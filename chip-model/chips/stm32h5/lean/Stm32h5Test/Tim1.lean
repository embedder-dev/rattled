module

meta import Stm32h5.Platform.Platform
meta import Chip.Exec.Interp

/-! Runs of TIM1, each `#guard` against RM0481 43 or ES0565 2.10.1. -/

namespace Stm32h5Test.Tim1
open Chip Stm32h5 Stm32h5.Desc

meta def storeEv (r : Revision) (a v : Nat) (answers : List Nat) (s : State) :
    Option (List Event × State) :=
  DevTree.run r.profile (platform.store s (BitVec.ofNat 32 a) .word (BitVec.ofNat 32 v)) answers

meta def store (r : Revision) (a v : Nat) (s : State) : Option State :=
  (storeEv r a v [] s).map (·.2)

meta def value (r : Revision) (a : Nat) (answers : List Nat := []) (s : State) : Option Nat :=
  (DevTree.run r.profile (platform.load s (BitVec.ofNat 32 a) .word) answers).map
    fun (_, v, _) => v.toNat

meta def inputEv (r : Revision) (x : Input) (answers : List Nat) (s : State) :
    Option (List Event × State) :=
  DevTree.run r.profile (platform.input s x) answers

meta def input (r : Revision) (x : Input) (s : State) : Option State :=
  (inputEv r x [] s).map (·.2)

meta def stepEv (r : Revision) (answers : List Nat) (s : State) : Option (List Event × State) :=
  DevTree.run r.profile (platform.step s) answers

meta def boot (r : Revision) : State := reset r (fun _ => 0) (fun _ => 0) (fun _ => true)

meta def t1 (off : Nat) : Nat := 0x4001_2C00 + off

/-- TIM1 and GPIOE clocked, PE9 (CH1) and PE15 (BKIN) on AF1. -/
meta def pins (r : Revision) : Option State :=
  store r RCC.APB2ENR.addr (1 <<< 11) (boot r) |>.bind
    (store r RCC.AHB2ENR.addr 0xC000_0010) |>.bind
    (store r 0x4202_1024 0x1000_0010) |>.bind
    (store r 0x4202_1000 0xBFFB_FFFF)

/-- PWM mode 1 on CH1 with preload, ARR 999 and CCR1 250, loaded by UG; break enabled. -/
meta def armed (r : Revision) (bdtr : Nat := 0x1400) : Option State :=
  (pins r).bind (store r (t1 0x2C) 999) |>.bind (store r (t1 0x34) 250) |>.bind
    (store r (t1 0x18) 0x68) |>.bind (store r (t1 0x20) 1) |>.bind (store r (t1 0x14) 1) |>.bind
    (store r (t1 0x44) bdtr)

-- Unclocked, TIM1 is stuck; clocked, ARR reads its reset value.
#guard (value .x (t1 0x2C) [] (boot .x)).isNone
#guard ((store .x RCC.APB2ENR.addr (1 <<< 11) (boot .x)).bind (value .x (t1 0x2C))) = some 0xFFFF

-- Until MOE is set the timer leaves CH1 to GPIO. Setting MOE with the counter stopped at 0 drives
-- CH1 active (CNT < CCR1); starting the counter makes it a 25 % wave.
#guard ((armed .x).bind (storeEv .x (t1 0x44) 0x9400 [])).map (·.1) =
  some [.timOut .one 1 (.level true)]
meta def running (r : Revision) (bdtr : Nat := 0x9400) : Option State :=
  (armed r).bind (store r (t1 0x44) bdtr) |>.bind (store r (t1 0x00) 0x81)
#guard ((armed .x).bind (store .x (t1 0x44) 0x9400) |>.bind (storeEv .x (t1 0x00) 0x81 [])).map
  (·.1) = some [.timOut .one 1 (.pwm 250 1000)]
-- Active low (CC1P) inverts the wave.
#guard ((running .x).bind (storeEv .x (t1 0x20) 3 [])).map (·.1) =
  some [.timOut .one 1 (.pwm 750 1000)]

-- With preload, a new CCR1 waits for the update event.
#guard ((running .x).bind (storeEv .x (t1 0x34) 500 [])).map (·.1) = some []
#guard ((running .x).bind (store .x (t1 0x34) 500) |>.bind (stepEv .x [0])).map (·.1) =
  some [.timOut .one 1 (.pwm 500 1000)]
-- The update sets UIF, which raises TIM1_UP with UIE.
#guard ((running .x).bind (store .x (t1 0x0C) 1) |>.bind (stepEv .x [0])).map
  (fun (_, s) => (s.irq 42, s.irq 44)) = some (true, false)
-- A running counter reads as any value up to ARR.
#guard ((running .x).bind (value .x (t1 0x24) [999])) = some 999
#guard ((running .x).bind (value .x (t1 0x24) [1000])).isNone

-- A break on BKIN (active low): MOE clears, BIF sets, CH1 goes to its idle level (OSSI = 1,
-- OIS1 = 0) at once.
meta def broken (r : Revision) (bdtr : Nat := 0x9400) (answers : List Nat := []) :
    Option (List Event × State) :=
  (running r bdtr).bind (inputEv r (.pin 79 false) answers)
#guard (broken .x).map (·.1) = some [.timOut .one 1 (.level false)]
#guard ((broken .x).bind fun (_, s) => value .x (t1 0x10) [] s).map (· &&& 0x80) = some 0x80
#guard ((broken .x).bind fun (_, s) => value .x (t1 0x44) [] s).map (· &&& 0x8000) = some 0
-- With OSSI = 0 the timer lets go of CH1 instead.
#guard (broken .x 0x9000).map (·.1) = some [.timOut .one 1 .released]
-- MOE cannot be set, nor BIF cleared, while the break is active; once BKIN is back high, both can.
#guard ((broken .x).bind fun (_, s) => (store .x (t1 0x44) 0x9400 s).bind (value .x (t1 0x44)))
  = some 0x1400
#guard ((broken .x).bind fun (_, s) => (store .x (t1 0x10) 0 s).bind (value .x (t1 0x10))) =
  some 0x80
#guard ((broken .x).bind fun (_, s) => (input .x (.pin 79 true) s).bind
  (storeEv .x (t1 0x44) 0x9400 [])).map (·.1) = some [.timOut .one 1 (.pwm 250 1000)]
-- With AOE, the next update sets MOE again once the break is gone.
#guard ((broken .x 0xD400).bind fun (_, s) => (input .x (.pin 79 true) s).bind
  (stepEv .x [0])).map (·.1) = some [.timOut .one 1 (.pwm 250 1000)]
-- A software break (BG) acts the same.
#guard ((running .x).bind (storeEv .x (t1 0x14) 0x80 [])).map (·.1) =
  some [.timOut .one 1 (.level false)]

-- With the BKIN filter on, a break waits for a step that finds BKIN still active.
#guard ((running .x 0x9_9400).bind (inputEv .x (.pin 79 false) [])).map (·.1) = some []
#guard ((running .x 0x9_9400).bind (input .x (.pin 79 false)) |>.bind (stepEv .x [5])).map
  (·.1) = some [.timOut .one 1 (.level false)]
#guard ((running .x 0x9_9400).bind (input .x (.pin 79 false)) |>.bind (input .x (.pin 79 true))
  |>.bind (value .x (t1 0x44))) = some 0x9_9400

-- Bidirectional mode (BKBID): a break pulls BKIN low, which holds the break until BKDSRM lets go.
meta def bidi : Nat := 0x1000_9400
#guard (broken .x bidi [0]).map (·.1) = some [.timOut .one 1 (.level false), .pin 79 false]
#guard ((broken .x bidi [0]).bind fun (_, s) => (input .x (.pin 79 true) s).map (·.breakActive .one))
  = some true
#guard ((broken .x bidi [0]).bind fun (_, s) => (input .x (.pin 79 true) s).bind
  (storeEv .x (t1 0x44) (bidi ||| 0x0400_0000) [])).map (·.1) = some [.pin 79 true]
-- ES0565 2.10.1, on every revision: the pin may stay undriven though the break happens.
#guard (broken .a bidi [1]).map (·.1) = some [.timOut .one 1 (.level false)]
#guard ((running .w bidi).bind (storeEv .w (t1 0x14) 0x80 [1])).map (·.1) =
  some [.timOut .one 1 (.level false)]

-- LOCK level 1 keeps BKE once BDTR has been written.
#guard ((armed .x 0x1500).bind (store .x (t1 0x44) 0x8000) |>.bind (value .x (t1 0x44))) =
  some 0x9100

-- Outside the model: complementary outputs, input capture, centre-aligned counting, break2.
#guard ((armed .x).bind (store .x (t1 0x20) 5)).isNone
#guard ((armed .x).bind (store .x (t1 0x18) 0x69)).isNone
#guard ((armed .x).bind (store .x (t1 0x00) 0x21)).isNone
#guard ((armed .x).bind (store .x (t1 0x44) 0x0100_1400)).isNone
-- Moving CH1's pin to an alternate function no model handles is stuck.
#guard ((armed .x).bind (store .x 0x4202_1024 0x1000_0020)).isNone

end Stm32h5Test.Tim1

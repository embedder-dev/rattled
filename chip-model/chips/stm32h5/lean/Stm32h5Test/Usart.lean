module

meta import Stm32h5.Platform.Platform
meta import Chip.Exec.Interp

/-! Runs of USART3 and USART2, each `#guard` against RM0481 56 or ES0565 2.16. -/

namespace Stm32h5Test.Usart
open Chip Stm32h5 Stm32h5.Desc

meta def store (r : Revision) (a v : Nat) (s : State) : Option State :=
  (DevTree.run r.profile (platform.store s (BitVec.ofNat 32 a) .word (BitVec.ofNat 32 v)) []).map
    (·.2)

meta def load (r : Revision) (a : Nat) (s : State) : Option (Nat × State) :=
  (DevTree.run r.profile (platform.load s (BitVec.ofNat 32 a) .word) []).map
    fun (_, v, s) => (v.toNat, s)

meta def value (r : Revision) (a : Nat) (s : State) : Option Nat := (load r a s).map (·.1)

meta def settle (r : Revision) (i : Nat) (s : State) : Option State :=
  (DevTree.run r.profile (platform.step s) [i]).map (·.2)

meta def boot (r : Revision) : State := reset r (fun _ => 0) (fun _ => 0)

meta def inputA (r : Revision) (x : Input) (answers : List Nat) (s : State) : Option State :=
  (DevTree.run r.profile (platform.input s x) answers).map (·.2)

/-- `n` steps of the platform, each settling the first thing that is settling. -/
meta def steps (r : Revision) : Nat → State → Option State
  | 0, s => some s
  | n + 1, s => (settle r 0 s).bind (steps r n)

/-- A step, with the events it shows. -/
meta def stepEv (r : Revision) (i : Nat) (s : State) : Option (List Event × State) :=
  DevTree.run r.profile (platform.step s) [i]

meta def u3 (off : Nat) : Nat := 0x4000_4800 + off

/-- USART3 and GPIOD clocked, PD8 and PD9 on AF7, and the USART set up as `cr3` and `cr1`
say, with BRR 0x116 (115,200 baud from the 32 MHz PCLK1). -/
meta def setup (r : Revision) (cr1 : Nat := 0x0D) (cr3 : Nat := 0) : Option State :=
  store r RCC.APB1LENR.addr (1 <<< 18) (boot r) |>.bind
    (store r RCC.AHB2ENR.addr 0xC000_0008) |>.bind
    (store r 0x4202_0C24 0x77) |>.bind
    (store r 0x4202_0C00 0xFFFA_FFFF) |>.bind
    (store r (u3 0x0C) 0x116) |>.bind
    (store r (u3 0x08) cr3) |>.bind
    (store r (u3 0x00) cr1)

/-- Set up, then TEACK and REACK settle. -/
meta def ready (r : Revision) (cr1 : Nat := 0x0D) (cr3 : Nat := 0) : Option State :=
  (setup r cr1 cr3).bind (steps r 2)

meta def isr (r : Revision) (s : State) : Option Nat := value r (u3 0x1C) s

-- Unclocked, USART3 is stuck; clocked, ISR reads its reset value, TXE and TC set.
#guard (value .x (u3 0x1C) (boot .x)).isNone
#guard ((store .x RCC.APB1LENR.addr (1 <<< 18) (boot .x)).bind (isr .x)) = some 0xC0

-- TEACK and REACK follow TE and RE in later steps.
#guard ((setup .x).bind (isr .x)) = some 0xC0
#guard ((ready .x).bind (isr .x)) = some 0x60_00C0

-- A frame out: writing TDR clears TXE and TC; TDR moves to the shift register and TXE sets;
-- the frame leaves on PD8 and TC sets.
meta def written (r : Revision) : Option State := (ready r).bind (store r (u3 0x28) 0x41)
#guard ((written .x).bind (isr .x)) = some 0x60_0000
#guard ((written .x).bind (steps .x 1) |>.bind (isr .x)) = some 0x60_0080
#guard ((written .x).bind (steps .x 1) |>.bind (stepEv .x 0)).map (·.1) =
  some [.serialTx 3 0x41]
#guard ((written .x).bind (steps .x 2) |>.bind (isr .x)) = some 0x60_00C0

-- TDR must be written only while TXE is set, and only with TE set (RM0481 56.8.14, 56.5.6).
#guard ((written .x).bind (store .x (u3 0x28) 0x42)).isNone
#guard ((ready .x 0x05).bind (store .x (u3 0x28) 0x42)).isNone
-- TE may not clear while a frame goes out; once TC is set it may.
#guard ((written .x).bind (store .x (u3 0x00) 0x05)).isNone
#guard ((written .x).bind (steps .x 2) |>.bind (store .x (u3 0x00) 0x05)).isSome

-- Without PD8 on AF7 the frame goes nowhere outside the chip; moving PD8 to an alternate
-- function no model handles is stuck.
#guard ((written .x).bind (store .x 0x4202_0C00 0xFFF9_FFFF) |>.bind (steps .x 1) |>.bind
  (stepEv .x 0)).map (·.1) = some []
#guard ((written .x).bind (store .x 0x4202_0C24 0x70)).isNone

-- Even parity in the top bit of an 8-bit frame: 0x41 has two ones, 0x43 three.
meta def sendParity (c : Nat) : Option (List Event × State) :=
  (ready .x 0x40D).bind (store .x (u3 0x28) c) |>.bind (steps .x 1) |>.bind (stepEv .x 0)
#guard (sendParity 0x41).map (·.1) = some [.serialTx 3 0x41]
#guard (sendParity 0x43).map (·.1) = some [.serialTx 3 0xC3]

-- A break request sends a break, then SBKF clears.
#guard ((ready .x).bind (store .x (u3 0x18) 2) |>.bind (stepEv .x 0)).map (·.1) =
  some [.serialBreak 3]

-- Fields locked while UE = 1, modes outside the model, and bad baud rates are stuck.
#guard ((ready .x).bind (store .x (u3 0x0C) 0x200)).isNone
#guard ((ready .x).bind (store .x (u3 0x08) 0x800)).isNone
#guard ((ready .x).bind (store .x (u3 0x08) 0x1)).isSome
#guard ((ready .x).bind (store .x (u3 0x00) 0x2000_000D)).isNone
#guard ((store .x RCC.APB1LENR.addr (1 <<< 18) (boot .x)).bind (store .x (u3 0x00) 0x0D)).isNone
#guard ((store .x RCC.APB1LENR.addr (1 <<< 18) (boot .x)).bind (store .x (u3 0x04) 0x4000)).isNone

-- A frame in: RXNE sets and RDR holds it; reading RDR clears RXNE.
meta def got (r : Revision) (f : Usart.Frame) (answers : List Nat := []) (cr3 : Nat := 0)
    (cr1 : Nat := 0x0D) : Option State :=
  (ready r cr1 cr3).bind (inputA r (.serialRx 3 f) answers)
#guard ((got .x { bits := 0x42 }).bind (isr .x)) = some 0x60_00E0
#guard ((got .x { bits := 0x42 }).bind (load .x (u3 0x24))).map
  (fun (v, s) => (v, s.reg (u3 0x1C))) = some (0x42, 0x60_00C0)

-- A second frame before RDR is read is lost to an overrun; RDR keeps the first. With OVRDIS it
-- overwrites RDR instead.
#guard ((got .x { bits := 0x42 }).bind (inputA .x (.serialRx 3 { bits := 0x43 }) []) |>.bind
  (load .x (u3 0x24))).map (fun (v, s) => (v, s.reg (u3 0x1C))) = some (0x42, 0x60_00C8)
#guard ((got .x { bits := 0x42 } [] 0x1000).bind (inputA .x (.serialRx 3 { bits := 0x43 }) [])
  |>.bind (load .x (u3 0x24))).map (fun (v, s) => (v, s.reg (u3 0x1C))) = some (0x43, 0x60_00C0)

-- Noise on a data bit sets NE with three samples; a bad stop bit sets FE; a break reads 0 with FE.
#guard ((got .x { bits := 0x42, noise := .dataBit }).bind (isr .x)) = some 0x60_00E4
#guard ((got .x { bits := 0x42, badStop := true }).bind (isr .x)) = some 0x60_00E2
#guard ((got .x { bits := 0x42, brk := true }).bind (value .x (u3 0x24))) = some 0

-- ICR clears the flags it names.
#guard ((got .x { bits := 0x42, badStop := true }).bind (store .x (u3 0x20) 2) |>.bind
  (isr .x)) = some 0x60_00E0

-- The interrupt line: RXNEIE with RXNE.
#guard ((got .x { bits := 0x42 }).map (·.irq 60)) = some false
#guard ((ready .x 0x2D).bind (inputA .x (.serialRx 3 { bits := 0x42 }) []) |>.map (·.irq 60)) =
  some true

-- IDLE sets once after a frame, and not again until the next one.
#guard ((got .x { bits := 0x42 }).bind (inputA .x (.serialIdle 3) []) |>.bind (isr .x)) =
  some 0x60_00F0
#guard ((ready .x).bind (inputA .x (.serialIdle 3) []) |>.bind (isr .x)) = some 0x60_00C0

-- ES0565 2.16.1: a glitch in the second half of the stop bit. Revision A receives the frame as
-- sent and refuses the upset. Revision X may receive it shifted down a bit with the top bit set
-- and no flag, as the bench measured, and nothing else; the next frame is unharmed.
meta def glitch : Usart.Frame := { bits := 0x42, stopGlitch := true }
#guard ((got .a glitch [0]).bind (value .a (u3 0x24))) = some 0x42
#guard (got .a glitch [1, 0]).isNone
#guard ((got .x glitch [0]).bind (value .x (u3 0x24))) = some 0x42
#guard ((got .x glitch [1, 0]).bind (load .x (u3 0x24))).map
  (fun (v, s) => (v, s.reg (u3 0x1C))) = some (0xA1, 0x60_00C0)
#guard (got .x glitch [1, 1]).isNone
meta def thenB (r : Revision) (s : State) : Option Nat :=
  (load r (u3 0x24) s).bind fun (_, t) =>
    ((inputA r (.serialIdle 3) [] t).bind (inputA r (.serialRx 3 { bits := 0x43 }) [])).bind
      (value r (u3 0x24))
#guard ((got .x glitch [1, 0]).bind (thenB .x)) = some 0x43
-- Outside what was measured, here with parity, X keeps the erratum's wide reading: any data and
-- flags, and the next frame may be lost.
#guard ((got .x glitch [1, 0x99, 2] (cr1 := 0x40D)).bind (load .x (u3 0x24))).map
  (fun (v, s) => (v, s.reg (u3 0x1C))) = some (0x99, 0x60_00C2)
-- Revision W, which no bench has measured, keeps it everywhere.
#guard ((got .w glitch [1, 1, 0x99, 2]).bind (load .w (u3 0x24))).map
  (fun (v, s) => (v, s.reg (u3 0x1C))) = some (0x99, 0x60_00C2)
#guard ((got .w glitch [1, 1, 0x99, 0]).bind (load .w (u3 0x24)) |>.bind fun (_, s) =>
  (inputA .w (.serialRx 3 { bits := 0x43 }) [1] s).bind (isr .w)) = some 0x60_00C0
-- ...or a frame that was never sent may arrive.
#guard ((got .w glitch [1, 1, 0x99, 0]).bind (load .w (u3 0x24)) |>.bind fun (_, s) =>
  (DevTree.run Revision.w.profile (platform.step s) [0, 0x17, 0]).map (·.2) |>.bind
    (value .w (u3 0x24))) = some 0x17

-- With RE set and PD9 off AF7 (here in analog mode), the receiver may take any frame, such as a
-- break: data 0 with FE (and CMF, since ADD is 0).
meta def stray (answers : List Nat) : Option (Nat × State) :=
  ((ready .x).bind (store .x 0x4202_0C00 0xFFFF_FFFF)).bind fun s =>
    ((DevTree.run Revision.x.profile (platform.step s) answers).map (·.2)).bind (load .x (u3 0x24))
#guard (stray [0, 0, 2]).map (fun (v, s) => (v, s.reg (u3 0x1C))) = some (0, 0x62_00C2)

-- ES0565 2.16.5: with ONEBIT = 1, start-bit noise may set NE on every revision; RM0481 says it
-- never does.
#guard ((got .w { bits := 0x42, noise := .startBit } [1] 0x800).bind (isr .w)) = some 0x60_00E4
#guard ((got .w { bits := 0x42, noise := .startBit } [0] 0x800).bind (isr .w)) = some 0x60_00E0

-- USART2 on PD5 and PD6, the 2.16.1 reproducer's receiver, answers at its own base.
#guard ((store .x RCC.APB1LENR.addr (1 <<< 17) (boot .x)).bind (value .x 0x4000_441C)) =
  some 0xC0

end Stm32h5Test.Usart

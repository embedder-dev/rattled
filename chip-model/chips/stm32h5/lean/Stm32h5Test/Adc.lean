module

meta import Stm32h5.Platform.Platform
meta import Chip.Exec.Interp

/-! Runs of ADC1, each `#guard` against RM0481 28. -/

namespace Stm32h5Test.Adc
open Chip Stm32h5 Stm32h5.Desc

meta def store (r : Revision) (a v : Nat) (s : State) : Option State :=
  (DevTree.run r.profile (platform.store s (BitVec.ofNat 32 a) .word (BitVec.ofNat 32 v))
    []).map (·.2)

meta def loadSt (r : Revision) (a : Nat) (answers : List Nat := []) (s : State) :
    Option (Nat × State) :=
  (DevTree.run r.profile (platform.load s (BitVec.ofNat 32 a) .word) answers).map
    fun (_, v, t) => (v.toNat, t)

meta def value (r : Revision) (a : Nat) (answers : List Nat := []) (s : State) : Option Nat :=
  (loadSt r a answers s).map (·.1)

meta def input (r : Revision) (x : Input) (s : State) : Option State :=
  (DevTree.run r.profile (platform.input s x) []).map (·.2)

meta def step (r : Revision) (answers : List Nat) (s : State) : Option State :=
  (DevTree.run r.profile (platform.step s) answers).map (·.2)

meta def boot (r : Revision) : State := reset r (fun _ => 0) (fun _ => 0) (fun _ => true)

meta def a1 (off : Nat) : Nat := 0x4202_8000 + off

meta def bits (a : Nat) (s : State) : Nat := (s.reg a).toNat

/-- ADVREGEN, the bit that keeps the regulator on in every later write to ADC_CR. -/
meta def reg : Nat := 0x1000_0000

/-- ADC1 clocked, out of deep power-down, its regulator on. -/
meta def powered (r : Revision) : Option State :=
  store r RCC.AHB2ENR.addr 0xC000_0400 (boot r) |>.bind (store r (a1 0x08) 0) |>.bind
    (store r (a1 0x08) reg)

/-- Calibrated, enabled and ready. -/
meta def ready (r : Revision) : Option State :=
  (powered r).bind (store r (a1 0x08) (reg ||| 0x8000_0000)) |>.bind (step r [0, 0x55]) |>.bind
    (store r (a1 0x08) (reg ||| 1)) |>.bind (step r [0])

/-- Ready, with channel 3 at 2000 and channel 5 at 200, converting `sqr1` with `cfgr`. -/
meta def started (r : Revision) (cfgr : Nat := 0x8000_0000) (sqr1 : Nat := 3 <<< 6)
    (ier : Nat := 0) : Option State :=
  (ready r).bind (input r (.analog 3 2000)) |>.bind (input r (.analog 5 200)) |>.bind
    (store r (a1 0x0C) cfgr) |>.bind (store r (a1 0x30) sqr1) |>.bind
    (store r (a1 0x04) ier) |>.bind
    (store r (a1 0x08) (reg ||| 0x5))

-- Unclocked, ADC1 and its common registers are stuck; clocked, ADC_CR reads DEEPPWD.
#guard (value .x (a1 0x08) [] (boot .x)).isNone
#guard (value .x 0x4202_8308 [] (boot .x)).isNone
#guard ((store .x RCC.AHB2ENR.addr 0xC000_0400 (boot .x)).bind (value .x (a1 0x08))) =
  some 0x2000_0000

-- Calibration ends in a step of its own with some calibration factor; then ADEN gives ADRDY,
-- which raises ADC1's interrupt with ADRDYIE.
#guard ((powered .x).bind (store .x (a1 0x08) (reg ||| 0x8000_0000)) |>.bind
    (step .x [0, 0x55])).map
  (fun s => (bits (a1 0x08) s, bits (a1 0xB4) s)) = some (reg, 0x55)
#guard (ready .x).map (fun s => (bits (a1 0x00) s, s.irq 37)) = some (1, false)
#guard ((ready .x).bind (store .x (a1 0x04) 1)).map (·.irq 37) = some true

-- One conversion of channel 3: EOSMP, EOC and EOS, and ADSTART clears in single mode. Reading
-- ADC_DR gives the code and clears EOC.
#guard ((started .x).bind (step .x [0])).map (fun s => (bits (a1 0x00) s, bits (a1 0x08) s)) =
  some (0xF, reg ||| 1)
#guard ((started .x).bind (step .x [0]) |>.bind (loadSt .x (a1 0x40))).map
  (fun (v, s) => (v, bits (a1 0x00) s)) = some (2000, 0xB)
-- EOC raises the interrupt with EOCIE, which cannot change while converting; writing 1 to EOS
-- clears it.
#guard ((started .x (ier := 4)).bind (step .x [0])).map (·.irq 37) = some true
#guard ((started .x).bind (store .x (a1 0x04) 4)).isNone
#guard ((started .x).bind (step .x [0]) |>.bind (store .x (a1 0x00) 8)).map (bits (a1 0x00)) =
  some 0x7

-- Resolution and alignment: 8 bits right-aligned, and 10 bits left-aligned.
#guard ((started .x 0x8000_0010).bind (step .x [0]) |>.bind (value .x (a1 0x40))) = some 125
#guard ((started .x 0x8000_8008).bind (step .x [0]) |>.bind (value .x (a1 0x40))) = some 32000

-- Channel 19 (PA5) converts like any external channel; channel 16, inside the chip, is stuck.
#guard ((ready .x).bind (input .x (.analog 19 1234)) |>.bind (store .x (a1 0x0C) 0x8000_0000) |>.bind
    (store .x (a1 0x30) (19 <<< 6)) |>.bind (store .x (a1 0x08) (reg ||| 0x5)) |>.bind
    (step .x [0]) |>.bind (value .x (a1 0x40))) = some 1234
#guard ((ready .x).bind (store .x (a1 0x0C) 0x8000_0000) |>.bind (store .x (a1 0x30) (16 <<< 6))
    |>.bind (store .x (a1 0x08) (reg ||| 0x5)) |>.bind (step .x [0])).isNone

-- Continuous mode over two ranks (channels 3 and 5): EOS comes with the second, and ADSTART
-- stays set.
meta def cont (r : Revision) (cfgr : Nat := 0x8000_2000) : Option State :=
  started r cfgr (1 ||| 3 <<< 6 ||| 5 <<< 12)
#guard ((cont .x).bind (step .x [0]) |>.bind (loadSt .x (a1 0x40))).map
  (fun (v, s) => (v, bits (a1 0x00) s &&& 0x8)) = some (2000, 0)
#guard ((cont .x).bind (step .x [0]) |>.bind (loadSt .x (a1 0x40)) |>.bind (step .x [0] ·.2)).map
  (fun s => (bits (a1 0x40) s, bits (a1 0x00) s &&& 0x8, bits (a1 0x08) s &&& 4)) =
  some (200, 8, 4)

-- Overrun: with OVRMOD = 1 the newer data overwrite ADC_DR and OVR sets.
#guard ((cont .x 0x8000_3000).bind (step .x [0]) |>.bind (step .x [0])).map
  (fun s => (bits (a1 0x40) s, bits (a1 0x00) s &&& 0x10)) = some (200, 0x10)
-- With OVRMOD = 0 ADC_DR keeps the older data, and OVR may or may not set yet.
#guard ((cont .x).bind (step .x [0]) |>.bind (step .x [0, 1])).map
  (fun s => (bits (a1 0x40) s, bits (a1 0x00) s &&& 0x10)) = some (2000, 0x10)
#guard ((cont .x).bind (step .x [0]) |>.bind (step .x [0, 0])).map
  (fun s => (bits (a1 0x40) s, bits (a1 0x00) s &&& 0x10)) = some (2000, 0)

-- ADSTP stops a continuous sequence in a step of its own.
#guard ((cont .x).bind (store .x (a1 0x08) (reg ||| 0x15)) |>.bind (step .x [0])).map
  (bits (a1 0x08)) = some (reg ||| 1)
-- ADDIS turns ADC1 off: ADEN clears in a step of its own.
#guard ((ready .x).bind (store .x (a1 0x08) (reg ||| 3)) |>.bind (step .x [0])).map
  (bits (a1 0x08)) = some reg

-- Analog watchdog 1 on all channels, window 0 to 1000: 2000 sets AWD1, 200 does not.
meta def guarded (r : Revision) (ch : Nat) : Option State :=
  (ready r).bind (input r (.analog 3 2000)) |>.bind (input r (.analog 5 200)) |>.bind
    (store r (a1 0x20) (1000 <<< 16)) |>.bind (store r (a1 0x0C) 0x8080_0000) |>.bind
    (store r (a1 0x30) (ch <<< 6)) |>.bind (store r (a1 0x08) (reg ||| 0x5)) |>.bind
    (step r [0])
#guard (guarded .x 3).map (bits (a1 0x00) · &&& 0x80) = some 0x80
#guard (guarded .x 5).map (bits (a1 0x00) · &&& 0x80) = some 0

-- What RM0481 28.4.10 forbids is stuck: ADSTART before ADRDY, ADCAL with ADEN, changing the
-- configuration or the regulator while converting, and the clock mode with ADC1 enabled.
#guard ((powered .x).bind (store .x (a1 0x08) (reg ||| 1)) |>.bind
  (store .x (a1 0x08) (reg ||| 5))).isNone
#guard ((ready .x).bind (store .x (a1 0x08) (reg ||| 0x8000_0001))).isNone
#guard ((cont .x).bind (store .x (a1 0x0C) 0x8000_2004)).isNone
#guard ((ready .x).bind (store .x (a1 0x08) 1)).isNone
#guard ((ready .x).bind (store .x 0x4202_8308 (1 <<< 16))).isNone
#guard ((powered .x).bind (store .x 0x4202_8308 (1 <<< 16))).isSome
-- What the model leaves out is stuck: injected conversions, hardware triggers, oversampling,
-- the internal channels, and writes to ADC_DR.
#guard ((ready .x).bind (store .x (a1 0x08) (reg ||| 9))).isNone
#guard ((ready .x).bind (store .x (a1 0x0C) 0x8000_0400)).isNone
#guard ((ready .x).bind (store .x (a1 0x10) 1)).isNone
#guard ((started .x 0x8000_0000 (17 <<< 6)).bind (step .x [0])).isNone
#guard ((ready .x).bind (store .x (a1 0x40) 1)).isNone

end Stm32h5Test.Adc

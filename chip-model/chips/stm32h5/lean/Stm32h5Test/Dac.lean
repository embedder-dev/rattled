module

meta import Stm32h5.Platform.Platform
meta import Chip.Exec.Interp

/-! Runs of DAC1, each `#guard` against RM0481 30. -/

namespace Stm32h5Test.Dac
open Chip Stm32h5 Stm32h5.Desc

meta def run (r : Revision) (a v : Nat) (s : State) : Option (List Event × State) :=
  DevTree.run r.profile (platform.store s (BitVec.ofNat 32 a) .word (BitVec.ofNat 32 v)) []

meta def store (r : Revision) (a v : Nat) (s : State) : Option State := (run r a v s).map (·.2)

meta def value (r : Revision) (a : Nat) (s : State) : Option Nat :=
  (DevTree.run r.profile (platform.load s (BitVec.ofNat 32 a) .word) []).map fun (_, v, _) =>
    v.toNat

meta def step (r : Revision) (answers : List Nat) (s : State) : Option State :=
  (DevTree.run r.profile (platform.step s) answers).map (·.2)

meta def boot (r : Revision) : State := reset r (fun _ => 0) (fun _ => 0) (fun _ => true)

meta def d1 (off : Nat) : Nat := 0x4202_8400 + off

/-- The DAC events of a run, as channel and code. -/
meta def outs (es : List Event) : List (Nat × Option Nat) :=
  es.filterMap fun | .dacOut ch code => some (ch, code) | _ => none

/-- DAC1 clocked. -/
meta def clocked (r : Revision) : Option State := store r RCC.AHB2ENR.addr 0xC000_0800 (boot r)

/-- Channel 2 unbuffered with HFSEL for AHB above 80 MHz, then on. -/
meta def on2 (r : Revision) : Option State :=
  (clocked r).bind (store r (d1 0x3C) 0x2_4000) |>.bind (store r (d1 0x00) 0x1_0000)

-- Unclocked, DAC1 is stuck.
#guard (value .x (d1 0x00) (boot .x)).isNone
#guard (store .x (d1 0x00) 0x1_0000 (boot .x)).isNone

-- MODE2 at 010 with HFSEL 01 is modelled; MODE1 at 001 (internal connection) and HFSEL 11 are
-- not.
#guard ((clocked .x).bind (store .x (d1 0x3C) 0x2_4000)).isSome
#guard ((clocked .x).bind (store .x (d1 0x3C) 0x1)).isNone
#guard ((clocked .x).bind (store .x (d1 0x3C) 0xC000)).isNone

-- Enabling channel 2 shows it at DOR2's code, 0 after reset; DAC2RDY follows in a step.
#guard ((clocked .x).bind (store .x (d1 0x3C) 0x2_4000) |>.bind (run .x (d1 0x00) 0x1_0000)).map
  (outs ·.1) = some [(2, some 0)]
#guard ((on2 .x).bind (value .x (d1 0x34))) = some 0
#guard ((on2 .x).bind (step .x [0]) |>.bind (value .x (d1 0x34))) = some 0x0800_0000

-- A write to DHR12R2 moves to DOR2 and the pin; bits above 12 are dropped.
#guard ((on2 .x).bind (run .x (d1 0x14) 2048)).map (outs ·.1) = some [(2, some 2048)]
#guard ((on2 .x).bind (store .x (d1 0x14) 2048) |>.bind (value .x (d1 0x30))) = some 2048
#guard ((on2 .x).bind (store .x (d1 0x14) 0x1234) |>.bind (value .x (d1 0x30))) = some 0x234

-- Writing the same code again shows nothing; turning the channel off shows it undriven.
#guard ((on2 .x).bind (store .x (d1 0x14) 2048) |>.bind (run .x (d1 0x14) 2048)).map (outs ·.1) =
  some []
#guard ((on2 .x).bind (store .x (d1 0x14) 2048) |>.bind (run .x (d1 0x00) 0)).map (outs ·.1) =
  some [(2, none)]

-- MODE2 cannot change while EN2 is set; the same MCR value can be written again.
#guard ((on2 .x).bind (store .x (d1 0x3C) 0x4000)).isNone
#guard ((on2 .x).bind (store .x (d1 0x3C) 0x2_4000)).isSome

-- A trigger (TEN2) and the other data holding registers are stuck.
#guard ((on2 .x).bind (store .x (d1 0x00) 0x3_0000)).isNone
#guard ((on2 .x).bind (store .x (d1 0x20) 0)).isNone

end Stm32h5Test.Dac

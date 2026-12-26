module

meta import Stm32h5.Platform.Platform
meta import Chip.Exec.Interp

/-! Runs of the platform alone, answered by the oracle interpreter. Each `#guard` checks one
behaviour against RM0481 or ES0565. -/

namespace Stm32h5Test
open Chip Stm32h5 Stm32h5.Desc

meta def store (r : Revision) (a v : Nat) (s : State) : Option State :=
  (DevTree.run r.profile (platform.store s (BitVec.ofNat 32 a) .word (BitVec.ofNat 32 v)) []).map
    (·.2)

/-- A store, with the events it shows. -/
meta def storeEv (r : Revision) (a v : Nat) (s : State) : Option (List Event × State) :=
  DevTree.run r.profile (platform.store s (BitVec.ofNat 32 a) .word (BitVec.ofNat 32 v)) []

meta def input (r : Revision) (x : Input) (s : State) : Option State :=
  (DevTree.run r.profile (platform.input s x) []).map (·.2)

meta def load (r : Revision) (a : Nat) (answers : List Nat := []) (s : State) : Option (Nat × State) :=
  (DevTree.run r.profile (platform.load s (BitVec.ofNat 32 a) .word) answers).map
    fun (_, v, s) => (v.toNat, s)

meta def value (r : Revision) (a : Nat) (s : State) : Option Nat := (load r a [] s).map (·.1)

/-- A step of the platform in which the `i`th thing that is settling settles. -/
meta def settle (r : Revision) (i : Nat := 0) (s : State) : Option State :=
  (DevTree.run r.profile (platform.step s) [i]).map (·.2)

meta def image : Nat → BitVec 8 := fun a => BitVec.ofNat 8 a

meta def boot (r : Revision) : State := reset r image fun _ => 0

-- DBGMCU_IDCODE: REV_ID over DEV_ID 0x484 (RM0481 66.12.4).
#guard value .x DBGMCU.IDCODE.addr (boot .x) = some 0x1007_6484
#guard value .a DBGMCU.IDCODE.addr (boot .a) = some 0x1000_6484

-- Reset values that RM0481 gives and the SVD does not.
#guard value .x PWR.VOSSR.addr (boot .x) = some 0x2008
#guard value .x RCC.CR.addr (boot .x) = some 0x2B
#guard value .x FLASH.ACR.addr (boot .x) = some 0x13

-- After reset the core runs at 32 MHz from HSI/2 in VOS3, with three wait states.
#guard (boot .x).hclkHz = some 32_000_000
#guard (boot .x).clockOk && (boot .x).latencyOk

-- Flash reads the image, little-endian, with no choice in VOS3.
#guard value .a 0x0800_0004 (boot .a) =
  some (4 + 5 * 0x100 + 6 * 0x1_0000 + 7 * 0x100_0000)

-- Selecting VOS0: VOSRDY reads 0 until VCORE settles, then 1.
meta def vos0 (r : Revision) : Option State := store r PWR.VOSCR.addr 0x30 (boot r)
#guard ((vos0 .x).bind (value .x PWR.VOSSR.addr)) = some 0xC000
#guard ((vos0 .x).bind (settle .x) |>.bind (value .x PWR.VOSSR.addr)) = some 0xE008

-- ES0565 2.2.18: while VCORE moves, a flash read on revision A may fail, set ECCD and raise
-- the NMI; on revision X it may not.
#guard ((vos0 .a).bind (load .a 0x0800_0000 [1, 5, 7])).map (fun (v, s) => (v, s.irq nmiLine)) =
  some (5, true)
#guard ((vos0 .x).bind (load .x 0x0800_0000 [1, 5, 7])).isNone
#guard ((vos0 .x).bind (load .x 0x0800_0000 [0])).isSome

-- In VOS1, once settled, revision Z may still fail and revision W may not.
meta def vos1 (r : Revision) : Option State := (store r PWR.VOSCR.addr 0x20 (boot r)).bind (settle r)
#guard ((vos1 .z).bind (load .z 0x0800_0000 [1, 0, 0])).isSome
#guard ((vos1 .w).bind (load .w 0x0800_0000 [1, 0, 0])).isNone

-- Writing 1 to ECCD clears it, and the NMI with it.
#guard ((vos0 .a).bind (load .a 0x0800_0000 [1, 5, 7]) |>.bind fun (_, s) =>
  store .a FLASH.ECCDETR.addr 0x8000_0000 s).map (·.irq nmiLine) = some false

/-- PLL1 from HSI/2: DIVM 4 gives 8 MHz (PLL1RGE 3), N = 62 a 496 MHz VCO, P = 2 248 MHz. -/
meta def pllSetup (r : Revision) (s : State) : Option State :=
  (store r RCC.PLL1CFGR.addr ((4 <<< 8) ||| (1 <<< 16) ||| (3 <<< 2) ||| 1) s).bind
    (store r RCC.PLL1DIVR.addr (61 ||| (1 <<< 9))) |>.bind
    (store r RCC.CR.addr (0x2B ||| (1 <<< 24))) |>.bind (settle r)

meta def at248 (r : Revision) : Option State :=
  (vos0 r).bind (settle r) |>.bind (store r FLASH.ACR.addr 0x25) |>.bind (pllSetup r) |>.bind
    (store r RCC.CFGR1.addr 3) |>.bind (settle r)

#guard (at248 .x).map (·.hclkHz) = some (some 248_000_000)
#guard ((at248 .x).bind (value .x 0x0800_0000)).isSome
#guard ((at248 .x).bind (settle .x)).isSome

/-- Raising the clock before VCORE: the state is beyond what VOS3 allows. -/
meta def tooFast : Option State :=
  (store .x FLASH.ACR.addr 0x25 (boot .x)).bind (pllSetup .x) |>.bind
    (store .x RCC.CFGR1.addr 3) |>.bind (settle .x)
#guard tooFast.map (·.clockOk) = some false
#guard (tooFast.bind (settle .x)).isNone

-- Too few wait states: a flash read is stuck.
#guard ((at248 .x).bind (store .x FLASH.ACR.addr 0x24) |>.bind (value .x 0x0800_0000)).isNone

-- Changing PLL1's setup while it runs, or stopping it while it clocks the system, is stuck.
#guard ((at248 .x).bind (store .x RCC.PLL1DIVR.addr (61 ||| (3 <<< 9)))).isNone
#guard ((at248 .x).bind (store .x RCC.PLL1CFGR.addr ((4 <<< 8) ||| (3 <<< 2) ||| 1))).isNone
#guard ((at248 .x).bind (store .x RCC.CR.addr 0x2B)).isNone

-- GPIO: LD1 is PB0 (UM3115). Unclocked, the port is stuck; clocked, PB0 as output, BSRR
-- drives it high and BRR low, and each change is an event on line 16.
#guard (value .x 0x4202_0400 (boot .x)).isNone
meta def portB : Option State :=
  store .x RCC.AHB2ENR.addr 0xC000_0002 (boot .x) |>.bind (store .x 0x4202_0400 0xFFFF_FEBD)
#guard (portB.bind (value .x 0x4202_0400)) = some 0xFFFF_FEBD
#guard (portB.bind (storeEv .x 0x4202_0418 1)).map (·.1) = some [.pin 16 true]
#guard (portB.bind (store .x 0x4202_0418 1) |>.bind (storeEv .x 0x4202_0428 1)).map (·.1) =
  some [.pin 16 false]
#guard (portB.bind (store .x 0x4202_0418 1) |>.bind (value .x 0x4202_0414)) = some 1
-- Setting and resetting a bit in one BSRR write: setting wins.
#guard (portB.bind (store .x 0x4202_0418 0x0001_0001) |>.bind (value .x 0x4202_0414)) = some 1
-- IDR reads the driven level of an output, the line of an input, and 0 in analog mode.
#guard (portB.bind (store .x 0x4202_0418 1) |>.bind (value .x 0x4202_0410)) = some 1
#guard (portB.bind (store .x 0x4202_0400 0xFFFF_FEBC) |>.bind (input .x (.pin 16 true)) |>.bind
  (value .x 0x4202_0410)) = some 1
#guard (portB.bind (input .x (.pin 17 true)) |>.bind (value .x 0x4202_0410)) = some 0
-- Switching a pin to an alternate function, and the lock register, are stuck.
#guard (portB.bind (store .x 0x4202_0400 0xFFFF_FEBE)).isNone
#guard (portB.bind (store .x 0x4202_041C 0x1_0001)).isNone

-- Peripherals without a model and reserved addresses are stuck.
#guard (value .x 0x4001_2C00 (boot .x)).isNone
#guard (value .x 0x3000_0000 (boot .x)).isNone

end Stm32h5Test

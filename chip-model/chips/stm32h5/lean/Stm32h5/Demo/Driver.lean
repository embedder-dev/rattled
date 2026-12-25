module

public import Chip.Machine.Machine
public import Stm32h5.Platform.Platform

/-! Two clock-setup drivers for the ES0565 2.2.18 demo, on a core that runs a fixed list of
register writes and polls. Each instruction is fetched from flash or SRAM before it runs, which
is all that 2.2.18 needs to see of a core: where the code runs from while VCORE changes. The core
does not take exceptions; what the demo proves is whether the NMI is raised.

`vos1At100` raises the clock to 100 MHz in VOS1, running from flash throughout. `vos0At248`
follows the erratum's workaround: it raises VCORE from VOS3 to VOS0 in code that runs from SRAM,
waits there until VCORE has reached VOS0, and only then goes back to flash and raises the clock to
248 MHz. -/

@[expose] public section
namespace Stm32h5.Demo
open Chip Chip.Desc Stm32h5.Desc

/-- What an instruction does once fetched. -/
inductive Op
  /-- Write the word `v` to the register at `a`. -/
  | store (a v : Nat)
  /-- Read the register at `a`, and go on only once its field `f` reads `x`. -/
  | poll (a : Nat) (f : Field) (x : Nat)

structure Instr where
  /-- Where the instruction is fetched from. -/
  addr : Nat
  op : Op

structure Regs where
  pc : Nat
  deriving DecidableEq, Repr

abbrev Prog := List Instr

/-- The instruction at `pc` once fetched. -/
def body (op : Op) (pc : Nat) : CoreTree Choice Regs :=
  match op with
  | .store a v =>
    (CoreTree.store (BitVec.ofNat 32 a) .word (BitVec.ofNat 32 v)).bind fun _ => .ret ⟨pc + 1⟩
  | .poll a f x =>
    (CoreTree.load (BitVec.ofNat 32 a) .word).bind fun w =>
      .ret (if f.get w = x then ⟨pc + 1⟩ else ⟨pc⟩)

/-- Fetch the instruction at `pc` and run it. Past the end of the program the core idles. -/
def cycle (prog : Prog) (r : Regs) : CoreTree Choice Regs :=
  match prog[r.pc]? with
  | none => .ret r
  | some i => (CoreTree.load (BitVec.ofNat 32 i.addr) .word).bind fun _ => body i.op r.pc

def core (prog : Prog) : Core Choice Regs := ⟨fun r _ => cycle prog r⟩

def config (prog : Prog) (p : Profile Choice) : Config Choice Event Input Regs State where
  core := core prog
  platform := platform
  profile := p
  lateWrite := .deviceWriteLate

/-- Power-on reset, with the program counter at the first instruction. -/
def boot (rev : Revision) (image ram : Nat → BitVec 8) : Chip.State Choice Regs State where
  regs := ⟨0⟩
  run := none
  dev := Stm32h5.reset rev image ram
  queue := []

/-- Code in flash and in SRAM1. -/
def inFlashAt (i : Nat) : Nat := flashBase + 4 * i
def inSramAt (i : Nat) : Nat := sram1Base + 4 * i

/-- PLL1 from HSI/2 (32 MHz), divided by 4 to 8 MHz (PLL1RGE 3), with PLL1P enabled. -/
def pll1cfgr : Nat := (4 <<< 8) ||| (1 <<< 16) ||| (3 <<< 2) ||| 1

/-- 100 MHz in VOS1, all from flash: VCO 400 MHz (N = 50), P = 4, two wait states. -/
def vos1At100 : Prog :=
  [ ⟨inFlashAt 0, .store PWR.VOSCR.addr 0x20⟩,
    ⟨inFlashAt 1, .poll PWR.VOSSR.addr PWR.VOSSR.VOSRDY 1⟩,
    ⟨inFlashAt 2, .store FLASH.ACR.addr 0x12⟩,
    ⟨inFlashAt 3, .store RCC.PLL1CFGR.addr pll1cfgr⟩,
    ⟨inFlashAt 4, .store RCC.PLL1DIVR.addr (49 ||| (3 <<< 9))⟩,
    ⟨inFlashAt 5, .store RCC.CR.addr (0x2B ||| (1 <<< 24))⟩,
    ⟨inFlashAt 6, .poll RCC.CR.addr RCC.CR.PLL1RDY 1⟩,
    ⟨inFlashAt 7, .store RCC.CFGR1.addr 3⟩,
    ⟨inFlashAt 8, .poll RCC.CFGR1.addr RCC.CFGR1.SWS 3⟩ ]

/-- 248 MHz in VOS0 with the workaround: VCORE moves while the code runs from SRAM. VCO
496 MHz (N = 62), P = 2, five wait states. -/
def vos0At248 : Prog :=
  [ ⟨inFlashAt 0, .store FLASH.ACR.addr 0x25⟩,
    ⟨inSramAt 0, .store PWR.VOSCR.addr 0x30⟩,
    ⟨inSramAt 1, .poll PWR.VOSSR.addr PWR.VOSSR.ACTVOSRDY 1⟩,
    ⟨inFlashAt 3, .store RCC.PLL1CFGR.addr pll1cfgr⟩,
    ⟨inFlashAt 4, .store RCC.PLL1DIVR.addr (61 ||| (1 <<< 9))⟩,
    ⟨inFlashAt 5, .store RCC.CR.addr (0x2B ||| (1 <<< 24))⟩,
    ⟨inFlashAt 6, .poll RCC.CR.addr RCC.CR.PLL1RDY 1⟩,
    ⟨inFlashAt 7, .store RCC.CFGR1.addr 3⟩,
    ⟨inFlashAt 8, .poll RCC.CFGR1.addr RCC.CFGR1.SWS 3⟩ ]

end Stm32h5.Demo

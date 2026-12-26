module

public import Stm32h5.Platform.State

/-! Clock frequencies from the RCC registers, and the limits that RM0481 puts on them: the
VCORE range bounds the AHB clock, and the flash wait states (FLASH_ACR.LATENCY) must suit both
(RM0481 Table 48). A frequency is `none` where the configuration is one RM0481 forbids. -/

@[expose] public section
namespace Stm32h5
open Chip Chip.Desc Stm32h5.Desc

def mhz (n : Nat) : Nat := n * 1_000_000

/-- The CSI's frequency (RM0481 11.4). -/
def csiHz : Nat := mhz 4

/-- The NUCLEO-H563ZI drives OSC_IN with ST-LINK's 8 MHz MCO by default (UM3115 10.1), so the
HSE runs in bypass mode at 8 MHz. -/
def hseHz : Nat := mhz 8

/-- The AHB clock's limit in each VCORE range, coded as PWR_VOSCR.VOS (RM0481 Table 48). -/
def vosMaxHz : Nat → Nat
  | 0 => mhz 100
  | 1 => mhz 150
  | 2 => mhz 200
  | _ => mhz 250

/-- The highest AHB clock that `latency` wait states allow in a VCORE range (RM0481 Table 48).
More wait states than the table lists allow what its last row allows. -/
def latencyMaxHz (vos latency : Nat) : Nat :=
  let row := match vos with
    | 0 => [20, 40, 60, 80, 100]
    | 1 => [30, 60, 90, 120, 150]
    | 2 => [34, 68, 102, 136, 170, 200]
    | _ => [42, 84, 126, 168, 210, 250]
  mhz (row.getD (min latency (row.length - 1)) 0)

namespace State

def hsiHz (s : State) : Nat := mhz 64 / 2 ^ s.hsiDiv

/-- The PLL1 reference clock after its DIVM prescaler, if PLL1 has one. -/
def pll1RefHz (s : State) : Option Nat :=
  let m := s.get RCC.PLL1CFGR.addr RCC.PLL1CFGR.DIVM1
  let src : Option Nat := match s.get RCC.PLL1CFGR.addr RCC.PLL1CFGR.PLL1SRC with
    | 1 => some s.hsiHz
    | 2 => some csiHz
    | 3 => some hseHz
    | _ => none
  if m = 0 then none else src.map (· / m)

def pll1VcoHz (s : State) : Option Nat :=
  let n := s.get RCC.PLL1DIVR.addr RCC.PLL1DIVR.PLL1N
  if n < 3 then none else s.pll1RefHz.map (· * (n + 1))

/-- PLL1's P output. Odd divisions are not allowed. -/
def pll1PHz (s : State) : Option Nat :=
  let p := s.get RCC.PLL1DIVR.addr RCC.PLL1DIVR.PLL1P
  if p % 2 = 0 then none else s.pll1VcoHz.map (· / (p + 1))

/-- Whether PLL1 may lock as configured: a reference in the range PLL1RGE names, a VCO in the
range PLL1VCOSEL names, the P output enabled, and no fractional mode (left out of the model). -/
def pll1Valid (s : State) : Bool :=
  let rge := s.get RCC.PLL1CFGR.addr RCC.PLL1CFGR.PLL1RGE
  let wide := s.get RCC.PLL1CFGR.addr RCC.PLL1CFGR.PLL1VCOSEL = 0
  match s.pll1RefHz, s.pll1VcoHz, s.pll1PHz with
  | some r, some v, some _ =>
    mhz (2 ^ rge) ≤ r && r ≤ mhz (2 ^ (rge + 1)) &&
    (if wide then mhz 128 ≤ v && v ≤ mhz 560 else mhz 150 ≤ v && v ≤ mhz 420) &&
    s.get RCC.PLL1CFGR.addr RCC.PLL1CFGR.PLL1FRACEN = 0 &&
    s.get RCC.PLL1CFGR.addr RCC.PLL1CFGR.PLL1PEN = 1
  | _, _, _ => false

/-- The system clock, from the source the switch is using (RCC_CFGR1.SWS). -/
def sysHz (s : State) : Option Nat :=
  match s.get RCC.CFGR1.addr RCC.CFGR1.SWS with
  | 0 => some s.hsiHz
  | 1 => some csiHz
  | 2 => some hseHz
  | _ => s.pll1PHz

def hpreDiv (hpre : Nat) : Nat := if hpre < 8 then 1 else if hpre < 12 then 2 ^ (hpre - 7) else 2 ^ (hpre - 6)

/-- The AHB clock, which also clocks the flash interface. -/
def hclkHz (s : State) : Option Nat :=
  s.sysHz.map (· / hpreDiv (s.get RCC.CFGR2.addr RCC.CFGR2.HPRE))

/-- The AHB clock is within what VCORE allows. -/
def clockOk (s : State) : Bool :=
  match s.hclkHz with
  | some f => f ≤ vosMaxHz s.vcore
  | none => false

/-- Flash reads get enough wait states for the AHB clock and VCORE. -/
def latencyOk (s : State) : Bool :=
  match s.hclkHz with
  | some f => f ≤ latencyMaxHz s.vcore (s.get FLASH.ACR.addr FLASH.ACR.LATENCY)
  | none => false

end State
end Stm32h5

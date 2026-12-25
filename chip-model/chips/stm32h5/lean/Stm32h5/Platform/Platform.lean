module

public import Chip.Machine.Device
public import Stm32h5.Platform.Clock
public import Stm32h5.Platform.Gpio
public import Stm32h5.Periph.Usart
public import Stm32h5.Periph.Tim
public import Stm32h5.Periph.Dac
public import Stm32h5.Periph.Adc

/-! The STM32H563's bus: flash, SRAM, and the registers of FLASH, PWR, RCC and DBGMCU. It is
untimed: oscillators, PLL1, the clock switch and VCORE settle in steps of the platform's own, in
any order, after any delay. Whatever RM0481 forbids, or says the hardware refuses, is stuck, so
a driver proved against the model never does it: changing the PLL1 setup while PLL1 runs,
stopping a clock in use, running the AHB clock faster than VCORE or the flash wait states allow.
GPIO is in `Gpio`, USART2 and USART3 in `Periph.Usart`, TIM1 and TIM8 in `Periph.Tim`, ADC1 and the
ADC common registers in `Periph.Adc`, DAC1 in `Periph.Dac`. Peripherals without a model are stuck.

ES0565 2.2.18 is the choice `flashReadFailsMidVos`: while PWR_VOSCR selects VOS1 or VOS2, or
VCORE has not yet reached the range it selects, a flash read may fail with a double ECC error,
which sets FLASH_ECCDETR.ECCD and raises the NMI. -/

@[expose] public section
namespace Stm32h5
open Chip Chip.Desc Stm32h5.Desc

/-- The NMI's line. NVIC lines keep their IRQ numbers; the NMI is not one of them. -/
def nmiLine : Nat := 0x1_0000

namespace State

def inFlash (a : Nat) (z : Size) : Bool := flashBase ≤ a && a + z.bytes ≤ flashBase + flashSize

def inSram (a : Nat) (z : Size) : Bool := sram1Base ≤ a && a + z.bytes ≤ sramEnd

/-- The clock gate of the SRAM block holding `a` (RCC_AHB1ENR.SRAM1EN, RCC_AHB2ENR.SRAM2EN and
SRAM3EN). -/
def sramClocked (s : State) (a : Nat) : Bool :=
  if a < sram2Base then s.get RCC.AHB1ENR.addr RCC.AHB1ENR.SRAM1EN = 1
  else if a < sram3Base then s.get RCC.AHB2ENR.addr RCC.AHB2ENR.SRAM2EN = 1
  else s.get RCC.AHB2ENR.addr RCC.AHB2ENR.SRAM3EN = 1

def flashClocked (s : State) : Bool := s.get RCC.AHB1ENR.addr RCC.AHB1ENR.FLITFEN = 1

def vos (s : State) : Nat := s.get PWR.VOSCR.addr PWR.VOSCR.VOS

/-- Where ES0565 2.2.18 lets a flash read fail: VOS1 or VOS2 selected, or VCORE still moving
to the range selected. -/
def vosRisky (s : State) : Bool := s.vos = 1 || s.vos = 2 || s.vcore != s.vos

/-- A failed read sets ECCD; the address it records is left open. -/
def eccFail (s : State) : Tree State := do
  let at_ ← DevTree.any 0xFFFF
  let v := FLASH.ECCDETR.ADDR_ECC.set (s.reg FLASH.ECCDETR.addr) at_
  pure (s.put FLASH.ECCDETR.addr (FLASH.ECCDETR.ECCD.set v 1))

def flashRead (s : State) (a : Nat) (z : Size) : Tree (Word × State) :=
  if !s.flashClocked then .stuck .unclocked
  else if !s.latencyOk then .stuck .unpredictable
  else do
    let fail ← if s.vosRisky then DevTree.shows .flashReadFailsMidVos else pure false
    if fail then
      let v ← DevTree.any (2 ^ 32 - 1)
      let s' ← s.eccFail
      pure (z.trunc (BitVec.ofNat 32 v), s')
    else pure (s.read a z, s)

/-- The peripheral of `modelled` and its register at `a`. -/
def register? (a : Nat) : Option (Peripheral × Register) :=
  (modelled.find? fun p => p.base ≤ a && a < p.base + p.size).bind fun p =>
    (p.at? (a - p.base)).map (p, ·)

/-- What software reads from a register. The status bits that hardware computes come from the
state. -/
def readReg (s : State) (a : Nat) : Word :=
  if a = PWR.VOSSR.addr then
    let v := PWR.VOSSR.VOSRDY.set 0 (if s.vcore ≥ s.vos then 1 else 0)
    let v := PWR.VOSSR.ACTVOS.set v s.vos
    PWR.VOSSR.ACTVOSRDY.set v (if s.vcore = s.vos then 1 else 0)
  else if a = RCC.CR.addr then
    RCC.CR.HSIDIVF.set (s.reg a) (if s.hsiDiv = s.get a RCC.CR.HSIDIV then 1 else 0)
  else if a = DBGMCU.IDCODE.addr then BitVec.ofNat 32 (s.rev.revId * 0x1_0000 + 0x6484)
  else s.reg a

def load (s : State) (addr : Addr) (z : Size) : Tree (Word × State) :=
  let a := addr.toNat
  if inFlash a z then s.flashRead a z
  else if inSram a z then
    if s.sramClocked a then pure (s.read a z, s) else .stuck .unclocked
  else if let some (i, off) := Usart.locate a then
    if z != .word || a % 4 != 0 then .stuck .register
    else if !s.usartClocked i then .stuck .unclocked
    else s.usartLoad i off
  else if let some (i, off) := Tim.locate a then
    if z != .word || a % 4 != 0 then .stuck .register
    else if !s.timClocked i then .stuck .unclocked
    else s.timLoad i off
  else if let some off := Dac.locate a then
    if z != .word || a % 4 != 0 then .stuck .register
    else if !s.dacClocked then .stuck .unclocked
    else s.dacLoad off
  else if let some off := Adc.locate a then
    if z != .word || a % 4 != 0 then .stuck .register
    else if !s.adcClocked then .stuck .unclocked
    else s.adcLoad off
  else if Adc.common ≤ a && a < Adc.common + 0x100 then
    if z != .word || a % 4 != 0 then .stuck .register
    else if !s.adcClocked then .stuck .unclocked
    else if a = Adc.common + 0x08 then pure (s.reg a, s)
    else .stuck .register
  else match Gpio.locate a, register? a with
    | some (port, off), some _ =>
      if z != .word || a % 4 != 0 then .stuck .register
      else if !s.gpioClocked port then .stuck .unclocked
      else if off = Gpio.idr then pure (s.readIdr port, s)
      else if off = Gpio.bsrr || off = Gpio.brr then pure (0, s)
      else if off = Gpio.lckr || off = Gpio.seccfgr then .stuck .register
      else pure (s.reg a, s)
    | _, _ => match register? a with
    | some (p, _) =>
      if z != .word || a % 4 != 0 then .stuck .register
      else if p.name = "FLASH" && !s.flashClocked then .stuck .unclocked
      else pure (s.readReg a, s)
    | none => .stuck .address

/-- Bits of `f` that differ between `old` and `new`. -/
def changes (f : Field) (old new : Word) : Bool := f.get old != f.get new

/-- A write to RCC_CR. Turning on what the model leaves out (HSI48, PLL2, PLL3, the clock
security system, an HSE crystal: the board has none by default) or stopping a clock in use is
stuck. -/
def writeRcc (s : State) (w : Word) : Tree State :=
  let old := s.reg RCC.CR.addr
  let new := RCC.CR.write old w
  let on (f : Field) := f.get new = 1
  let sws := s.get RCC.CFGR1.addr RCC.CFGR1.SWS
  let pllOn := RCC.CR.PLL1ON.get old = 1 || RCC.CR.PLL1RDY.get old = 1
  let pllSrc := s.get RCC.PLL1CFGR.addr RCC.PLL1CFGR.PLL1SRC
  if on RCC.CR.HSI48ON || on RCC.CR.PLL2ON || on RCC.CR.PLL3ON || on RCC.CR.HSECSSON ||
      (on RCC.CR.HSEON && !on RCC.CR.HSEBYP) then .stuck .feature
  else if (!on RCC.CR.HSION && (sws = 0 || pllOn && pllSrc = 1)) ||
      (!on RCC.CR.CSION && (sws = 1 || pllOn && pllSrc = 2)) ||
      (!on RCC.CR.HSEON && (sws = 2 || pllOn && pllSrc = 3)) ||
      (!on RCC.CR.PLL1ON && sws = 3) ||
      (changes RCC.CR.HSIDIV old new && pllOn && pllSrc = 1) ||
      ((changes RCC.CR.HSEBYP old new || changes RCC.CR.HSEEXT old new) &&
        RCC.CR.HSEON.get old = 1) then .stuck .unpredictable
  else pure (s.put RCC.CR.addr new)

/-- A write to a PLL1 setup register: allowed only while PLL1 is off and unlocked. Clearing
PLL1PEN while PLL1 runs is therefore stuck on every revision, which also covers ES0565
2.2.27. -/
def writePll (s : State) (r : Register) (a : Nat) (w : Word) : Tree State :=
  let new := r.write (s.reg a) w
  let pllOn := s.get RCC.CR.addr RCC.CR.PLL1ON = 1 || s.get RCC.CR.addr RCC.CR.PLL1RDY = 1
  if pllOn && new != s.reg a then .stuck .unpredictable else pure (s.put a new)

def store (s : State) (addr : Addr) (z : Size) (v : Word) : Tree State :=
  let a := addr.toNat
  if inFlash a z then .stuck .feature
  else if inSram a z then
    if s.sramClocked a then pure (s.write a z v) else .stuck .unclocked
  else if let some (i, off) := Usart.locate a then
    if z != .word || a % 4 != 0 then .stuck .register
    else if !s.usartClocked i then .stuck .unclocked
    else match register? a with
      | some (_, r) => s.usartStore i off r v
      | none => .stuck .register
  else if let some (i, off) := Tim.locate a then
    if z != .word || a % 4 != 0 then .stuck .register
    else if !s.timClocked i then .stuck .unclocked
    else match register? a with
      | some (_, r) => s.timStore i off r v
      | none => .stuck .register
  else if let some off := Dac.locate a then
    if z != .word || a % 4 != 0 then .stuck .register
    else if !s.dacClocked then .stuck .unclocked
    else match register? a with
      | some (_, r) => s.dacStore off r v
      | none => .stuck .register
  else if let some off := Adc.locate a then
    if z != .word || a % 4 != 0 then .stuck .register
    else if !s.adcClocked then .stuck .unclocked
    else match register? a with
      | some (_, r) => s.adcStore off r v
      | none => .stuck .register
  else if Adc.common ≤ a && a < Adc.common + 0x100 then
    if z != .word || a % 4 != 0 then .stuck .register
    else if !s.adcClocked then .stuck .unclocked
    else match register? a with
      | some (_, r) => s.adcCommonStore (a - Adc.common) r v
      | none => .stuck .register
  else match Gpio.locate a, register? a with
    | some (port, off), some (_, r) =>
      if z != .word || a % 4 != 0 then .stuck .register
      else if !s.gpioClocked port then .stuck .unclocked
      else do
        let t ← s.writeGpio port off r v
        s.timsAfterPin t
    | _, _ => match register? a with
    | some (_, r) =>
      if z != .word || a % 4 != 0 then .stuck .register
      else if a = FLASH.ACR.addr || a = FLASH.ECCDETR.addr then
        if s.flashClocked then pure (s.put a (r.write (s.reg a) v)) else .stuck .unclocked
      else if a = PWR.VOSCR.addr then pure (s.put a (r.write (s.reg a) v))
      else if a = RCC.CR.addr then s.writeRcc v
      else if a = RCC.CFGR1.addr then pure (s.put a (r.write (s.reg a) v))
      else if a = RCC.CFGR2.addr then
        let new := r.write (s.reg a) v
        if RCC.CFGR2.AHB1DIS.get new = 1 || RCC.CFGR2.AHB2DIS.get new = 1 ||
            RCC.CFGR2.AHB4DIS.get new = 1 || RCC.CFGR2.APB1DIS.get new = 1 ||
            RCC.CFGR2.APB2DIS.get new = 1 || RCC.CFGR2.APB3DIS.get new = 1 then .stuck .feature
        else pure (s.put a new)
      else if a = RCC.PLL1CFGR.addr || a = RCC.PLL1DIVR.addr || a = RCC.PLL1FRACR.addr then
        s.writePll r a v
      else if a = RCC.AHB1ENR.addr || a = RCC.AHB2ENR.addr || a = RCC.APB1LENR.addr ||
          a = RCC.APB2ENR.addr then pure (s.put a (r.write (s.reg a) v))
      else .stuck .register
    | none => .stuck .address

/-- Whether the clock that RCC_CFGR1.SW names is ready to switch to. -/
def swReady (s : State) : Bool :=
  match s.get RCC.CFGR1.addr RCC.CFGR1.SW with
  | 0 => s.get RCC.CR.addr RCC.CR.HSIRDY = 1
  | 1 => s.get RCC.CR.addr RCC.CR.CSIRDY = 1
  | 2 => s.get RCC.CR.addr RCC.CR.HSERDY = 1
  | _ => s.get RCC.CR.addr RCC.CR.PLL1RDY = 1

/-- The things that may settle next: each is one step of the platform. -/
def settling (s : State) : List (Tree State) :=
  let cr := s.reg RCC.CR.addr
  let follow (on rdy : Field) : List (Tree State) :=
    if on.get cr != rdy.get cr then [pure (s.set RCC.CR.addr rdy (on.get cr))] else []
  let pll : List (Tree State) :=
    if RCC.CR.PLL1ON.get cr = 1 && RCC.CR.PLL1RDY.get cr = 0 then
      [if s.pll1Valid then pure (s.set RCC.CR.addr RCC.CR.PLL1RDY 1) else .stuck .unpredictable]
    else if RCC.CR.PLL1ON.get cr = 0 && RCC.CR.PLL1RDY.get cr = 1 then
      [pure (s.set RCC.CR.addr RCC.CR.PLL1RDY 0)]
    else []
  let sw := s.get RCC.CFGR1.addr RCC.CFGR1.SW
  follow RCC.CR.HSION RCC.CR.HSIRDY ++ follow RCC.CR.CSION RCC.CR.CSIRDY ++
    follow RCC.CR.HSEON RCC.CR.HSERDY ++ pll ++
    (if s.hsiDiv != RCC.CR.HSIDIV.get cr then [pure { s with hsiDiv := RCC.CR.HSIDIV.get cr }]
     else []) ++
    (if sw != s.get RCC.CFGR1.addr RCC.CFGR1.SWS && s.swReady then
      [pure (s.set RCC.CFGR1.addr RCC.CFGR1.SWS sw)] else []) ++
    (if s.vcore != s.vos then [pure { s with vcore := s.vos }] else []) ++
    Usart.all.flatMap s.usartSettling ++ s.timSettling .one ++ s.timSettling .eight ++ s.adcSettling ++
    s.dacSettling

/-- One step of the platform: one thing settles, or nothing does. A state whose AHB clock is
beyond what VCORE allows is stuck. -/
def step (s : State) : Tree State :=
  if !s.clockOk then .stuck .unpredictable
  else do
    let ts := s.settling
    let i ← DevTree.any ts.length
    ts.getD i (pure s)

def irq (s : State) (line : Nat) : Bool :=
  (line = nmiLine && s.get FLASH.ECCDETR.addr FLASH.ECCDETR.ECCD = 1) ||
    (Usart.all.any fun i => line = i.irq && s.usartIrq i) || (Tim.units.any fun i => s.timIrq i line) ||
    (line = Adc.irq && s.adcIrq)

/-- What comes in from outside: a level on a pin's line, a frame or an idle line on a USART's
RX pin, or the analog level on one of ADC1's channels. -/
def input (s : State) : Input → Tree State
  | .pin line high => do
    let t ← s.pinInput line high
    s.timsAfterPin t
  | .serialRx n f => match Usart.all.find? (·.num = n) with
    | some i => s.usartRx i f
    | none => pure s
  | .serialIdle n => match Usart.all.find? (·.num = n) with
    | some i => pure (s.usartIdle i)
    | none => pure s
  | .analog ch code => pure (s.adcAnalog ch code)

end State

/-- The STM32H563 as a bus-device platform. -/
def platform : Platform Choice Event Input State where
  load := State.load
  store := State.store
  step := State.step
  irq := State.irq
  input := State.input
  device a := 0x4000_0000 ≤ a.toNat && a.toNat < 0x6000_0000
  block a := a.toNat / 0x400

end Stm32h5

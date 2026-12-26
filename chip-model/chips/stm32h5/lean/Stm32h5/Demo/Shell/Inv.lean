module

public import Stm32h5.Demo.Shell.Bits

/-! The invariant that `Stm32h5.Shell.track` keeps: what the record says of the registers that the
protocol touches, of ADC1's state, and of the HSI divider in effect. -/

@[expose] public section
namespace Stm32h5.Shell
open Chip Chip.Desc Stm32h5.Desc Stm32h5.State

/-- The registers that the record speaks of, and what ADC1 and RCC keep beyond them. -/
structure Seen where
  rccAhb1 : Word
  rccAhb2 : Word
  rccApb1 : Word
  rccApb2 : Word
  rccCr : Word
  dModer : Word
  dAfrl : Word
  dAfrh : Word
  cModer : Word
  cAfrl : Word
  cAfrh : Word
  uCr1 : Word
  uBrr : Word
  uIsr : Word
  t1Bdtr : Word
  tCr1 : Word
  tCcmr1 : Word
  tCcer : Word
  tBdtr : Word
  aIsr : Word
  aCr : Word
  aCfgr : Word
  aSqr1 : Word
  dacCr : Word
  dacMcr : Word
  cfgr1 : Word
  pllCfgr : Word
  aCcr : Word
  adcOn : Bool
  adcFifo : Bool
  adcRank : Nat
  hsiDiv : Nat

def view (s : State) : Seen where
  rccAhb1 := s.reg RCC.AHB1ENR.addr
  rccAhb2 := s.reg RCC.AHB2ENR.addr
  rccApb1 := s.reg RCC.APB1LENR.addr
  rccApb2 := s.reg RCC.APB2ENR.addr
  rccCr := s.reg RCC.CR.addr
  dModer := s.portReg 3 Gpio.moder
  dAfrl := s.portReg 3 Gpio.afrl
  dAfrh := s.portReg 3 Gpio.afrh
  cModer := s.portReg 2 Gpio.moder
  cAfrl := s.portReg 2 Gpio.afrl
  cAfrh := s.portReg 2 Gpio.afrh
  uCr1 := s.uReg Usart.usart3 Usart.cr1
  uBrr := s.uReg Usart.usart3 Usart.brr
  uIsr := s.uReg Usart.usart3 Usart.isr
  t1Bdtr := s.tReg .one Tim.bdtr
  tCr1 := s.tReg .eight Tim.cr1
  tCcmr1 := s.tReg .eight Tim.ccmr1
  tCcer := s.tReg .eight Tim.ccer
  tBdtr := s.tReg .eight Tim.bdtr
  aIsr := s.aReg Adc.isr
  aCr := s.aReg Adc.cr
  aCfgr := s.aReg Adc.cfgr
  aSqr1 := s.aReg 0x30
  dacCr := s.dReg Dac.cr
  dacMcr := s.dReg Dac.mcr
  cfgr1 := s.reg RCC.CFGR1.addr
  pllCfgr := s.reg RCC.PLL1CFGR.addr
  aCcr := s.reg (Adc.common + 0x08)
  adcOn := s.adc1.on
  adcFifo := s.adc1.fifo
  adcRank := s.adc1.rank
  hsiDiv := s.hsiDiv

/-- ADC1 off, with neither ADRDY nor EOC set. -/
def Low (r : Seen) : Prop :=
  r.adcOn = false ∧ ADC1.ISR.ADRDY.get r.aIsr = 0 ∧ ADC1.ISR.EOC.get r.aIsr = 0

/-- What ADC1's CR and ISR hold in each of the record's phases. -/
def AdcPhase (n : Nat) (r : Seen) : Prop :=
  match n with
  | 0 => r.aCr = 536870912 ∧ Low r
  | 1 => r.aCr = 0 ∧ Low r
  | 2 => r.aCr = 268435456 ∧ Low r
  | 3 => (r.aCr = 2415919104 ∨ r.aCr = 268435456) ∧ Low r
  | 4 => r.aCr = 268435456 ∧ Low r
  | 5 => r.aCr = 268435457 ∧ (ADC1.ISR.ADRDY.get r.aIsr = 1 → r.adcOn = true) ∧
      ADC1.ISR.EOC.get r.aIsr = 0
  | 6 => r.aCr = 268435457 ∧ r.adcOn = true ∧ ADC1.ISR.EOC.get r.aIsr = 0
  | 7 => r.adcOn = true ∧
      (r.aCr = 268435457 ∨ (r.aCr = 268435461 ∧ ADC1.ISR.EOC.get r.aIsr = 0))
  | 8 => r.aCr = 268435457 ∧ r.adcOn = true
  | _ => False

/-- RCC_CR as reset left it (HSI on and ready, divided by 2), with PLL1 on, and with PLL1 on and
locked. -/
def crReset : Nat := 43
def crOn : Nat := 16777259
def crLocked : Nat := 50331691

/-- What the record says of the registers. -/
structure Holds (b : Bus) (r : Seen) : Prop where
  gpioc : b.gpioc = true → Gpio.bit r.rccAhb2 2 = true
  gpiod : b.gpiod = true → Gpio.bit r.rccAhb2 3 = true
  adc : b.adc = true → RCC.AHB2ENR.ADC12EN.get r.rccAhb2 = 1
  dac : b.dac = true → RCC.AHB2ENR.DAC12EN.get r.rccAhb2 = 1
  usart : b.usart = true → RCC.APB1LENR.USART3EN.get r.rccApb1 = 1
  tim8 : b.tim8 = true → RCC.APB2ENR.TIM8EN.get r.rccApb2 = 1
  flash : RCC.AHB1ENR.FLITFEN.get r.rccAhb1 = 1
  afrh : ∀ w, b.afrh = some w → r.dAfrh.toNat = w
  moder : ∀ w, b.moder = some w → r.dModer.toNat = w
  afrlC : ∀ w, b.afrlC = some w → r.cAfrl.toNat = w
  moderC : ∀ w, b.moderC = some w → r.cModer.toNat = w
  af8 : b.af8 = true → Gpio.afOf r.dAfrl r.dAfrh 8 = 7
  af9 : b.af9 = true → Gpio.afOf r.dAfrl r.dAfrh 9 = 7
  afPc6 : b.afPc6 = true → Gpio.afOf r.cAfrl r.cAfrh 6 = 3
  cr1Off : b.cr1 = false → r.uCr1 = 0
  cr1On : b.cr1 = true → r.uCr1 = 13
  brr : b.brr = true → 16 ≤ USART3.BRR.BRR.get r.uBrr
  txe : b.txe = true → USART3.ISR_disabled.TXE.get r.uIsr = 1
  t1Bdtr : r.t1Bdtr = 0
  tCr1 : r.tCr1 = 0 ∨ r.tCr1 = 129
  tCcmr1 : r.tCcmr1 = 0 ∨ r.tCcmr1 = 104 ∨ r.tCcmr1 = 72
  tCcer : r.tCcer = 0 ∨ r.tCcer = 1
  tBdtr : r.tBdtr = 0 ∨ r.tBdtr = 32768
  aSqr1 : r.aSqr1 = 0 ∨ r.aSqr1 = 1216
  aCfgr : r.aCfgr = 2147483648
  adcFifo : r.adcFifo = false
  adcRank : r.adcRank = 0
  phase : AdcPhase b.phase r
  dacCr : r.dacCr = 0 ∨ r.dacCr = 65536
  dacMcr : r.dacMcr = 0 ∨ r.dacMcr = 147456
  dacOn : r.dacCr = 65536 → r.dacMcr = 147456
  dacMode : b.dacMode = true → r.dacMcr = 147456
  rccCr : r.rccCr.toNat = crReset ∨ r.rccCr.toNat = crOn ∨ r.rccCr.toNat = crLocked
  pllOff : b.pllOn = false → r.rccCr.toNat = crReset
  hsiDiv : r.hsiDiv = 1
  crRead : ∀ w, b.cr = some w → w = crReset ∨ w = crOn ∨ w = crLocked
  cfgr1 : r.cfgr1 = 0 ∨ r.cfgr1 = 3 ∨ r.cfgr1 = 27
  cfgr1Read : ∀ w, b.cfgr1 = some w → w = 0 ∨ w = 3 ∨ w = 27
  pllCfgr : r.pllCfgr = 0 ∨ r.pllCfgr = 66573
  pllSrc : b.pllCfg = true → r.pllCfgr = 66573
  aCcr : r.aCcr = 0 ∨ r.aCcr = 131072

/-- The record `b` tells the truth about the chip's state `s`. -/
def Inv (b : Bus) (s : State) : Prop := Holds b (view s)

theorem reset_ahb1 :
    (resetRegs.find? (·.1 == RCC.AHB1ENR.addr)).map (·.2) = some (BitVec.ofNat 32 0xD0000100) := by
  decide

theorem inv_reset (rev : Revision) (image ram : Nat → BitVec 8) (lines : Nat → Bool) :
    Inv start (reset rev image ram lines) :=
  { gpioc := nofun, gpiod := nofun, adc := nofun, dac := nofun, usart := nofun, tim8 := nofun,
    flash := by
      show RCC.AHB1ENR.FLITFEN.get (((resetRegs.find? (·.1 == RCC.AHB1ENR.addr)).map (·.2)).getD 0) = 1
      rw [reset_ahb1]; decide,
    afrh := nofun, moder := nofun, afrlC := nofun, moderC := nofun,
    af8 := nofun, af9 := nofun, afPc6 := nofun, cr1Off := fun _ => rfl, cr1On := nofun,
    brr := nofun, txe := nofun, t1Bdtr := rfl, tCr1 := Or.inl rfl, tCcmr1 := Or.inl rfl,
    tCcer := Or.inl rfl, tBdtr := Or.inl rfl, aSqr1 := Or.inl rfl, aCfgr := rfl,
    adcFifo := rfl, adcRank := rfl,
    phase := ⟨rfl, rfl, rfl, (rfl : ADC1.ISR.EOC.get (0 : Word) = 0)⟩,
    dacCr := Or.inl rfl, dacMcr := Or.inl rfl, dacOn := nofun, dacMode := nofun,
    rccCr := Or.inl rfl, pllOff := fun _ => rfl, hsiDiv := rfl, crRead := nofun,
    cfgr1 := Or.inl rfl, cfgr1Read := nofun, pllCfgr := Or.inl rfl, pllSrc := nofun,
    aCcr := Or.inl rfl }

/-! ## The registers the record watches -/

theorem put_adc1 (s : State) (r : Nat) (v : Word) : (s.put r v).adc1 = s.adc1 := rfl

theorem put_hsiDiv (s : State) (r : Nat) (v : Word) : (s.put r v).hsiDiv = s.hsiDiv := rfl

def watched : List Nat :=
  [RCC.AHB1ENR.addr,
    RCC.AHB2ENR.addr,
    RCC.APB1LENR.addr,
    RCC.APB2ENR.addr,
    RCC.CR.addr,
    gpioBase + 0x400 * 3 + Gpio.moder,
    gpioBase + 0x400 * 3 + Gpio.afrl,
    gpioBase + 0x400 * 3 + Gpio.afrh,
    gpioBase + 0x400 * 2 + Gpio.moder,
    gpioBase + 0x400 * 2 + Gpio.afrl,
    gpioBase + 0x400 * 2 + Gpio.afrh,
    Usart.usart3.base + Usart.cr1,
    Usart.usart3.base + Usart.brr,
    Usart.usart3.base + Usart.isr,
    Tim.base .one + Tim.bdtr,
    Tim.base .eight + Tim.cr1,
    Tim.base .eight + Tim.ccmr1,
    Tim.base .eight + Tim.ccer,
    Tim.base .eight + Tim.bdtr,
    Adc.base + Adc.isr,
    Adc.base + Adc.cr,
    Adc.base + Adc.cfgr,
    Adc.base + 0x30,
    Dac.base + Dac.cr,
    Dac.base + Dac.mcr,
    RCC.CFGR1.addr,
    RCC.PLL1CFGR.addr,
    Adc.common + 0x08]

/-- A state that agrees with `s` on the watched registers, on ADC1's hidden state and on the HSI
divider looks the same. -/
theorem view_congr {s d : State} (h : ∀ a ∈ watched, d.reg a = s.reg a) (ha : d.adc1 = s.adc1)
    (hh : d.hsiDiv = s.hsiDiv) : view d = view s := by
  simp only [watched, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
      h20, h21, h22, h23, h24, h25, h26, h27, h28⟩ := h
  simp only [view, portReg, uReg, tReg, aReg, dReg, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
      h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, ha, hh]

/-- A write to a register the record doesn't watch leaves the view. -/
theorem view_put_out (s : State) {a : Nat} (ha : ∀ w ∈ watched, w ≠ a) (x : Word) :
    view (s.put a x) = view s :=
  view_congr (fun w hw => by simp [ha w hw]) rfl rfl

theorem addrs : RCC.AHB1ENR.addr = 1140984968 ∧
    RCC.AHB2ENR.addr = 1140984972 ∧
    RCC.APB1LENR.addr = 1140984988 ∧
    RCC.APB2ENR.addr = 1140984996 ∧
    RCC.CR.addr = 1140984832 ∧
    gpioBase + 0x400 * 3 + Gpio.moder = 1107430400 ∧
    gpioBase + 0x400 * 3 + Gpio.afrl = 1107430432 ∧
    gpioBase + 0x400 * 3 + Gpio.afrh = 1107430436 ∧
    gpioBase + 0x400 * 2 + Gpio.moder = 1107429376 ∧
    gpioBase + 0x400 * 2 + Gpio.afrl = 1107429408 ∧
    gpioBase + 0x400 * 2 + Gpio.afrh = 1107429412 ∧
    Usart.usart3.base + Usart.cr1 = 1073760256 ∧
    Usart.usart3.base + Usart.brr = 1073760268 ∧
    Usart.usart3.base + Usart.isr = 1073760284 ∧
    Tim.base .one + Tim.bdtr = 1073818692 ∧
    Tim.base .eight + Tim.cr1 = 1073820672 ∧
    Tim.base .eight + Tim.ccmr1 = 1073820696 ∧
    Tim.base .eight + Tim.ccer = 1073820704 ∧
    Tim.base .eight + Tim.bdtr = 1073820740 ∧
    Adc.base + Adc.isr = 1107460096 ∧
    Adc.base + Adc.cr = 1107460104 ∧
    Adc.base + Adc.cfgr = 1107460108 ∧
    Adc.base + 0x30 = 1107460144 ∧
    Dac.base + Dac.cr = 1107461120 ∧
    Dac.base + Dac.mcr = 1107461180 ∧
    RCC.CFGR1.addr = 1140984860 ∧
    RCC.PLL1CFGR.addr = 1140984872 ∧
    Adc.common + 0x08 = 1107460872 := by
  decide

theorem view_put_rccAhb1 (s : State) (x : Word) :
    view (s.put (RCC.AHB1ENR.addr) x) = { view s with rccAhb1 := x } := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
      a20, a21, a22, a23, a24, a25, a26, a27, a28⟩ := addrs
  simp [view, portReg, uReg, tReg, aReg, dReg, put_adc1, put_hsiDiv, a1, a2, a3, a4, a5, a6, a7,
      a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26,
      a27, a28]

theorem view_put_rccAhb2 (s : State) (x : Word) :
    view (s.put (RCC.AHB2ENR.addr) x) = { view s with rccAhb2 := x } := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
      a20, a21, a22, a23, a24, a25, a26, a27, a28⟩ := addrs
  simp [view, portReg, uReg, tReg, aReg, dReg, put_adc1, put_hsiDiv, a1, a2, a3, a4, a5, a6, a7,
      a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26,
      a27, a28]

theorem view_put_rccApb1 (s : State) (x : Word) :
    view (s.put (RCC.APB1LENR.addr) x) = { view s with rccApb1 := x } := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
      a20, a21, a22, a23, a24, a25, a26, a27, a28⟩ := addrs
  simp [view, portReg, uReg, tReg, aReg, dReg, put_adc1, put_hsiDiv, a1, a2, a3, a4, a5, a6, a7,
      a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26,
      a27, a28]

theorem view_put_rccApb2 (s : State) (x : Word) :
    view (s.put (RCC.APB2ENR.addr) x) = { view s with rccApb2 := x } := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
      a20, a21, a22, a23, a24, a25, a26, a27, a28⟩ := addrs
  simp [view, portReg, uReg, tReg, aReg, dReg, put_adc1, put_hsiDiv, a1, a2, a3, a4, a5, a6, a7,
      a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26,
      a27, a28]

theorem view_put_rccCr (s : State) (x : Word) :
    view (s.put (RCC.CR.addr) x) = { view s with rccCr := x } := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
      a20, a21, a22, a23, a24, a25, a26, a27, a28⟩ := addrs
  simp [view, portReg, uReg, tReg, aReg, dReg, put_adc1, put_hsiDiv, a1, a2, a3, a4, a5, a6, a7,
      a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26,
      a27, a28]

theorem view_put_dModer (s : State) (x : Word) :
    view (s.put (gpioBase + 0x400 * 3 + Gpio.moder) x) = { view s with dModer := x } := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
      a20, a21, a22, a23, a24, a25, a26, a27, a28⟩ := addrs
  simp [view, portReg, uReg, tReg, aReg, dReg, put_adc1, put_hsiDiv, a1, a2, a3, a4, a5, a6, a7,
      a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26,
      a27, a28]

theorem view_put_dAfrl (s : State) (x : Word) :
    view (s.put (gpioBase + 0x400 * 3 + Gpio.afrl) x) = { view s with dAfrl := x } := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
      a20, a21, a22, a23, a24, a25, a26, a27, a28⟩ := addrs
  simp [view, portReg, uReg, tReg, aReg, dReg, put_adc1, put_hsiDiv, a1, a2, a3, a4, a5, a6, a7,
      a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26,
      a27, a28]

theorem view_put_dAfrh (s : State) (x : Word) :
    view (s.put (gpioBase + 0x400 * 3 + Gpio.afrh) x) = { view s with dAfrh := x } := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
      a20, a21, a22, a23, a24, a25, a26, a27, a28⟩ := addrs
  simp [view, portReg, uReg, tReg, aReg, dReg, put_adc1, put_hsiDiv, a1, a2, a3, a4, a5, a6, a7,
      a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26,
      a27, a28]

theorem view_put_cModer (s : State) (x : Word) :
    view (s.put (gpioBase + 0x400 * 2 + Gpio.moder) x) = { view s with cModer := x } := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
      a20, a21, a22, a23, a24, a25, a26, a27, a28⟩ := addrs
  simp [view, portReg, uReg, tReg, aReg, dReg, put_adc1, put_hsiDiv, a1, a2, a3, a4, a5, a6, a7,
      a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26,
      a27, a28]

theorem view_put_cAfrl (s : State) (x : Word) :
    view (s.put (gpioBase + 0x400 * 2 + Gpio.afrl) x) = { view s with cAfrl := x } := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
      a20, a21, a22, a23, a24, a25, a26, a27, a28⟩ := addrs
  simp [view, portReg, uReg, tReg, aReg, dReg, put_adc1, put_hsiDiv, a1, a2, a3, a4, a5, a6, a7,
      a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26,
      a27, a28]

theorem view_put_cAfrh (s : State) (x : Word) :
    view (s.put (gpioBase + 0x400 * 2 + Gpio.afrh) x) = { view s with cAfrh := x } := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
      a20, a21, a22, a23, a24, a25, a26, a27, a28⟩ := addrs
  simp [view, portReg, uReg, tReg, aReg, dReg, put_adc1, put_hsiDiv, a1, a2, a3, a4, a5, a6, a7,
      a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26,
      a27, a28]

theorem view_put_uCr1 (s : State) (x : Word) :
    view (s.put (Usart.usart3.base + Usart.cr1) x) = { view s with uCr1 := x } := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
      a20, a21, a22, a23, a24, a25, a26, a27, a28⟩ := addrs
  simp [view, portReg, uReg, tReg, aReg, dReg, put_adc1, put_hsiDiv, a1, a2, a3, a4, a5, a6, a7,
      a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26,
      a27, a28]

theorem view_put_uBrr (s : State) (x : Word) :
    view (s.put (Usart.usart3.base + Usart.brr) x) = { view s with uBrr := x } := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
      a20, a21, a22, a23, a24, a25, a26, a27, a28⟩ := addrs
  simp [view, portReg, uReg, tReg, aReg, dReg, put_adc1, put_hsiDiv, a1, a2, a3, a4, a5, a6, a7,
      a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26,
      a27, a28]

theorem view_put_uIsr (s : State) (x : Word) :
    view (s.put (Usart.usart3.base + Usart.isr) x) = { view s with uIsr := x } := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
      a20, a21, a22, a23, a24, a25, a26, a27, a28⟩ := addrs
  simp [view, portReg, uReg, tReg, aReg, dReg, put_adc1, put_hsiDiv, a1, a2, a3, a4, a5, a6, a7,
      a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26,
      a27, a28]

theorem view_put_t1Bdtr (s : State) (x : Word) :
    view (s.put (Tim.base .one + Tim.bdtr) x) = { view s with t1Bdtr := x } := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
      a20, a21, a22, a23, a24, a25, a26, a27, a28⟩ := addrs
  simp [view, portReg, uReg, tReg, aReg, dReg, put_adc1, put_hsiDiv, a1, a2, a3, a4, a5, a6, a7,
      a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26,
      a27, a28]

theorem view_put_tCr1 (s : State) (x : Word) :
    view (s.put (Tim.base .eight + Tim.cr1) x) = { view s with tCr1 := x } := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
      a20, a21, a22, a23, a24, a25, a26, a27, a28⟩ := addrs
  simp [view, portReg, uReg, tReg, aReg, dReg, put_adc1, put_hsiDiv, a1, a2, a3, a4, a5, a6, a7,
      a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26,
      a27, a28]

theorem view_put_tCcmr1 (s : State) (x : Word) :
    view (s.put (Tim.base .eight + Tim.ccmr1) x) = { view s with tCcmr1 := x } := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
      a20, a21, a22, a23, a24, a25, a26, a27, a28⟩ := addrs
  simp [view, portReg, uReg, tReg, aReg, dReg, put_adc1, put_hsiDiv, a1, a2, a3, a4, a5, a6, a7,
      a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26,
      a27, a28]

theorem view_put_tCcer (s : State) (x : Word) :
    view (s.put (Tim.base .eight + Tim.ccer) x) = { view s with tCcer := x } := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
      a20, a21, a22, a23, a24, a25, a26, a27, a28⟩ := addrs
  simp [view, portReg, uReg, tReg, aReg, dReg, put_adc1, put_hsiDiv, a1, a2, a3, a4, a5, a6, a7,
      a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26,
      a27, a28]

theorem view_put_tBdtr (s : State) (x : Word) :
    view (s.put (Tim.base .eight + Tim.bdtr) x) = { view s with tBdtr := x } := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
      a20, a21, a22, a23, a24, a25, a26, a27, a28⟩ := addrs
  simp [view, portReg, uReg, tReg, aReg, dReg, put_adc1, put_hsiDiv, a1, a2, a3, a4, a5, a6, a7,
      a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26,
      a27, a28]

theorem view_put_aIsr (s : State) (x : Word) :
    view (s.put (Adc.base + Adc.isr) x) = { view s with aIsr := x } := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
      a20, a21, a22, a23, a24, a25, a26, a27, a28⟩ := addrs
  simp [view, portReg, uReg, tReg, aReg, dReg, put_adc1, put_hsiDiv, a1, a2, a3, a4, a5, a6, a7,
      a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26,
      a27, a28]

theorem view_put_aCr (s : State) (x : Word) :
    view (s.put (Adc.base + Adc.cr) x) = { view s with aCr := x } := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
      a20, a21, a22, a23, a24, a25, a26, a27, a28⟩ := addrs
  simp [view, portReg, uReg, tReg, aReg, dReg, put_adc1, put_hsiDiv, a1, a2, a3, a4, a5, a6, a7,
      a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26,
      a27, a28]

theorem view_put_aCfgr (s : State) (x : Word) :
    view (s.put (Adc.base + Adc.cfgr) x) = { view s with aCfgr := x } := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
      a20, a21, a22, a23, a24, a25, a26, a27, a28⟩ := addrs
  simp [view, portReg, uReg, tReg, aReg, dReg, put_adc1, put_hsiDiv, a1, a2, a3, a4, a5, a6, a7,
      a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26,
      a27, a28]

theorem view_put_aSqr1 (s : State) (x : Word) :
    view (s.put (Adc.base + 0x30) x) = { view s with aSqr1 := x } := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
      a20, a21, a22, a23, a24, a25, a26, a27, a28⟩ := addrs
  simp [view, portReg, uReg, tReg, aReg, dReg, put_adc1, put_hsiDiv, a1, a2, a3, a4, a5, a6, a7,
      a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26,
      a27, a28]

theorem view_put_dacCr (s : State) (x : Word) :
    view (s.put (Dac.base + Dac.cr) x) = { view s with dacCr := x } := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
      a20, a21, a22, a23, a24, a25, a26, a27, a28⟩ := addrs
  simp [view, portReg, uReg, tReg, aReg, dReg, put_adc1, put_hsiDiv, a1, a2, a3, a4, a5, a6, a7,
      a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26,
      a27, a28]

theorem view_put_dacMcr (s : State) (x : Word) :
    view (s.put (Dac.base + Dac.mcr) x) = { view s with dacMcr := x } := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
      a20, a21, a22, a23, a24, a25, a26, a27, a28⟩ := addrs
  simp [view, portReg, uReg, tReg, aReg, dReg, put_adc1, put_hsiDiv, a1, a2, a3, a4, a5, a6, a7,
      a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26,
      a27, a28]

theorem view_put_cfgr1 (s : State) (x : Word) :
    view (s.put (RCC.CFGR1.addr) x) = { view s with cfgr1 := x } := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
      a20, a21, a22, a23, a24, a25, a26, a27, a28⟩ := addrs
  simp [view, portReg, uReg, tReg, aReg, dReg, put_adc1, put_hsiDiv, a1, a2, a3, a4, a5, a6, a7,
      a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26,
      a27, a28]

theorem view_put_pllCfgr (s : State) (x : Word) :
    view (s.put (RCC.PLL1CFGR.addr) x) = { view s with pllCfgr := x } := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
      a20, a21, a22, a23, a24, a25, a26, a27, a28⟩ := addrs
  simp [view, portReg, uReg, tReg, aReg, dReg, put_adc1, put_hsiDiv, a1, a2, a3, a4, a5, a6, a7,
      a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26,
      a27, a28]

theorem view_put_aCcr (s : State) (x : Word) :
    view (s.put (Adc.common + 0x08) x) = { view s with aCcr := x } := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
      a20, a21, a22, a23, a24, a25, a26, a27, a28⟩ := addrs
  simp [view, portReg, uReg, tReg, aReg, dReg, put_adc1, put_hsiDiv, a1, a2, a3, a4, a5, a6, a7,
      a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26,
      a27, a28]

end Stm32h5.Shell

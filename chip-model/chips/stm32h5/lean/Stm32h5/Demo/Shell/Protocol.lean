module

public import Stm32h5.Proofs.Access

/-! The protocol of the STM32H5 showcase firmware (`poc/h5-monitor/chip/specs/Lib.antt`) in Lean.
The firmware's claim tracks a small record of what its accesses have done (`Bus`) and lets each
access through only given that record (`allows`, Lib's `ok`). The modules beside this one show
that the STM32H5 keeps up with it.

`allows` and `track` follow Lib clause for clause, over `Nat`. Names differ from Lib's where the
AnTT translation would otherwise rename declarations that already exist, and where Lib computes a
field or a flag inline, a definition here names it. -/

@[expose] public section
namespace Stm32h5.Shell

/-! ## The registers -/

def atUsart3Cr1 : Nat := 1073760256
def atUsart3Brr : Nat := 1073760268
def atUsart3Isr : Nat := 1073760284
def atUsart3Rdr : Nat := 1073760292
def atUsart3Tdr : Nat := 1073760296
def atTim8Cr1 : Nat := 1073820672
def atTim8Sr : Nat := 1073820688
def atTim8Egr : Nat := 1073820692
def atTim8Ccmr1 : Nat := 1073820696
def atTim8Ccer : Nat := 1073820704
def atTim8Psc : Nat := 1073820712
def atTim8Arr : Nat := 1073820716
def atTim8Ccr1 : Nat := 1073820724
def atTim8Bdtr : Nat := 1073820740
def atFlashAcr : Nat := 1073881088
def atGpiocModer : Nat := 1107429376
def atGpiocPupdr : Nat := 1107429388
def atGpiocIdr : Nat := 1107429392
def atGpiocAfrl : Nat := 1107429408
def atGpiodModer : Nat := 1107430400
def atGpiodBsrr : Nat := 1107430424
def atGpiodAfrh : Nat := 1107430436
def atAdcIsr : Nat := 1107460096
def atAdcCr : Nat := 1107460104
def atAdcSqr1 : Nat := 1107460144
def atAdcDr : Nat := 1107460160
def atAdcCcr : Nat := 1107460872
def atDacCr : Nat := 1107461120
def atDacDhr12r2 : Nat := 1107461140
def atDacMcr : Nat := 1107461180
def atRccCr : Nat := 1140984832
def atRccCfgr1 : Nat := 1140984860
def atPll1cfgr : Nat := 1140984872
def atPll1divr : Nat := 1140984884
def atAhb2enr : Nat := 1140984972
def atApb1lenr : Nat := 1140984988
def atApb2enr : Nat := 1140984996
def atIdcode : Nat := 1140998144

/-- Every write is below 0x4800_0000, which says at once that none is to the NVIC. -/
def peripheralEnd : Nat := 1207959552

/-- The addresses in order, so that `omega` tells them apart without computing them. -/
theorem order : atUsart3Cr1 < atUsart3Brr ∧ atUsart3Brr < atUsart3Isr ∧ atUsart3Isr < atUsart3Rdr ∧
    atUsart3Rdr < atUsart3Tdr ∧ atUsart3Tdr < atTim8Cr1 ∧ atTim8Cr1 < atTim8Sr ∧
    atTim8Sr < atTim8Egr ∧ atTim8Egr < atTim8Ccmr1 ∧ atTim8Ccmr1 < atTim8Ccer ∧
    atTim8Ccer < atTim8Psc ∧ atTim8Psc < atTim8Arr ∧ atTim8Arr < atTim8Ccr1 ∧
    atTim8Ccr1 < atTim8Bdtr ∧ atTim8Bdtr < atFlashAcr ∧ atFlashAcr < atGpiocModer ∧
    atGpiocModer < atGpiocPupdr ∧ atGpiocPupdr < atGpiocIdr ∧ atGpiocIdr < atGpiocAfrl ∧
    atGpiocAfrl < atGpiodModer ∧ atGpiodModer < atGpiodBsrr ∧ atGpiodBsrr < atGpiodAfrh ∧
    atGpiodAfrh < atAdcIsr ∧ atAdcIsr < atAdcCr ∧ atAdcCr < atAdcSqr1 ∧ atAdcSqr1 < atAdcDr ∧
    atAdcDr < atAdcCcr ∧ atAdcCcr < atDacCr ∧ atDacCr < atDacDhr12r2 ∧ atDacDhr12r2 < atDacMcr ∧
    atDacMcr < atRccCr ∧ atRccCr < atRccCfgr1 ∧ atRccCfgr1 < atPll1cfgr ∧
    atPll1cfgr < atPll1divr ∧ atPll1divr < atAhb2enr ∧ atAhb2enr < atApb1lenr ∧
    atApb1lenr < atApb2enr ∧ atApb2enr < atIdcode ∧ atIdcode < peripheralEnd := by
  decide

theorem cond_ne {α : Type} {a b : Nat} (h : a ≠ b) (x y : α) : cond (a == b) x y = y := by
  simp [h]

theorem cond_self {α : Type} (a : Nat) (x y : α) : cond (a == a) x y = x := by
  simp

/-! ## Fields and values -/

/-- `bit_not 32` of antt's `native.Bits`. -/
def bitNot32 (n : Nat) : Nat := 2 ^ 32 - 1 - n % 2 ^ 32

/-- `value` with the `width` bits from `lsb` set to `x`. -/
def withField (value lsb width x : Nat) : Nat :=
  (value &&& bitNot32 ((2 ^ width - 1) * 2 ^ lsb)) ||| (x * 2 ^ lsb)

/-- RCC_AHB2ENR with the clocks of GPIOC, GPIOD, ADC12 and DAC12 on. -/
def clocksOn (was : Nat) : Nat := was ||| 3084
/-- RCC_APB1LENR with USART3's clock on. -/
def usart3On (was : Nat) : Nat := withField was 18 1 1
/-- RCC_APB2ENR with TIM8's clock on. -/
def tim8On (was : Nat) : Nat := withField was 13 1 1
/-- GPIOD_AFRH with PD8 on AF7. -/
def pd8Af7 (was : Nat) : Nat := withField was 0 4 7
/-- GPIOD_AFRH with PD9 on AF7. -/
def pd9Af7 (was : Nat) : Nat := withField was 4 4 7
/-- GPIOD_MODER with PD8 in alternate-function mode. -/
def pd8Af (was : Nat) : Nat := withField was 16 2 2
/-- GPIOD_MODER with PD9 in alternate-function mode. -/
def pd9Af (was : Nat) : Nat := withField was 18 2 2
/-- GPIOD_MODER with PD14 an output. -/
def pd14Out (was : Nat) : Nat := withField was 28 2 1
/-- GPIOC_MODER with PC13 an input. -/
def pc13In (was : Nat) : Nat := withField was 26 2 0
/-- GPIOC_MODER with PC6 in alternate-function mode. -/
def pc6Af (was : Nat) : Nat := withField was 12 2 2
/-- GPIOC_PUPDR with PC13 pulled down. -/
def pc13Down (was : Nat) : Nat := withField was 26 2 2
/-- GPIOC_AFRL with PC6 on AF3. -/
def pc6Af3 (was : Nat) : Nat := withField was 24 4 3
/-- RCC_CR with PLL1 on. -/
def pll1On (was : Nat) : Nat := withField was 24 1 1
/-- RCC_CFGR1 with PLL1 as the system clock. -/
def sysPll1 (was : Nat) : Nat := withField was 0 2 3
/-- PLL1 from the 32 MHz HSI: DIVM1 4, PLL1RGE for 8 to 16 MHz, the wide VCO, the P output on. -/
def pll1Source : Nat := 66573
/-- N 25 for a 200 MHz VCO, and P 2 for 100 MHz. -/
def pll1Dividers : Nat := 16843288
/-- FLASH_ACR at 4 wait states, WRHIGHFREQ 2 and the prefetch on. -/
def flash100mhz : Nat := 292
/-- A baud-rate divisor that USART3 takes. -/
def divisor (value : Nat) : Bool := Nat.ble 16 value && Nat.blt value 65536
/-- A byte. -/
def byte (value : Nat) : Bool := Nat.blt value 256
/-- A 16-bit value. -/
def half (value : Nat) : Bool := Nat.blt value 65536
/-- A 12-bit value. -/
def code12 (value : Nat) : Bool := Nat.blt value 4096
/-- A USART ISR value with TXE (bit 7) set. -/
def txeSet (isr : Nat) : Bool := isr / 128 % 2 == 1
/-- An ADC_CR value with ADCAL (bit 31) clear. -/
def calClear (cr : Nat) : Bool := cr / 2147483648 % 2 == 0
/-- An ADC_ISR value with ADRDY (bit 0) set. -/
def adrdySet (isr : Nat) : Bool := isr % 2 == 1
/-- An ADC_ISR value with EOC (bit 2) set. -/
def eocSet (isr : Nat) : Bool := isr / 4 % 2 == 1
/-- A FLASH_ACR value with LATENCY's bit 2 set. -/
def acr4Set (acr : Nat) : Bool := acr / 4 % 2 == 1
/-- An RCC_CR value with PLL1RDY (bit 25) set. -/
def pllRdySet (cr : Nat) : Bool := cr / 33554432 % 2 == 1

/-! ## What the accesses so far tell -/

structure Bus where
  gpiod : Bool
  usart : Bool
  rccAhb2 : Option Nat
  rccApb1 : Option Nat
  afrh : Option Nat
  moder : Option Nat
  af8 : Bool
  af9 : Bool
  brr : Bool
  cr1 : Bool
  txe : Bool
  gpioc : Bool
  adc : Bool
  dac : Bool
  tim8 : Bool
  rccApb2 : Option Nat
  afrlC : Option Nat
  moderC : Option Nat
  pupdrC : Option Nat
  afPc6 : Bool
  dacMode : Bool
  acr4 : Bool
  pllCfg : Bool
  pllDiv : Bool
  cr : Option Nat
  cfgr1 : Option Nat
  pllOn : Bool
  pllRdy : Bool
  /-- How far ADC1 has come: 0 at reset, 1 out of deep power-down, 2 with its regulator on, 3
  calibrating, 4 calibrated, 5 enabling, 6 ready, 7 converting, 8 converted with DR unread. -/
  phase : Nat

def start : Bus :=
  { gpiod := false, usart := false, rccAhb2 := none, rccApb1 := none, afrh := none,
    moder := none, af8 := false, af9 := false, brr := false, cr1 := false, txe := false,
    gpioc := false, adc := false, dac := false, tim8 := false, rccApb2 := none, afrlC := none,
    moderC := none, pupdrC := none, afPc6 := false, dacMode := false, acr4 := false,
    pllCfg := false, pllDiv := false, cr := none, cfgr1 := none, pllOn := false,
    pllRdy := false, phase := 0 }

/-- The value is `change` of the one just read. -/
def changes : Option Nat → (Nat → Nat) → Nat → Bool
  | none, _, _ => false
  | some was, change, value => value == change was

def mayRead (bus : Bus) (address : Nat) : Bool :=
  cond (address == atAhb2enr) true
  (cond (address == atApb1lenr) true
  (cond (address == atIdcode) true
  (cond (address == atGpiodAfrh) bus.gpiod
  (cond (address == atGpiodModer) bus.gpiod
  (cond (address == atUsart3Isr) bus.usart
  (cond (address == atUsart3Rdr) bus.usart
  (cond (address == atApb2enr) true
  (cond (address == atGpiocModer) bus.gpioc
  (cond (address == atGpiocPupdr) bus.gpioc
  (cond (address == atGpiocIdr) bus.gpioc
  (cond (address == atGpiocAfrl) bus.gpioc
  (cond (address == atTim8Sr) bus.tim8
  (cond (address == atAdcIsr) bus.adc
  (cond (address == atAdcCr) bus.adc
  (cond (address == atAdcDr) bus.adc
  (cond (address == atFlashAcr) true
  (cond (address == atRccCr) true
  (cond (address == atRccCfgr1) true false))))))))))))))))))

/-- TIM8's writes: the showcase's PWM, and its output on and off. -/
def timer (address value : Nat) : Bool :=
  cond (address == atTim8Psc) (half value)
  (cond (address == atTim8Arr) (half value)
  (cond (address == atTim8Ccr1) (half value)
  (cond (address == atTim8Ccmr1) (value == 104 || value == 72)
  (cond (address == atTim8Egr) (value == 1)
  (cond (address == atTim8Sr) (value == 4294967294)
  (cond (address == atTim8Cr1) (value == 129)
  (cond (address == atTim8Bdtr) (value == 32768)
  (cond (address == atTim8Ccer) (value == 0 || value == 1) false))))))))

/-- ADC1's CR, one command in each phase: out of deep power-down, the regulator on, calibrate,
enable, and start a conversion. -/
def command (phase value : Nat) : Bool :=
  (phase == 0 && value == 0) || (phase == 1 && value == 268435456)
  || (phase == 2 && value == 2415919104) || (phase == 4 && value == 268435457)
  || (phase == 6 && value == 268435461)

def mayWrite (bus : Bus) (address value : Nat) : Bool :=
  cond (address == atAhb2enr) (changes bus.rccAhb2 clocksOn value)
  (cond (address == atApb1lenr) (changes bus.rccApb1 usart3On value)
  (cond (address == atGpiodAfrh)
    (bus.gpiod && (changes bus.afrh pd8Af7 value || changes bus.afrh pd9Af7 value))
  (cond (address == atGpiodModer)
    (bus.gpiod && ((bus.af8 && changes bus.moder pd8Af value)
      || ((bus.af9 && changes bus.moder pd9Af value) || changes bus.moder pd14Out value)))
  (cond (address == atUsart3Brr) (bus.usart && (!bus.cr1 && divisor value))
  (cond (address == atUsart3Cr1) (bus.usart && (bus.brr && (!bus.cr1 && value == 13)))
  (cond (address == atUsart3Tdr) (bus.usart && (bus.cr1 && (bus.txe && byte value)))
  (cond (address == atApb2enr) (changes bus.rccApb2 tim8On value)
  (cond (address == atGpiocModer)
    (bus.gpioc && (changes bus.moderC pc13In value || (bus.afPc6 && changes bus.moderC pc6Af value)))
  (cond (address == atGpiocPupdr) (bus.gpioc && changes bus.pupdrC pc13Down value)
  (cond (address == atGpiocAfrl) (bus.gpioc && changes bus.afrlC pc6Af3 value)
  (cond (address == atGpiodBsrr) (bus.gpiod && (value == 16384 || value == 1073741824))
  (cond (address == atDacMcr) (bus.dac && value == 147456)
  (cond (address == atDacDhr12r2) (bus.dac && code12 value)
  (cond (address == atDacCr) (bus.dac && (bus.dacMode && value == 65536))
  (cond (address == atAdcCr) (bus.adc && command bus.phase value)
  (cond (address == atAdcIsr) (bus.adc && (bus.phase == 4 && value == 1))
  (cond (address == atAdcSqr1) (bus.adc && (bus.phase == 6 && value == 1216))
  (cond (address == atAdcCcr) (bus.adc && (bus.phase == 0 && value == 131072))
  (cond (address == atFlashAcr) (value == flash100mhz)
  (cond (address == atPll1cfgr) (!bus.pllOn && value == pll1Source)
  (cond (address == atPll1divr) (!bus.pllOn && value == pll1Dividers)
  (cond (address == atRccCr) (bus.pllCfg && (bus.pllDiv && changes bus.cr pll1On value))
  (cond (address == atRccCfgr1) (bus.acr4 && (bus.pllRdy && changes bus.cfgr1 sysPll1 value))
    (bus.tim8 && timer address value))))))))))))))))))))))))

def writes (bus : Bus) (address value : Nat) : Bool :=
  Nat.blt address peripheralEnd && mayWrite bus address value

/-- A word access: a read that answered `v`, or a write of `v`. -/
inductive Req where
  | read (address value : Nat)
  | write (address value : Nat)

def allows (bus : Bus) : Req → Bool
  | .read address _ => mayRead bus address
  | .write address value => writes bus address value

/-- A read of ADC1's CR that shows ADCAL clear ends the calibration. -/
def calibrated (phase cr : Nat) : Nat := cond (phase == 3 && calClear cr) 4 phase

/-- A read of ADC1's ISR that shows ADRDY makes it ready, and one that shows EOC ends the
conversion. -/
def flagged (phase isr : Nat) : Nat :=
  cond (phase == 5 && adrdySet isr) 6 (cond (phase == 7 && eocSet isr) 8 phase)

def track (bus : Bus) : Req → Bus
  | .read address value =>
    cond (address == atAhb2enr) { bus with rccAhb2 := some value }
    (cond (address == atApb1lenr) { bus with rccApb1 := some value }
    (cond (address == atGpiodAfrh) { bus with afrh := some value }
    (cond (address == atGpiodModer) { bus with moder := some value }
    (cond (address == atUsart3Isr) { bus with txe := bus.txe || txeSet value }
    (cond (address == atApb2enr) { bus with rccApb2 := some value }
    (cond (address == atGpiocModer) { bus with moderC := some value }
    (cond (address == atGpiocPupdr) { bus with pupdrC := some value }
    (cond (address == atGpiocAfrl) { bus with afrlC := some value }
    (cond (address == atAdcCr) { bus with phase := calibrated bus.phase value }
    (cond (address == atAdcIsr) { bus with phase := flagged bus.phase value }
    (cond (address == atAdcDr) { bus with phase := cond (bus.phase == 8) 6 bus.phase }
    (cond (address == atFlashAcr) { bus with acr4 := bus.acr4 || acr4Set value }
    (cond (address == atRccCr)
      { bus with cr := some value, pllRdy := bus.pllRdy || (bus.pllOn && pllRdySet value) }
    (cond (address == atRccCfgr1) { bus with cfgr1 := some value }
      bus))))))))))))))
  | .write address value =>
    cond (address == atAhb2enr)
      { bus with rccAhb2 := none, gpioc := true, gpiod := true, adc := true, dac := true }
    (cond (address == atApb1lenr) { bus with rccApb1 := none, usart := true }
    (cond (address == atGpiodAfrh)
      { bus with
        afrh := none
        af8 := changes bus.afrh pd8Af7 value || (bus.af8 && changes bus.afrh pd9Af7 value)
        af9 := changes bus.afrh pd9Af7 value || (bus.af9 && changes bus.afrh pd8Af7 value) }
    (cond (address == atGpiodModer) { bus with moder := none }
    (cond (address == atUsart3Brr) { bus with brr := true }
    (cond (address == atUsart3Cr1) { bus with cr1 := true }
    (cond (address == atUsart3Tdr) { bus with txe := false }
    (cond (address == atApb2enr) { bus with rccApb2 := none, tim8 := true }
    (cond (address == atGpiocModer) { bus with moderC := none }
    (cond (address == atGpiocPupdr) { bus with pupdrC := none }
    (cond (address == atGpiocAfrl) { bus with afrlC := none, afPc6 := true }
    (cond (address == atDacMcr) { bus with dacMode := true }
    (cond (address == atAdcCr) { bus with phase := bus.phase + 1 }
    (cond (address == atPll1cfgr) { bus with pllCfg := true }
    (cond (address == atPll1divr) { bus with pllDiv := true }
    (cond (address == atRccCr) { bus with cr := none, pllOn := true }
    (cond (address == atRccCfgr1) { bus with cfgr1 := none }
      bus))))))))))))))))

end Stm32h5.Shell

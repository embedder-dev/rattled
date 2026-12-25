module

public import Stm32h5.Demo.Shell.Chip

/-! Where the protocol's registers fall in `State.load` and `State.store`, and what a load or a
store there comes to. -/

@[expose] public section
namespace Stm32h5.Shell
open Chip Chip.Desc Chip.DevTree Stm32h5.Desc Stm32h5.State

theorem toNat_ofNat_word {a : Nat} (h : a < 2 ^ 32) : (BitVec.ofNat 32 a).toNat = a := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem of_pure {p : Profile Choice} {α : Type} {t : Tree α} {x : α} (e : t = pure x)
    {Q : α → Prop} (h : Q x) : Total p t ∧ Ensures p t Q := by
  subst e; exact ⟨Totals.pure, Ensures.pure h⟩

/-- An address outside the memories and the USARTs, word-aligned. -/
def outside (a : Nat) : Bool :=
  !inFlash a .word && !inSram a .word && (Usart.locate a).isNone && a % 4 == 0

/-- An address in DAC1's block, outside the blocks that `load` and `store` try before it. -/
def dacPlace (a : Nat) : Bool := outside a && (Tim.locate a).isNone

/-- An address in ADC1's block, outside the blocks that `load` and `store` try before it. -/
def adcPlace (a : Nat) : Bool := dacPlace a && (Dac.locate a).isNone

/-- An address in a GPIO port, outside the blocks that `load` and `store` try before it. -/
def portPlace (a port off : Nat) : Bool :=
  adcPlace a && (Adc.locate a).isNone && !(Adc.common ≤ a && a < Adc.common + 0x100) &&
    Gpio.locate a == some (port, off)

theorem load_tim (s : State) (addr : Addr) {off : Nat} (hp : outside addr.toNat = true)
    (hl : Tim.locate addr.toNat = some (.eight, off)) (hc : s.timClocked .eight = true) :
    s.load addr .word = s.timLoad .eight off := by
  simp only [outside, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none,
    beq_iff_eq] at hp
  obtain ⟨⟨⟨hfl, hsr⟩, hu⟩, hal⟩ := hp
  unfold State.load
  simp only [hfl, hsr, hu, hl, hal, hc, Bool.false_eq_true, ite_false, bne_self_eq_false,
    Bool.or_false, Bool.not_true]

theorem store_tim (s : State) (addr : Addr) (v : Word) {off : Nat} {pp : Peripheral}
    {r : Register} (hp : outside addr.toNat = true)
    (hl : Tim.locate addr.toNat = some (.eight, off))
    (hr : register? addr.toNat = some (pp, r)) (hc : s.timClocked .eight = true) :
    s.store addr .word v = s.timStore .eight off r v := by
  simp only [outside, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none,
    beq_iff_eq] at hp
  obtain ⟨⟨⟨hfl, hsr⟩, hu⟩, hal⟩ := hp
  unfold State.store
  simp only [hfl, hsr, hu, hl, hal, hc, hr, Bool.false_eq_true, ite_false, bne_self_eq_false,
    Bool.or_false, Bool.not_true]

theorem load_dac (s : State) (addr : Addr) {off : Nat} (hp : dacPlace addr.toNat = true)
    (hl : Dac.locate addr.toNat = some off) (hc : s.dacClocked = true) :
    s.load addr .word = s.dacLoad off := by
  simp only [dacPlace, outside, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none,
    beq_iff_eq] at hp
  obtain ⟨⟨⟨⟨hfl, hsr⟩, hu⟩, hal⟩, ht⟩ := hp
  unfold State.load
  simp only [hfl, hsr, hu, ht, hl, hal, hc, Bool.false_eq_true, ite_false, bne_self_eq_false,
    Bool.or_false, Bool.not_true]

theorem store_dac (s : State) (addr : Addr) (v : Word) {off : Nat} {pp : Peripheral}
    {r : Register} (hp : dacPlace addr.toNat = true) (hl : Dac.locate addr.toNat = some off)
    (hr : register? addr.toNat = some (pp, r)) (hc : s.dacClocked = true) :
    s.store addr .word v = s.dacStore off r v := by
  simp only [dacPlace, outside, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none,
    beq_iff_eq] at hp
  obtain ⟨⟨⟨⟨hfl, hsr⟩, hu⟩, hal⟩, ht⟩ := hp
  unfold State.store
  simp only [hfl, hsr, hu, ht, hl, hal, hc, hr, Bool.false_eq_true, ite_false, bne_self_eq_false,
    Bool.or_false, Bool.not_true]

theorem load_adc (s : State) (addr : Addr) {off : Nat} (hp : adcPlace addr.toNat = true)
    (hl : Adc.locate addr.toNat = some off) (hc : s.adcClocked = true) :
    s.load addr .word = s.adcLoad off := by
  simp only [adcPlace, dacPlace, outside, Bool.and_eq_true, Bool.not_eq_true',
    Option.isNone_iff_eq_none, beq_iff_eq] at hp
  obtain ⟨⟨⟨⟨⟨hfl, hsr⟩, hu⟩, hal⟩, ht⟩, hd⟩ := hp
  unfold State.load
  simp only [hfl, hsr, hu, ht, hd, hl, hal, hc, Bool.false_eq_true, ite_false, bne_self_eq_false,
    Bool.or_false, Bool.not_true]

theorem store_adc (s : State) (addr : Addr) (v : Word) {off : Nat} {pp : Peripheral}
    {r : Register} (hp : adcPlace addr.toNat = true) (hl : Adc.locate addr.toNat = some off)
    (hr : register? addr.toNat = some (pp, r)) (hc : s.adcClocked = true) :
    s.store addr .word v = s.adcStore off r v := by
  simp only [adcPlace, dacPlace, outside, Bool.and_eq_true, Bool.not_eq_true',
    Option.isNone_iff_eq_none, beq_iff_eq] at hp
  obtain ⟨⟨⟨⟨⟨hfl, hsr⟩, hu⟩, hal⟩, ht⟩, hd⟩ := hp
  unfold State.store
  simp only [hfl, hsr, hu, ht, hd, hl, hal, hc, hr, Bool.false_eq_true, ite_false,
    bne_self_eq_false, Bool.or_false, Bool.not_true]

/-- ADC12's common CCR, while ADC1 is clocked. -/
theorem store_adcc (s : State) (addr : Addr) (v : Word) {pp : Peripheral} {r : Register}
    (hp : adcPlace addr.toNat = true) (hl : Adc.locate addr.toNat = none)
    (h1 : Adc.common ≤ addr.toNat) (h2 : addr.toNat < Adc.common + 0x100)
    (hr : register? addr.toNat = some (pp, r)) (hc : s.adcClocked = true) :
    s.store addr .word v = s.adcCommonStore (addr.toNat - Adc.common) r v := by
  simp only [adcPlace, dacPlace, outside, Bool.and_eq_true, Bool.not_eq_true',
    Option.isNone_iff_eq_none, beq_iff_eq] at hp
  obtain ⟨⟨⟨⟨⟨hfl, hsr⟩, hu⟩, hal⟩, ht⟩, hd⟩ := hp
  have hcom : (decide (Adc.common ≤ addr.toNat) && decide (addr.toNat < Adc.common + 0x100)) =
      true := by simp [h1, h2]
  unfold State.store
  simp only [hfl, hsr, hu, ht, hd, hl, hcom, hal, hc, hr, Bool.false_eq_true, ite_false,
    ite_true, bne_self_eq_false, Bool.or_false, Bool.not_true]

theorem load_port (s : State) (addr : Addr) {a port off : Nat} (ha : addr.toNat = a)
    (hp : portPlace a port off = true) (hr : (register? a).isSome = true)
    (hc : s.gpioClocked port = true)
    (ho : off ≠ Gpio.idr ∧ off ≠ Gpio.bsrr ∧ off ≠ Gpio.brr ∧ off ≠ Gpio.lckr ∧
      off ≠ Gpio.seccfgr) :
    s.load addr .word = pure (s.reg a, s) := by
  subst ha
  simp only [portPlace, adcPlace, dacPlace, outside, Bool.and_eq_true, Bool.not_eq_true',
    Option.isNone_iff_eq_none, beq_iff_eq] at hp
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hfl, hsr⟩, hu⟩, hal⟩, ht⟩, hd⟩, had⟩, hcom⟩, hl⟩ := hp
  obtain ⟨⟨pp, r⟩, hr⟩ := Option.isSome_iff_exists.mp hr
  obtain ⟨h1, h2, h3, h4, h5⟩ := ho
  unfold State.load
  simp only [hfl, hsr, hu, ht, hd, had, hcom, hl, hr, hal, hc, h1, h2, h3, h4, h5,
    Bool.false_eq_true, ite_false, bne_self_eq_false, Bool.not_true, decide_false, Bool.or_self]

theorem load_idr (s : State) (addr : Addr) {port : Nat}
    (hp : portPlace addr.toNat port Gpio.idr = true) (hr : (register? addr.toNat).isSome = true)
    (hc : s.gpioClocked port = true) :
    s.load addr .word = pure (s.readIdr port, s) := by
  simp only [portPlace, adcPlace, dacPlace, outside, Bool.and_eq_true, Bool.not_eq_true',
    Option.isNone_iff_eq_none, beq_iff_eq] at hp
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hfl, hsr⟩, hu⟩, hal⟩, ht⟩, hd⟩, had⟩, hcom⟩, hl⟩ := hp
  obtain ⟨⟨pp, r⟩, hr⟩ := Option.isSome_iff_exists.mp hr
  unfold State.load
  simp only [hfl, hsr, hu, ht, hd, had, hcom, hl, hr, hal, hc, Bool.false_eq_true, ite_false,
    bne_self_eq_false, Bool.not_true, ite_true, Bool.or_self]

theorem store_port (s : State) (addr : Addr) (v : Word) {port off : Nat} {pp : Peripheral}
    {r : Register} (hp : portPlace addr.toNat port off = true)
    (hr : register? addr.toNat = some (pp, r)) (hc : s.gpioClocked port = true) :
    s.store addr .word v = (s.writeGpio port off r v >>= s.timsAfterPin) := by
  simp only [portPlace, adcPlace, dacPlace, outside, Bool.and_eq_true, Bool.not_eq_true',
    Option.isNone_iff_eq_none, beq_iff_eq] at hp
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hfl, hsr⟩, hu⟩, hal⟩, ht⟩, hd⟩, had⟩, hcom⟩, hl⟩ := hp
  unfold State.store
  simp only [hfl, hsr, hu, ht, hd, had, hcom, hl, hr, hal, hc, Bool.false_eq_true, ite_false,
    bne_self_eq_false, Bool.or_false, Bool.not_true]

/-- A GPIO write that lands, while no break can come: the store is the port's write. -/
theorem store_port_quiet {p : Profile Choice} (s : State) (addr : Addr) (v : Word)
    {port off : Nat} {pp : Peripheral} {r : Register} {es : List Event} {t : State}
    (hp : portPlace addr.toNat port off = true) (hr : register? addr.toNat = some (pp, r))
    (hc : s.gpioClocked port = true) (hb1 : TIM1.BDTR.BKE.get (s.tReg .one Tim.bdtr) = 0)
    (hb8 : TIM1.BDTR.BKE.get (s.tReg .eight Tim.bdtr) = 0)
    (hw : s.writeGpio port off r v = (do emitAll es; pure t))
    (ht1 : t.tReg .one Tim.bdtr = s.tReg .one Tim.bdtr)
    (ht8 : t.tReg .eight Tim.bdtr = s.tReg .eight Tim.bdtr) :
    Total p (s.store addr .word v) ∧ Ensures p (s.store addr .word v) fun d => view d = view t := by
  rw [store_port s addr v hp hr hc, hw]
  have hbt1 : TIM1.BDTR.BKE.get (t.tReg .one Tim.bdtr) = 0 := by rw [ht1]; exact hb1
  have hbt8 : TIM1.BDTR.BKE.get (t.tReg .eight Tim.bdtr) = 0 := by rw [ht8]; exact hb8
  have q := timsAfterPin_quiet (p := p) hb1 hbt1 hb8 hbt8
  refine ⟨Totals.bind (Totals.bind (emitAll_total es) fun _ => .ret) fun _ =>
    timsAfterPin_total _ _, ?_⟩
  refine Ensures.bind' (Ensures.bind' (ens_emitAll (Ensures.pure ?_) es))
  exact q.2.mono fun d hd => view_of hd.1 hd.2.1 hd.2.2

/-! ### What TIM8, ADC1 and DAC1 answer -/

theorem timLoad_plain (s : State) {off : Nat} (h1 : off < 0x68) (h2 : off ≠ Tim.egr)
    (h3 : off ≠ Tim.cnt) : s.timLoad .eight off = pure (s.tReg .eight off, s) := by
  have h1' : ¬ off ≥ 0x68 := by omega
  unfold timLoad
  simp [h1', h2, h3]

theorem timLoad_egr (s : State) : s.timLoad .eight Tim.egr = pure (0, s) := by
  unfold timLoad
  simp [Tim.egr]

theorem adcLoad_plain (s : State) {off : Nat} (h : off ≠ Adc.dr) :
    s.adcLoad off = pure (s.aReg off, s) := by
  unfold adcLoad
  simp [h]

theorem adcLoad_dr (s : State) (h : s.adc1.fifo = false) :
    s.adcLoad Adc.dr = pure (s.aReg Adc.dr, s.aSet Adc.isr ADC1.ISR.EOC false) := by
  unfold adcLoad
  simp [h]

/-! ### FLASH's and RCC's registers -/

theorem acr_reg : register? atFlashAcr = some (flash, FLASH.ACR) := by rfl
theorem rcc_cr_reg : register? atRccCr = some (rcc, RCC.CR) := by rfl
theorem cfgr1_reg : register? atRccCfgr1 = some (rcc, RCC.CFGR1) := by rfl
theorem pll1cfgr_reg : register? atPll1cfgr = some (rcc, RCC.PLL1CFGR) := by rfl
theorem pll1divr_reg : register? atPll1divr = some (rcc, RCC.PLL1DIVR) := by rfl

/-! Each lemma below is first proved for any address with the register's facts, and only then
for the register's own address: checked with the address written out, the kernel would work out
`BitVec.ofNat 32 a` by counting up to 2 ^ 32. -/

/-- A word load of FLASH_ACR, with the flash interface clocked, reads it and changes nothing. -/
theorem load_flash (s : State) (addr : Addr) {r : Register} (hplace : otherPlace addr.toNat = true)
    (hr : register? addr.toNat = some (flash, r)) (hc : s.flashClocked = true) :
    s.load addr .word = pure (s.readReg addr.toNat, s) := by
  simp only [otherPlace, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none,
    beq_iff_eq] at hplace
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hfl, hsr⟩, hu⟩, htim⟩, hdac⟩, hadc⟩, hcom⟩, hl⟩, hal⟩ := hplace
  unfold State.load
  simp only [hfl, hsr, hu, htim, hdac, hadc, hcom, hl, hr, hal, hc, Bool.false_eq_true,
    ite_false, bne_self_eq_false, Bool.or_false, Bool.not_true, Bool.and_false]

/-- The registers that `store` tries before RCC_CR, CFGR1 and PLL1's, none of them. -/
theorem past_flash {a : Nat} (ha : a = RCC.CR.addr ∨ a = RCC.CFGR1.addr ∨ a = RCC.PLL1CFGR.addr ∨
    a = RCC.PLL1DIVR.addr) :
    (a = FLASH.ACR.addr || a = FLASH.ECCDETR.addr) = false ∧ ¬ a = PWR.VOSCR.addr := by
  rcases ha with h | h | h | h <;> subst h <;> exact ⟨by decide, by decide⟩

theorem store_flash_acr (s : State) (addr : Addr) (v : Word) {r : Register}
    (hplace : otherPlace addr.toNat = true) (hr : register? addr.toNat = some (flash, r))
    (ha : addr.toNat = FLASH.ACR.addr) (hc : s.flashClocked = true) :
    s.store addr .word v = pure (s.put addr.toNat (r.write (s.reg addr.toNat) v)) := by
  simp only [otherPlace, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none,
    beq_iff_eq] at hplace
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hfl, hsr⟩, hu⟩, htim⟩, hdac⟩, hadc⟩, hcom⟩, hl⟩, hal⟩ := hplace
  have e : (addr.toNat = FLASH.ACR.addr || addr.toNat = FLASH.ECCDETR.addr) = true := by
    simp [ha]
  unfold State.store
  simp only [hfl, hsr, hu, htim, hdac, hadc, hcom, hl, hr, hal, hc, e, Bool.false_eq_true,
    ite_false, ite_true, bne_self_eq_false, Bool.or_false]

theorem store_rcc (s : State) (addr : Addr) (v : Word) {r : Register}
    (hplace : otherPlace addr.toNat = true) (hr : register? addr.toNat = some (rcc, r))
    (ha : addr.toNat = RCC.CR.addr) : s.store addr .word v = s.writeRcc v := by
  simp only [otherPlace, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none,
    beq_iff_eq] at hplace
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hfl, hsr⟩, hu⟩, htim⟩, hdac⟩, hadc⟩, hcom⟩, hl⟩, hal⟩ := hplace
  obtain ⟨e1, e2⟩ := past_flash (Or.inl ha)
  unfold State.store
  simp only [hfl, hsr, hu, htim, hdac, hadc, hcom, hl, hr, hal, e1, e2, eq_true ha,
    Bool.false_eq_true,
    ite_false, ite_true, bne_self_eq_false, Bool.or_false]

theorem store_rcc_cfgr1 (s : State) (addr : Addr) (v : Word) {r : Register}
    (hplace : otherPlace addr.toNat = true) (hr : register? addr.toNat = some (rcc, r))
    (ha : addr.toNat = RCC.CFGR1.addr) :
    s.store addr .word v = pure (s.put addr.toNat (r.write (s.reg addr.toNat) v)) := by
  simp only [otherPlace, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none,
    beq_iff_eq] at hplace
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hfl, hsr⟩, hu⟩, htim⟩, hdac⟩, hadc⟩, hcom⟩, hl⟩, hal⟩ := hplace
  obtain ⟨e1, e2⟩ := past_flash (Or.inr (Or.inl ha))
  have e3 : ¬ addr.toNat = RCC.CR.addr := by rw [ha]; decide
  unfold State.store
  simp only [hfl, hsr, hu, htim, hdac, hadc, hcom, hl, hr, hal, e1, e2, e3, eq_true ha,
    Bool.false_eq_true,
    ite_false, ite_true, bne_self_eq_false, Bool.or_false]

theorem store_pll (s : State) (addr : Addr) (v : Word) {r : Register}
    (hplace : otherPlace addr.toNat = true) (hr : register? addr.toNat = some (rcc, r))
    (ha : addr.toNat = RCC.PLL1CFGR.addr ∨ addr.toNat = RCC.PLL1DIVR.addr) :
    s.store addr .word v = s.writePll r addr.toNat v := by
  simp only [otherPlace, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none,
    beq_iff_eq] at hplace
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hfl, hsr⟩, hu⟩, htim⟩, hdac⟩, hadc⟩, hcom⟩, hl⟩, hal⟩ := hplace
  obtain ⟨e1, e2⟩ := past_flash (Or.inr (Or.inr ha))
  have e3 : ¬ addr.toNat = RCC.CR.addr ∧ ¬ addr.toNat = RCC.CFGR1.addr ∧
      ¬ addr.toNat = RCC.CFGR2.addr ∧
      (addr.toNat = RCC.PLL1CFGR.addr || addr.toNat = RCC.PLL1DIVR.addr ||
        addr.toNat = RCC.PLL1FRACR.addr) = true := by
    rcases ha with h | h <;> rw [h] <;> decide
  obtain ⟨e3, e4, e5, e6⟩ := e3
  unfold State.store
  simp only [hfl, hsr, hu, htim, hdac, hadc, hcom, hl, hr, hal, e1, e2, e3, e4, e5, e6,
    Bool.false_eq_true, ite_false, ite_true, bne_self_eq_false, Bool.or_false]

theorem load_acr (s : State) (hc : s.flashClocked = true) :
    s.load (BitVec.ofNat 32 atFlashAcr) .word = pure (s.readReg atFlashAcr, s) := by
  have h := load_flash s (BitVec.ofNat 32 atFlashAcr) (by decide)
    (by rw [toNat_ofNat_word (by decide)]; exact acr_reg) hc
  rwa [toNat_ofNat_word (by decide)] at h

theorem store_acr (s : State) (v : Word) (hc : s.flashClocked = true) :
    s.store (BitVec.ofNat 32 atFlashAcr) .word v =
      pure (s.put atFlashAcr (FLASH.ACR.write (s.reg atFlashAcr) v)) := by
  have h := store_flash_acr s (BitVec.ofNat 32 atFlashAcr) v (by decide)
    (by rw [toNat_ofNat_word (by decide)]; exact acr_reg) (toNat_ofNat_word (by decide)) hc
  rwa [toNat_ofNat_word (by decide)] at h

theorem store_rcc_cr (s : State) (v : Word) :
    s.store (BitVec.ofNat 32 atRccCr) .word v = s.writeRcc v :=
  store_rcc s _ v (by decide) (by rw [toNat_ofNat_word (by decide)]; exact rcc_cr_reg)
    (toNat_ofNat_word (by decide))

theorem store_cfgr1 (s : State) (v : Word) :
    s.store (BitVec.ofNat 32 atRccCfgr1) .word v =
      pure (s.put atRccCfgr1 (RCC.CFGR1.write (s.reg atRccCfgr1) v)) := by
  have h := store_rcc_cfgr1 s (BitVec.ofNat 32 atRccCfgr1) v (by decide)
    (by rw [toNat_ofNat_word (by decide)]; exact cfgr1_reg) (toNat_ofNat_word (by decide))
  rwa [toNat_ofNat_word (by decide)] at h

theorem store_pll1cfgr (s : State) (v : Word) :
    s.store (BitVec.ofNat 32 atPll1cfgr) .word v = s.writePll RCC.PLL1CFGR atPll1cfgr v := by
  have h := store_pll s (BitVec.ofNat 32 atPll1cfgr) v (by decide)
    (by rw [toNat_ofNat_word (by decide)]; exact pll1cfgr_reg)
    (Or.inl (toNat_ofNat_word (by decide)))
  rwa [toNat_ofNat_word (by decide)] at h

theorem store_pll1divr (s : State) (v : Word) :
    s.store (BitVec.ofNat 32 atPll1divr) .word v = s.writePll RCC.PLL1DIVR atPll1divr v := by
  have h := store_pll s (BitVec.ofNat 32 atPll1divr) v (by decide)
    (by rw [toNat_ofNat_word (by decide)]; exact pll1divr_reg)
    (Or.inr (toNat_ofNat_word (by decide)))
  rwa [toNat_ofNat_word (by decide)] at h

end Stm32h5.Shell

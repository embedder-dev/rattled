module

public import Stm32h5.Demo.Shell.Places

/-! Why each read that the protocol allows can't get stuck, and leaves `Inv` holding of the record
that `track` gives. -/

@[expose] public section
namespace Stm32h5.Shell
open Chip Chip.Desc Chip.DevTree Stm32h5.Desc Stm32h5.State

theorem Inv.holds {b : Bus} {s : State} (h : Inv b s) : Holds b (view s) := h

/-! ## What a read does to the record -/

theorem track_r_ahb2 (b : Bus) (v : Nat) :
    track b (.read atAhb2enr v) = { b with rccAhb2 := some v } := by
  have := order
  simp (disch := omega) only [track, cond_ne, cond_self]
theorem track_r_apb1 (b : Bus) (v : Nat) :
    track b (.read atApb1lenr v) = { b with rccApb1 := some v } := by
  have := order
  simp (disch := omega) only [track, cond_ne, cond_self]
theorem track_r_idcode (b : Bus) (v : Nat) :
    track b (.read atIdcode v) = b := by
  have := order
  simp (disch := omega) only [track, cond_ne]
theorem track_r_dAfrh (b : Bus) (v : Nat) :
    track b (.read atGpiodAfrh v) = { b with afrh := some v } := by
  have := order
  simp (disch := omega) only [track, cond_ne, cond_self]
theorem track_r_dModer (b : Bus) (v : Nat) :
    track b (.read atGpiodModer v) = { b with moder := some v } := by
  have := order
  simp (disch := omega) only [track, cond_ne, cond_self]
theorem track_r_uIsr (b : Bus) (v : Nat) :
    track b (.read atUsart3Isr v) = { b with txe := b.txe || txeSet v } := by
  have := order
  simp (disch := omega) only [track, cond_ne, cond_self]
theorem track_r_uRdr (b : Bus) (v : Nat) :
    track b (.read atUsart3Rdr v) = b := by
  have := order
  simp (disch := omega) only [track, cond_ne]
theorem track_r_apb2 (b : Bus) (v : Nat) :
    track b (.read atApb2enr v) = { b with rccApb2 := some v } := by
  have := order
  simp (disch := omega) only [track, cond_ne, cond_self]
theorem track_r_cModer (b : Bus) (v : Nat) :
    track b (.read atGpiocModer v) = { b with moderC := some v } := by
  have := order
  simp (disch := omega) only [track, cond_ne, cond_self]
theorem track_r_cPupdr (b : Bus) (v : Nat) :
    track b (.read atGpiocPupdr v) = { b with pupdrC := some v } := by
  have := order
  simp (disch := omega) only [track, cond_ne, cond_self]
theorem track_r_cIdr (b : Bus) (v : Nat) :
    track b (.read atGpiocIdr v) = b := by
  have := order
  simp (disch := omega) only [track, cond_ne]
theorem track_r_cAfrl (b : Bus) (v : Nat) :
    track b (.read atGpiocAfrl v) = { b with afrlC := some v } := by
  have := order
  simp (disch := omega) only [track, cond_ne, cond_self]
theorem track_r_tSr (b : Bus) (v : Nat) :
    track b (.read atTim8Sr v) = b := by
  have := order
  simp (disch := omega) only [track, cond_ne]
theorem track_r_aIsr (b : Bus) (v : Nat) :
    track b (.read atAdcIsr v) = { b with phase := flagged b.phase v } := by
  have := order
  simp (disch := omega) only [track, cond_ne, cond_self]
theorem track_r_aCr (b : Bus) (v : Nat) :
    track b (.read atAdcCr v) = { b with phase := calibrated b.phase v } := by
  have := order
  simp (disch := omega) only [track, cond_ne, cond_self]
theorem track_r_aDr (b : Bus) (v : Nat) :
    track b (.read atAdcDr v) = { b with phase := cond (b.phase == 8) 6 b.phase } := by
  have := order
  simp (disch := omega) only [track, cond_ne, cond_self]
theorem track_r_acr (b : Bus) (v : Nat) :
    track b (.read atFlashAcr v) = { b with acr4 := b.acr4 || acr4Set v } := by
  have := order
  simp (disch := omega) only [track, cond_ne, cond_self]
theorem track_r_rccCr (b : Bus) (v : Nat) :
    track b (.read atRccCr v) = { b with cr := some v, pllRdy := b.pllRdy || (b.pllOn && pllRdySet v) } := by
  have := order
  simp (disch := omega) only [track, cond_ne, cond_self]
theorem track_r_cfgr1 (b : Bus) (v : Nat) :
    track b (.read atRccCfgr1 v) = { b with cfgr1 := some v } := by
  have := order
  simp (disch := omega) only [track, cond_ne, cond_self]

/-! ## What lets a read through -/

theorem gate_r_dAfrh {b : Bus} (h : mayRead b atGpiodAfrh = true) : b.gpiod = true := by
  have := order
  simpa (disch := omega) only [mayRead, cond_ne, cond_self] using h
theorem gate_r_dModer {b : Bus} (h : mayRead b atGpiodModer = true) : b.gpiod = true := by
  have := order
  simpa (disch := omega) only [mayRead, cond_ne, cond_self] using h
theorem gate_r_uIsr {b : Bus} (h : mayRead b atUsart3Isr = true) : b.usart = true := by
  have := order
  simpa (disch := omega) only [mayRead, cond_ne, cond_self] using h
theorem gate_r_uRdr {b : Bus} (h : mayRead b atUsart3Rdr = true) : b.usart = true := by
  have := order
  simpa (disch := omega) only [mayRead, cond_ne, cond_self] using h
theorem gate_r_cModer {b : Bus} (h : mayRead b atGpiocModer = true) : b.gpioc = true := by
  have := order
  simpa (disch := omega) only [mayRead, cond_ne, cond_self] using h
theorem gate_r_cPupdr {b : Bus} (h : mayRead b atGpiocPupdr = true) : b.gpioc = true := by
  have := order
  simpa (disch := omega) only [mayRead, cond_ne, cond_self] using h
theorem gate_r_cIdr {b : Bus} (h : mayRead b atGpiocIdr = true) : b.gpioc = true := by
  have := order
  simpa (disch := omega) only [mayRead, cond_ne, cond_self] using h
theorem gate_r_cAfrl {b : Bus} (h : mayRead b atGpiocAfrl = true) : b.gpioc = true := by
  have := order
  simpa (disch := omega) only [mayRead, cond_ne, cond_self] using h
theorem gate_r_tSr {b : Bus} (h : mayRead b atTim8Sr = true) : b.tim8 = true := by
  have := order
  simpa (disch := omega) only [mayRead, cond_ne, cond_self] using h
theorem gate_r_aIsr {b : Bus} (h : mayRead b atAdcIsr = true) : b.adc = true := by
  have := order
  simpa (disch := omega) only [mayRead, cond_ne, cond_self] using h
theorem gate_r_aCr {b : Bus} (h : mayRead b atAdcCr = true) : b.adc = true := by
  have := order
  simpa (disch := omega) only [mayRead, cond_ne, cond_self] using h
theorem gate_r_aDr {b : Bus} (h : mayRead b atAdcDr = true) : b.adc = true := by
  have := order
  simpa (disch := omega) only [mayRead, cond_ne, cond_self] using h

theorem usart_clocked {b : Bus} {s : State} (hi : Inv b s) (h : b.usart = true) :
    s.usartClocked Usart.usart3 = true := by
  unfold usartClocked; exact decide_eq_true (hi.holds.usart h)

theorem tim_clocked {b : Bus} {s : State} (hi : Inv b s) (h : b.tim8 = true) :
    s.timClocked .eight = true := by
  unfold timClocked; exact decide_eq_true (hi.holds.tim8 h)

theorem dac_clocked {b : Bus} {s : State} (hi : Inv b s) (h : b.dac = true) :
    s.dacClocked = true := by
  unfold dacClocked; exact decide_eq_true (hi.holds.dac h)

theorem flash_clocked {b : Bus} {s : State} (hi : Inv b s) : s.flashClocked = true := by
  unfold flashClocked; exact decide_eq_true hi.holds.flash

theorem adc_clocked {b : Bus} {s : State} (hi : Inv b s) (h : b.adc = true) :
    s.adcClocked = true := by
  unfold adcClocked; exact decide_eq_true (hi.holds.adc h)

/-! ## ADC1's flags -/

theorem adrdy_get (w : Word) : ADC1.ISR.ADRDY.get w = w.toNat % 2 := by
  unfold Field.get; simp [ADC1.ISR.ADRDY]

theorem eoc_get (w : Word) : ADC1.ISR.EOC.get w = w.toNat / 4 % 2 := by
  unfold Field.get; simp [ADC1.ISR.EOC, Nat.shiftRight_eq_div_pow]

theorem eoc_cleared (w : Word) : ADC1.ISR.EOC.get (ADC1.ISR.EOC.set w 0) = 0 := by
  rw [Bits.get_eq_of_bits (v := 0) fun k h1 h2 => ?_]
  · decide
  · have : k = 2 := by simp only [ADC1.ISR.EOC] at h1 h2; omega
    subst this
    simp [Field.set, Field.mask, ADC1.ISR.EOC]

theorem adrdy_eoc (w : Word) : ADC1.ISR.ADRDY.get (ADC1.ISR.EOC.set w 0) = ADC1.ISR.ADRDY.get w :=
  Bits.get_set_apart _ _ _ _ (by decide)

/-- Clearing EOC keeps each phase's claims. -/
theorem phase_eoc {n : Nat} {r : Seen} {x : Word} (h : AdcPhase n r)
    (ha : ADC1.ISR.ADRDY.get x = ADC1.ISR.ADRDY.get r.aIsr) (he : ADC1.ISR.EOC.get x = 0) :
    AdcPhase n { r with aIsr := x } := by
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | n <;> simp only [AdcPhase, Low] at h ⊢
  · exact ⟨h.1, h.2.1, ha.trans h.2.2.1, he⟩
  · exact ⟨h.1, h.2.1, ha.trans h.2.2.1, he⟩
  · exact ⟨h.1, h.2.1, ha.trans h.2.2.1, he⟩
  · exact ⟨h.1, h.2.1, ha.trans h.2.2.1, he⟩
  · exact ⟨h.1, h.2.1, ha.trans h.2.2.1, he⟩
  · exact ⟨h.1, fun e => h.2.1 (ha.symm.trans e), he⟩
  · exact ⟨h.1, h.2.1, he⟩
  · exact ⟨h.1, h.2.elim Or.inl fun c => Or.inr ⟨c.1, he⟩⟩
  · exact h

theorem holds_cr_read {b : Bus} {r : Seen} (h : Holds b r) :
    Holds { b with phase := calibrated b.phase r.aCr.toNat } r := by
  have hp : AdcPhase (calibrated b.phase r.aCr.toNat) r := by
    by_cases hn : b.phase = 3
    · have hp := h.phase
      rw [hn] at hp
      obtain ⟨e | e, hl⟩ := hp
      · have c : calibrated b.phase r.aCr.toNat = 3 := by rw [hn, e]; decide
        rw [c]; exact ⟨Or.inl e, hl⟩
      · have c : calibrated b.phase r.aCr.toNat = 4 := by rw [hn, e]; decide
        rw [c]; exact ⟨e, hl⟩
    · have c : calibrated b.phase r.aCr.toNat = b.phase := by
        unfold calibrated; simp [hn]
      rw [c]; exact h.phase
  exact { h with phase := hp }

theorem holds_isr_read {b : Bus} {r : Seen} (h : Holds b r) :
    Holds { b with phase := flagged b.phase r.aIsr.toNat } r := by
  have hp : AdcPhase (flagged b.phase r.aIsr.toNat) r := by
    by_cases h5 : b.phase = 5
    · have hp := h.phase
      rw [h5] at hp
      obtain ⟨hcr, hon, heoc⟩ := hp
      by_cases ha : r.aIsr.toNat % 2 = 1
      · have c : flagged b.phase r.aIsr.toNat = 6 := by
          unfold flagged adrdySet; simp [h5, ha]
        rw [c]; exact ⟨hcr, hon (by rw [adrdy_get]; exact ha), heoc⟩
      · have c : flagged b.phase r.aIsr.toNat = b.phase := by
          unfold flagged adrdySet; simp [h5, ha]
        rw [c]; exact h.phase
    by_cases h7 : b.phase = 7
    · have hp := h.phase
      rw [h7] at hp
      obtain ⟨hon, hcr⟩ := hp
      by_cases he : r.aIsr.toNat / 4 % 2 = 1
      · have c : flagged b.phase r.aIsr.toNat = 8 := by
          unfold flagged eocSet; simp [h7, he]
        have e : r.aCr = 268435457 := by
          rcases hcr with e | ⟨-, h0⟩
          · exact e
          · rw [eoc_get] at h0; omega
        rw [c]; exact ⟨e, hon⟩
      · have c : flagged b.phase r.aIsr.toNat = b.phase := by
          unfold flagged eocSet; simp [h7, he]
        rw [c]; exact h.phase
    · have c : flagged b.phase r.aIsr.toNat = b.phase := by
        unfold flagged; simp [h5, h7]
      rw [c]; exact h.phase
  exact { h with phase := hp }

theorem holds_dr_read {b : Bus} {r : Seen} (h : Holds b r) :
    Holds { b with phase := cond (b.phase == 8) 6 b.phase }
      { r with aIsr := ADC1.ISR.EOC.set r.aIsr 0 } := by
  have hp : AdcPhase (cond (b.phase == 8) 6 b.phase) { r with aIsr := ADC1.ISR.EOC.set r.aIsr 0 } := by
    by_cases h8 : b.phase = 8
    · have hp := h.phase
      rw [h8] at hp
      obtain ⟨e, hon⟩ := hp
      rw [h8]; exact ⟨e, hon, eoc_cleared _⟩
    · have c : cond (b.phase == 8) 6 b.phase = b.phase := by simp [h8]
      rw [c]; exact phase_eoc h.phase (adrdy_eoc _) (eoc_cleared _)
  exact { h with phase := hp }

/-- An ISR value whose bit 7 is set has TXE set. -/
theorem txe_of_bit (v : Word) (h : v.toNat / 128 % 2 = 1) :
    USART3.ISR_disabled.TXE.get v = 1 := by
  have : USART3.ISR_disabled.TXE.lsb = 7 ∧ USART3.ISR_disabled.TXE.width = 1 := by decide
  unfold Field.get; rw [this.1, this.2, Nat.shiftRight_eq_div_pow]; exact h

/-! ## Each read that `allows` lets through -/

section
variable {p : Profile Choice} {b : Bus} {s : State}

theorem read_ahb2 (hi : Inv b s) :
    Total p (s.load (BitVec.ofNat 32 atAhb2enr) .word) ∧
      Ensures p (s.load (BitVec.ofNat 32 atAhb2enr) .word) fun x =>
        Inv (track b (.read atAhb2enr x.1.toNat)) x.2 := by
  refine of_pure (load_enr s _ (toNat_ofNat_word (by decide)) (Or.inr (Or.inl rfl))) ?_
  show Holds _ (view s)
  rw [track_r_ahb2]
  exact { hi.holds with }

theorem read_apb1 (hi : Inv b s) :
    Total p (s.load (BitVec.ofNat 32 atApb1lenr) .word) ∧
      Ensures p (s.load (BitVec.ofNat 32 atApb1lenr) .word) fun x =>
        Inv (track b (.read atApb1lenr x.1.toNat)) x.2 := by
  refine of_pure (load_enr s _ (toNat_ofNat_word (by decide)) (Or.inr (Or.inr (Or.inl rfl)))) ?_
  show Holds _ (view s)
  rw [track_r_apb1]
  exact { hi.holds with }

theorem read_idcode (hi : Inv b s) :
    Total p (s.load (BitVec.ofNat 32 atIdcode) .word) ∧
      Ensures p (s.load (BitVec.ofNat 32 atIdcode) .word) fun x =>
        Inv (track b (.read atIdcode x.1.toNat)) x.2 := by
  refine of_pure (load_idcode s _ (toNat_ofNat_word (by decide))) ?_
  dsimp only
  rw [track_r_idcode]
  exact hi

theorem read_dAfrh (hok : mayRead b atGpiodAfrh = true) (hi : Inv b s) :
    Total p (s.load (BitVec.ofNat 32 atGpiodAfrh) .word) ∧
      Ensures p (s.load (BitVec.ofNat 32 atGpiodAfrh) .word) fun x =>
        Inv (track b (.read atGpiodAfrh x.1.toNat)) x.2 := by
  have hc : s.gpioClocked 3 = true := hi.holds.gpiod (gate_r_dAfrh hok)
  refine of_pure (load_port s _ (a := gpioBase + 0x400 * 3 + Gpio.afrh) (port := 3) (off := Gpio.afrh)
    (toNat_ofNat_word (by decide)) (by decide) (by decide) hc (by decide)) ?_
  show Holds _ (view s)
  rw [track_r_dAfrh]
  exact { hi.holds with afrh := fun w e => by cases e; rfl }

theorem read_dModer (hok : mayRead b atGpiodModer = true) (hi : Inv b s) :
    Total p (s.load (BitVec.ofNat 32 atGpiodModer) .word) ∧
      Ensures p (s.load (BitVec.ofNat 32 atGpiodModer) .word) fun x =>
        Inv (track b (.read atGpiodModer x.1.toNat)) x.2 := by
  have hc : s.gpioClocked 3 = true := hi.holds.gpiod (gate_r_dModer hok)
  refine of_pure (load_port s _ (a := gpioBase + 0x400 * 3 + Gpio.moder) (port := 3) (off := Gpio.moder)
    (toNat_ofNat_word (by decide)) (by decide) (by decide) hc (by decide)) ?_
  show Holds _ (view s)
  rw [track_r_dModer]
  exact { hi.holds with moder := fun w e => by cases e; rfl }

theorem read_uIsr (hok : mayRead b atUsart3Isr = true) (hi : Inv b s) :
    Total p (s.load (BitVec.ofNat 32 atUsart3Isr) .word) ∧
      Ensures p (s.load (BitVec.ofNat 32 atUsart3Isr) .word) fun x =>
        Inv (track b (.read atUsart3Isr x.1.toNat)) x.2 := by
  have hc := usart_clocked hi (gate_r_uIsr hok)
  refine of_pure (load_isr s _ (toNat_ofNat_word (by decide)) hc) ?_
  show Holds _ (view s)
  rw [track_r_uIsr]
  refine { hi.holds with txe := fun ht => ?_ }
  simp only [txeSet, Bool.or_eq_true, beq_iff_eq] at ht
  rcases ht with ht | ht
  · exact hi.holds.txe ht
  · exact txe_of_bit _ ht

theorem read_uRdr (hok : mayRead b atUsart3Rdr = true) (hi : Inv b s) :
    Total p (s.load (BitVec.ofNat 32 atUsart3Rdr) .word) ∧
      Ensures p (s.load (BitVec.ofNat 32 atUsart3Rdr) .word) fun x =>
        Inv (track b (.read atUsart3Rdr x.1.toNat)) x.2 := by
  have hc := usart_clocked hi (gate_r_uRdr hok)
  refine of_pure (load_rdr s _ (toNat_ofNat_word (by decide)) hc) ?_
  show Holds _ (view _)
  rw [track_r_uRdr]
  unfold uSet State.set
  rw [view_put_uIsr]
  refine holds_isr _ (fun e => ?_) hi.holds
  rw [Bits.get_set_apart _ _ _ _ (by decide)]
  exact e

theorem read_apb2 (hi : Inv b s) :
    Total p (s.load (BitVec.ofNat 32 atApb2enr) .word) ∧
      Ensures p (s.load (BitVec.ofNat 32 atApb2enr) .word) fun x =>
        Inv (track b (.read atApb2enr x.1.toNat)) x.2 := by
  refine of_pure (load_enr s _ (toNat_ofNat_word (by decide)) (Or.inr (Or.inr (Or.inr rfl)))) ?_
  show Holds _ (view s)
  rw [track_r_apb2]
  exact { hi.holds with }

theorem read_cModer (hok : mayRead b atGpiocModer = true) (hi : Inv b s) :
    Total p (s.load (BitVec.ofNat 32 atGpiocModer) .word) ∧
      Ensures p (s.load (BitVec.ofNat 32 atGpiocModer) .word) fun x =>
        Inv (track b (.read atGpiocModer x.1.toNat)) x.2 := by
  have hc : s.gpioClocked 2 = true := hi.holds.gpioc (gate_r_cModer hok)
  refine of_pure (load_port s _ (a := gpioBase + 0x400 * 2 + Gpio.moder) (port := 2) (off := Gpio.moder)
    (toNat_ofNat_word (by decide)) (by decide) (by decide) hc (by decide)) ?_
  show Holds _ (view s)
  rw [track_r_cModer]
  exact { hi.holds with moderC := fun w e => by cases e; rfl }

theorem read_cPupdr (hok : mayRead b atGpiocPupdr = true) (hi : Inv b s) :
    Total p (s.load (BitVec.ofNat 32 atGpiocPupdr) .word) ∧
      Ensures p (s.load (BitVec.ofNat 32 atGpiocPupdr) .word) fun x =>
        Inv (track b (.read atGpiocPupdr x.1.toNat)) x.2 := by
  have hc : s.gpioClocked 2 = true := hi.holds.gpioc (gate_r_cPupdr hok)
  refine of_pure (load_port s _ (a := gpioBase + 0x400 * 2 + 0x0C) (port := 2) (off := 0x0C)
    (toNat_ofNat_word (by decide)) (by decide) (by decide) hc (by decide)) ?_
  show Holds _ (view s)
  rw [track_r_cPupdr]
  exact { hi.holds with  }

theorem read_cIdr (hok : mayRead b atGpiocIdr = true) (hi : Inv b s) :
    Total p (s.load (BitVec.ofNat 32 atGpiocIdr) .word) ∧
      Ensures p (s.load (BitVec.ofNat 32 atGpiocIdr) .word) fun x =>
        Inv (track b (.read atGpiocIdr x.1.toNat)) x.2 := by
  have hc : s.gpioClocked 2 = true := hi.holds.gpioc (gate_r_cIdr hok)
  refine of_pure (load_idr s _ (port := 2) (by decide) (by decide) hc) ?_
  dsimp only
  rw [track_r_cIdr]
  exact hi

theorem read_cAfrl (hok : mayRead b atGpiocAfrl = true) (hi : Inv b s) :
    Total p (s.load (BitVec.ofNat 32 atGpiocAfrl) .word) ∧
      Ensures p (s.load (BitVec.ofNat 32 atGpiocAfrl) .word) fun x =>
        Inv (track b (.read atGpiocAfrl x.1.toNat)) x.2 := by
  have hc : s.gpioClocked 2 = true := hi.holds.gpioc (gate_r_cAfrl hok)
  refine of_pure (load_port s _ (a := gpioBase + 0x400 * 2 + Gpio.afrl) (port := 2) (off := Gpio.afrl)
    (toNat_ofNat_word (by decide)) (by decide) (by decide) hc (by decide)) ?_
  show Holds _ (view s)
  rw [track_r_cAfrl]
  exact { hi.holds with afrlC := fun w e => by cases e; rfl }

theorem read_acr (hi : Inv b s) :
    Total p (s.load (BitVec.ofNat 32 atFlashAcr) .word) ∧
      Ensures p (s.load (BitVec.ofNat 32 atFlashAcr) .word) fun x =>
        Inv (track b (.read atFlashAcr x.1.toNat)) x.2 := by
  refine of_pure (load_acr s (flash_clocked hi)) ?_
  show Holds _ (view s)
  rw [track_r_acr]
  exact { hi.holds with }

/-- What a read of RCC_CR answers: the register itself, while the HSI divider in effect is
HSIDIV's. -/
theorem readReg_cr {b : Bus} {s : State} (hi : Inv b s) :
    s.readReg atRccCr = s.reg atRccCr := by
  have h := hi.holds
  have hcr : s.reg RCC.CR.addr = 43#32 ∨ s.reg RCC.CR.addr = 16777259#32 ∨
      s.reg RCC.CR.addr = 50331691#32 := cr_cases h.rccCr
  have hdiv : s.hsiDiv = 1 := h.hsiDiv
  have ha : atRccCr = RCC.CR.addr := rfl
  unfold readReg
  rw [ite_eq_right_of_eq_false _ _ (by decide), ite_eq_left_of_eq_true _ _ (by decide), ha, hdiv]
  unfold State.get
  rcases hcr with e | e | e <;> rw [e] <;> decide

theorem read_rccCr (hi : Inv b s) :
    Total p (s.load (BitVec.ofNat 32 atRccCr) .word) ∧
      Ensures p (s.load (BitVec.ofNat 32 atRccCr) .word) fun x =>
        Inv (track b (.read atRccCr x.1.toNat)) x.2 := by
  refine of_pure (load_other s (BitVec.ofNat 32 atRccCr) (p := rcc) (r := RCC.CR) (by decide)
    (by rw [toNat_ofNat_word (by decide)]; exact rcc_cr_reg) (by decide)) ?_
  show Holds _ (view s)
  rw [track_r_rccCr]
  have hn : (BitVec.ofNat 32 atRccCr).toNat = atRccCr := by decide
  rw [hn, readReg_cr hi]
  refine { hi.holds with crRead := fun w e => ?_ }
  cases e
  exact hi.holds.rccCr

theorem read_cfgr1 (hi : Inv b s) :
    Total p (s.load (BitVec.ofNat 32 atRccCfgr1) .word) ∧
      Ensures p (s.load (BitVec.ofNat 32 atRccCfgr1) .word) fun x =>
        Inv (track b (.read atRccCfgr1 x.1.toNat)) x.2 := by
  refine of_pure (load_other s (BitVec.ofNat 32 atRccCfgr1) (p := rcc) (r := RCC.CFGR1) (by decide)
    (by rw [toNat_ofNat_word (by decide)]; exact cfgr1_reg) (by decide)) ?_
  show Holds _ (view s)
  rw [track_r_cfgr1]
  have hn : (BitVec.ofNat 32 atRccCfgr1).toNat = atRccCfgr1 := by decide
  have hr : s.readReg atRccCfgr1 = s.reg RCC.CFGR1.addr := by
    unfold readReg
    rw [ite_eq_right_of_eq_false _ _ (by decide), ite_eq_right_of_eq_false _ _ (by decide),
      ite_eq_right_of_eq_false _ _ (by decide)]
    rfl
  rw [hn, hr]
  refine { hi.holds with cfgr1Read := fun w e => ?_ }
  cases e
  have hc : s.reg RCC.CFGR1.addr = 0#32 ∨ s.reg RCC.CFGR1.addr = 3#32 ∨
      s.reg RCC.CFGR1.addr = 27#32 := hi.holds.cfgr1
  dsimp only
  rcases hc with e | e | e <;> rw [e] <;> simp

theorem read_tSr (hok : mayRead b atTim8Sr = true) (hi : Inv b s) :
    Total p (s.load (BitVec.ofNat 32 atTim8Sr) .word) ∧
      Ensures p (s.load (BitVec.ofNat 32 atTim8Sr) .word) fun x =>
        Inv (track b (.read atTim8Sr x.1.toNat)) x.2 := by
  have hc := tim_clocked hi (gate_r_tSr hok)
  refine of_pure ((load_tim s _ (by decide) (by decide : Tim.locate _ = some (.eight, Tim.sr)) hc).trans
    (timLoad_plain s (by decide) (by decide) (by decide))) ?_
  dsimp only
  rw [track_r_tSr]
  exact hi

theorem read_aIsr (hok : mayRead b atAdcIsr = true) (hi : Inv b s) :
    Total p (s.load (BitVec.ofNat 32 atAdcIsr) .word) ∧
      Ensures p (s.load (BitVec.ofNat 32 atAdcIsr) .word) fun x =>
        Inv (track b (.read atAdcIsr x.1.toNat)) x.2 := by
  have hc := adc_clocked hi (gate_r_aIsr hok)
  refine of_pure ((load_adc s _ (by decide) (by decide : Adc.locate _ = some Adc.isr) hc).trans
    (adcLoad_plain s (by decide))) ?_
  show Holds _ (view s)
  rw [track_r_aIsr]
  exact holds_isr_read hi.holds

theorem read_aCr (hok : mayRead b atAdcCr = true) (hi : Inv b s) :
    Total p (s.load (BitVec.ofNat 32 atAdcCr) .word) ∧
      Ensures p (s.load (BitVec.ofNat 32 atAdcCr) .word) fun x =>
        Inv (track b (.read atAdcCr x.1.toNat)) x.2 := by
  have hc := adc_clocked hi (gate_r_aCr hok)
  refine of_pure ((load_adc s _ (by decide) (by decide : Adc.locate _ = some Adc.cr) hc).trans
    (adcLoad_plain s (by decide))) ?_
  show Holds _ (view s)
  rw [track_r_aCr]
  exact holds_cr_read hi.holds

theorem read_aDr (hok : mayRead b atAdcDr = true) (hi : Inv b s) :
    Total p (s.load (BitVec.ofNat 32 atAdcDr) .word) ∧
      Ensures p (s.load (BitVec.ofNat 32 atAdcDr) .word) fun x =>
        Inv (track b (.read atAdcDr x.1.toNat)) x.2 := by
  have hc := adc_clocked hi (gate_r_aDr hok)
  refine of_pure ((load_adc s _ (by decide) (by decide : Adc.locate _ = some Adc.dr) hc).trans
    (adcLoad_dr s hi.holds.adcFifo)) ?_
  show Holds _ (view _)
  rw [track_r_aDr]
  unfold aSet State.set
  rw [view_put_aIsr]
  simp only [Bool.false_eq_true, ite_false]
  exact holds_dr_read hi.holds

end

/-- Every read that `allows` lets through can't get stuck, and leaves `Inv` holding of the record
that `track` gives. -/
theorem read_inv {p : Profile Choice} (b : Bus) (s : State) (a v : Nat)
    (hok : allows b (.read a v) = true) (hi : Inv b s) :
    Total p (s.load (BitVec.ofNat 32 a) .word) ∧
      Ensures p (s.load (BitVec.ofNat 32 a) .word) fun x =>
        Inv (track b (.read a x.1.toNat)) x.2 := by
  have h : mayRead b a = true := hok
  by_cases h1 : a = atAhb2enr
  · subst h1; exact read_ahb2 hi
  by_cases h2 : a = atApb1lenr
  · subst h2; exact read_apb1 hi
  by_cases h3 : a = atIdcode
  · subst h3; exact read_idcode hi
  by_cases h4 : a = atGpiodAfrh
  · subst h4; exact read_dAfrh h hi
  by_cases h5 : a = atGpiodModer
  · subst h5; exact read_dModer h hi
  by_cases h6 : a = atUsart3Isr
  · subst h6; exact read_uIsr h hi
  by_cases h7 : a = atUsart3Rdr
  · subst h7; exact read_uRdr h hi
  by_cases h8 : a = atApb2enr
  · subst h8; exact read_apb2 hi
  by_cases h9 : a = atGpiocModer
  · subst h9; exact read_cModer h hi
  by_cases h10 : a = atGpiocPupdr
  · subst h10; exact read_cPupdr h hi
  by_cases h11 : a = atGpiocIdr
  · subst h11; exact read_cIdr h hi
  by_cases h12 : a = atGpiocAfrl
  · subst h12; exact read_cAfrl h hi
  by_cases h13 : a = atTim8Sr
  · subst h13; exact read_tSr h hi
  by_cases h14 : a = atAdcIsr
  · subst h14; exact read_aIsr h hi
  by_cases h15 : a = atAdcCr
  · subst h15; exact read_aCr h hi
  by_cases h16 : a = atAdcDr
  · subst h16; exact read_aDr h hi
  by_cases h17 : a = atFlashAcr
  · subst h17; exact read_acr hi
  by_cases h18 : a = atRccCr
  · subst h18; exact read_rccCr hi
  by_cases h19 : a = atRccCfgr1
  · subst h19; exact read_cfgr1 hi
  simp [mayRead, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19] at h

end Stm32h5.Shell

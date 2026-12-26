module

public import Stm32h5.Proofs.Model.Usart

/-! What `desc/model.json` says about ADC1 and the ADC common registers holds of the platform:
`Model.adcAccepts` says which claims the ADC model meets, and `Model.adc_holds` proves that each
one it accepts holds. Every ADC1 register answers word loads; the configuration registers read
back what is written; DR and the injected data registers only read; writing 1 to an ISR flag
clears it. Of the common registers only CCR answers. -/

-- Each proof runs one simp set over cases where different lemmas apply.
set_option linter.unusedSimpArgs false

@[expose] public section
namespace Stm32h5
open Chip Chip.Desc Chip.DevTree Stm32h5.Desc

namespace Model

/-- The offset of the ADC1 register at `a`, if `a` is a word that one sits at. -/
def adc (a : Nat) : Option Nat :=
  if a % 4 == 0 && (State.register? a).isSome then Adc.locate a else none

/-- The offset of the common register at `a`, if `a` is a word that one sits at. -/
def adcc (a : Nat) : Option Nat :=
  if a % 4 == 0 && (State.register? a).isSome && Adc.common ≤ a && a < Adc.common + 0x100 then
    some (a - Adc.common)
  else none

/-- ADC1 registers that read back, in their fields, what is written. -/
def aLatched : List Nat := [0x04, 0x0C, 0x14, 0x18, 0x20, 0x24, 0x28, 0x30, 0x34, 0x38, 0x3C, 0xB4]

/-- ADC1 registers that only read: DR and the injected data registers. -/
def aReadOnly : List Nat := [0x40, 0x80, 0x84, 0x88, 0x8C]

def masked (a m : Nat) : Bool := match State.register? a with
  | some (_, r) => r.fields.all Field.modifies && r.fieldMask == BitVec.ofNat 32 m
  | none => false

/-- The claims about ADC1 and the common registers that the model meets. -/
def adcAccepts : Claim → Bool
  | .owned a => (adc a).isSome || adcc a == some 0x08
  | .stuck a => match adcc a with
    | some off => off != 0x08
    | none => false
  | .readOnly a => match adc a with
    | some off => aReadOnly.contains off
    | none => false
  | .widths a bits => ((adc a).isSome || (adcc a).isSome) && bits == [32]
  | .latches a m => masked a m && (match adc a with
    | some off => aLatched.contains off
    | none => adcc a == some 0x08)
  | .effect src sb dst db does _ => adc src == some Adc.isr && adc dst == some Adc.isr &&
      db == sb && Claim.bit Adc.isrFlags sb && does == .clear
  | _ => false

theorem adc_some {a off : Nat} (h : adc a = some off) :
    a % 4 = 0 ∧ (State.register? a).isSome ∧ Adc.locate a = some off := by
  unfold adc at h
  split at h
  · rename_i c
    simp only [Bool.and_eq_true, beq_iff_eq] at c
    exact ⟨c.1, c.2, h⟩
  · cases h

theorem adcc_some {a off : Nat} (h : adcc a = some off) :
    a % 4 = 0 ∧ (State.register? a).isSome ∧ Adc.common ≤ a ∧ a < Adc.common + 0x100 ∧
      off = a - Adc.common := by
  unfold adcc at h
  split at h
  · rename_i c
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at c
    simp only [Option.some.injEq] at h
    exact ⟨c.1.1.1, c.1.1.2, c.1.2, c.2, h.symm⟩
  · cases h

theorem adc_facts {a off : Nat} (hd : Adc.locate a = some off) (z : Size) :
    State.inFlash a z = false ∧ State.inSram a z = false ∧ (BitVec.ofNat 32 a).toNat = a ∧
      Usart.locate a = none ∧ Tim.locate a = none ∧ off < 0x100 ∧ a = Adc.base + off := by
  obtain ⟨ho, ha⟩ := State.adc_locate_some hd
  have hb : 0x4202_8000 ≤ a ∧ a < 0x4202_8100 := by unfold Adc.base at ha; omega
  obtain ⟨f, sr, n⟩ := high (a := a) (by omega) (by omega) z
  have ht : Tim.locate a = none := Tim.locate_none (by simp only [Adc.base, Adc.common] at *; omega)
  exact ⟨f, sr, n, usart_none (by omega), ht, ho, ha⟩

theorem dac_none_adc {a off : Nat} (hd : Adc.locate a = some off) : Dac.locate a = none := by
  obtain ⟨ho, ha⟩ := State.adc_locate_some hd
  exact Dac.locate_none (Or.inl (by unfold Dac.base; unfold Adc.base at ha; omega))

theorem dac_none_adcc {a : Nat} (h2 : a < Adc.common + 0x100) : Dac.locate a = none :=
  Dac.locate_none (Or.inl (by unfold Dac.base; unfold Adc.common at h2; omega))

theorem load_adc {a off : Nat} (hd : Adc.locate a = some off) (s : State) (z : Size) :
    s.load (BitVec.ofNat 32 a) z =
      if z != .word || a % 4 != 0 then .stuck .register
      else if !s.adcClocked then .stuck .unclocked
      else s.adcLoad off := by
  obtain ⟨f, sr, n, u, t, -⟩ := adc_facts hd z
  unfold State.load
  simp only [n, f, sr, u, t, dac_none_adc hd, hd, Bool.false_eq_true, ↓reduceIte]

theorem store_adc {a off : Nat} (hd : Adc.locate a = some off) {q r}
    (hr : State.register? a = some (q, r)) (s : State) (z : Size) (v : Word) :
    s.store (BitVec.ofNat 32 a) z v =
      if z != .word || a % 4 != 0 then .stuck .register
      else if !s.adcClocked then .stuck .unclocked
      else s.adcStore off r v := by
  obtain ⟨f, sr, n, u, t, -⟩ := adc_facts hd z
  unfold State.store
  simp only [n, f, sr, u, t, dac_none_adc hd, hd, hr, Bool.false_eq_true, ↓reduceIte]

theorem adcc_facts {a : Nat} (h1 : Adc.common ≤ a) (h2 : a < Adc.common + 0x100) (z : Size) :
    State.inFlash a z = false ∧ State.inSram a z = false ∧ (BitVec.ofNat 32 a).toNat = a ∧
      Usart.locate a = none ∧ Tim.locate a = none ∧ Adc.locate a = none ∧
      (decide (Adc.common ≤ a) && decide (a < Adc.common + 0x100)) = true := by
  have hc : (decide (Adc.common ≤ a) && decide (a < Adc.common + 0x100)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h1, h2⟩
  unfold Adc.common at h1 h2
  obtain ⟨f, sr, n⟩ := high (a := a) (by omega) (by omega) z
  have ht : Tim.locate a = none := Tim.locate_none (by simp only [Adc.base, Adc.common] at *; omega)
  have hd : Adc.locate a = none := by
    unfold Adc.locate Adc.base
    rw [ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)]
  exact ⟨f, sr, n, usart_none (by omega), ht, hd, hc⟩

theorem load_adcc {a : Nat} (h1 : Adc.common ≤ a) (h2 : a < Adc.common + 0x100) (s : State)
    (z : Size) :
    s.load (BitVec.ofNat 32 a) z =
      if z != .word || a % 4 != 0 then .stuck .register
      else if !s.adcClocked then .stuck .unclocked
      else if a = Adc.common + 0x08 then pure (s.reg a, s)
      else .stuck .register := by
  obtain ⟨f, sr, n, u, t, d, c⟩ := adcc_facts h1 h2 z
  unfold State.load
  simp only [n, f, sr, u, t, dac_none_adcc h2, d, c, Bool.false_eq_true, ↓reduceIte]

theorem store_adcc {a : Nat} (h1 : Adc.common ≤ a) (h2 : a < Adc.common + 0x100) {q r}
    (hr : State.register? a = some (q, r)) (s : State) (z : Size) (v : Word) :
    s.store (BitVec.ofNat 32 a) z v =
      if z != .word || a % 4 != 0 then .stuck .register
      else if !s.adcClocked then .stuck .unclocked
      else s.adcCommonStore (a - Adc.common) r v := by
  obtain ⟨f, sr, n, u, t, d, c⟩ := adcc_facts h1 h2 z
  unfold State.store
  simp only [n, f, sr, u, t, dac_none_adcc h2, d, c, hr, Bool.false_eq_true, ↓reduceIte]

section
variable {p : Profile Choice}

theorem adc_load_ok {a off : Nat} (hd : Adc.locate a = some off) (h4 : a % 4 = 0) (s : State)
    {w : Unmodelled} (hw : s.load (BitVec.ofNat 32 a) .word = .stuck w) : w = .unclocked := by
  rw [load_adc hd] at hw
  simp only [h4, bne_self_eq_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hw
  split at hw
  · cases hw
    rfl
  · unfold State.adcLoad at hw
    repeat' split at hw
    all_goals cases hw

/-- A word load of an ADC1 register other than DR reads it, if ADC1 is clocked. -/
theorem adc_load_plain {a off : Nat} (hd : Adc.locate a = some off) (h4 : a % 4 = 0)
    (hoff : off ≠ Adc.dr) (t : State) {Q : Word → Prop} (h : Q (t.reg a)) :
    Ensures p (t.load (BitVec.ofNat 32 a) .word) fun x => Q x.1 := by
  obtain ⟨-, -, -, -, -, -, ha⟩ := adc_facts hd .word
  rw [load_adc hd]
  simp only [h4, bne_self_eq_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  split
  · exact Ensures.stuck
  · unfold State.adcLoad
    simp only [hoff, ↓reduceIte]
    exact Ensures.pure (by rw [State.aReg, ← ha]; exact h)

theorem adc_store_latched {off : Nat} (ho : off ∈ aLatched) (s : State) (r : Register)
    (w : Word) : Ensures p (s.adcStore off r w) fun t =>
      t.reg (Adc.base + off) = r.write (s.aReg off) w := by
  simp only [aLatched, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · unfold State.adcStore
    simp (config := { decide := true }) only [Adc.cr, Adc.isr, Adc.ier, Adc.cfgr, Adc.cfgr2,
      Adc.tr1, Adc.difsel, ↓reduceIte, Bool.or_self, Bool.or_false, Bool.false_or, Bool.or_true,
      Bool.true_or, Bool.and_true, Bool.true_and, Bool.and_false, Bool.false_and]
    repeat' (first | exact Ensures.stuck | refine State.ens_ite (fun _ => ?_) (fun _ => ?_))
    all_goals exact Ensures.pure (by simp [State.put_reg])

theorem adc_store_isr (s : State) (r : Register) (w : Word) :
    Ensures p (s.adcStore Adc.isr r w) fun t =>
      t.reg (Adc.base + Adc.isr) = s.aReg Adc.isr &&& ~~~(w &&& Adc.isrFlags) := by
  unfold State.adcStore
  simp (config := { decide := true }) only [Adc.cr, Adc.isr, ↓reduceIte]
  exact Ensures.pure (by simp [State.put_reg])

end

theorem adc_owned {a : Nat} (hc : adcAccepts (.owned a)) (p : Profile Choice) :
    (Claim.owned a).Holds platform p := by
  simp only [adcAccepts, Bool.or_eq_true, beq_iff_eq] at hc
  rcases hc with hc | hc
  · obtain ⟨off, hu⟩ := Option.isSome_iff_exists.mp hc
    obtain ⟨h4, -, hd⟩ := adc_some hu
    exact fun s _ hw => adc_load_ok hd h4 s hw
  · obtain ⟨h4, -, h1, h2, ho⟩ := adcc_some hc
    intro s w hw
    change State.load _ _ _ = _ at hw
    rw [load_adcc h1 h2] at hw
    have : a = Adc.common + 0x08 := by omega
    simp only [h4, bne_self_eq_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hw
    split at hw
    · cases hw
      rfl
    · first | cases hw | (rw [ite_eq_left this] at hw; cases hw)

theorem adc_stuck {a : Nat} (hc : adcAccepts (.stuck a)) (p : Profile Choice) :
    (Claim.stuck a).Holds platform p := by
  simp only [adcAccepts] at hc
  split at hc
  · rename_i off hu
    obtain ⟨-, hr, h1, h2, ho⟩ := adcc_some hu
    obtain ⟨⟨q, r⟩, hr⟩ := Option.isSome_iff_exists.mp hr
    simp only [bne_iff_ne, ne_eq] at hc
    have hne : a ≠ Adc.common + 0x08 := fun h => hc (by omega)
    intro s z
    refine ⟨?_, fun v => ?_⟩
    · change Claim.IsStuck (State.load _ _ _)
      rw [load_adcc h1 h2]
      simp only [hne, ↓reduceIte]
      repeat' split
      all_goals exact ⟨_, rfl⟩
    · change Claim.IsStuck (State.store _ _ _ _)
      rw [store_adcc h1 h2 hr, ← ho]
      by_cases hz : (z != .word || a % 4 != 0) = true
      · rw [ite_eq_left hz]
        exact ⟨_, rfl⟩
      rw [ite_eq_right hz]
      by_cases hk : (!s.adcClocked) = true
      · rw [ite_eq_left hk]
        exact ⟨_, rfl⟩
      rw [ite_eq_right hk]
      unfold State.adcCommonStore
      simp only [bne_iff_ne, ne_eq, hc, not_false_eq_true, decide_true, ↓reduceIte]
      exact ⟨_, rfl⟩
  · cases hc

theorem adc_readOnly {a : Nat} (hc : adcAccepts (.readOnly a)) (p : Profile Choice) :
    (Claim.readOnly a).Holds platform p := by
  simp only [adcAccepts] at hc
  split at hc
  · rename_i off hu
    obtain ⟨h4, hr, hd⟩ := adc_some hu
    obtain ⟨⟨q, r⟩, hr⟩ := Option.isSome_iff_exists.mp hr
    refine ⟨fun s _ hw => adc_load_ok hd h4 s hw, fun s z v => ?_⟩
    change Claim.IsStuck (State.store _ _ _ _)
    rw [store_adc hd hr]
    split
    · exact ⟨_, rfl⟩
    split
    · exact ⟨_, rfl⟩
    simp only [aReadOnly, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
      beq_iff_eq] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;>
    · unfold State.adcStore
      simp (config := { decide := true }) only [Adc.cr, Adc.isr, Adc.ier, Adc.cfgr, Adc.cfgr2,
        Adc.tr1, Adc.difsel, ↓reduceIte, Bool.or_self, Bool.or_false, Bool.false_or,
        Bool.and_false, Bool.false_and, Bool.and_true, Bool.true_and]
      exact ⟨_, rfl⟩
  · cases hc

theorem adc_widths {a : Nat} {bits : List Nat} (hc : adcAccepts (.widths a bits))
    (p : Profile Choice) : (Claim.widths a bits).Holds platform p := by
  simp only [adcAccepts, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
  obtain ⟨hc, rfl⟩ := hc
  intro s z hz
  have hw : (z != .word) = true := by cases z <;> simp_all [Size.bits, Size.bytes]
  rcases hc with hc | hc
  · obtain ⟨off, hu⟩ := Option.isSome_iff_exists.mp hc
    obtain ⟨-, hr, hd⟩ := adc_some hu
    obtain ⟨⟨q, r⟩, hr⟩ := Option.isSome_iff_exists.mp hr
    refine ⟨?_, fun v => ?_⟩
    · change Claim.IsStuck (State.load _ _ _)
      rw [load_adc hd]
      simp only [hw, Bool.true_or, ↓reduceIte]
      exact ⟨_, rfl⟩
    · change Claim.IsStuck (State.store _ _ _ _)
      rw [store_adc hd hr]
      simp only [hw, Bool.true_or, ↓reduceIte]
      exact ⟨_, rfl⟩
  · obtain ⟨off, hu⟩ := Option.isSome_iff_exists.mp hc
    obtain ⟨-, hr, h1, h2, -⟩ := adcc_some hu
    obtain ⟨⟨q, r⟩, hr⟩ := Option.isSome_iff_exists.mp hr
    refine ⟨?_, fun v => ?_⟩
    · change Claim.IsStuck (State.load _ _ _)
      rw [load_adcc h1 h2]
      simp only [hw, Bool.true_or, ↓reduceIte]
      exact ⟨_, rfl⟩
    · change Claim.IsStuck (State.store _ _ _ _)
      rw [store_adcc h1 h2 hr]
      simp only [hw, Bool.true_or, ↓reduceIte]
      exact ⟨_, rfl⟩

theorem adc_latches {a m : Nat} (hc : adcAccepts (.latches a m)) (p : Profile Choice) :
    (Claim.latches a m).Holds platform p := by
  simp only [adcAccepts, Bool.and_eq_true] at hc
  obtain ⟨hm, hc⟩ := hc
  unfold masked at hm
  split at hm
  · rename_i q r hr
    simp only [Bool.and_eq_true, beq_iff_eq] at hm
    obtain ⟨hmod, hmask⟩ := hm
    intro s w
    change Ensures p (State.store _ _ _ _) fun t => Ensures p (State.load _ _ _) _
    split at hc
    · rename_i off hu
      obtain ⟨h4, -, hd⟩ := adc_some hu
      obtain ⟨-, -, -, -, -, -, ha⟩ := adc_facts hd .word
      simp only [List.contains_iff_mem] at hc
      have hoff : off ≠ Adc.dr := by
        simp only [aLatched, List.mem_cons, List.not_mem_nil, or_false] at hc
        unfold Adc.dr
        omega
      rw [store_adc hd hr]
      simp only [h4, bne_self_eq_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      split
      · exact Ensures.stuck
      · refine (adc_store_latched hc s r w).mono fun t ht => ?_
        refine adc_load_plain (Q := fun x => x &&& BitVec.ofNat 32 m = w &&& BitVec.ofNat 32 m)
          hd h4 hoff t ?_
        rw [ha, ht, ← hmask, State.aReg, ← ha]
        exact Register.write_masked hmod _ _
    · simp only [beq_iff_eq] at hc
      obtain ⟨h4, -, h1, h2, ho⟩ := adcc_some hc
      have ha : a = Adc.common + 0x08 := by omega
      rw [store_adcc h1 h2 hr]
      simp only [h4, bne_self_eq_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      split
      · exact Ensures.stuck
      · rw [← ho]
        unfold State.adcCommonStore
        simp (config := { decide := true }) only [bne_self_eq_false, Bool.false_eq_true,
          ↓reduceIte]
        repeat' (first | exact Ensures.stuck | refine State.ens_ite (fun _ => ?_) (fun _ => ?_))
        refine Ensures.pure ?_
        rw [load_adcc h1 h2]
        simp only [h4, bne_self_eq_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
        rw [ite_eq_left ha]
        refine State.ens_ite (fun _ => Ensures.stuck) (fun _ => Ensures.pure ?_)
        simp only [State.put_reg, ↓reduceIte, ← hmask]
        rw [ha]
        exact Register.write_masked hmod _ _
  · simp at hm

theorem adc_effect {src sb dst db : Nat} {does : Does} {us : List Nat}
    (hc : adcAccepts (.effect src sb dst db does us)) (p : Profile Choice) :
    (Claim.effect src sb dst db does us).Holds platform p := by
  simp only [adcAccepts, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨hs, hd⟩, rfl⟩, hm⟩, rfl⟩ := hc
  obtain ⟨hs4, hrs, hls⟩ := adc_some hs
  obtain ⟨h4, -, hld⟩ := adc_some hd
  obtain ⟨⟨q, r⟩, hrs⟩ := Option.isSome_iff_exists.mp hrs
  obtain ⟨-, -, -, -, -, -, hsa⟩ := adc_facts hls .word
  obtain ⟨-, -, -, -, -, -, hda⟩ := adc_facts hld .word
  intro s w hw _ _ _ _
  change Ensures p (State.store _ _ _ _) _
  rw [store_adc hls hrs]
  simp only [hs4, bne_self_eq_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  split
  · exact Ensures.stuck
  · refine (adc_store_isr s r w).mono fun t ht => ?_
    refine adc_load_plain (Q := fun x => Claim.bit x db = false) hld h4 (by decide) t ?_
    rw [hda, ht]
    rw [bit_eq] at hw hm ⊢
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hw, hm, Bool.true_and, Bool.not_true,
      Bool.and_false]

theorem adc_holds {c : Claim} (hc : adcAccepts c) (p : Profile Choice) : c.Holds platform p := by
  cases c with
  | owned => exact adc_owned hc p
  | stuck => exact adc_stuck hc p
  | readOnly => exact adc_readOnly hc p
  | widths => exact adc_widths hc p
  | latches => exact adc_latches hc p
  | effect => exact adc_effect hc p
  | _ => simp [adcAccepts] at hc

end Model
end Stm32h5

module

public import Stm32h5.Demo.Shell.Inv

/-! Why the chip keeps `Inv` on its own: in each step of the platform and each event from
outside. -/

@[expose] public section
namespace Stm32h5.Shell
open Chip Chip.Desc Chip.DevTree Stm32h5.Desc Stm32h5.State

/-! ## The view, and what keeps it -/

theorem view_set_out (s : State) {a : Nat} (ha : ∀ w ∈ watched, w ≠ a) (f : Field) (x : Nat) :
    view (s.set a f x) = view s := view_put_out s ha _

/-- A state with the registers, ADC1 and HSI divider of `t` looks like `t`. -/
theorem view_of {t d : State} (h1 : d.reg = t.reg) (h2 : d.adc1 = t.adc1)
    (h3 : d.hsiDiv = t.hsiDiv) : view d = view t :=
  view_congr (fun a _ => by rw [h1]) h2 h3

theorem holds_isr {b : Bus} {r : Seen} (x : Word)
    (hx : USART3.ISR_disabled.TXE.get r.uIsr = 1 → USART3.ISR_disabled.TXE.get x = 1)
    (h : Holds b r) : Holds b { r with uIsr := x } :=
  { h with txe := fun e => hx (h.txe e) }

/-! ## The USARTs -/

/-- `d` differs from `s` only in the USARTs' registers and what they keep beyond them. -/
def Calm (s d : State) : Prop :=
  (∀ a, ¬ inUsart a → d.reg a = s.reg a) ∧ d.adc1 = s.adc1 ∧ d.hsiDiv = s.hsiDiv

theorem Calm.refl (s : State) : Calm s s := ⟨fun _ _ => rfl, rfl, rfl⟩

theorem Calm.trans {s t u : State} (h1 : Calm s t) (h2 : Calm t u) : Calm s u :=
  ⟨fun a ha => (h2.1 a ha).trans (h1.1 a ha), h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

theorem calm_ite {s a b : State} {c : Prop} [Decidable c] (ha : Calm s a) (hb : Calm s b) :
    Calm s (if c then a else b) := by split <;> assumption

theorem calm_put {s t : State} {a : Nat} (ha : inUsart a) (v : Word) (h : Calm s t) :
    Calm s (t.put a v) := by
  refine ⟨fun b hb => ?_, h.2.1, h.2.2⟩
  simp only [put_reg]
  split
  · subst b; exact absurd ha hb
  · exact h.1 b hb

theorem calm_uSet {s t : State} {i : Usart.Instance} (hi : i ∈ Usart.all) (f : Field) (x : Bool)
    (h : Calm s t) : Calm s (t.uSet i f x) := calm_put (usart_base_in hi (by decide)) _ h

theorem calm_uWith {s t : State} (i : Usart.Instance) (u : Usart.Hidden) (h : Calm s t) :
    Calm s (t.uWith i u) := h

/-- Shows `Calm s d` for a state `d` that the USART `hi` names builds from `s`. -/
macro "calm_state" hi:term : tactic => `(tactic| repeat' (first
  | assumption
  | exact Calm.refl _
  | decide
  | (apply calm_ite)
  | (apply calm_uSet $hi)
  | (apply calm_uWith)
  | (apply calm_put (usart_base_in $hi ?_))))

/-- Shows that every result of a USART's tree keeps what `Calm` asks. -/
macro "calm_tree" hi:term : tactic => `(tactic| repeat' (first
  | extract_lets
  | split
  | with_reducible exact Ensures.stuck
  | (refine bind_all fun _ => ?_)
  | (with_reducible apply Ensures.pure; calm_state $hi)
  | (with_reducible apply Ensures.ret; calm_state $hi)))

section Usart
variable {p : Profile Choice} {s : State} {i : Usart.Instance}

theorem usartReceive_calm (hi : i ∈ Usart.all) (v : Nat) (ne fe pe : Bool) :
    Ensures p (s.usartReceive i v ne fe pe) (Calm s) := by
  unfold usartReceive
  calm_tree hi

theorem usartGarbled_calm (hi : i ∈ Usart.all) : Ensures p (s.usartGarbled i) (Calm s) := by
  unfold usartGarbled
  extract_lets
  refine bind_all fun _ => bind_all fun _ => ?_
  exact (usartReceive_calm hi _ _ _ _).mono fun d hd => (calm_uWith i _ (Calm.refl s)).trans hd

theorem usartIdle_calm (hi : i ∈ Usart.all) : Calm s (s.usartIdle i) := by
  unfold usartIdle
  calm_state hi

set_option maxHeartbeats 400000 in
theorem usartRx_calm (hi : i ∈ Usart.all) (f : Usart.Frame) :
    Ensures p (s.usartRx i f) (Calm s) := by
  unfold usartRx
  split
  · exact Ensures.ret (Calm.refl s)
  extract_lets c1 len oneBit fe h measured jpv jpr
  clear_value measured
  split <;> refine bind_all fun ready => ?_ <;> simp only [jpr]
  split
  · exact Ensures.ret (Calm.refl s)
  all_goals repeat' (first | (refine bind_all fun _ => ?_) | split)
  all_goals try simp only [jpv]
  all_goals cases f.noise <;> try dsimp only
  all_goals
    repeat' (first
      | split
      | with_reducible exact Ensures.stuck
      | with_reducible exact usartGarbled_calm hi
      | with_reducible exact usartReceive_calm hi _ _ _ _
      | (with_reducible apply Ensures.bind' (usartGarbled_calm hi |>.mono ?_); intro _ _)
      | (refine bind_all fun _ => ?_)
      | (with_reducible apply Ensures.pure; calm_state hi)
      | (with_reducible apply Ensures.ret; calm_state hi))

theorem usartSettling_calm (hi : i ∈ Usart.all) :
    ∀ t ∈ s.usartSettling i, Ensures p t (Calm s) := by
  intro t ht
  dsimp only [usartSettling] at ht
  split at ht
  · cases ht
  simp only [List.mem_append] at ht
  rcases ht with ((((h | h) | h) | h) | h) | h
  all_goals
    repeat' (first | (split at h) | (simp only [List.mem_cons, List.not_mem_nil, or_false] at h))
  all_goals subst h
  all_goals first
    | with_reducible exact usartGarbled_calm hi
    | calm_tree hi

end Usart

/-- What a USART does keeps the record's claims: its configuration and TXE are steady, and the
rest is outside its block. -/
theorem view_calm {s d : State} (hs : Steady s d) (hc : Calm s d) :
    view d = { view s with uIsr := d.uReg Usart.usart3 Usart.isr } := by
  have h3 : Usart.usart3 ∈ Usart.all := by simp [Usart.all]
  have c1 := hs.2.1 _ h3 Usart.cr1 (by decide)
  have c2 := hs.2.1 _ h3 Usart.brr (by decide)
  unfold uReg at c1 c2
  have e := hc.1
  simp only [view, portReg, uReg, tReg, aReg, dReg, hc.2.1, hc.2.2, c1, c2]
  simp (disch := (unfold inUsart; decide)) only [e]

theorem holds_calm {b : Bus} {s d : State} (hs : Steady s d) (hc : Calm s d) (h : Inv b s) :
    Inv b d := by
  have h3 : Usart.usart3 ∈ Usart.all := by simp [Usart.all]
  show Holds b (view d)
  rw [view_calm hs hc]
  refine holds_isr _ (fun e => ?_) h
  have := hs.2.2 _ h3 (decide_eq_true e)
  exact of_decide_eq_true this

/-! ## TIM1 and TIM8 -/

/-- BDTR as the record allows it: no break input, no automatic output, LOCK off. -/
theorem bdtr_bits {x : Word} (h : x = 0 ∨ x = 32768) :
    TIM1.BDTR.BKE.get x = 0 ∧ TIM1.BDTR.AOE.get x = 0 ∧ TIM1.BDTR.BKDSRM.get x = 0 ∧
      TIM1.BDTR.LOCK.get x = 0 := by
  rcases h with rfl | rfl <;> decide

theorem breakActive_off {s : State} {i : Tim.Unit} (h : TIM1.BDTR.BKE.get (s.tReg i Tim.bdtr) = 0) :
    s.breakActive i = false := by
  have e : s.tIs i Tim.bdtr TIM1.BDTR.BKE = false := by
    unfold tIs State.get; unfold tReg at h; rw [h]; decide
  unfold breakActive
  rw [e, Bool.false_and, Bool.false_and, Bool.false_and]

/-- One timer's pin logic, while no break can come: nothing changes but what the timer keeps
beyond its registers. -/
theorem timAfterPin_quiet {p : Profile Choice} {s t : State} {i : Tim.Unit}
    (hs : s.breakActive i = false) (ht : t.breakActive i = false) :
    Ensures p (s.timAfterPin i t) fun d => d.reg = t.reg ∧ d.adc1 = t.adc1 ∧ d.hsiDiv = t.hsiDiv := by
  unfold timAfterPin
  rw [hs, ht]
  simp only [Bool.not_false, Bool.and_false, Bool.false_eq_true, ite_false, ite_true]
  exact Ensures.bind' (Ensures.pure (bind_all fun _ => bind_all fun _ => Ensures.pure ⟨rfl, rfl, rfl⟩))

/-- TIM1's and TIM8's pin logic, while no break can come on either. -/
theorem timsAfterPin_quiet {p : Profile Choice} {s t : State}
    (h1 : TIM1.BDTR.BKE.get (s.tReg .one Tim.bdtr) = 0)
    (h1' : TIM1.BDTR.BKE.get (t.tReg .one Tim.bdtr) = 0)
    (h8 : TIM1.BDTR.BKE.get (s.tReg .eight Tim.bdtr) = 0)
    (h8' : TIM1.BDTR.BKE.get (t.tReg .eight Tim.bdtr) = 0) :
    Total p (s.timsAfterPin t) ∧
      Ensures p (s.timsAfterPin t) fun d => d.reg = t.reg ∧ d.adc1 = t.adc1 ∧ d.hsiDiv = t.hsiDiv := by
  refine ⟨timsAfterPin_total s t, ?_⟩
  unfold timsAfterPin
  refine Ensures.bind' ((timAfterPin_quiet (breakActive_off h1) (breakActive_off h1')).mono
    fun a ha => ?_)
  have h8a : TIM1.BDTR.BKE.get (a.tReg .eight Tim.bdtr) = 0 := by unfold tReg; rw [ha.1]; exact h8'
  exact (timAfterPin_quiet (breakActive_off h8) (breakActive_off h8a)).mono fun d hd =>
    ⟨hd.1.trans ha.1, hd.2.1.trans ha.2.1, hd.2.2.trans ha.2.2⟩

/-- `d` differs from `s` only in timer `i`'s SR and what the timer keeps beyond its registers. -/
def Quiet (i : Tim.Unit) (s d : State) : Prop :=
  (∀ a, a ≠ Tim.base i + Tim.sr → d.reg a = s.reg a) ∧ d.adc1 = s.adc1 ∧ d.hsiDiv = s.hsiDiv

theorem view_quiet {i : Tim.Unit} {s d : State} (h : Quiet i s d) : view d = view s :=
  view_congr (fun a ha => h.1 a (by cases i <;> revert a <;> decide)) h.2.1 h.2.2

theorem quiet_tSet (s : State) (i : Tim.Unit) (f : Field) (x : Bool) :
    Quiet i s (s.tSet i Tim.sr f x) :=
  ⟨fun a ha => by simp [tSet, ha], rfl, rfl⟩

theorem quiet_aoe {i : Tim.Unit} {s t u : State} (ht : Quiet i s t)
    (hb : t.tIs i Tim.bdtr TIM1.BDTR.AOE = false) :
    Quiet i s (if (t.tIs i Tim.bdtr TIM1.BDTR.AOE && !t.breakActive i) = true then u else t) := by
  rw [hb, Bool.false_and]
  exact ht

theorem timUpdate_quiet {s : State} {i : Tim.Unit}
    (ha : TIM1.BDTR.AOE.get (s.tReg i Tim.bdtr) = 0) (q : Bool) : Quiet i s (s.timUpdate i q) := by
  have hb : ∀ t : State, Quiet i s t → t.tIs i Tim.bdtr TIM1.BDTR.AOE = false := by
    intro t ht
    unfold tIs State.get
    rw [ht.1 _ (by cases i <;> decide)]
    unfold tReg at ha; rw [ha]; decide
  unfold timUpdate
  dsimp only
  have ht : Quiet i s (if q = true then s.tWith i { (s.tim i) with
      arr := TIM1.ARR.ARR.get (s.tReg i Tim.arr)
      ccr := fun ch => if Tim.channels.contains ch = true then
        TIM1.CCR1.CCR1.get (s.tReg i (Tim.ccr ch)) else (s.tim i).ccr ch }
    else (s.tWith i { (s.tim i) with
      arr := TIM1.ARR.ARR.get (s.tReg i Tim.arr)
      ccr := fun ch => if Tim.channels.contains ch = true then
        TIM1.CCR1.CCR1.get (s.tReg i (Tim.ccr ch)) else (s.tim i).ccr ch }).tSet i Tim.sr
        TIM1.SR.UIF true) := by
    cases q
    · exact quiet_tSet _ _ _ _
    · exact ⟨fun _ _ => rfl, rfl, rfl⟩
  exact quiet_aoe ht (hb _ ht)

section Tim
variable {p : Profile Choice} {s : State}

theorem timSettling_quiet (i : Tim.Unit) (hb : TIM1.BDTR.BKE.get (s.tReg i Tim.bdtr) = 0)
    (ha : TIM1.BDTR.AOE.get (s.tReg i Tim.bdtr) = 0)
    (hd : TIM1.BDTR.BKDSRM.get (s.tReg i Tim.bdtr) = 0) :
    ∀ t ∈ s.timSettling i, Ensures p t (Quiet i s) := by
  intro t ht
  dsimp only [timSettling] at ht
  split at ht
  · cases ht
  simp only [List.mem_append] at ht
  rcases ht with ((h | h) | h) | h
  · split at h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      subst h
      exact timShow_ens (timUpdate_quiet ha false)
    · cases h
  · split at h
    · obtain ⟨ch, _, hc⟩ := List.mem_filterMap.mp h
      split at hc
      · cases hc
        exact Ensures.pure (quiet_tSet _ _ _ _)
      · cases hc
    · cases h
  · split at h
    · rename_i hc
      rw [breakActive_off hb, Bool.and_false] at hc
      cases hc
    · cases h
  · split at h
    · rename_i hc
      have e : s.tIs i Tim.bdtr TIM1.BDTR.BKDSRM = false := by
        unfold tIs State.get; unfold tReg at hd; rw [hd]; decide
      rw [e, Bool.false_and] at hc
      cases hc
    · cases h

end Tim

/-! ## ADC1 -/

theorem view_aWith (s : State) (u : Adc.Hidden) :
    view (s.aWith u) = { view s with adcOn := u.on, adcFifo := u.fifo, adcRank := u.rank } := rfl

/-- The values CR takes in the record's phases. -/
theorem phase_cr {n : Nat} {r : Seen} (h : AdcPhase n r) :
    r.aCr = 536870912 ∨ r.aCr = 0 ∨ r.aCr = 268435456 ∨ r.aCr = 2415919104 ∨
      r.aCr = 268435457 ∨ r.aCr = 268435461 := by
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | n <;> simp only [AdcPhase] at h
  · exact Or.inl h.1
  · exact Or.inr (Or.inl h.1)
  · exact Or.inr (Or.inr (Or.inl h.1))
  · rcases h.1 with e | e
    · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
    · exact Or.inr (Or.inr (Or.inl e))
  · exact Or.inr (Or.inr (Or.inl h.1))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h.1))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h.1))))
  · rcases h.2 with e | ⟨e, -⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h.1))))

/-- In no phase does CR ask to disable or stop ADC1. -/
theorem phase_quiet {n : Nat} {r : Seen} (h : AdcPhase n r) :
    ADC1.CR.ADDIS.get r.aCr = 0 ∧ ADC1.CR.ADSTP.get r.aCr = 0 := by
  rcases phase_cr h with e | e | e | e | e | e <;> rw [e] <;> decide

/-- A calibration runs only in phase 3. -/
theorem cal_phase {n : Nat} {r : Seen} (h : AdcPhase n r) (hc : ADC1.CR.ADCAL.get r.aCr = 1) :
    n = 3 ∧ r.aCr = 2415919104 ∧ Low r := by
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | n <;> simp only [AdcPhase] at h
  · obtain ⟨e, -⟩ := h; (rw [e] at hc; exact absurd hc (by decide))
  · obtain ⟨e, -⟩ := h; (rw [e] at hc; exact absurd hc (by decide))
  · obtain ⟨e, -⟩ := h; (rw [e] at hc; exact absurd hc (by decide))
  · obtain ⟨e | e, hl⟩ := h
    · exact ⟨rfl, e, hl⟩
    · (rw [e] at hc; exact absurd hc (by decide))
  · obtain ⟨e, -⟩ := h; (rw [e] at hc; exact absurd hc (by decide))
  · obtain ⟨e, -⟩ := h; (rw [e] at hc; exact absurd hc (by decide))
  · obtain ⟨e, -⟩ := h; (rw [e] at hc; exact absurd hc (by decide))
  · obtain ⟨-, e | ⟨e, -⟩⟩ := h <;> (rw [e] at hc; exact absurd hc (by decide))
  · obtain ⟨e, -⟩ := h; (rw [e] at hc; exact absurd hc (by decide))

/-- ADC1 comes on only in phase 5. -/
theorem rdy_phase {n : Nat} {r : Seen} (h : AdcPhase n r) (he : ADC1.CR.ADEN.get r.aCr = 1)
    (ho : r.adcOn = false) :
    n = 5 ∧ r.aCr = 268435457 ∧ ADC1.ISR.EOC.get r.aIsr = 0 := by
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | n <;> simp only [AdcPhase] at h
  · obtain ⟨e, -⟩ := h; (rw [e] at he; exact absurd he (by decide))
  · obtain ⟨e, -⟩ := h; (rw [e] at he; exact absurd he (by decide))
  · obtain ⟨e, -⟩ := h; (rw [e] at he; exact absurd he (by decide))
  · obtain ⟨e | e, -⟩ := h <;> (rw [e] at he; exact absurd he (by decide))
  · obtain ⟨e, -⟩ := h; (rw [e] at he; exact absurd he (by decide))
  · obtain ⟨e, -, h3⟩ := h; exact ⟨rfl, e, h3⟩
  · obtain ⟨-, h2, -⟩ := h; rw [ho] at h2; cases h2
  · obtain ⟨h1, -⟩ := h; rw [ho] at h1; cases h1
  · obtain ⟨-, h2⟩ := h; rw [ho] at h2; cases h2

/-- A conversion runs only in phase 7, with CR as the start left it. -/
theorem conv_phase {n : Nat} {r : Seen} (h : AdcPhase n r) (hs : ADC1.CR.ADSTART.get r.aCr = 1) :
    n = 7 ∧ r.adcOn = true ∧ r.aCr = 268435461 ∧ ADC1.ISR.EOC.get r.aIsr = 0 := by
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | n <;> simp only [AdcPhase] at h
  · obtain ⟨e, -⟩ := h; (rw [e] at hs; exact absurd hs (by decide))
  · obtain ⟨e, -⟩ := h; (rw [e] at hs; exact absurd hs (by decide))
  · obtain ⟨e, -⟩ := h; (rw [e] at hs; exact absurd hs (by decide))
  · obtain ⟨e | e, -⟩ := h <;> (rw [e] at hs; exact absurd hs (by decide))
  · obtain ⟨e, -⟩ := h; (rw [e] at hs; exact absurd hs (by decide))
  · obtain ⟨e, -⟩ := h; (rw [e] at hs; exact absurd hs (by decide))
  · obtain ⟨e, -⟩ := h; (rw [e] at hs; exact absurd hs (by decide))
  · obtain ⟨h1, e | ⟨e, h3⟩⟩ := h
    · (rw [e] at hs; exact absurd hs (by decide))
    · exact ⟨rfl, h1, e, h3⟩
  · obtain ⟨e, -⟩ := h; (rw [e] at hs; exact absurd hs (by decide))

section Adc
variable {p : Profile Choice} {s : State}

/-- A conversion of the one-rank sequence in single mode, with EOC clear: DR and ISR take the
result, ADSTART clears, and ADC1 stays on, with nothing in DR's FIFO. -/
theorem adcConvert_view (hsq : s.aReg 0x30 = 0 ∨ s.aReg 0x30 = 1216)
    (hcf : s.aReg Adc.cfgr = 2147483648)
    (hrank : s.adc1.rank = 0) (heoc : ADC1.ISR.EOC.get (s.aReg Adc.isr) = 0) :
    Ensures p s.adcConvert fun d => view d = { view s with
      aCr := ADC1.CR.ADSTART.set (s.aReg Adc.cr) 0
      aIsr := d.aReg Adc.isr } := by
  unfold adcConvert
  obtain ⟨c, e1, hc⟩ : ∃ c, Adc.seqChannel (fun i => s.aReg (0x30 + 4 * i)) s.adc1.rank = c ∧
      (c = 0 ∨ c = 19) := by
    refine ⟨_, rfl, ?_⟩
    rw [hrank]; unfold Adc.seqChannel; simp only
    rcases hsq with hsq | hsq <;> rw [hsq] <;> decide
  have e2 : ADC1.SQR1.L.get (s.aReg (0x30 + 4 * 0)) = 0 := by
    rcases hsq with hsq | hsq <;> rw [hsq] <;> decide
  have e3 : (s.aSet Adc.isr ADC1.ISR.EOSMP true).aIs Adc.isr ADC1.ISR.EOC = false := by
    unfold aIs aSet State.get State.set
    rw [put_reg, ite_eq_left rfl, Bits.get_set_apart _ _ _ _ (by decide)]
    unfold aReg at heoc; rw [heoc]; decide
  have c1 : ADC1.CFGR.CONT.get 2147483648 = 0 := by decide
  have c2 : ADC1.CFGR.AWD1EN.get 2147483648 = 0 := by decide
  rcases hc with rfl | rfl <;>
  simp only [e1, e2, hcf, e3, c1, c2, Bool.false_and, Bool.false_eq_true, ite_false,
    ge_iff_le, decide_true, Nat.reduceLeDiff] <;>
  simp only [Tree.bind_eq, Tree.pure_eq, Tree.ret_bind, Nat.zero_le, decide_true, Bool.and_true,
    ite_true, Nat.zero_ne_one, decide_false, Bool.false_and, Bool.false_eq_true, ite_false] <;>
  apply Ensures.ret <;>
  (have adr : Adc.base + Adc.dr = 1107460160 := by decide
   obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
       a20, a21, a22, a23, a24, a25, a26, a27, a28⟩ := addrs
   simp [view, portReg, uReg, tReg, aReg, dReg, aSet, State.set, aWith, put_adc1, put_hsiDiv,
     a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20,
         a21, a22, a23, a24, a25, a26, a27, a28, adr, hrank])

theorem adcSettling_inv {b : Bus} (hi : Inv b s) : ∀ t ∈ s.adcSettling, Ensures p t (Inv b) := by
  have h : Holds b (view s) := hi
  obtain ⟨hdis, hstp⟩ := phase_quiet h.phase
  have hdis' : ADC1.CR.ADDIS.get (s.aReg Adc.cr) = 0 := hdis
  have hstp' : ADC1.CR.ADSTP.get (s.aReg Adc.cr) = 0 := hstp
  intro t ht
  dsimp only [adcSettling] at ht
  split at ht
  · cases ht
  simp only [List.mem_append] at ht
  rcases ht with ((((ht | ht) | ht) | ht) | ht)
  · split at ht
    · rename_i hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      subst ht
      obtain ⟨hn, hcr, hl⟩ := cal_phase h.phase hc
      refine bind_all fun f => Ensures.pure ?_
      show Holds b (view _)
      rw [view_set_out _ (by decide)]
      unfold aSet State.set
      rw [view_put_aCr]
      have e : ADC1.CR.ADCAL.set (s.reg (Adc.base + Adc.cr)) (if false = true then 1 else 0) =
          268435456 := by
        have : s.reg (Adc.base + Adc.cr) = 2415919104 := hcr
        rw [this]; decide
      rw [e]
      exact { h with phase := by rw [hn]; exact ⟨Or.inr rfl, hl⟩ }
    · cases ht
  · split at ht
    · rename_i hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      subst ht
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
      obtain ⟨⟨hen, -⟩, hon⟩ := hc
      obtain ⟨hn, hcr, heoc⟩ := rdy_phase h.phase hen hon
      apply Ensures.pure
      show Holds b (view _)
      unfold aSet State.set
      rw [view_put_aIsr, view_aWith]
      refine { h with phase := ?_ }
      rw [hn]
      exact ⟨hcr, fun _ => rfl, by rw [Bits.get_set_apart _ _ _ _ (by decide)]; exact heoc⟩
    · cases ht
  · split at ht
    · rename_i hc; omega
    · cases ht
  · split at ht
    · rename_i hc; omega
    · cases ht
  · split at ht
    · rename_i hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      subst ht
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨-, hst⟩, -⟩ := hc
      obtain ⟨hn, hon, hcr, heoc⟩ := conv_phase h.phase hst
      refine (adcConvert_view h.aSqr1 h.aCfgr h.adcRank heoc).mono fun d hd => ?_
      show Holds b (view d)
      rw [hd]
      have e : ADC1.CR.ADSTART.set (s.aReg Adc.cr) 0 = 268435457 := by
        have : s.aReg Adc.cr = 268435461 := hcr
        rw [this]; decide
      rw [e]
      refine { h with phase := ?_ }
      rw [hn]
      exact ⟨hon, Or.inl rfl⟩
    · cases ht

end Adc

/-! ## A step of the platform, and an event from outside -/

/-- RCC_CR's values in the record, as words. -/
theorem cr_cases {r : Seen} (h : r.rccCr.toNat = crReset ∨ r.rccCr.toNat = crOn ∨
    r.rccCr.toNat = crLocked) :
    r.rccCr = 43#32 ∨ r.rccCr = 16777259#32 ∨ r.rccCr = 50331691#32 := by
  rcases h with h | h | h
  · exact Or.inl (BitVec.eq_of_toNat_eq h)
  · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))
  · exact Or.inr (Or.inr (BitVec.eq_of_toNat_eq h))

theorem settling_inv {p : Profile Choice} {b : Bus} (s : State) (hi : Inv b s) :
    ∀ t ∈ s.settling, Ensures p t (Inv b) := by
  have h : Holds b (view s) := hi
  obtain ⟨hbke, haoe, hbkd, -⟩ := bdtr_bits h.tBdtr
  obtain ⟨hbke1, haoe1, hbkd1, -⟩ := bdtr_bits (Or.inl h.t1Bdtr)
  have hcr : s.reg RCC.CR.addr = 43#32 ∨ s.reg RCC.CR.addr = 16777259#32 ∨
      s.reg RCC.CR.addr = 50331691#32 := cr_cases h.rccCr
  have hdiv : s.hsiDiv = 1 := h.hsiDiv
  intro t ht
  simp only [settling, List.mem_append] at ht
  rcases ht with ht | ht
  rotate_left
  · obtain ⟨c, _, hc⟩ := List.mem_filterMap.mp ht
    dsimp only at hc
    split at hc
    · cases hc
      apply Ensures.pure
      show Holds b (view _)
      rw [view_set_out (a := Dac.base + Dac.sr) _ (by decide)]
      exact h
    · cases hc
  rcases ht with ht | ht
  rotate_left
  · exact adcSettling_inv hi t ht
  rcases ht with ht | ht
  rotate_left
  · refine (timSettling_quiet .eight hbke haoe hbkd t ht).mono fun d hd => ?_
    show Holds b (view d)
    rw [view_quiet hd]
    exact h
  rcases ht with ht | ht
  rotate_left
  · refine (timSettling_quiet .one hbke1 haoe1 hbkd1 t ht).mono fun d hd => ?_
    show Holds b (view d)
    rw [view_quiet hd]
    exact h
  rcases ht with ht | ht
  rotate_left
  · obtain ⟨i, hi', ht⟩ := List.mem_flatMap.mp ht
    exact fun es d y =>
      holds_calm (usartSettling_steady hi' t ht es d y) (usartSettling_calm hi' t ht es d y) hi
  rcases ht with (((((h' | h') | h') | h') | h') | h') | h'
  -- HSI, CSI and HSE: each ready flag already follows its switch.
  · split at h'
    · rename_i hc; exfalso; rcases hcr with e | e | e <;> rw [e] at hc <;> revert hc <;> decide
    · simp only [List.not_mem_nil] at h'
  · split at h'
    · rename_i hc; exfalso; rcases hcr with e | e | e <;> rw [e] at hc <;> revert hc <;> decide
    · simp only [List.not_mem_nil] at h'
  · split at h'
    · rename_i hc; exfalso; rcases hcr with e | e | e <;> rw [e] at hc <;> revert hc <;> decide
    · simp only [List.not_mem_nil] at h'
  -- PLL1: from on to locked, or stuck.
  · split at h'
    · rename_i hc
      rcases hcr with e | e | e
      · exfalso; rw [e] at hc; revert hc; decide
      rotate_left
      · exfalso; rw [e] at hc; revert hc; decide
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h'
      subst h'
      split
      · apply Ensures.pure
        show Holds b (view _)
        unfold State.set
        rw [view_put_rccCr]
        have e' : RCC.CR.PLL1RDY.set (s.reg RCC.CR.addr) 1 = 50331691#32 := by rw [e]; decide
        rw [e']
        refine { h with rccCr := Or.inr (Or.inr rfl), pllOff := fun hp => ?_ }
        have := h.pllOff hp
        have e2 : (view s).rccCr = 16777259#32 := e
        rw [e2] at this
        exact absurd this (by decide)
      · exact Ensures.stuck
    · split at h'
      · rename_i hc
        exfalso; rcases hcr with e | e | e <;> rw [e] at hc <;> revert hc <;> decide
      · simp only [List.not_mem_nil] at h'
  -- The HSI divider in effect already follows HSIDIV.
  · split at h'
    · rename_i hc
      exfalso; rw [hdiv] at hc; rcases hcr with e | e | e <;> rw [e] at hc <;> revert hc <;> decide
    · simp only [List.not_mem_nil] at h'
  -- The switch: SWS follows SW, from 3 to 27.
  · split at h'
    · rename_i hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h'
      subst h'
      apply Ensures.pure
      show Holds b (view _)
      have hcf : s.reg RCC.CFGR1.addr = 0#32 ∨ s.reg RCC.CFGR1.addr = 3#32 ∨
          s.reg RCC.CFGR1.addr = 27#32 := h.cfgr1
      simp only [State.get, Bool.and_eq_true] at hc
      unfold State.set
      simp only [State.get]
      rw [view_put_cfgr1]
      rcases hcf with e | e | e
      · exfalso; rw [e] at hc; exact absurd hc.1 (by decide)
      · have e' : RCC.CFGR1.SWS.set (s.reg RCC.CFGR1.addr) (RCC.CFGR1.SW.get (s.reg RCC.CFGR1.addr)) =
            27#32 := by rw [e]; decide
        rw [e']
        exact { h with cfgr1 := Or.inr (Or.inr rfl) }
      · exfalso; rw [e] at hc; exact absurd hc.1 (by decide)
    · simp only [List.not_mem_nil] at h'
  -- VCORE: not watched.
  · split at h'
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h'
      subst h'
      exact Ensures.pure hi
    · simp only [List.not_mem_nil] at h'

/-- A step of the platform keeps `Inv`. -/
theorem step_inv {p : Profile Choice} (b : Bus) (s : State) (hi : Inv b s) :
    Ensures p s.step (Inv b) := by
  dsimp only [State.step, Tree.bind_eq, DevTree.any]
  split
  · exact Ensures.stuck
  · apply Ensures.any
    intro i _
    show Ensures p (s.settling.getD i (pure s)) _
    rcases getD_mem s.settling i (pure s) with h | h
    · exact settling_inv s hi _ h
    · rw [h]; exact Ensures.ret hi

/-- An event from outside keeps `Inv`. -/
theorem input_inv {p : Profile Choice} (b : Bus) (s : State) (x : Input) (hi : Inv b s) :
    Ensures p (s.input x) (Inv b) := by
  have h : Holds b (view s) := hi
  obtain ⟨hbke, -⟩ := bdtr_bits h.tBdtr
  obtain ⟨hbke1, -⟩ := bdtr_bits (Or.inl h.t1Bdtr)
  cases x with
  | pin line high =>
    refine Ensures.bind' (Ensures.pure ?_)
    have e1 : ∀ t : State, t.reg = s.reg → TIM1.BDTR.BKE.get (t.tReg .one Tim.bdtr) = 0 :=
      fun t ht => by unfold tReg; rw [ht]; exact hbke1
    have e8 : ∀ t : State, t.reg = s.reg → TIM1.BDTR.BKE.get (t.tReg .eight Tim.bdtr) = 0 :=
      fun t ht => by unfold tReg; rw [ht]; exact hbke
    refine (timsAfterPin_quiet hbke1 (e1 _ (by rfl)) hbke (e8 _ (by rfl))).2.mono fun d hd => ?_
    show Holds b (view d)
    rw [view_of hd.1 hd.2.1 hd.2.2]
    exact h
  | serialRx n f =>
    dsimp only [State.input]
    split
    · rename_i i hf
      have hi' := List.mem_of_find?_eq_some hf
      exact fun es d y => holds_calm (usartRx_steady hi' f es d y) (usartRx_calm hi' f es d y) hi
    · exact Ensures.ret hi
  | serialIdle n =>
    dsimp only [State.input]
    split
    · rename_i i hf
      have hi' := List.mem_of_find?_eq_some hf
      exact Ensures.ret (holds_calm (usartIdle_steady hi') (usartIdle_calm hi') hi)
    · exact Ensures.ret hi
  | analog ch code => exact Ensures.ret hi

end Stm32h5.Shell

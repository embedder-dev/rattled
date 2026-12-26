module

public import Chip.Machine.Ensures
public import Stm32h5.Platform.Platform

/-! What each answer of the platform can change. A load changes nothing outside the peripherals'
blocks unless it is a flash read that fails under ES0565 2.2.18. A store changes the register it
addresses and, from the GPIO, USART, TIM1, TIM8, ADC1 and DAC1 blocks, other registers of the peripherals'
blocks. A step of the platform changes RCC_CR, RCC_CFGR1, the HSI divider and the peripherals'
blocks, and moves VCORE only to what PWR_VOSCR selects. An event from outside changes only the
pin lines and the peripherals' blocks. -/

@[expose] public section
namespace Stm32h5
open Chip Chip.Desc Chip.DevTree Stm32h5.Desc

namespace State

@[simp] theorem put_reg (s : State) (r : Nat) (v : Word) (b : Nat) :
    (s.put r v).reg b = if b = r then v else s.reg b := rfl
@[simp] theorem put_vcore (s : State) (r : Nat) (v : Word) : (s.put r v).vcore = s.vcore := rfl
@[simp] theorem set_reg (s : State) (r : Nat) (f : Field) (x : Nat) (b : Nat) :
    (s.set r f x).reg b = if b = r then f.set (s.reg r) x else s.reg b := rfl
@[simp] theorem set_vcore (s : State) (r : Nat) (f : Field) (x : Nat) :
    (s.set r f x).vcore = s.vcore := rfl

theorem emitAll_ensures {p : Profile Choice} {P : Prop} (h : P) :
    ∀ es, Ensures p (emitAll es) fun _ => P
  | [] => Ensures.ret h
  | e :: es => by
    simp only [emitAll, Tree.bind_eq]
    exact Ensures.bind (Ensures.emit (Ensures.ret (emitAll_ensures h es)))

theorem locate_some {a port off : Nat} (h : Gpio.locate a = some (port, off)) :
    a = gpioBase + 0x400 * port + off ∧ port < gpioPorts ∧ off < 0x400 := by
  unfold Gpio.locate at h
  split at h
  · rename_i c
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at c
    simp only [gpioBase, gpioPorts] at *
    omega
  · cases h


/-- The GPIO block. -/
def inGpio (b : Nat) : Prop := gpioBase ≤ b ∧ b < gpioBase + 0x400 * gpioPorts

/-- The blocks of USART2 and USART3. -/
def inUsart (b : Nat) : Prop := 0x4000_4400 ≤ b ∧ b < 0x4000_4C00

/-- TIM1's and TIM8's blocks. -/
def inTim (b : Nat) : Prop :=
  (0x4001_2C00 ≤ b ∧ b < 0x4001_3000) ∨ (0x4001_3400 ≤ b ∧ b < 0x4001_3800)

/-- ADC1's block, with the ADC common registers. -/
def inAdc (b : Nat) : Prop := Adc.base ≤ b ∧ b < Adc.base + 0x400

/-- DAC1's block. -/
def inDac (b : Nat) : Prop := Dac.base ≤ b ∧ b < Dac.base + 0x400

/-- The registers of the peripherals that change on their own or with other registers. -/
def inPeriph (b : Nat) : Prop := inGpio b ∨ inUsart b ∨ inTim b ∨ inAdc b ∨ inDac b

/-- What the peripherals keep: VCORE and the HSI divider in effect, and every register outside
their blocks. -/
def Keeps (s d : State) : Prop :=
  (d.vcore, d.hsiDiv) = (s.vcore, s.hsiDiv) ∧ ∀ b, ¬ inPeriph b → d.reg b = s.reg b

theorem Keeps.vcore {s d : State} (h : Keeps s d) : d.vcore = s.vcore := congrArg Prod.fst h.1

theorem Keeps.hsiDiv {s d : State} (h : Keeps s d) : d.hsiDiv = s.hsiDiv := congrArg Prod.snd h.1

/-- What a store keeps: VCORE, and every register outside the peripherals' blocks but the one
it addresses. -/
def Frame (s d : State) (a : Nat) : Prop :=
  (d.vcore, d.hsiDiv) = (s.vcore, s.hsiDiv) ∧ ∀ b, ¬ inPeriph b → b ≠ a → d.reg b = s.reg b

theorem Frame.vcore {s d : State} {a : Nat} (h : Frame s d a) : d.vcore = s.vcore :=
  congrArg Prod.fst h.1

theorem Frame.hsiDiv {s d : State} {a : Nat} (h : Frame s d a) : d.hsiDiv = s.hsiDiv :=
  congrArg Prod.snd h.1

theorem Keeps.refl (s : State) : Keeps s s := ⟨rfl, fun _ _ => rfl⟩

theorem Keeps.frame {s d : State} (h : Keeps s d) (a : Nat) : Frame s d a :=
  ⟨h.1, fun b hb _ => h.2 b hb⟩

theorem keeps_put {s t : State} {a : Nat} (ha : inPeriph a) (v : Word) (h : Keeps s t) :
    Keeps s (t.put a v) := by
  refine ⟨h.1, fun b hb => ?_⟩
  simp only [put_reg]
  split
  · subst b; exact absurd ha hb
  · exact h.2 b hb

theorem keeps_set {s t : State} {a : Nat} (ha : inPeriph a) (f : Field) (x : Nat)
    (h : Keeps s t) : Keeps s (t.set a f x) := keeps_put ha _ h

theorem keeps_uWith {s t : State} (i : Usart.Instance) (u : Usart.Hidden) (h : Keeps s t) :
    Keeps s (t.uWith i u) := h

theorem usart_mem {i : Usart.Instance} (hi : i ∈ Usart.all) {c : Nat} (hc : c < 0x400) :
    inPeriph (i.base + c) := by
  right; left
  simp only [Usart.all, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl <;> simp only [inUsart, Usart.usart2, Usart.usart3] <;> omega

theorem keeps_uSet {s t : State} {i : Usart.Instance} (hi : i ∈ Usart.all) (f : Field) (x : Bool)
    (h : Keeps s t) : Keeps s (t.uSet i f x) := keeps_set (usart_mem hi (by decide)) _ _ h

theorem usart_locate_some {a : Nat} {i : Usart.Instance} {off : Nat}
    (h : Usart.locate a = some (i, off)) : i ∈ Usart.all ∧ off < 0x400 ∧ a = i.base + off := by
  unfold Usart.locate at h
  obtain ⟨j, hj, he⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have hm := List.mem_of_find?_eq_some hj
  have hp := List.find?_some hj
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  exact ⟨hm, by omega, by omega⟩

section Usart
variable {p : Profile Choice} {s : State} {i : Usart.Instance}

theorem keeps_ite {s a b : State} {c : Prop} [Decidable c] (ha : Keeps s a) (hb : Keeps s b) :
    Keeps s (if c then a else b) := by split <;> assumption

theorem Keeps.trans {s t u : State} (h1 : Keeps s t) (h2 : Keeps t u) : Keeps s u :=
  ⟨h2.1.trans h1.1, fun b hb => (h2.2 b hb).trans (h1.2 b hb)⟩

theorem bind_all {α β : Type} {t : Tree α} {f : α → Tree β} {Q : β → Prop}
    (h : ∀ a, Ensures p (f a) Q) : Ensures p (t >>= f) Q :=
  Ensures.bind' fun _ a _ => h a

/-- Shows `Keeps s d` for a state `d` that the USART `hi` names builds from `s`. -/
macro "keeps_state" hi:term : tactic => `(tactic| repeat' (first
  | assumption
  | exact Keeps.refl _
  | decide
  | (apply keeps_ite)
  | (apply keeps_uSet $hi)
  | (apply keeps_uWith)
  | (apply keeps_put (usart_mem $hi ?_))))

/-- Shows that every result of a USART's tree keeps what `Keeps` asks. -/
macro "keeps_tree" hi:term : tactic => `(tactic| repeat' (first
  | extract_lets
  | split
  | with_reducible exact Ensures.stuck
  | (refine bind_all fun _ => ?_)
  | (with_reducible apply Ensures.pure; keeps_state $hi)
  | (with_reducible apply Ensures.ret; keeps_state $hi)))

theorem usartReceive_keeps (hi : i ∈ Usart.all) (v : Nat) (ne fe pe : Bool) :
    Ensures p (s.usartReceive i v ne fe pe) (Keeps s) := by
  unfold usartReceive
  keeps_tree hi

theorem usartLoad_keeps (hi : i ∈ Usart.all) (off : Nat) :
    Ensures p (s.usartLoad i off) fun x => Keeps s x.2 := by
  unfold usartLoad
  keeps_tree hi

theorem usartWriteCr1_keeps (hi : i ∈ Usart.all) (w : Word) :
    Ensures p (s.usartWriteCr1 i w) (Keeps s) := by
  unfold usartWriteCr1
  keeps_tree hi

theorem usartStore_keeps (hi : i ∈ Usart.all) {off : Nat} (hoff : off < 0x400) (r : Register)
    (w : Word) : Ensures p (s.usartStore i off r w) (Keeps s) := by
  unfold usartStore
  extract_lets
  split
  · exact usartWriteCr1_keeps hi w
  keeps_tree hi

theorem usartGarbled_keeps (hi : i ∈ Usart.all) : Ensures p (s.usartGarbled i) (Keeps s) := by
  unfold usartGarbled
  extract_lets
  refine bind_all fun _ => bind_all fun _ => ?_
  exact (usartReceive_keeps hi _ _ _ _).mono fun d hd => (keeps_uWith i _ (Keeps.refl s)).trans hd

theorem usartIdle_keeps (hi : i ∈ Usart.all) : Keeps s (s.usartIdle i) := by
  unfold usartIdle
  keeps_state hi

set_option maxHeartbeats 400000 in
theorem usartRx_keeps (hi : i ∈ Usart.all) (f : Usart.Frame) :
    Ensures p (s.usartRx i f) (Keeps s) := by
  unfold usartRx
  split
  · exact Ensures.ret (Keeps.refl s)
  extract_lets c1 len oneBit fe h measured jpv jpr
  clear_value measured
  split <;> refine bind_all fun ready => ?_ <;> simp only [jpr]
  split
  · exact Ensures.ret (Keeps.refl s)
  all_goals repeat' (first | (refine bind_all fun _ => ?_) | split)
  all_goals try simp only [jpv]
  all_goals cases f.noise <;> try dsimp only
  all_goals
    repeat' (first
      | split
      | with_reducible exact Ensures.stuck
      | with_reducible exact usartGarbled_keeps hi
      | with_reducible exact usartReceive_keeps hi _ _ _ _
      | (with_reducible apply Ensures.bind' (usartGarbled_keeps hi |>.mono ?_); intro _ _)
      | (refine bind_all fun _ => ?_)
      | (with_reducible apply Ensures.pure; keeps_state hi)
      | (with_reducible apply Ensures.ret; keeps_state hi))

theorem usartSettling_keeps (hi : i ∈ Usart.all) :
    ∀ t ∈ s.usartSettling i, Ensures p t (Keeps s) := by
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
    | with_reducible exact usartGarbled_keeps hi
    | keeps_tree hi

end Usart

theorem tim_locate_some {a off : Nat} {i : Tim.Unit} (h : Tim.locate a = some (i, off)) :
    off < 0x400 ∧ a = Tim.base i + off := by
  unfold Tim.locate at h
  split at h
  · rename_i c
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at c
    omega
  · split at h
    · rename_i c
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at c
      omega
    · cases h

theorem Frame.keeps {s t d : State} {a : Nat} (h1 : Frame s t a) (h2 : Keeps t d) : Frame s d a :=
  ⟨h2.1.trans h1.1, fun b hb hne => (h2.2 b hb).trans (h1.2 b hb hne)⟩

section Tim
variable {p : Profile Choice} {s : State}

theorem tim_mem {i : Tim.Unit} {c : Nat} (hc : c < 0x400) : inPeriph (Tim.base i + c) := by
  right; right; left; cases i <;> simp only [inTim, Tim.base] <;> omega

theorem keeps_tSet {s t : State} {i : Tim.Unit} {off : Nat} (ho : off < 0x400) (f : Field) (x : Bool)
    (h : Keeps s t) : Keeps s (t.tSet i off f x) := keeps_set (tim_mem ho) _ _ h

theorem keeps_tWith {s t : State} {i : Tim.Unit} (u : Tim.Hidden) (h : Keeps s t) :
    Keeps s (t.tWith i u) := h

theorem keeps_timDirect {s t : State} {i : Tim.Unit} (h : Keeps s t) : Keeps s (t.timDirect i) := h

theorem keeps_foldl {α : Type} {s : State} (f : State → α → State)
    (hf : ∀ t a, Keeps s t → Keeps s (f t a)) : ∀ (l : List α) t, Keeps s t → Keeps s (l.foldl f t)
  | [], _, h => h
  | a :: l, t, h => keeps_foldl f hf l (f t a) (hf t a h)

theorem foldlM_keeps' {α : Type} {s : State} {f : State → α → Tree State}
    (hf : ∀ t a, Keeps s t → Ensures p (f t a) (Keeps s)) :
    ∀ (l : List α) t, Keeps s t → Ensures p (l.foldlM f t) (Keeps s)
  | [], _, h => Ensures.pure h
  | a :: l, t, h => by
    simp only [List.foldlM_cons]
    exact Ensures.bind' ((hf t a h).mono fun u hu => foldlM_keeps' hf l u hu)

theorem foldlM_keeps {α : Type} {s : State} {f : State → α → Tree State} {k : State → Tree State}
    (hf : ∀ t a, Keeps s t → Ensures p (f t a) (Keeps s))
    (hk : ∀ u, Keeps s u → Ensures p (k u) (Keeps s)) (l : List α) (t : State) (h : Keeps s t) :
    Ensures p (l.foldlM f t >>= k) (Keeps s) :=
  Ensures.bind' ((foldlM_keeps' hf l t h).mono hk)

theorem keeps_timUpdate {s t : State} {i : Tim.Unit} (q : Bool) (h : Keeps s t) :
    Keeps s (t.timUpdate i q) := by
  unfold timUpdate
  extract_lets
  repeat' (first
    | assumption
    | decide
    | (apply keeps_ite)
    | (apply keeps_tSet ?_)
    | (apply keeps_tWith))

/-- Shows `Keeps s d` for a state `d` that TIM1 builds from `s`. -/
macro "keeps_tim" : tactic => `(tactic| repeat' (first
  | (with_reducible apply keeps_ite)
  | (with_reducible apply keeps_timDirect)
  | (with_reducible apply keeps_timUpdate)
  | (with_reducible refine keeps_tSet (by first | decide | assumption) _ _ ?_)
  | (with_reducible apply keeps_tWith)
  | (with_reducible refine keeps_foldl _ (fun _ _ _ => ?_) _ _ ?_)
  | (with_reducible refine keeps_put (tim_mem (by first | decide | assumption)) _ ?_)
  | (with_reducible exact Keeps.refl _)
  | assumption))

theorem timBreak_ens {t : State} {i : Tim.Unit} {Q : State → Prop} (ht : Keeps s t)
    (hk : ∀ u, Keeps s u → Q u) : Ensures p (t.timBreak i) Q := by
  unfold timBreak
  extract_lets
  split
  · refine bind_all fun _ => ?_
    exact Ensures.pure (hk _ (by keeps_tim))
  · exact Ensures.pure (hk _ (by keeps_tim))

theorem timBreak_keeps {t : State} {i : Tim.Unit} (ht : Keeps s t) : Ensures p (t.timBreak i) (Keeps s) :=
  timBreak_ens ht fun _ h => h

theorem timShow_ens {t u : State} {i : Tim.Unit} {Q : State → Prop} (h : Q u) :
    Ensures p (t.timShow i u) Q := by
  unfold timShow
  exact bind_all fun _ => bind_all fun _ => Ensures.pure h

theorem ens_ite {β : Type} {c : Prop} [Decidable c] {a b : Tree β} {Q : β → Prop}
    (h1 : c → Ensures p a Q) (h2 : ¬ c → Ensures p b Q) : Ensures p (if c then a else b) Q := by
  split
  · exact h1 ‹_›
  · exact h2 ‹_›

theorem ens_any {b : Nat} {Q : Nat → Prop} (h : ∀ n, n ≤ b → Q n) :
    Ensures p (DevTree.any b : Tree Nat) Q := Ensures.any fun n le => Ensures.ret (h n le)

theorem ens_shows {c : Choice} {Q : Bool → Prop} (h : ∀ b, Q b) :
    Ensures p (DevTree.shows c : Tree Bool) Q := Ensures.choice fun b _ => Ensures.ret (h b)

theorem ens_emitAll {Q : Unit → Prop} (h : Q ()) : ∀ es, Ensures p (emitAll es) Q
  | [] => Ensures.ret h
  | e :: es => by
    simp only [emitAll, Tree.bind_eq]
    exact Ensures.bind (Ensures.emit (Ensures.ret (ens_emitAll h es)))

/-- Shows that every result of TIM1's tree keeps what `Keeps` asks. Every step matches the tree
syntactically, so no step unfolds a register condition. -/
macro "keeps_tim_tree" : tactic => `(tactic| repeat' (first
  | extract_lets
  | (with_reducible refine ens_ite (fun _ => ?_) (fun _ => ?_))
  | split
  | with_reducible exact Ensures.stuck
  | (with_reducible refine timBreak_keeps ?_)
  | (with_reducible refine timShow_ens ?_)
  | (with_reducible refine foldlM_keeps (fun _ _ _ => ?_) (fun _ _ => ?_) _ _ ?_)
  | (with_reducible refine Ensures.bind' ?_)
  | (with_reducible refine ens_any fun _ _ => ?_; try dsimp (config := { zeta := false }) only)
  | (with_reducible refine ens_shows fun _ => ?_; try dsimp (config := { zeta := false }) only)
  | (with_reducible refine ens_emitAll ?_ _; try dsimp (config := { zeta := false }) only)
  | (with_reducible refine Ensures.pure ?_; try dsimp (config := { zeta := false }) only)
  | keeps_tim))

theorem timLoad_keeps (i : Tim.Unit) (off : Nat) : Ensures p (s.timLoad i off) fun x => Keeps s x.2 := by
  unfold timLoad
  keeps_tim_tree

theorem timWriteBdtr_keeps (i : Tim.Unit) (r : Register) (w : Word) :
    Ensures p (s.timWriteBdtr i r w) (Keeps s) := by
  unfold timWriteBdtr
  keeps_tim_tree

theorem timWrite_keeps (i : Tim.Unit) {off : Nat} (hoff : off < 0x400) (r : Register) (w : Word) :
    Ensures p (s.timWrite i off r w) (Keeps s) := by
  unfold timWrite
  extract_lets new put within
  repeat' (first
    | (with_reducible refine ens_ite (fun _ => ?_) (fun _ => ?_))
    | with_reducible exact timWriteBdtr_keeps i r w
    | with_reducible exact Ensures.stuck)
  all_goals keeps_tim_tree

theorem timStore_keeps (i : Tim.Unit) {off : Nat} (hoff : off < 0x400) (r : Register) (w : Word) :
    Ensures p (s.timStore i off r w) (Keeps s) := by
  unfold timStore
  exact Ensures.bind' ((timWrite_keeps i hoff r w).mono fun _ h => timShow_ens h)

/-- What TIM1 does after a pin changes from `s` to `t` keeps what `t` keeps. -/
theorem timAfterPin_keeps (i : Tim.Unit) (t : State) : Ensures p (s.timAfterPin i t) (Keeps t) := by
  unfold timAfterPin
  extract_lets jp
  have hk : ∀ u, Keeps t u → Ensures p (jp u) (Keeps t) :=
    fun _ h => bind_all fun _ => bind_all fun _ => Ensures.pure h
  repeat' (first
    | split
    | exact Ensures.bind' (timBreak_ens (Keeps.refl t) hk)
    | exact Ensures.bind' (Ensures.pure (hk _ (keeps_tWith _ (Keeps.refl t))))
    | exact Ensures.bind' (Ensures.pure (hk _ (Keeps.refl t))))

/-- Both timers after a pin change. -/
theorem timsAfterPin_keeps (t : State) : Ensures p (s.timsAfterPin t) (Keeps t) := by
  unfold timsAfterPin
  exact Ensures.bind' ((timAfterPin_keeps .one t).mono fun a ha =>
    (timAfterPin_keeps .eight a).mono fun _ hd => ha.trans hd)

theorem timSettling_keeps (i : Tim.Unit) : ∀ t ∈ s.timSettling i, Ensures p t (Keeps s) := by
  intro t ht
  dsimp only [timSettling] at ht
  split at ht
  · cases ht
  simp only [List.mem_append] at ht
  rcases ht with ((h | h) | h) | h
  · split at h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      subst h
      exact timShow_ens (keeps_timUpdate false (Keeps.refl s))
    · cases h
  · split at h
    · obtain ⟨ch, _, hc⟩ := List.mem_filterMap.mp h
      split at hc
      · cases hc
        exact Ensures.pure (keeps_tSet (by decide) _ _ (Keeps.refl s))
      · cases hc
    · cases h
  · split at h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      subst h
      exact Ensures.bind' (timBreak_ens (Keeps.refl s) fun _ h => timShow_ens h)
    · cases h
  · split at h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      subst h
      exact Ensures.pure (keeps_tSet (by decide) _ _ (Keeps.refl s))
    · cases h

end Tim

section Adc
variable {p : Profile Choice} {s : State}

theorem adc_mem {a : Nat} (h1 : Adc.base ≤ a) (h2 : a < Adc.base + 0x400) : inPeriph a := by
  right; right; right; left; exact ⟨h1, h2⟩

theorem adc_off_mem {c : Nat} (hc : c < 0x400) : inPeriph (Adc.base + c) :=
  adc_mem (by omega) (by omega)

theorem keeps_aSet {s t : State} {off : Nat} (ho : off < 0x400) (f : Field) (x : Bool)
    (h : Keeps s t) : Keeps s (t.aSet off f x) := keeps_set (adc_off_mem ho) _ _ h

theorem keeps_aWith {s t : State} (u : Adc.Hidden) (h : Keeps s t) : Keeps s (t.aWith u) := h

theorem adc_locate_some {a off : Nat} (h : Adc.locate a = some off) :
    off < 0x100 ∧ a = Adc.base + off := by
  unfold Adc.locate at h
  split at h
  · rename_i c
    simp only [Option.some.injEq] at h
    subst h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at c
    omega
  · cases h

theorem ens_map {α β : Type} {f : α → β} {t : Tree α} {Q : β → Prop}
    (h : Ensures p t fun a => Q (f a)) : Ensures p (f <$> t) Q :=
  Ensures.bind' (h.mono fun _ ha => Ensures.pure ha)

/-- Shows `Keeps s d` for a state `d` that ADC1 builds from `s`. -/
macro "keeps_adc" : tactic => `(tactic| repeat' (first
  | (with_reducible apply keeps_ite)
  | (with_reducible refine keeps_aSet (by first | decide | omega) _ _ ?_)
  | (with_reducible apply keeps_aWith)
  | (with_reducible refine keeps_set (adc_off_mem (by first | decide | omega)) _ _ ?_)
  | (with_reducible refine keeps_put (adc_off_mem (by first | decide | omega)) _ ?_)
  | (with_reducible exact Keeps.refl _)
  | assumption))

/-- Shows that every result of ADC1's tree keeps what `Keeps` asks. -/
macro "keeps_adc_tree" : tactic => `(tactic| repeat' (first
  | extract_lets
  | (with_reducible refine ens_ite (fun _ => ?_) (fun _ => ?_))
  | split
  | with_reducible exact Ensures.stuck
  | (with_reducible refine Ensures.bind' ?_)
  | (with_reducible refine ens_map ?_)
  | (with_reducible refine ens_any fun _ _ => ?_; try dsimp (config := { zeta := false }) only)
  | (with_reducible refine Ensures.pure ?_; try dsimp (config := { zeta := false }) only)
  | keeps_adc))

theorem adcLoad_keeps (off : Nat) : Ensures p (s.adcLoad off) fun x => Keeps s x.2 := by
  unfold adcLoad
  keeps_adc_tree

theorem adcWriteCr_keeps (w : Word) : Ensures p (s.adcWriteCr w) (Keeps s) := by
  unfold adcWriteCr
  keeps_adc_tree

theorem adcStore_keeps {off : Nat} (hoff : off < 0x100) (r : Register) (w : Word) :
    Ensures p (s.adcStore off r w) (Keeps s) := by
  unfold adcStore
  extract_lets
  repeat' (first
    | (with_reducible refine ens_ite (fun _ => ?_) (fun _ => ?_))
    | with_reducible exact adcWriteCr_keeps w
    | with_reducible exact Ensures.stuck)
  all_goals keeps_adc_tree

theorem adcCommonStore_keeps {off : Nat} (hoff : off < 0x100) (r : Register) (w : Word) :
    Ensures p (s.adcCommonStore off r w) (Keeps s) := by
  unfold adcCommonStore
  extract_lets
  repeat' (first
    | (with_reducible refine ens_ite (fun _ => ?_) (fun _ => ?_))
    | with_reducible exact Ensures.stuck)
  exact Ensures.pure (keeps_put (adc_mem (by simp only [Adc.common, Adc.base]; omega)
    (by simp only [Adc.common, Adc.base]; omega)) _ (Keeps.refl s))

theorem adcConvert_keeps : Ensures p s.adcConvert (Keeps s) := by
  unfold adcConvert
  keeps_adc_tree

theorem adcSettling_keeps : ∀ t ∈ s.adcSettling, Ensures p t (Keeps s) := by
  intro t ht
  dsimp only [adcSettling] at ht
  split at ht
  · cases ht
  simp only [List.mem_append] at ht
  rcases ht with ((((h | h) | h) | h) | h)
  all_goals
    repeat' (first | (split at h) | (simp only [List.mem_cons, List.not_mem_nil, or_false] at h))
  all_goals subst h
  all_goals first
    | with_reducible exact adcConvert_keeps
    | keeps_adc_tree

end Adc

section Dac
variable {p : Profile Choice} {s : State}

theorem dac_off_mem {c : Nat} (hc : c < 0x400) : inPeriph (Dac.base + c) := by
  right; right; right; right; simp only [inDac]; omega

theorem dac_locate_some {a off : Nat} (h : Dac.locate a = some off) :
    off < 0x400 ∧ a = Dac.base + off := by
  unfold Dac.locate at h
  split at h
  · rename_i c
    simp only [Option.some.injEq] at h
    subst h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at c
    omega
  · cases h

theorem dacShow_ens {t u : State} {Q : State → Prop} (h : Q u) : Ensures p (t.dacShow u) Q := by
  unfold dacShow
  exact bind_all fun _ => Ensures.pure h

theorem dacLoad_keeps (off : Nat) : Ensures p (s.dacLoad off) fun x => Keeps s x.2 := by
  unfold dacLoad
  split
  · exact Ensures.pure (Keeps.refl s)
  · exact Ensures.stuck

theorem dacWrite_keeps {off : Nat} (hoff : off < 0x400) (r : Register) (w : Word) :
    Ensures p (s.dacWrite off r w) (Keeps s) := by
  unfold dacWrite
  extract_lets new put within
  have hput : Keeps s put := keeps_put (dac_off_mem hoff) _ (Keeps.refl s)
  refine ens_ite (fun _ => ens_ite (fun _ => Ensures.pure hput) (fun _ => Ensures.stuck)) ?_
  refine fun _ => ens_ite (fun _ => ens_ite (fun _ => Ensures.stuck) fun _ =>
    ens_ite (fun _ => Ensures.stuck) fun _ => ens_ite (fun _ => Ensures.stuck) fun _ =>
      Ensures.pure hput) (fun _ => ens_ite (fun _ => ?_) (fun _ => Ensures.stuck))
  have hdor : ∀ (c : Prop) [Decidable c], (if c then Dac.dor1 else Dac.dor2) < 0x400 := by
    intro c _; split <;> decide
  exact Ensures.pure
    (keeps_put (dac_off_mem (hdor _)) _ (keeps_put (dac_off_mem hoff) _ (Keeps.refl s)))

theorem dacStore_keeps {off : Nat} (hoff : off < 0x400) (r : Register) (w : Word) :
    Ensures p (s.dacStore off r w) (Keeps s) := by
  unfold dacStore
  exact Ensures.bind' ((dacWrite_keeps hoff r w).mono fun _ h => dacShow_ens h)

theorem dacSettling_keeps : ∀ t ∈ s.dacSettling, Ensures p t (Keeps s) := by
  intro t ht
  obtain ⟨ch, _, hc⟩ := List.mem_filterMap.mp ht
  dsimp only at hc
  split at hc
  · cases hc
    exact Ensures.pure (keeps_set (dac_off_mem (by decide)) _ _ (Keeps.refl s))
  · cases hc

end Dac

theorem load_ensures {p : Profile Choice} (s : State) (addr : Addr) (z : Size) :
    Ensures p (s.load addr z) fun x =>
      Keeps s x.2 ∨ (inFlash addr.toNat z = true ∧ s.vosRisky = true ∧
        (p .flashReadFailsMidVos).admits true = true) := by
  dsimp only [State.load, flashRead, eccFail, DevTree.shows, DevTree.any]
  simp only [Tree.bind_eq, Tree.pure_eq, Tree.ret_bind]
  split
  · rename_i hf
    repeat' (first | exact Ensures.stuck | exact Ensures.ret (Or.inl (Keeps.refl s)) | split)
    · rename_i hr
      apply Ensures.choice
      intro b ok
      cases b
      · exact Ensures.ret (Or.inl (Keeps.refl s))
      · apply Ensures.any; intro _ _
        apply Ensures.any; intro _ _
        exact Ensures.ret (Or.inr ⟨hf, hr, ok⟩)
  split
  · repeat' (first | exact Ensures.stuck | exact Ensures.ret (Or.inl (Keeps.refl s)) | split)
  split
  · rename_i i off hu
    have hi := (usart_locate_some hu).1
    repeat' (first | with_reducible exact Ensures.stuck | split)
    exact (usartLoad_keeps hi off).mono fun _ h => Or.inl h
  split
  · repeat' (first | with_reducible exact Ensures.stuck | split)
    exact (timLoad_keeps _ _).mono fun _ h => Or.inl h
  split
  · repeat' (first | with_reducible exact Ensures.stuck | split)
    exact (dacLoad_keeps _).mono fun _ h => Or.inl h
  split
  · repeat' (first | with_reducible exact Ensures.stuck | split)
    exact (adcLoad_keeps _).mono fun _ h => Or.inl h
  · repeat' (first | exact Ensures.stuck | exact Ensures.ret (Or.inl (Keeps.refl s)) | split)


theorem writeRcc_frame {p : Profile Choice} (s : State) (v : Word) :
    Ensures p (s.writeRcc v) fun d => Frame s d RCC.CR.addr := by
  dsimp only [writeRcc]
  split
  · exact Ensures.stuck
  split
  · exact Ensures.stuck
  · exact Ensures.ret ⟨rfl, fun b _ hne => by simp [hne]⟩

theorem writePll_frame {p : Profile Choice} (s : State) (r : Register) (a : Nat) (v : Word) :
    Ensures p (s.writePll r a v) fun d => Frame s d a := by
  dsimp only [writePll]
  split
  · exact Ensures.stuck
  · exact Ensures.ret ⟨rfl, fun b _ hne => by simp [hne]⟩

theorem writeGpio_frame {p : Profile Choice} (s : State) (port off : Nat) (r : Register)
    (v : Word) (hp : port < gpioPorts) (ho : off < 0x400) :
    Ensures p (s.writeGpio port off r v) fun d => Frame s d (gpioBase + 0x400 * port + off) := by
  dsimp only [writeGpio, Tree.bind_eq, Tree.pure_eq]
  split
  · exact Ensures.stuck
  · rename_i t heq
    apply Ensures.bind
    apply emitAll_ensures
    apply Ensures.ret
    refine ⟨?_, fun b hb hne => ?_⟩ <;>
    repeat' (first | (split at heq) | (simp only [Option.some.injEq, reduceCtorEq] at heq; subst heq))
    all_goals first
      | rfl
      | (simp at heq)
      | (simp only [State.put_reg]
         split
         · exfalso; apply hb; left; simp only [inGpio, gpioBase, gpioPorts, Gpio.odr] at *; omega
         · rfl)

theorem store_frame {p : Profile Choice} (s : State) (addr : Addr) (z : Size) (v : Word) :
    Ensures p (s.store addr z v) fun d => Frame s d addr.toNat := by
  dsimp only [State.store]
  refine ens_ite (fun _ => Ensures.stuck) (fun _ => ?_)
  refine ens_ite (fun _ => ?_) (fun _ => ?_)
  · split
    · exact Ensures.ret ⟨rfl, fun _ _ _ => rfl⟩
    · exact Ensures.stuck
  split
  · rename_i i off hu
    obtain ⟨hi, hoff, -⟩ := usart_locate_some hu
    repeat' (first | with_reducible exact Ensures.stuck | split)
    exact (usartStore_keeps hi hoff _ v).mono fun d h => h.frame _
  split
  · rename_i off ht
    have hoff := (tim_locate_some ht).1
    repeat' (first | with_reducible exact Ensures.stuck | split)
    exact (timStore_keeps _ hoff _ v).mono fun d h => h.frame _
  split
  · rename_i off hd
    have hoff := (dac_locate_some hd).1
    repeat' (first | with_reducible exact Ensures.stuck | split)
    exact (dacStore_keeps hoff _ v).mono fun d h => h.frame _
  split
  · rename_i off ha
    have hoff := (adc_locate_some ha).1
    repeat' (first | with_reducible exact Ensures.stuck | split)
    exact (adcStore_keeps hoff _ v).mono fun d h => h.frame _
  split
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    repeat' (first | with_reducible exact Ensures.stuck | split)
    exact (adcCommonStore_keeps (by omega) _ v).mono fun d h => h.frame _
  split
  · rename_i port off _ r hl _
    obtain ⟨ha, hp, ho⟩ := locate_some hl
    split
    · exact Ensures.stuck
    split
    · exact Ensures.stuck
    · rw [ha]
      exact Ensures.bind' ((writeGpio_frame s port off r v hp ho).mono fun t ht =>
        (timsAfterPin_keeps t).mono fun _ hd => ht.keeps hd)
  · repeat' (first | exact Ensures.stuck | split)
    all_goals first
      | exact Ensures.ret ⟨rfl, fun b _ hne => by simp [hne]⟩
      | (rename_i h; rw [h]; exact writeRcc_frame s v)
      | exact writePll_frame s _ _ v

theorem input_ensures {p : Profile Choice} (s : State) (x : Input) :
    Ensures p (s.input x) (Keeps s) := by
  cases x with
  | pin =>
    exact Ensures.bind' (Ensures.pure ((timsAfterPin_keeps _).mono fun _ hd =>
      (show Keeps s _ from ⟨rfl, fun _ _ => rfl⟩).trans hd))
  | serialRx n f =>
    dsimp only [State.input]
    split
    · rename_i i hf
      exact usartRx_keeps (List.mem_of_find?_eq_some hf) f
    · exact Ensures.ret (Keeps.refl s)
  | serialIdle n =>
    dsimp only [State.input]
    split
    · rename_i i hf
      exact Ensures.ret (usartIdle_keeps (List.mem_of_find?_eq_some hf))
    · exact Ensures.ret (Keeps.refl s)
  | analog ch code => exact Ensures.ret (keeps_aWith _ (Keeps.refl s))

theorem eccdetr_write_zero (v : Word) : FLASH.ECCDETR.write 0 v = 0 := by
  simp [Register.write, Field.written, FLASH.ECCDETR, FLASH.ECCDETR.ECCD, FLASH.ECCDETR.ADDR_ECC,
    FLASH.ECCDETR.OBK_ECC, FLASH.ECCDETR.EDATA_ECC, FLASH.ECCDETR.BK_ECC,
    FLASH.ECCDETR.SYSF_ECC, FLASH.ECCDETR.OTP_ECC]

theorem eccdetr_not_periph : ¬ inPeriph FLASH.ECCDETR.addr := by
  unfold inPeriph inGpio inUsart inTim inAdc inDac; decide

/-! Where FLASH_ECCDETR's address falls, one fact a lemma: inside a proof, AnTT's checker can't
follow these through `State.store`. -/
theorem eccdetr_gpio : Gpio.locate FLASH.ECCDETR.addr = none := by decide
theorem eccdetr_usart : Usart.locate FLASH.ECCDETR.addr = none := by decide
theorem eccdetr_tim : Tim.locate FLASH.ECCDETR.addr = none := by decide
theorem eccdetr_adc : Adc.locate FLASH.ECCDETR.addr = none := by decide
theorem eccdetr_dac : Dac.locate FLASH.ECCDETR.addr = none := by decide
theorem eccdetr_com :
    (Adc.common ≤ FLASH.ECCDETR.addr && FLASH.ECCDETR.addr < Adc.common + 0x100) = false := by
  decide
theorem eccdetr_flash : inFlash FLASH.ECCDETR.addr .word = false := by decide
theorem eccdetr_sram : inSram FLASH.ECCDETR.addr .word = false := by decide
theorem eccdetr_reg : register? FLASH.ECCDETR.addr = some (flash, FLASH.ECCDETR) := by rfl

theorem store_eccdetr_word (s : State) (addr : Addr) (v : Word)
    (ha : addr.toNat = FLASH.ECCDETR.addr) :
    s.store addr .word v =
      if s.flashClocked then
        pure (s.put FLASH.ECCDETR.addr (FLASH.ECCDETR.write (s.reg FLASH.ECCDETR.addr) v))
      else .stuck .unclocked := by
  unfold State.store
  simp only [ha, eccdetr_gpio, eccdetr_usart, eccdetr_tim, eccdetr_dac, eccdetr_adc, eccdetr_com, eccdetr_flash,
    eccdetr_sram, eccdetr_reg, Bool.false_eq_true, ite_false]
  rw [ite_eq_right (by decide), ite_eq_left (by simp)]

theorem store_eccdetr_narrow (s : State) (addr : Addr) (z : Size) (v : Word)
    (ha : addr.toNat = FLASH.ECCDETR.addr) (hz : z ≠ .word) :
    s.store addr z v = .stuck .register := by
  cases z
  · unfold State.store; simp only [ha]; rfl
  · unfold State.store; simp only [ha]; rfl
  · exact absurd rfl hz

/-- A store never sets a bit of FLASH_ECCDETR that reads 0: ECCD is write-one-to-clear and the
rest is read-only. -/
theorem store_eccdetr {p : Profile Choice} (s : State) (addr : Addr) (z : Size) (v : Word)
    (h0 : s.reg FLASH.ECCDETR.addr = 0) :
    Ensures p (s.store addr z v) fun d => d.reg FLASH.ECCDETR.addr = 0 := by
  by_cases ha : addr.toNat = FLASH.ECCDETR.addr
  · by_cases hz : z = .word
    · subst hz
      rw [store_eccdetr_word s addr v ha]
      split
      · exact Ensures.pure (by simp only [put_reg, ite_true, h0]; exact eccdetr_write_zero v)
      · exact Ensures.stuck
    · rw [store_eccdetr_narrow s addr z v ha hz]
      exact Ensures.stuck
  · exact (store_frame s addr z v).mono fun d hd =>
      (hd.2 _ eccdetr_not_periph (Ne.symm ha)).trans h0

theorem store_voscr_eq (s : State) (addr : Addr) (v : Word) (ha : addr.toNat = PWR.VOSCR.addr) :
    s.store addr .word v =
      pure (s.put PWR.VOSCR.addr (PWR.VOSCR.write (s.reg PWR.VOSCR.addr) v)) := by
  unfold State.store
  simp only [ha]
  rfl

/-- A word store to PWR_VOSCR writes it as its description says, and leaves VCORE. -/
theorem store_voscr {p : Profile Choice} (s : State) (addr : Addr) (v : Word)
    (ha : addr.toNat = PWR.VOSCR.addr) :
    Ensures p (s.store addr .word v) fun d =>
      d.reg PWR.VOSCR.addr = PWR.VOSCR.write (s.reg PWR.VOSCR.addr) v ∧ d.vcore = s.vcore := by
  rw [store_voscr_eq s addr v ha]
  exact Ensures.pure ⟨by simp [put_reg], rfl⟩

/-- A word load of PWR_VOSSR reads what `readReg` computes and changes nothing. -/
theorem load_vossr {p : Profile Choice} (s : State) (addr : Addr)
    (ha : addr.toNat = PWR.VOSSR.addr) :
    Ensures p (s.load addr .word) fun (w, d) => w = s.readReg PWR.VOSSR.addr ∧ d = s := by
  have hreg : register? PWR.VOSSR.addr = some (pwr, PWR.VOSSR) := by rfl
  have hloc : Gpio.locate PWR.VOSSR.addr = none := by decide
  have hu : Usart.locate PWR.VOSSR.addr = none := by decide
  have htim : Tim.locate PWR.VOSSR.addr = none := by decide
  have hadc : Adc.locate PWR.VOSSR.addr = none := by decide
  have hdac : Dac.locate PWR.VOSSR.addr = none := by decide
  have hcom : (Adc.common ≤ PWR.VOSSR.addr && PWR.VOSSR.addr < Adc.common + 0x100) = false := by
    decide
  have hfl : inFlash PWR.VOSSR.addr .word = false := by decide
  have hsr : inSram PWR.VOSSR.addr .word = false := by decide
  dsimp only [State.load]
  rw [ha]
  simp only [hreg, hloc, hu, htim, hdac, hadc, hcom, hfl, hsr, Bool.false_eq_true, ite_false]
  repeat' (first | exact Ensures.stuck | split)
  all_goals first
    | exact Ensures.pure ⟨rfl, rfl⟩
    | (exfalso; rename_i h; revert h; decide)

/-- What a step of the platform keeps: every register outside the peripherals' blocks but
RCC_CR and RCC_CFGR1, and VCORE unless it moves to what PWR_VOSCR selects. -/
def Settles (s d : State) : Prop :=
  (∀ b, ¬ inPeriph b → b ≠ RCC.CR.addr → b ≠ RCC.CFGR1.addr → d.reg b = s.reg b) ∧
    (d.vcore = s.vcore ∨ d.vcore = s.vos)

theorem getD_mem {α : Type} (l : List α) (i : Nat) (d : α) : l.getD i d ∈ l ∨ l.getD i d = d := by
  induction l generalizing i with
  | nil => exact Or.inr rfl
  | cons x xs ih =>
    cases i with
    | zero => exact Or.inl (List.mem_cons_self ..)
    | succ i => rcases ih i with h | h
                · exact Or.inl (List.mem_cons_of_mem _ h)
                · exact Or.inr h

theorem settling_ensures {p : Profile Choice} (s : State) :
    ∀ t ∈ s.settling, Ensures p t (Settles s) := by
  intro t ht
  simp only [settling, List.mem_append] at ht
  rcases ht with ht | ht
  rotate_left
  · exact (dacSettling_keeps t ht).mono fun _ h => ⟨fun b hb _ _ => h.2 b hb, Or.inl h.vcore⟩
  rcases ht with ht | ht
  rotate_left
  · exact (adcSettling_keeps t ht).mono fun _ h => ⟨fun b hb _ _ => h.2 b hb, Or.inl h.vcore⟩
  rcases ht with ht | ht
  rotate_left
  · exact (timSettling_keeps .eight t ht).mono fun _ h => ⟨fun b hb _ _ => h.2 b hb, Or.inl h.vcore⟩
  rcases ht with ht | ht
  rotate_left
  · exact (timSettling_keeps .one t ht).mono fun _ h => ⟨fun b hb _ _ => h.2 b hb, Or.inl h.vcore⟩
  rcases ht with ht | ht
  rotate_left
  · obtain ⟨i, hi, ht⟩ := List.mem_flatMap.mp ht
    exact (usartSettling_keeps hi t ht).mono fun _ h => ⟨fun b hb _ _ => h.2 b hb, Or.inl h.vcore⟩
  rcases ht with (((((h | h) | h) | h) | h) | h) | h
  all_goals
    repeat' (first | (split at h) | (simp only [List.mem_cons, List.not_mem_nil, or_false] at h))
  all_goals subst h
  all_goals first
    | exact Ensures.stuck
    | (apply Ensures.pure; unfold Settles
       refine ⟨fun b _ h1 h2 => ?_, ?_⟩
       · simp [h1, h2]
       · simp)

theorem step_ensures {p : Profile Choice} (s : State) : Ensures p s.step (Settles s) := by
  dsimp only [State.step, Tree.bind_eq, DevTree.any]
  split
  · exact Ensures.stuck
  · apply Ensures.any
    intro i _
    show Ensures p (s.settling.getD i (pure s)) _
    rcases getD_mem s.settling i (pure s) with h | h
    · exact settling_ensures s _ h
    · rw [h]; exact Ensures.ret ⟨fun _ _ _ _ => rfl, Or.inl rfl⟩

end State
end Stm32h5

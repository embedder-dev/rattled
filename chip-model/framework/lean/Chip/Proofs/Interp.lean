module

public import Chip.Theory.Theorems

/-! `InterpreterExact`: the oracle's answers reproduce every way a tree can end, and nothing
else. -/

@[expose] public section
namespace Chip

namespace DevTree
variable {C E α : Type}

theorem run_of_yields {p : Profile C} {t : DevTree C E α} {es : List E} {a : α}
    (h : t.Yields p es a) : ∃ o, t.run p o = some (es, a) := by
  induction h with
  | ret => exact ⟨[], rfl⟩
  | @any bound n k es a le _ ih =>
    obtain ⟨o, h⟩ := ih
    exact ⟨n :: o, by simp [run, le, h]⟩
  | @choice c b k es a ok _ ih =>
    obtain ⟨o, h⟩ := ih
    refine ⟨(if b then 1 else 0) :: o, ?_⟩
    cases b <;> simp_all [run]
  | emit _ ih =>
    obtain ⟨o, h⟩ := ih
    exact ⟨o, by simp [run, h]⟩

theorem yields_of_run {p : Profile C} :
    ∀ {t : DevTree C E α} {o : List Nat} {es : List E} {a : α},
      t.run p o = some (es, a) → t.Yields p es a
  | .ret _, _, _, _, h => by simp [run] at h; obtain ⟨rfl, rfl⟩ := h; exact .ret
  | .stuck _, _, _, _, h => by simp [run] at h
  | .ask (.any bound) k, n :: o, es, a, h => by
    simp only [run] at h
    split at h
    · exact .any (by assumption) (yields_of_run h)
    · cases h
  | .ask (.choice c) k, n :: o, es, a, h => by
    simp only [run] at h
    split at h
    · exact .choice (by assumption) (yields_of_run h)
    · cases h
  | .ask (.emit e) k, o, es, a, h => by
    simp only [run, Option.map_eq_some_iff] at h
    obtain ⟨⟨es', a'⟩, h1, h2⟩ := h
    simp only [Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    exact .emit (yields_of_run h1)
  | .ask (.any _) _, [], _, _, h => by simp [run] at h
  | .ask (.choice _) _, [], _, _, h => by simp [run] at h

theorem yields_iff_run {p : Profile C} {t : DevTree C E α} {es : List E} {a : α} :
    t.Yields p es a ↔ ∃ o, t.run p o = some (es, a) :=
  ⟨run_of_yields, fun ⟨_, h⟩ => yields_of_run h⟩

end DevTree

namespace Interp
variable {C E P R S : Type}

theorem next_of_step {cfg : Config C E P R S} {s t : State C R S} {l : Label E P}
    (h : machine cfg s l t) : ∃ a, next cfg s a = some (l, t) := by
  cases h with
  | start idle => exact ⟨.start, by simp [next, idle]⟩
  | commit done => exact ⟨.commit, by simp [next, done]⟩
  | @any bound n _ asks le => exact ⟨.answer [n], by simp [next, asks, le]⟩
  | @choice c b _ asks ok =>
    refine ⟨.answer [if b then 1 else 0], ?_⟩
    cases b <;> simp_all [next]
  | load asks clear answer =>
    obtain ⟨o, h⟩ := DevTree.run_of_yields answer
    exact ⟨.answer o, by simp [next, asks, clear, h]⟩
  | store asks clear answer =>
    obtain ⟨o, h⟩ := DevTree.run_of_yields answer
    exact ⟨.answer o, by simp [next, asks, clear, h]⟩
  | storeLate asks device late => exact ⟨.storeLate, by simp [next, asks, device, late]⟩
  | dmb asks => exact ⟨.answer [], by simp [next, asks]⟩
  | dsb asks empty => exact ⟨.answer [], by simp [next, asks, empty]⟩
  | land oldest answer =>
    obtain ⟨o, h⟩ := DevTree.run_of_yields answer
    exact ⟨.land o, by simp [next, oldest, h]⟩
  | unfence oldest => exact ⟨.unfence, by simp [next, oldest]⟩
  | platform step =>
    obtain ⟨o, h⟩ := DevTree.run_of_yields step
    exact ⟨.platform o, by simp [next, h]⟩
  | @input x _ _ step =>
    obtain ⟨o, h⟩ := DevTree.run_of_yields step
    exact ⟨.input x o, by simp [next, h]⟩

theorem step_of_next {cfg : Config C E P R S} {s t : State C R S} {l : Label E P} :
    ∀ {a : Action P}, next cfg s a = some (l, t) → machine cfg s l t
  | .start, h => by
    simp only [next] at h
    split at h
    · cases h; exact .start (by assumption)
    · cases h
  | .commit, h => by
    simp only [next] at h
    split at h
    · cases h; exact .commit (by assumption)
    · cases h
  | .answer o, h => by
    simp only [next] at h
    split at h
    · split at h
      · cases h; exact .any (by assumption) (by assumption)
      · cases h
    · split at h
      · cases h; exact .choice (by assumption) (by assumption)
      · cases h
    · split at h
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨⟨es, v, d⟩, h1, h2⟩ := h
        cases h2
        exact .load (by assumption) (by assumption) (DevTree.yields_of_run h1)
      · cases h
    · split at h
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨⟨es, d⟩, h1, h2⟩ := h
        cases h2
        exact .store (by assumption) (by assumption) (DevTree.yields_of_run h1)
      · cases h
    · cases h; exact .dmb (by assumption)
    · split at h
      · cases h; exact .dsb (by assumption) (by simpa using (by assumption : s.queue.isEmpty = true))
      · cases h
    · cases h
  | .storeLate, h => by
    simp only [next] at h
    split at h
    · split at h
      · cases h
        rename_i hb
        simp only [Bool.and_eq_true] at hb
        exact .storeLate (by assumption) hb.1 hb.2
      · cases h
    · cases h
  | .land o, h => by
    simp only [next] at h
    split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨es, d⟩, h1, h2⟩ := h
      cases h2
      exact .land (by assumption) (DevTree.yields_of_run h1)
    · cases h
  | .unfence, h => by
    simp only [next] at h
    split at h
    · cases h; exact .unfence (by assumption)
    · cases h
  | .platform o, h => by
    simp only [next, Option.map_eq_some_iff] at h
    obtain ⟨⟨es, d⟩, h1, h2⟩ := h
    cases h2
    exact .platform (DevTree.yields_of_run h1)
  | .input x o, h => by
    simp only [next, Option.map_eq_some_iff] at h
    obtain ⟨⟨es, d⟩, h1, h2⟩ := h
    cases h2
    exact .input (DevTree.yields_of_run h1)

/-- The state that a list of actions ends in is reachable. -/
theorem reachable_of_runAll {cfg : Config C E P R S} :
    ∀ {s t : State C R S} {as : List (Action P)}, runAll cfg s as = some t →
      (machine cfg).Reachable s t
  | _, _, [], h => by cases h; exact .start
  | _, _, _ :: _, h => by
    simp only [runAll, Option.bind_eq_some_iff] at h
    obtain ⟨⟨_, _⟩, hn, hr⟩ := h
    have r := reachable_of_runAll hr
    clear hr
    induction r with
    | start => exact .step .start (step_of_next hn)
    | step _ st ih => exact .step ih st

end Interp

theorem interpreterExact : Theorems.InterpreterExact :=
  fun _ _ _ _ _ _ _ _ _ => ⟨Interp.next_of_step, fun ⟨_, h⟩ => Interp.step_of_next h⟩

end Chip

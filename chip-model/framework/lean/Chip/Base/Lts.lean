-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Modified by Embedder, 2026: copied from x86-model/x86/lean/X86/Base/Lts.lean into namespace Chip,
-- with `Always.mono` and `Always.of_invariant`.
module

/-! Labelled transition systems and their runs. -/

@[expose] public section
namespace Chip

/-- A step relation. -/
abbrev Lts (Label State : Type) := State → Label → State → Prop

namespace Lts
variable {L σ : Type}

inductive Steps (S : Lts L σ) : σ → List L → σ → Prop
  | nil {s : σ} : Steps S s [] s
  | cons {s t u : σ} {l : L} {ls : List L} (step : S s l t) (rest : Steps S t ls u) :
      Steps S s (l :: ls) u

inductive Reachable (S : Lts L σ) (s : σ) : σ → Prop
  | start : Reachable S s s
  | step {t u : σ} {l : L} (before : Reachable S s t) (step : S t l u) : Reachable S s u

/-- Every state reached from `s` satisfies `P`. -/
def Always (S : Lts L σ) (s : σ) (P : σ → Prop) : Prop := ∀ t, S.Reachable s t → P t

/-- An infinite run. -/
structure Run (S : Lts L σ) where
  state : Nat → σ
  label : Nat → L
  step : ∀ t, S (state t) (label t) (state (t + 1))

/-- Every step of `S` is a step of `T`. -/
def Le (S T : Lts L σ) : Prop := ∀ s l t, S s l t → T s l t

theorem Reachable.mono {S T : Lts L σ} (le : S.Le T) {s t : σ} (h : S.Reachable s t) :
    T.Reachable s t := by
  induction h with
  | start => exact .start
  | step _ st ih => exact .step ih (le _ _ _ st)

theorem Steps.mono {S T : Lts L σ} (le : S.Le T) {s t : σ} {ls : List L} (h : S.Steps s ls t) :
    T.Steps s ls t := by
  induction h with
  | nil => exact .nil
  | cons st _ ih => exact .cons (le _ _ _ st) ih

/-- What holds on every state of a larger system holds on every state of a smaller one. -/
theorem Always.mono {S T : Lts L σ} (le : S.Le T) {s : σ} {P : σ → Prop} (h : T.Always s P) :
    S.Always s P := fun t r => h t (r.mono le)

/-- What an invariant implies holds on every state reached: the invariant holds at `s`, and every
step keeps it. -/
theorem Always.of_invariant {S : Lts L σ} {s : σ} {I P : σ → Prop} (start : I s)
    (step : ∀ t l u, I t → S t l u → I u) (implies : ∀ t, I t → P t) : S.Always s P := by
  intro t r
  apply implies
  induction r with
  | start => exact start
  | step _ st ih => exact step _ _ _ ih st

end Lts
end Chip

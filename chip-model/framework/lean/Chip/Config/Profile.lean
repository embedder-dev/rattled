module

/-! A profile says which choices a machine never, sometimes or always shows. A chip names its own
choices: each erratum, and each case that a manual leaves open, is one. A silicon revision is a
profile, and `Profile.union` covers several revisions at once. Shaped like
`x86-model/x86/lean/X86/Config/Profile.lean`. -/

@[expose] public section
namespace Chip

/-- How often a machine shows a choice where it could. -/
inductive Policy | never | may | always
  deriving DecidableEq, Repr

namespace Policy

def admits : Policy → (shown : Bool) → Bool
  | .never, shown => !shown
  | .may, _ => true
  | .always, shown => shown

/-- The policy that admits what either admits. -/
def join : Policy → Policy → Policy
  | .never, .never => .never
  | .always, .always => .always
  | _, _ => .may

theorem admits_join_left (x y : Policy) (b : Bool) (h : x.admits b = true) :
    (x.join y).admits b = true := by
  cases x <;> cases y <;> cases b <;> simp_all [admits, join]

theorem admits_join_right (x y : Policy) (b : Bool) (h : y.admits b = true) :
    (x.join y).admits b = true := by
  cases x <;> cases y <;> cases b <;> simp_all [admits, join]

end Policy

/-- When a machine shows each of the choices `C`. -/
abbrev Profile (C : Type) := C → Policy

namespace Profile
variable {C : Type}

abbrev allows (p : Profile C) (c : C) : Bool := (p c).admits true

/-- No choice is shown: the chip as its manual describes it. -/
def strict : Profile C := fun _ => .never

/-- Every choice may show. -/
def all : Profile C := fun _ => .may

/-- Shows what either profile shows: a machine that may be either revision. -/
def union (p q : Profile C) : Profile C := fun c => (p c).join (q c)

/-- `q` admits every answer that `p` admits. -/
def Le (p q : Profile C) : Prop := ∀ c shown, (p c).admits shown = true → (q c).admits shown = true

theorem Le.refl (p : Profile C) : p.Le p := fun _ _ h => h

theorem Le.trans {p q r : Profile C} (a : p.Le q) (b : q.Le r) : p.Le r :=
  fun c s h => b c s (a c s h)

theorem le_union_left (p q : Profile C) : p.Le (p.union q) :=
  fun _ _ h => Policy.admits_join_left _ _ _ h

theorem le_union_right (p q : Profile C) : q.Le (p.union q) :=
  fun _ _ h => Policy.admits_join_right _ _ _ h

theorem le_all (p : Profile C) : p.Le all := by
  intro _ _ _; simp [all, Policy.admits]

/-- The union of a list of profiles, `strict` if it is empty. -/
def unionAll : List (Profile C) → Profile C
  | [] => strict
  | p :: ps => p.union (unionAll ps)

theorem le_unionAll {ps : List (Profile C)} {p : Profile C} (m : p ∈ ps) : p.Le (unionAll ps) := by
  induction ps with
  | nil => cases m
  | cons q qs ih =>
    cases m with
    | head => exact le_union_left _ _
    | tail _ m => exact (ih m).trans (le_union_right _ _)

end Profile

/-- How a profile is known. `manual`: from the vendor's documents (reference manual and errata
sheet) alone. `measured`: also checked on a chip of that revision by the validation records. -/
inductive Evidence | manual | measured
  deriving DecidableEq, Repr

end Chip

module

public import Chip.Machine.Device

/-! A rule per tree shape for showing that every way a device's tree can end has some property,
so a proof about a platform follows the platform's code branch by branch. -/

@[expose] public section
namespace Chip.DevTree
variable {C E α β : Type}

/-- Every result that `t` yields under `p` satisfies `Q`. -/
def Ensures (p : Profile C) (t : DevTree C E α) (Q : α → Prop) : Prop :=
  ∀ es a, t.Yields p es a → Q a

namespace Ensures
variable {p : Profile C} {Q : α → Prop}

theorem ret {a : α} (h : Q a) : Ensures p (.ret a : DevTree C E α) Q := by
  intro _ _ y; cases y; exact h

theorem pure {a : α} (h : Q a) : Ensures p (Pure.pure a : DevTree C E α) Q := ret h

theorem stuck {w : Unmodelled} : Ensures p (.stuck w : DevTree C E α) Q := by
  intro _ _ y; cases y

theorem any {bound : Nat} {k : Nat → DevTree C E α} (h : ∀ n, n ≤ bound → Ensures p (k n) Q) :
    Ensures p (.ask (S := devSig C E) (.any bound) k) Q := by
  intro _ _ y; cases y with | any le rest => exact h _ le _ _ rest

theorem choice {c : C} {k : Bool → DevTree C E α}
    (h : ∀ b, (p c).admits b = true → Ensures p (k b) Q) :
    Ensures p (.ask (S := devSig C E) (.choice c) k) Q := by
  intro _ _ y; cases y with | choice ok rest => exact h _ ok _ _ rest

theorem emit {e : E} {k : Unit → DevTree C E α} (h : Ensures p (k ()) Q) :
    Ensures p (.ask (S := devSig C E) (.emit e) k) Q := by
  intro _ _ y; cases y with | emit rest => exact h _ _ rest

theorem mono {t : DevTree C E α} {Q' : α → Prop} (h : Ensures p t Q) (w : ∀ a, Q a → Q' a) :
    Ensures p t Q' := fun es a y => w a (h es a y)

theorem bind {t : DevTree C E α} {f : α → DevTree C E β} {Q : β → Prop}
    (h : Ensures p t fun a => Ensures p (f a) Q) : Ensures p (t.bind f) Q := by
  induction t with
  | ret a => exact h _ _ .ret
  | stuck => exact stuck
  | ask q k ih =>
    cases q with
    | any bound => exact any fun n le => ih n fun es a y => h es a (.any le y)
    | choice c => exact choice fun b ok => ih b fun es a y => h es a (.choice ok y)
    | emit e => exact emit (ih () fun es a y => h (e :: es) a (.emit y))

theorem bind' {t : DevTree C E α} {f : α → DevTree C E β} {Q : β → Prop}
    (h : Ensures p t fun a => Ensures p (f a) Q) : Ensures p (t >>= f) Q := bind h

/-- Holds whatever the profile answers. -/
theorem of_all {t : DevTree C E α} (h : ∀ q : Profile C, Ensures q t Q) : Ensures p t Q := h p

end Ensures
end Chip.DevTree

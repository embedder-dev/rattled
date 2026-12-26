module

/-! Trees of requests. A computation asks the rest of the machine one question per step, with one
subtree for each answer; a leaf returns a value or is stuck, where the model stops describing the
chip. Cores and devices ask different questions (`Sig`), and share the monad and its lemmas. As in
`x86-model/x86/lean/X86/Machine/Prog.lean`, these are finite interaction trees. -/

@[expose] public section
namespace Chip

/-- What the model leaves out at a stuck state. -/
inductive Unmodelled
  /-- An encoding the decoder does not know, or an instruction left out of the model. -/
  | instruction
  /-- An address that no region or peripheral answers, or a reserved one. -/
  | address
  /-- A register, field value or access width that the peripheral model leaves out. -/
  | register
  /-- A feature outside the claim, such as floating point or the Secure state. -/
  | feature
  /-- An access to a peripheral whose clock is off. -/
  | unclocked
  /-- A case the manual calls UNPREDICTABLE or leaves undefined. -/
  | unpredictable
  deriving DecidableEq, Repr

/-- A set of questions and the type of each answer. -/
structure Sig where
  Q : Type
  A : Q → Type

inductive Tree (S : Sig) (α : Type)
  | ret (a : α)
  | stuck (why : Unmodelled)
  | ask (q : S.Q) (k : S.A q → Tree S α)

namespace Tree
variable {S : Sig} {α β γ : Type}

def bind : Tree S α → (α → Tree S β) → Tree S β
  | .ret a, f => f a
  | .stuck w, _ => .stuck w
  | .ask q k, f => .ask q fun a => bind (k a) f

instance : Monad (Tree S) where
  pure := .ret
  bind := bind

def request (q : S.Q) : Tree S (S.A q) := .ask q .ret

@[simp] theorem pure_eq (a : α) : (pure a : Tree S α) = .ret a := rfl
@[simp] theorem bind_eq (t : Tree S α) (f : α → Tree S β) : t >>= f = t.bind f := rfl
@[simp] theorem ret_bind (a : α) (f : α → Tree S β) : (Tree.ret a).bind f = f a := rfl
@[simp] theorem stuck_bind (w : Unmodelled) (f : α → Tree S β) :
    (Tree.stuck w : Tree S α).bind f = .stuck w := rfl
@[simp] theorem ask_bind (q : S.Q) (k : S.A q → Tree S α) (f : α → Tree S β) :
    (Tree.ask q k).bind f = .ask q fun a => (k a).bind f := rfl

theorem bind_ret (t : Tree S α) : t.bind .ret = t := by
  induction t with
  | ret => rfl
  | stuck => rfl
  | ask q k ih => simp only [ask_bind]; exact congrArg _ (funext ih)

theorem bind_assoc (t : Tree S α) (f : α → Tree S β) (g : β → Tree S γ) :
    (t.bind f).bind g = t.bind fun a => (f a).bind g := by
  induction t with
  | ret => rfl
  | stuck => rfl
  | ask q k ih => simp only [ask_bind]; exact congrArg _ (funext ih)

/-- `small` describes the chip as `large` does wherever it is not stuck: modelling more only
replaces stuck leaves. -/
inductive Extends : Tree S α → Tree S α → Prop
  | stuck {w : Unmodelled} {t : Tree S α} : Extends (.stuck w) t
  | ret {a : α} : Extends (.ret a) (.ret a)
  | ask {q : S.Q} {k k' : S.A q → Tree S α} (h : ∀ a, Extends (k a) (k' a)) :
      Extends (.ask q k) (.ask q k')

theorem Extends.refl : (t : Tree S α) → Extends t t
  | .ret _ => .ret
  | .stuck _ => .stuck
  | .ask _ k => .ask fun a => Extends.refl (k a)

theorem Extends.bind {t t' : Tree S α} {f f' : α → Tree S β} (h : Extends t t')
    (hf : ∀ a, Extends (f a) (f' a)) : Extends (t.bind f) (t'.bind f') := by
  induction h with
  | stuck => exact .stuck
  | ret => exact hf _
  | ask _ ih => exact .ask ih

end Tree
end Chip

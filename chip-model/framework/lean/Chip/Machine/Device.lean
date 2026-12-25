module

public import Chip.Config.Profile
public import Chip.Machine.Request

/-! The bus-device interface, shared with the MIR semantics (WS1): a platform answers loads and
stores, takes steps of its own, drives interrupt lines and takes events from outside the chip.
Every answer is a tree that the profile resolves, so one peripheral model serves a MIR volatile
access and an instruction's load alike. -/

@[expose] public section
namespace Chip

namespace DevTree
variable {C E α : Type}

/-- `t` can end with `a`, showing the events `es`, when the profile answers its choices. -/
inductive Yields (p : Profile C) : DevTree C E α → List E → α → Prop
  | ret {a : α} : Yields p (.ret a) [] a
  | any {bound n : Nat} {k : Nat → DevTree C E α} {es : List E} {a : α} (le : n ≤ bound)
      (rest : Yields p (k n) es a) : Yields p (.ask (S := devSig C E) (.any bound) k) es a
  | choice {c : C} {b : Bool} {k : Bool → DevTree C E α} {es : List E} {a : α}
      (ok : (p c).admits b = true) (rest : Yields p (k b) es a) :
      Yields p (.ask (S := devSig C E) (.choice c) k) es a
  | emit {e : E} {k : Unit → DevTree C E α} {es : List E} {a : α} (rest : Yields p (k ()) es a) :
      Yields p (.ask (S := devSig C E) (.emit e) k) (e :: es) a

theorem Yields.mono {p q : Profile C} (le : p.Le q) {t : DevTree C E α} {es : List E} {a : α}
    (h : Yields p t es a) : Yields q t es a := by
  induction h with
  | ret => exact .ret
  | any l _ ih => exact .any l ih
  | choice ok _ ih => exact .choice (le _ _ ok) ih
  | emit _ ih => exact .emit ih

/-- No answer that the profile admits leads `t` to a stuck leaf. -/
inductive Total (p : Profile C) : DevTree C E α → Prop
  | ret {a : α} : Total p (.ret a)
  | any {bound : Nat} {k : Nat → DevTree C E α} (h : ∀ n, n ≤ bound → Total p (k n)) :
      Total p (.ask (S := devSig C E) (.any bound) k)
  | choice {c : C} {k : Bool → DevTree C E α}
      (h : ∀ b, (p c).admits b = true → Total p (k b)) :
      Total p (.ask (S := devSig C E) (.choice c) k)
  | emit {e : E} {k : Unit → DevTree C E α} (h : Total p (k ())) :
      Total p (.ask (S := devSig C E) (.emit e) k)

/-- Where `small` is total, it ends as `large` does. -/
theorem Yields.of_extends {p : Profile C} {small large : DevTree C E α} {es : List E} {a : α}
    (ext : Tree.Extends small large) (tot : Total p small) (h : Yields p large es a) :
    Yields p small es a := by
  induction h generalizing small with
  | ret => cases ext with
    | stuck => cases tot
    | ret => exact .ret
  | any l _ ih => cases ext with
    | stuck => cases tot
    | ask e => cases tot with | any t => exact .any l (ih (e _) (t _ l))
  | choice ok _ ih => cases ext with
    | stuck => cases tot
    | ask e => cases tot with | choice t => exact .choice ok (ih (e _) (t _ ok))
  | emit _ ih => cases ext with
    | stuck => cases tot
    | ask e => cases tot with | emit t => exact .emit (ih (e _) t)

/-- What `small` yields, `large` yields too. -/
theorem Yields.to_extends {p : Profile C} {small large : DevTree C E α} {es : List E} {a : α}
    (ext : Tree.Extends small large) (h : Yields p small es a) : Yields p large es a := by
  induction h generalizing large with
  | ret => cases ext with | ret => exact .ret
  | any l _ ih => cases ext with | ask e => exact .any l (ih (e _))
  | choice ok _ ih => cases ext with | ask e => exact .choice ok (ih (e _))
  | emit _ ih => cases ext with | ask e => exact .emit (ih (e _))

end DevTree

/-- Everything on the bus outside the core, with state `S`: memories and peripherals, which see one
another's state (a clock gate in RCC decides whether a USART answers). `C` names the choices, `E`
the events shown outside the chip, and `P` the events that come in from outside. -/
structure Platform (C E P S : Type) where
  load : S → Addr → Size → DevTree C E (Word × S)
  store : S → Addr → Size → Word → DevTree C E S
  /-- One step of the platform's own: a counter, a conversion ending, a byte leaving a shift
  register. A tree that can return the state unchanged also lets the step do nothing. -/
  step : S → DevTree C E S
  /-- The level of each interrupt line. -/
  irq : S → Nat → Bool
  input : S → P → DevTree C E S
  /-- Whether a store to the address may land after later instructions (device memory). -/
  device : Addr → Bool
  /-- The peripheral that an address belongs to. Accesses to one peripheral stay in order. -/
  block : Addr → Nat

namespace Platform
variable {C E P S : Type}

/-- `small` describes the platform as `large` does wherever it is not stuck. -/
structure Extends (small large : Platform C E P S) : Prop where
  load : ∀ s a z, Tree.Extends (small.load s a z) (large.load s a z)
  store : ∀ s a z v, Tree.Extends (small.store s a z v) (large.store s a z v)
  step : ∀ s, Tree.Extends (small.step s) (large.step s)
  irq : small.irq = large.irq
  input : ∀ s x, Tree.Extends (small.input s x) (large.input s x)
  device : small.device = large.device
  block : small.block = large.block

end Platform
end Chip

module

public import Chip.Base.Word
public import Chip.Machine.Tree

/-! The questions that a core and a device may ask. A core asks the bus to load and store, and a
device answers through a tree of its own, which may branch on a number, on a choice of the profile,
or show an event to the outside world. -/

@[expose] public section
namespace Chip

/-- Barriers, as far as the bus sees them. -/
inductive Barrier
  /-- Later accesses wait for earlier ones (DMB). -/
  | memory
  /-- The instruction waits until earlier accesses are done (DSB). -/
  | sync
  deriving DecidableEq, Repr

/-- What a core may ask. -/
inductive CoreReq (C : Type)
  /-- Any number up to `bound`. -/
  | any (bound : Nat)
  /-- Whether to behave as the choice describes. The profile says which answers it admits. -/
  | choice (c : C)
  | load (a : Addr) (s : Size)
  | store (a : Addr) (s : Size) (v : Word)
  | barrier (b : Barrier)

def CoreReq.Ans {C : Type} : CoreReq C → Type
  | .any _ => Nat
  | .choice _ => Bool
  | .load _ _ => Word
  | .store _ _ _ | .barrier _ => Unit

abbrev coreSig (C : Type) : Sig := ⟨CoreReq C, CoreReq.Ans⟩

/-- A computation of the core. -/
abbrev CoreTree (C α : Type) := Tree (coreSig C) α

/-- What a device may ask while it answers an access or takes a step of its own. -/
inductive DevReq (C E : Type)
  | any (bound : Nat)
  | choice (c : C)
  /-- Show an event outside the chip: a pin level, a byte sent, a PWM output switched off. -/
  | emit (e : E)

def DevReq.Ans {C E : Type} : DevReq C E → Type
  | .any _ => Nat
  | .choice _ => Bool
  | .emit _ => Unit

abbrev devSig (C E : Type) : Sig := ⟨DevReq C E, DevReq.Ans⟩

/-- A computation of a device. -/
abbrev DevTree (C E α : Type) := Tree (devSig C E) α

namespace CoreTree
variable {C α : Type}
def any (bound : Nat) : CoreTree C Nat := Tree.ask (S := coreSig C) (CoreReq.any bound) .ret
def shows (c : C) : CoreTree C Bool := Tree.ask (S := coreSig C) (CoreReq.choice c) .ret
def load (a : Addr) (s : Size) : CoreTree C Word := Tree.ask (S := coreSig C) (CoreReq.load a s) .ret
def store (a : Addr) (s : Size) (v : Word) : CoreTree C Unit :=
  Tree.ask (S := coreSig C) (CoreReq.store a s v) .ret
def barrier (b : Barrier) : CoreTree C Unit := Tree.ask (S := coreSig C) (CoreReq.barrier b) .ret
end CoreTree

namespace DevTree
variable {C E α : Type}
def any (bound : Nat) : DevTree C E Nat := Tree.ask (S := devSig C E) (DevReq.any bound) .ret
def shows (c : C) : DevTree C E Bool := Tree.ask (S := devSig C E) (DevReq.choice c) .ret
def emit (e : E) : DevTree C E Unit := Tree.ask (S := devSig C E) (DevReq.emit e) .ret
/-- One of the given results, picked by the machine. -/
def oneOf (a : α) (as : List α) : DevTree C E α := do
  let i ← any as.length
  pure ((a :: as).getD i a)
end DevTree

end Chip

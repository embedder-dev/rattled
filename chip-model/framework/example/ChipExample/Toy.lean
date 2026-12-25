module

public import Chip

/-! A toy chip with one data register and an erratum that revision A shows and revision B does
not: a store may write one more than asked. The core stores 5 and reads it back. -/

@[expose] public section
namespace ChipExample
open Chip

inductive Choice
  /-- Revision A's erratum: a store to DATA may write one more than asked. -/
  | storeGlitch
  /-- A store may land after later instructions. -/
  | late
  deriving DecidableEq

def data : Addr := 0x4000_0000

def platform : Platform Choice Empty Empty Word where
  load s a _ := if a = data then pure (s, s) else .stuck .address
  store _ a _ v := if a = data then do
      let glitch ← DevTree.shows .storeGlitch
      pure (if glitch then v + 1 else v)
    else .stuck .address
  step s := pure s
  irq _ _ := false
  input _ x := nomatch x
  device a := a = data
  block _ := 0

/-- Registers: the value read back, once the program has run. -/
def core : Core Choice (Option Word) where
  cycle r _ := match r with
    | none => do
      CoreTree.store data .word 5
      let v ← CoreTree.load data .word
      pure (some v)
    | some v => pure (some v)

def revA : Profile Choice := fun _ => .may
def revB : Profile Choice
  | .storeGlitch => .never
  | .late => .may

def config (p : Profile Choice) : Config Choice Empty Empty (Option Word) Word :=
  { core, platform, profile := p, lateWrite := .late }

def start : State Choice (Option Word) Word := { regs := none, run := none, dev := 0, queue := [] }

/-- Revision B writes what it is asked. -/
theorem revB_store {s v d : Word} {es : List Empty}
    (h : (platform.store s data .word v).Yields revB es d) : d = v := by
  have h' : DevTree.Yields revB (Tree.ask (S := devSig Choice Empty) (DevReq.choice .storeGlitch)
      fun (g : Bool) => Tree.ret (if g then v + 1 else v)) es d := h
  cases h' with
  | @choice _ b _ _ _ ok rest => cases rest; cases b <;> simp_all [revB, Policy.admits]

/-- Revision A may write one more. -/
theorem revA_store_glitch (s v : Word) :
    (platform.store s data .word v).Yields revA [] (v + 1) := by
  exact .choice (b := true) rfl .ret

/-- Whatever holds on every run of the machine that may be either revision holds on each. -/
theorem union_covers_each (inv : State Choice (Option Word) Word → Prop)
    (h : (machine (config (Profile.unionAll [revA, revB]))).Always start inv) :
    (machine (config revA)).Always start inv ∧ (machine (config revB)).Always start inv :=
  ⟨unionCovers _ _ _ _ _ (config revA) [revA, revB] start inv h revA (by simp),
   unionCovers _ _ _ _ _ (config revA) [revA, revB] start inv h revB (by simp)⟩

/-- On revision A, the interpreter can run the program and read back 6. -/
example : (Interp.next (config revA) start .start).bind (fun (_, s) =>
    (Interp.next (config revA) s (.answer [1])).bind fun (_, s) =>
    (Interp.next (config revA) s (.answer [])).bind fun (_, s) =>
    (Interp.next (config revA) s .commit).map (·.2.regs)) = some (some 6) := by
  decide

end ChipExample

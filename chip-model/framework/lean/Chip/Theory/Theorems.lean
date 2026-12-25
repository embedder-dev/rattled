module

public import Chip.Exec.Interp

/-! The top-level statements. Each holds for every chip built on the framework: every core,
platform and profile. Each is proved in `Proofs`, under its name with a lower-case first letter. -/

@[expose] public section
namespace Chip.Theorems

/-- A larger profile only adds steps. -/
def ProfileMonotone : Prop :=
  ∀ (C E P R S : Type) (cfg : Config C E P R S) (q : Profile C), cfg.profile.Le q →
    (machine cfg).Le (machine { cfg with profile := q })

/-- What holds on every state of the machine whose profile is the union of several revisions'
holds on each revision's machine. -/
def UnionCovers : Prop :=
  ∀ (C E P R S : Type) (cfg : Config C E P R S) (revisions : List (Profile C))
    (s : State C R S) (inv : State C R S → Prop),
    (machine { cfg with profile := Profile.unionAll revisions }).Always s inv →
    ∀ p ∈ revisions, (machine { cfg with profile := p }).Always s inv

/-- Modelling more never breaks a proof that the machine is never stuck: if the machine with the
smaller core and platform is never stuck from `s`, it follows every run of the larger one, through
states equal but for instructions that the smaller one has not finished. -/
def SubsetMonotone : Prop :=
  ∀ (C E P R S : Type) (small large : Config C E P R S),
    small.profile = large.profile → small.lateWrite = large.lateWrite →
    small.core.Extends large.core → small.platform.Extends large.platform →
    ∀ (s : State C R S), (machine small).Always s (Machine.Live small) →
    ∀ (ls : List (Label E P)) (t : State C R S), (machine large).Steps s ls t →
      ∃ t', (machine small).Steps s ls t' ∧ State.Extends t' t

/-- The interpreter takes exactly the steps of the machine. -/
def InterpreterExact : Prop :=
  ∀ (C E P R S : Type) (cfg : Config C E P R S) (s t : State C R S) (l : Label E P),
    machine cfg s l t ↔ ∃ a, Interp.next cfg s a = some (l, t)

end Chip.Theorems

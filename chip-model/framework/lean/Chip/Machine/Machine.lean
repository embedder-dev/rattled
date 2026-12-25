module

public import Chip.Base.Lts
public import Chip.Machine.Device

/-! A machine: one core running trees of requests, and a platform that answers them. A step
starts an instruction, answers one request, finishes an instruction, lets a late write land, or
is a step of the platform or an event from outside. Steps of the platform can come between any two
requests of an instruction, so a peripheral may change between two loads of one instruction.

A store to device memory may land after later instructions (`Config.lateWrite`), until a barrier:
DMB keeps later accesses behind it, DSB waits until every write has landed. Accesses to one
peripheral stay in order. -/

@[expose] public section
namespace Chip

/-- A core with registers `R`: from the registers and the levels of the interrupt lines, the tree
of one instruction, or of entering an exception. Its leaves are the new registers. -/
structure Core (C R : Type) where
  cycle : R → (Nat → Bool) → CoreTree C R

/-- `small` runs as `large` does wherever it is not stuck. -/
def Core.Extends {C R : Type} (small large : Core C R) : Prop :=
  ∀ r irq, Tree.Extends (small.cycle r irq) (large.cycle r irq)

/-- What is fixed when a machine starts. -/
structure Config (C E P R S : Type) where
  core : Core C R
  platform : Platform C E P S
  profile : Profile C
  /-- The choice that lets a store to device memory land after later instructions. -/
  lateWrite : C

/-- An entry of the queue of writes that have not landed. -/
inductive Pending
  | write (a : Addr) (z : Size) (v : Word)
  /-- A DMB: what comes after waits for what came before. -/
  | fence
  deriving DecidableEq, Repr

/-- Whether an access to `a` may go ahead of the queue: no DMB is waiting, and no write to the
same peripheral. -/
def Pending.clear (block : Addr → Nat) (q : List Pending) (a : Addr) : Bool :=
  q.all fun
    | .fence => false
    | .write b _ _ => block b != block a

structure State (C R S : Type) where
  regs : R
  /-- The rest of the instruction that the core is running, if any. -/
  run : Option (CoreTree C R)
  dev : S
  /-- Writes that have not landed yet, oldest first. -/
  queue : List Pending

/-- What a step shows: an event that came in, and the events that went out. -/
structure Label (E P : Type) where
  input : Option P := none
  out : List E := []

namespace Machine
variable {C E P R S : Type}

/-- Every step rule. -/
inductive Step (cfg : Config C E P R S) : State C R S → Label E P → State C R S → Prop
  | start {s : State C R S} (idle : s.run = none) :
      Step cfg s {} { s with run := some (cfg.core.cycle s.regs (cfg.platform.irq s.dev)) }
  | commit {s : State C R S} {r : R} (done : s.run = some (.ret r)) :
      Step cfg s {} { s with regs := r, run := none }
  | any {s : State C R S} {bound n : Nat} {k : Nat → CoreTree C R}
      (asks : s.run = some (.ask (S := coreSig C) (.any bound) k)) (le : n ≤ bound) :
      Step cfg s {} { s with run := some (k n) }
  | choice {s : State C R S} {c : C} {b : Bool} {k : Bool → CoreTree C R}
      (asks : s.run = some (.ask (S := coreSig C) (.choice c) k))
      (ok : (cfg.profile c).admits b = true) :
      Step cfg s {} { s with run := some (k b) }
  | load {s : State C R S} {a : Addr} {z : Size} {k : Word → CoreTree C R} {es : List E}
      {v : Word} {d : S} (asks : s.run = some (.ask (S := coreSig C) (.load a z) k))
      (clear : Pending.clear cfg.platform.block s.queue a = true)
      (answer : (cfg.platform.load s.dev a z).Yields cfg.profile es (v, d)) :
      Step cfg s { out := es } { s with run := some (k v), dev := d }
  | store {s : State C R S} {a : Addr} {z : Size} {v : Word} {k : Unit → CoreTree C R}
      {es : List E} {d : S} (asks : s.run = some (.ask (S := coreSig C) (.store a z v) k))
      (clear : Pending.clear cfg.platform.block s.queue a = true)
      (answer : (cfg.platform.store s.dev a z v).Yields cfg.profile es d) :
      Step cfg s { out := es } { s with run := some (k ()), dev := d }
  /-- A store to device memory joins the queue and lands later. -/
  | storeLate {s : State C R S} {a : Addr} {z : Size} {v : Word} {k : Unit → CoreTree C R}
      (asks : s.run = some (.ask (S := coreSig C) (.store a z v) k))
      (device : cfg.platform.device a = true) (late : cfg.profile.allows cfg.lateWrite = true) :
      Step cfg s {} { s with run := some (k ()), queue := s.queue ++ [.write a z v] }
  | dmb {s : State C R S} {k : Unit → CoreTree C R}
      (asks : s.run = some (.ask (S := coreSig C) (.barrier .memory) k)) :
      Step cfg s {}
        { s with run := some (k ()), queue := (if s.queue.isEmpty then [] else s.queue ++ [.fence]) }
  | dsb {s : State C R S} {k : Unit → CoreTree C R}
      (asks : s.run = some (.ask (S := coreSig C) (.barrier .sync) k)) (empty : s.queue = []) :
      Step cfg s {} { s with run := some (k ()) }
  /-- The oldest write lands. -/
  | land {s : State C R S} {a : Addr} {z : Size} {v : Word} {rest : List Pending} {es : List E}
      {d : S} (oldest : s.queue = .write a z v :: rest)
      (answer : (cfg.platform.store s.dev a z v).Yields cfg.profile es d) :
      Step cfg s { out := es } { s with dev := d, queue := rest }
  | unfence {s : State C R S} {rest : List Pending} (oldest : s.queue = .fence :: rest) :
      Step cfg s {} { s with queue := rest }
  | platform {s : State C R S} {es : List E} {d : S}
      (step : (cfg.platform.step s.dev).Yields cfg.profile es d) :
      Step cfg s { out := es } { s with dev := d }
  | input {s : State C R S} {x : P} {es : List E} {d : S}
      (step : (cfg.platform.input s.dev x).Yields cfg.profile es d) :
      Step cfg s { input := some x, out := es } { s with dev := d }

end Machine

def machine {C E P R S : Type} (cfg : Config C E P R S) : Lts (Label E P) (State C R S) :=
  Machine.Step cfg

namespace Machine
variable {C E P R S : Type}

/-- Nothing at `s` is stuck: not the instruction, not the platform's answer to its request or to
the oldest write, not a step of the platform's own, and not an event from outside. -/
structure Live (cfg : Config C E P R S) (s : State C R S) : Prop where
  run : ∀ w, s.run ≠ some (.stuck w)
  load : ∀ a z k, s.run = some (.ask (S := coreSig C) (.load a z) k) →
    (cfg.platform.load s.dev a z).Total cfg.profile
  store : ∀ a z v k, s.run = some (.ask (S := coreSig C) (.store a z v) k) →
    (cfg.platform.store s.dev a z v).Total cfg.profile
  land : ∀ a z v rest, s.queue = .write a z v :: rest →
    (cfg.platform.store s.dev a z v).Total cfg.profile
  platform : (cfg.platform.step s.dev).Total cfg.profile
  input : ∀ x, (cfg.platform.input s.dev x).Total cfg.profile

end Machine

/-- Equal but for the rest of the instruction, where `small` may be stuck sooner. -/
structure State.Extends {C R S : Type} (small large : State C R S) : Prop where
  regs : small.regs = large.regs
  dev : small.dev = large.dev
  queue : small.queue = large.queue
  run : (small.run = none ∧ large.run = none) ∨
    ∃ t t', small.run = some t ∧ large.run = some t' ∧ Tree.Extends t t'

end Chip

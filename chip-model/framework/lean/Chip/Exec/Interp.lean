module

public import Chip.Machine.Machine

/-! An interpreter that takes exactly the steps of the machine (`Theorems.InterpreterExact`). The
machine's choices come from an oracle: which rule to apply, and a list of numbers that answers the
requests of a tree in order (a number for `any`, 0 or 1 for a choice). -/

@[expose] public section
namespace Chip

namespace DevTree
variable {C E α : Type}

/-- Run a tree on the answers `o`, refusing an answer that the bound or the profile forbids. -/
def run (p : Profile C) : DevTree C E α → List Nat → Option (List E × α)
  | .ret a, _ => some ([], a)
  | .stuck _, _ => none
  | .ask (.any bound) k, n :: o => if n ≤ bound then run p (k n) o else none
  | .ask (.choice c) k, n :: o =>
    if (p c).admits (n != 0) then run p (k (n != 0)) o else none
  | .ask (.emit e) k, o => (run p (k ()) o).map fun (es, a) => (e :: es, a)
  | .ask (.any _) _, [] | .ask (.choice _) _, [] => none

end DevTree

namespace Interp
variable {C E P R S : Type}

/-- Which rule to apply, with the answers it needs. -/
inductive Action (P : Type)
  | start | commit
  /-- Answer the core's request: a number, a choice (0 or 1), or the answers of the platform's
  tree for a load or store. -/
  | answer (o : List Nat)
  | storeLate | land (o : List Nat) | unfence
  | platform (o : List Nat)
  | input (x : P) (o : List Nat)

/-- The step that the action names, if the machine can take it. -/
def next (cfg : Config C E P R S) (s : State C R S) : Action P → Option (Label E P × State C R S)
  | .start => match s.run with
    | none => some ({}, { s with run := some (cfg.core.cycle s.regs (cfg.platform.irq s.dev)) })
    | some _ => none
  | .commit => match s.run with
    | some (.ret r) => some ({}, { s with regs := r, run := none })
    | _ => none
  | .answer o => match s.run, o with
    | some (.ask (.any bound) k), n :: _ =>
      if n ≤ bound then some ({}, { s with run := some (k n) }) else none
    | some (.ask (.choice c) k), n :: _ =>
      if (cfg.profile c).admits (n != 0) then some ({}, { s with run := some (k (n != 0)) })
      else none
    | some (.ask (.load a z) k), o =>
      if Pending.clear cfg.platform.block s.queue a then
        (DevTree.run cfg.profile (cfg.platform.load s.dev a z) o).map fun (es, v, d) =>
          ({ out := es }, { s with run := some (k v), dev := d })
      else none
    | some (.ask (.store a z v) k), o =>
      if Pending.clear cfg.platform.block s.queue a then
        (DevTree.run cfg.profile (cfg.platform.store s.dev a z v) o).map fun (es, d) =>
          ({ out := es }, { s with run := some (k ()), dev := d })
      else none
    | some (.ask (.barrier .memory) k), _ =>
      let queue := if s.queue.isEmpty then [] else s.queue ++ [Pending.fence]
      some ({}, { s with run := some (k ()), queue })
    | some (.ask (.barrier .sync) k), _ =>
      if s.queue.isEmpty then some ({}, { s with run := some (k ()) }) else none
    | _, _ => none
  | .storeLate => match s.run with
    | some (.ask (.store a z v) k) =>
      if cfg.platform.device a && cfg.profile.allows cfg.lateWrite then
        some ({}, { s with run := some (k ()), queue := s.queue ++ [.write a z v] })
      else none
    | _ => none
  | .land o => match s.queue with
    | .write a z v :: rest =>
      (DevTree.run cfg.profile (cfg.platform.store s.dev a z v) o).map fun (es, d) =>
        ({ out := es }, { s with dev := d, queue := rest })
    | _ => none
  | .unfence => match s.queue with
    | .fence :: rest => some ({}, { s with queue := rest })
    | _ => none
  | .platform o => (DevTree.run cfg.profile (cfg.platform.step s.dev) o).map fun (es, d) =>
      ({ out := es }, { s with dev := d })
  | .input x o => (DevTree.run cfg.profile (cfg.platform.input s.dev x) o).map fun (es, d) =>
      ({ input := some x, out := es }, { s with dev := d })

/-- Take the actions in order, as long as the machine can. -/
def runAll (cfg : Config C E P R S) : State C R S → List (Action P) → Option (State C R S)
  | s, [] => some s
  | s, a :: as => (next cfg s a).bind fun (_, t) => runAll cfg t as

end Interp
end Chip

module

public import Chip.Proofs.Interp
public import Stm32h5.Proofs.Driver

/-! The ES0565 2.2.18 revision demo. The property is that the NMI never comes, which in this model
means FLASH_ECCDETR.ECCD is never set.

* On revisions X and W no software at all can set it: `noNmi_of_never`, so `vos1At100` passes.
* On revisions A and Z `vos1At100` fails: a run reaches the NMI (`vos1At100_nmi_a`, `_z`).
* `vos0At248`, which follows the workaround, passes on every profile, and so on each revision and
  on their union (`vos0At248_noNmi`).
* Neither pass is vacuous: each driver has a run that reaches its last instruction at its target
  clock (`vos1At100_finishes`, `vos0At248_finishes`). -/

@[expose] public section
namespace Stm32h5.Demo
open Chip Chip.Desc Chip.DevTree Stm32h5 Stm32h5.Desc

/-- Where a profile never lets a flash read fail mid-VOS, no run of any core sets ECCD from a
state where FLASH_ECCDETR is 0, so the NMI never comes. -/
theorem noNmi_of_never {R : Type} (cfg : Config Choice Event Input R State)
    (hp : cfg.platform = platform) (never : cfg.profile .flashReadFailsMidVos = .never)
    (s : Chip.State Choice R State) (h0 : s.dev.reg FLASH.ECCDETR.addr = 0) :
    (machine cfg).Always s fun t => t.dev.irq nmiLine = false := by
  refine Lts.Always.of_invariant (S := machine cfg) (P := fun t => t.dev.irq nmiLine = false)
    (I := fun (t : Chip.State Choice R State) => t.dev.reg FLASH.ECCDETR.addr = 0) h0 ?_
    fun _ ht => irq_of_eccdetr ht
  intro t l u ht st
  cases st with
  | start => exact ht
  | commit => exact ht
  | any => exact ht
  | choice => exact ht
  | load _ _ answer =>
    rw [hp] at answer
    rcases State.load_ensures (p := cfg.profile) _ _ _ _ _ answer with h | ⟨_, _, ok⟩
    · exact (h.2 _ State.eccdetr_not_periph).trans ht
    · rw [never] at ok; cases ok
  | store _ _ answer => rw [hp] at answer; exact State.store_eccdetr _ _ _ _ ht _ _ answer
  | storeLate => exact ht
  | dmb => exact ht
  | dsb => exact ht
  | land _ answer => rw [hp] at answer; exact State.store_eccdetr _ _ _ _ ht _ _ answer
  | unfence => exact ht
  | platform step =>
    rw [hp] at step
    exact ((State.step_ensures (p := cfg.profile) _ _ _ step).1 FLASH.ECCDETR.addr
      State.eccdetr_not_periph (by decide) (by decide)).trans ht
  | input step =>
    rw [hp] at step
    exact ((State.input_ensures (p := cfg.profile) _ _ _ _ step).2 _
      State.eccdetr_not_periph).trans ht

theorem reset_eccdetr (rev : Revision) (image ram : Nat → BitVec 8) :
    (boot rev image ram).dev.reg FLASH.ECCDETR.addr = 0 :=
  (inv_boot [] (fun _ => false) rev image ram).ecc

/-- Without the workaround, revisions X and W still never raise the 2.2.18 NMI. -/
theorem vos1At100_noNmi (rev : Revision) (fixed : rev = .x ∨ rev = .w)
    (image ram : Nat → BitVec 8) :
    (machine (config vos1At100 rev.profile)).Always (boot rev image ram)
      fun t => t.dev.irq nmiLine = false :=
  noNmi_of_never _ rfl (by rcases fixed with rfl | rfl <;> rfl) _ (reset_eccdetr rev image ram)

/-- Blank flash and SRAM. The drivers never read their contents. -/
def blank : Nat → BitVec 8 := fun _ => 0

/-- One instruction: start it, answer each of its requests, finish it. -/
def instr (answers : List (List Nat) := [[], []]) : List (Interp.Action Input) :=
  [.start] ++ answers.map .answer ++ [.commit]

/-- `vos1At100` on revision A or Z: select VOS1, then fetch the next instruction from flash,
and let that read fail. -/
def failRun : List (Interp.Action Input) := instr ++ [.start, .answer [1, 0, 0]]

theorem vos1At100_nmi (rev : Revision) (h : (rev.profile .flashReadFailsMidVos).admits true) :
    (Interp.runAll (config vos1At100 rev.profile) (boot rev blank blank) failRun).map
      (fun t => t.dev.irq nmiLine) = some true := by
  cases rev <;> first | decide | cases h

theorem not_always_of_runAll {cfg : Config Choice Event Input Regs State} {s : Chip.State Choice Regs State}
    {as : List (Interp.Action Input)}
    (h : (Interp.runAll cfg s as).map (fun t => t.dev.irq nmiLine) = some true) :
    ¬ (machine cfg).Always s fun t => t.dev.irq nmiLine = false := by
  intro always
  obtain ⟨t, ht, hirq⟩ := Option.map_eq_some_iff.mp h
  have : t.dev.irq nmiLine = false := always t (Interp.reachable_of_runAll ht)
  rw [hirq] at this
  cases this

/-- Without the workaround, revision A can raise the 2.2.18 NMI. -/
theorem vos1At100_nmi_a :
    ¬ (machine (config vos1At100 Revision.a.profile)).Always (boot .a blank blank)
      fun t => t.dev.irq nmiLine = false :=
  not_always_of_runAll (vos1At100_nmi .a rfl)

/-- Without the workaround, revision Z can raise the 2.2.18 NMI. -/
theorem vos1At100_nmi_z :
    ¬ (machine (config vos1At100 Revision.z.profile)).Always (boot .z blank blank)
      fun t => t.dev.irq nmiLine = false :=
  not_always_of_runAll (vos1At100_nmi .z rfl)

/-- The window of `vos0At248` that runs from SRAM. -/
def sramWindow (pc : Nat) : Bool := pc == 1 || pc == 2

theorem vos0At248_ok : ProgOk vos0At248 sramWindow := progOk_sound (by decide)

/-- With the workaround, no revision raises the 2.2.18 NMI: the proof holds for every profile,
so for each revision's and for their union. -/
theorem vos0At248_noNmi (p : Profile Choice) (rev : Revision) (image ram : Nat → BitVec 8) :
    (machine (config vos0At248 p)).Always (boot rev image ram)
      fun t => t.dev.irq nmiLine = false :=
  noNmi_of_progOk vos0At248_ok p rev image ram

theorem vos0At248_noNmi_anyRevision (rev : Revision) (image ram : Nat → BitVec 8) :
    (machine (config vos0At248 anyRevision)).Always (boot rev image ram)
      fun t => t.dev.irq nmiLine = false :=
  vos0At248_noNmi anyRevision rev image ram

/-- `vos0At248` to its end: VCORE settles once, PLL1 locks, the switch to PLL1 settles. -/
def run248 : List (Interp.Action Input) :=
  instr ++ instr ++ instr ++ [.platform [0]] ++ instr ++ instr ++ instr ++ instr ++
    [.platform [0]] ++ instr ++ instr ++ [.platform [0]] ++ instr

/-- `vos1At100` to its end on a revision whose flash reads never fail: every fetch after VOS1
answers the erratum's choice with no. -/
def run100 : List (Interp.Action Input) :=
  let risky := instr [[0], []]
  instr ++ [.platform [0]] ++ risky ++ risky ++ risky ++ risky ++ risky ++ [.platform [0]] ++
    risky ++ risky ++ [.platform [0]] ++ risky

theorem finishes_of_runAll {cfg : Config Choice Event Input Regs State} {s : Chip.State Choice Regs State}
    {as : List (Interp.Action Input)} {hz : Nat}
    (h : (Interp.runAll cfg s as).map (fun t => (t.regs.pc, t.dev.hclkHz)) = some (9, some hz)) :
    ∃ t, (machine cfg).Reachable s t ∧ t.regs.pc = 9 ∧ t.dev.hclkHz = some hz := by
  obtain ⟨t, ht, he⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at he
  exact ⟨t, Interp.reachable_of_runAll ht, he.1, he.2⟩

set_option maxRecDepth 4096 in
/-- The workaround's proof is not vacuous: on the union of all revisions, a run passes every
instruction and ends with the core at 248 MHz. -/
theorem vos0At248_finishes :
    ∃ t, (machine (config vos0At248 anyRevision)).Reachable (boot .x blank blank) t ∧
      t.regs.pc = 9 ∧ t.dev.hclkHz = some 248_000_000 :=
  finishes_of_runAll (as := run248) (by decide)

/-- Nor is the proof of `vos1At100` on revision X: a run ends with the core at 100 MHz. -/
theorem vos1At100_finishes :
    ∃ t, (machine (config vos1At100 Revision.x.profile)).Reachable (boot .x blank blank) t ∧
      t.regs.pc = 9 ∧ t.dev.hclkHz = some 100_000_000 :=
  finishes_of_runAll (as := run100) (by decide)

end Stm32h5.Demo

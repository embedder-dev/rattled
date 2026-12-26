module

public import Chip.Theory.Theorems

/-! `SubsetMonotone`: where the smaller machine is live, each step of the larger one is a step of
the smaller one, through states equal but for the rest of the running instruction. -/

@[expose] public section
namespace Chip

theorem Tree.Extends.ask_inv {S : Sig} {α : Type} {t : Tree S α} {q : S.Q} {k' : S.A q → Tree S α}
    (h : Tree.Extends t (.ask q k')) (live : ∀ w, t ≠ .stuck w) :
    ∃ k, t = .ask q k ∧ ∀ a, Tree.Extends (k a) (k' a) := by
  cases h with
  | stuck => exact absurd rfl (live _)
  | ask e => exact ⟨_, rfl, e⟩

theorem Tree.Extends.ret_inv {S : Sig} {α : Type} {t : Tree S α} {a : α}
    (h : Tree.Extends t (.ret a)) (live : ∀ w, t ≠ .stuck w) : t = .ret a := by
  cases h with
  | stuck => exact absurd rfl (live _)
  | ret => rfl

namespace Machine
variable {C E P R S : Type}

/-- The running trees, when the larger one is running `t'`. -/
theorem _root_.Chip.State.Extends.running {sS sL : State C R S} (x : sS.Extends sL) {t' : CoreTree C R}
    (h : sL.run = some t') : ∃ t, sS.run = some t ∧ Tree.Extends t t' := by
  rcases x.run with ⟨_, h2⟩ | ⟨t, t'', h1, h2, e⟩
  · simp [h2] at h
  · rw [h2] at h; cases h; exact ⟨t, h1, e⟩

theorem live_tree {cfg : Config C E P R S} {s : State C R S} (live : Live cfg s) {t : CoreTree C R}
    (h : s.run = some t) : ∀ w, t ≠ .stuck w := by
  intro w e; subst e; exact live.run w h

theorem back_step {small large : Config C E P R S} (prof : small.profile = large.profile)
    (late : small.lateWrite = large.lateWrite) (core : small.core.Extends large.core)
    (plat : small.platform.Extends large.platform) {sS sL tL : State C R S} {l : Label E P}
    (x : sS.Extends sL) (live : Live small sS) (h : machine large sL l tL) :
    ∃ tS, machine small sS l tS ∧ tS.Extends tL := by
  obtain ⟨rS, runS, dS, qS⟩ := sS
  obtain ⟨rL, runL, dL, qL⟩ := sL
  obtain ⟨hr, hd, hq, hrun⟩ := x
  simp only at hr hd hq
  subst hr hd hq
  have x' : State.Extends (⟨rS, runS, dS, qS⟩ : State C R S) ⟨rS, runL, dS, qS⟩ :=
    ⟨rfl, rfl, rfl, hrun⟩
  have cl : ∀ a, Pending.clear small.platform.block qS a = Pending.clear large.platform.block qS a :=
    fun a => by rw [plat.block]
  cases h with
  | start idle =>
    simp only at idle
    rcases hrun with ⟨h0, _⟩ | ⟨_, _, _, h2, _⟩
    · refine ⟨_, .start h0, rfl, rfl, rfl, .inr ⟨_, _, rfl, rfl, ?_⟩⟩
      simp only [plat.irq]; exact core _ _
    · simp_all
  | commit done =>
    obtain ⟨t, h1, e⟩ := x'.running done
    have := e.ret_inv (live_tree live h1); subst this
    exact ⟨_, .commit h1, rfl, rfl, rfl, .inl ⟨rfl, rfl⟩⟩
  | any asks le =>
    obtain ⟨t, h1, e⟩ := x'.running asks
    obtain ⟨k, rfl, ek⟩ := e.ask_inv (live_tree live h1)
    exact ⟨_, .any h1 le, rfl, rfl, rfl, .inr ⟨_, _, rfl, rfl, ek _⟩⟩
  | choice asks ok =>
    obtain ⟨t, h1, e⟩ := x'.running asks
    obtain ⟨k, rfl, ek⟩ := e.ask_inv (live_tree live h1)
    exact ⟨_, .choice h1 (prof ▸ ok), rfl, rfl, rfl, .inr ⟨_, _, rfl, rfl, ek _⟩⟩
  | load asks clear answer =>
    obtain ⟨t, h1, e⟩ := x'.running asks
    obtain ⟨k, rfl, ek⟩ := e.ask_inv (live_tree live h1)
    have tot := live.load _ _ _ h1
    have y := DevTree.Yields.of_extends (plat.load _ _ _) tot (prof ▸ answer)
    exact ⟨_, .load h1 ((cl _).trans clear) y, rfl, rfl, rfl, .inr ⟨_, _, rfl, rfl, ek _⟩⟩
  | store asks clear answer =>
    obtain ⟨t, h1, e⟩ := x'.running asks
    obtain ⟨k, rfl, ek⟩ := e.ask_inv (live_tree live h1)
    have tot := live.store _ _ _ _ h1
    have y := DevTree.Yields.of_extends (plat.store _ _ _ _) tot (prof ▸ answer)
    exact ⟨_, .store h1 ((cl _).trans clear) y, rfl, rfl, rfl, .inr ⟨_, _, rfl, rfl, ek _⟩⟩
  | storeLate asks device lw =>
    obtain ⟨t, h1, e⟩ := x'.running asks
    obtain ⟨k, rfl, ek⟩ := e.ask_inv (live_tree live h1)
    refine ⟨_, .storeLate h1 (by rw [plat.device]; exact device) (by rw [prof, late]; exact lw),
      rfl, rfl, rfl, .inr ⟨_, _, rfl, rfl, ek _⟩⟩
  | dmb asks =>
    obtain ⟨t, h1, e⟩ := x'.running asks
    obtain ⟨k, rfl, ek⟩ := e.ask_inv (live_tree live h1)
    exact ⟨_, .dmb h1, rfl, rfl, rfl, .inr ⟨_, _, rfl, rfl, ek _⟩⟩
  | dsb asks empty =>
    obtain ⟨t, h1, e⟩ := x'.running asks
    obtain ⟨k, rfl, ek⟩ := e.ask_inv (live_tree live h1)
    exact ⟨_, .dsb h1 empty, rfl, rfl, rfl, .inr ⟨_, _, rfl, rfl, ek _⟩⟩
  | land oldest answer =>
    have tot := live.land _ _ _ _ oldest
    have y := DevTree.Yields.of_extends (plat.store _ _ _ _) tot (prof ▸ answer)
    exact ⟨_, .land oldest y, rfl, rfl, rfl, hrun⟩
  | unfence oldest => exact ⟨_, .unfence oldest, rfl, rfl, rfl, hrun⟩
  | platform step =>
    have y := DevTree.Yields.of_extends (plat.step _) live.platform (prof ▸ step)
    exact ⟨_, .platform y, rfl, rfl, rfl, hrun⟩
  | input step =>
    have y := DevTree.Yields.of_extends (plat.input _ _) (live.input _) (prof ▸ step)
    exact ⟨_, .input y, rfl, rfl, rfl, hrun⟩

end Machine

theorem subsetMonotone : Theorems.SubsetMonotone := by
  intro C E P R S small large prof late core plat s always ls t h
  suffices ∀ sS sL, (machine small).Reachable s sS → sS.Extends sL → ∀ ls t,
      (machine large).Steps sL ls t → ∃ t', (machine small).Steps sS ls t' ∧ t'.Extends t by
    exact this s s .start ⟨rfl, rfl, rfl, by
      cases e : s.run
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr ⟨_, _, rfl, rfl, Tree.Extends.refl _⟩⟩ ls t h
  intro sS sL reach x ls t steps
  induction steps generalizing sS with
  | nil => exact ⟨sS, .nil, x⟩
  | cons st _ ih =>
    obtain ⟨tS, st', x'⟩ := Machine.back_step prof late core plat x (always _ reach) st
    obtain ⟨u, rest, xu⟩ := ih tS (.step reach st') x'
    exact ⟨u, .cons st' rest, xu⟩

end Chip

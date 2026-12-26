module

public import Stm32h5.Demo.Driver
public import Stm32h5.Proofs.Frame

/-! A certificate that a driver keeps to the ES0565 2.2.18 workaround, and the invariant that
follows from it on every profile: FLASH_ECCDETR stays 0, so the NMI never comes.

The certificate marks a window of instructions, `W`, that may run while VCORE is not settled in
VOS3 or VOS0. Code fetched from flash lies outside the window. The only value written to
PWR_VOSCR is VOS0, and only to enter the window. An instruction leaves the window only by a poll
that sees PWR_VOSSR.ACTVOSRDY at 1, which a load can only do once every write to PWR has landed.
The invariant carries this through every step of the machine: late writes, the platform's own
steps and events from outside included. -/

@[expose] public section
open Chip Chip.Desc Chip.DevTree Stm32h5 Stm32h5.Desc

namespace Stm32h5.Demo

/-- What PWR_VOSCR holds once VOS0 is written over its reset value. -/
def vos0Reg : Word := PWR.VOSCR.write 0 (BitVec.ofNat 32 0x30)

/-- The instruction `op` at `pc` keeps to the 2.2.18 workaround, where `W` marks the
instructions that may run while VCORE is not settled in VOS3 or VOS0. -/
def opOk (W : Nat → Bool) (pc : Nat) : Op → Bool
  | .store a v => decide (a < 2 ^ 32) &&
    (if a = PWR.VOSCR.addr then v == 0x30 && W (pc + 1) else W (pc + 1) || !W pc)
  | .poll a f x => decide (a < 2 ^ 32) && !(State.inFlash a .word) &&
    (W (pc + 1) || !W pc ||
      (a == PWR.VOSSR.addr && f.lsb == 13 && f.width == 1 && x == 1))

/-- Every instruction of `prog` keeps to the workaround: code in flash runs only outside `W`. -/
def ProgOk (prog : Prog) (W : Nat → Bool) : Prop :=
  W 0 = false ∧ ∀ pc (i : Instr), prog[pc]? = some i →
    i.addr < 2 ^ 32 ∧ (State.inFlash i.addr .word = true → W pc = false) ∧ opOk W pc i.op = true

/-- `ProgOk` as a computation. -/
def progOk (prog : Prog) (W : Nat → Bool) : Bool :=
  !W 0 && (List.range prog.length).all fun pc => match prog[pc]? with
    | some i => decide (i.addr < 2 ^ 32) && (!State.inFlash i.addr .word || !W pc) && opOk W pc i.op
    | none => true

theorem progOk_sound {prog : Prog} {W : Nat → Bool} (h : progOk prog W = true) : ProgOk prog W := by
  simp only [progOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_range] at h
  refine ⟨h.1, fun pc i hi => ?_⟩
  have hlt : pc < prog.length := (List.getElem?_eq_some_iff.mp hi).1
  have := h.2 pc hlt
  rw [hi] at this
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at this
  obtain ⟨⟨h32, hf⟩, hop⟩ := this
  refine ⟨h32, fun hfl => ?_, hop⟩
  rcases hf with hf | hf
  · rw [hfl] at hf; cases hf
  · exact hf

/-- The program counter that the current instruction leaves behind. -/
def pcAfter (s : Chip.State Choice Regs State) : Nat :=
  match s.run with
  | some (.ret r) => r.pc
  | _ => s.regs.pc

def after (prog : Prog) (pc : Nat) : CoreTree Choice Regs :=
  match prog[pc]? with
  | some i => body i.op pc
  | none => .ret ⟨pc⟩

/-- Where the core is in an instruction. -/
inductive Phase
  | idle | fetch | exec | done (r : Regs)

def Phase.run (prog : Prog) (regs : Regs) : Phase → Option (CoreTree Choice Regs)
  | .idle => none
  | .fetch => some (cycle prog regs)
  | .exec => some (after prog regs.pc)
  | .done r => some (.ret r)

structure Inv (prog : Prog) (W : Nat → Bool) (s : Chip.State Choice Regs State) : Prop where
  ecc : s.dev.reg FLASH.ECCDETR.addr = 0
  vos : s.dev.reg PWR.VOSCR.addr = 0 ∨ s.dev.reg PWR.VOSCR.addr = vos0Reg
  queue : ∀ q ∈ s.queue, ∃ a z v, q = .write a z v ∧
    (a.toNat = PWR.VOSCR.addr → z = .word ∧ v = BitVec.ofNat 32 0x30)
  phase : ∃ ph : Phase, s.run = ph.run prog s.regs
  safe : W (pcAfter s) = false → s.dev.vcore = s.dev.vos ∧
    ∀ q ∈ s.queue, ∀ a z v, q = .write a z v → a.toNat ≠ PWR.VOSCR.addr

theorem vos_of {d : State} (h : d.reg PWR.VOSCR.addr = 0 ∨ d.reg PWR.VOSCR.addr = vos0Reg) :
    d.vos = 0 ∨ d.vos = 3 := by
  unfold State.vos State.get
  rcases h with h | h <;> rw [h]
  · left; decide
  · right; decide

theorem not_risky {d : State} (h : d.reg PWR.VOSCR.addr = 0 ∨ d.reg PWR.VOSCR.addr = vos0Reg)
    (hv : d.vcore = d.vos) : d.vosRisky = false := by
  unfold State.vosRisky
  rcases vos_of h with h' | h' <;> simp [h', hv]

theorem settled_of_actvosrdy {d : State}
    (h : d.reg PWR.VOSCR.addr = 0 ∨ d.reg PWR.VOSCR.addr = vos0Reg) {f : Field}
    (hl : f.lsb = 13) (hw : f.width = 1) (hr : f.get (d.readReg PWR.VOSSR.addr) = 1) :
    d.vcore = d.vos := by
  unfold Field.get at hr
  rw [hl, hw] at hr
  unfold State.readReg at hr
  simp only [ite_true] at hr
  by_cases hv : d.vcore = d.vos
  · exact hv
  · exfalso
    rcases vos_of h with h' | h' <;> rw [h'] at hr hv
    · simp only [hv, ite_false, Nat.zero_le, ite_true] at hr; revert hr; decide
    · by_cases hg : d.vcore ≥ 3
      · simp only [hv, hg, ite_false, ite_true] at hr; revert hr; decide
      · simp only [hv, hg, ite_false] at hr; revert hr; decide


theorem body_ask (op : Op) (pc : Nat) : ∃ q k, body op pc = .ask q k := by
  cases op <;> exact ⟨_, _, rfl⟩

theorem pcAfter_ask {s : Chip.State Choice Regs State} {q : CoreReq Choice}
    {k : (coreSig Choice).A q → CoreTree Choice Regs} (h : s.run = some (.ask q k)) :
    pcAfter s = s.regs.pc := by
  simp [pcAfter, h]

theorem pcAfter_none {s : Chip.State Choice Regs State} (h : s.run = none) :
    pcAfter s = s.regs.pc := by
  simp [pcAfter, h]

theorem pcAfter_cycle {s : Chip.State Choice Regs State} {prog : Prog}
    (h : s.run = some (cycle prog s.regs)) : pcAfter s = s.regs.pc := by
  rcases hi : prog[s.regs.pc]? with _ | i <;>
    simp [pcAfter, h, cycle, hi, CoreTree.load, Tree.bind]

theorem pcAfter_exec {s : Chip.State Choice Regs State} {prog : Prog}
    (h : s.run = some (after prog s.regs.pc)) : pcAfter s = s.regs.pc := by
  rcases hi : prog[s.regs.pc]? with _ | i
  · simp [pcAfter, h, after, hi]
  · obtain ⟨q, k, hb⟩ := body_ask i.op s.regs.pc
    simp [pcAfter, h, after, hi, hb]

theorem toNat_ofNat_of_lt {a : Nat} (h : a < 2 ^ 32) : (BitVec.ofNat 32 a).toNat = a := by
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem voscr_not_periph : ¬ State.inPeriph PWR.VOSCR.addr := by
  unfold State.inPeriph State.inGpio State.inUsart State.inTim State.inAdc State.inDac; decide

theorem voscr_write_vos0 {r : Word} (h : r = 0 ∨ r = vos0Reg) :
    PWR.VOSCR.write r (BitVec.ofNat 32 0x30) = vos0Reg := by
  rcases h with h | h <;> rw [h]
  · rfl
  · decide

theorem phase_ask {prog : Prog} {regs : Regs} {ph : Phase} {q : CoreReq Choice}
    {k : (coreSig Choice).A q → CoreTree Choice Regs} (h : ph.run prog regs = some (.ask q k)) :
    (∃ a z, q = .load a z) ∨ (∃ a z v, q = .store a z v) := by
  cases ph <;> simp only [Phase.run, cycle, after, reduceCtorEq, Option.some.injEq] at h
  · rcases hi : prog[regs.pc]? with _ | i <;> rw [hi] at h <;> dsimp only at h
    · cases h
    · exact Or.inl ⟨_, _, (Tree.ask.inj h).1.symm⟩
  · rcases hi : prog[regs.pc]? with _ | i <;> rw [hi] at h <;> dsimp only at h
    · cases h
    · cases hb : i.op <;> rw [hb] at h <;> simp only [body, CoreTree.load, CoreTree.store] at h
      · exact Or.inr ⟨_, _, _, (Tree.ask.inj h).1.symm⟩
      · exact Or.inl ⟨_, _, (Tree.ask.inj h).1.symm⟩

theorem phase_store {prog : Prog} {regs : Regs} {ph : Phase} {a : Addr} {z : Size} {v : Word}
    {k : Unit → CoreTree Choice Regs} (h : ph.run prog regs = some (.ask (.store a z v) k)) :
    ph = .exec ∧ ∃ i a' v', prog[regs.pc]? = some i ∧ i.op = .store a' v' ∧
      a = BitVec.ofNat 32 a' ∧ z = .word ∧ v = BitVec.ofNat 32 v' ∧
      k = fun _ => .ret ⟨regs.pc + 1⟩ := by
  cases ph <;> simp only [Phase.run, cycle, after, reduceCtorEq, Option.some.injEq] at h
  · rcases hi : prog[regs.pc]? with _ | i <;> rw [hi] at h <;> dsimp only at h
    · cases h
    · cases (Tree.ask.inj h).1
  · rcases hi : prog[regs.pc]? with _ | i <;> rw [hi] at h <;> dsimp only at h
    · cases h
    · cases hb : i.op with
      | poll => rw [hb] at h; simp only [body, CoreTree.load] at h; cases (Tree.ask.inj h).1
      | store a' v' =>
        rw [hb] at h
        simp only [body, CoreTree.store] at h
        obtain ⟨hq, hk⟩ := Tree.ask.inj h
        cases hq; cases hk
        exact ⟨rfl, i, a', v', rfl, hb, rfl, rfl, rfl, rfl⟩

theorem vos_eq {s d : State} (h : d.reg PWR.VOSCR.addr = s.reg PWR.VOSCR.addr) : d.vos = s.vos := by
  simp [State.vos, State.get, h]

/-- The invariant survives a step that only the peripherals' blocks see, the queue and the
program counter's window kept. -/
theorem Inv.keeps {prog : Prog} {W : Nat → Bool} {s t : Chip.State Choice Regs State}
    (hs : Inv prog W s) (hk : State.Keeps s.dev t.dev) (hq : t.queue = s.queue)
    (hph : ∃ ph : Phase, t.run = ph.run prog t.regs)
    (hpc : W (pcAfter t) = false → W (pcAfter s) = false) : Inv prog W t := by
  have hV := hk.2 _ voscr_not_periph
  refine ⟨(hk.2 _ State.eccdetr_not_periph).trans hs.ecc, hV ▸ hs.vos, hq ▸ hs.queue, hph,
    fun hw => ?_⟩
  obtain ⟨h1, h2⟩ := hs.safe (hpc hw)
  exact ⟨by rw [hk.vcore, vos_eq hV]; exact h1, hq ▸ h2⟩

theorem inv_step {prog : Prog} {W : Nat → Bool} {p : Profile Choice} (ok : ProgOk prog W)
    {s t : Chip.State Choice Regs State} {l : Label Event Input} (hs : Inv prog W s)
    (st : machine (config prog p) s l t) : Inv prog W t := by
  obtain ⟨ph, hph⟩ := hs.phase
  cases st with
  | load asks clear answer =>
    rename_i a z k es v d
    rw [hph] at asks
    cases ph <;> simp only [Phase.run, cycle, after, reduceCtorEq, Option.some.injEq] at asks
    · -- fetch
      rcases hi : prog[s.regs.pc]? with _ | i <;> rw [hi] at asks
      · cases asks
      obtain ⟨haddr, hflash, hop⟩ := ok.2 _ _ hi
      simp only [CoreTree.load] at asks
      obtain ⟨hq, hk⟩ := Tree.ask.inj asks
      cases hq; cases hk
      have hk : State.Keeps s.dev d := by
        rcases State.load_ensures (p := p) s.dev _ _ _ _ answer with hd | ⟨hf, hr, _⟩
        · exact hd
        · exfalso
          rw [toNat_ofNat_of_lt haddr] at hf
          have hsafe := hs.safe (by rw [pcAfter_cycle (prog := prog) (by rw [hph]; rfl)]; exact hflash hf)
          rw [not_risky hs.vos hsafe.1] at hr
          cases hr
      have hrun : some ((fun a => (Tree.ret a).bind fun _ => body i.op s.regs.pc) v) =
          some (after prog s.regs.pc) := by simp [after, hi]
      refine hs.keeps hk rfl ⟨.exec, hrun⟩ fun hw => ?_
      rw [pcAfter_cycle (prog := prog) (by rw [hph]; rfl)]
      rwa [pcAfter_exec (prog := prog) hrun] at hw
    · -- exec: a poll
      rcases hi : prog[s.regs.pc]? with _ | i <;> rw [hi] at asks <;> dsimp only at asks
      · cases asks
      obtain ⟨haddr, hflash, hop⟩ := ok.2 _ _ hi
      cases hb : i.op with
      | store a' v' =>
        rw [hb] at asks
        simp only [body, CoreTree.store] at asks
        cases (Tree.ask.inj asks).1
      | poll a' f x =>
        rw [hb] at asks hop
        simp only [body, CoreTree.load] at asks
        obtain ⟨hq, hk⟩ := Tree.ask.inj asks
        cases hq; cases hk
        simp only [opOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
          Bool.or_eq_true, beq_iff_eq] at hop
        obtain ⟨⟨ha32, hnf⟩, hcont⟩ := hop
        have hk : State.Keeps s.dev d := by
          rcases State.load_ensures (p := p) s.dev _ _ _ _ answer with hd | ⟨hf, _, _⟩
          · exact hd
          · rw [toNat_ofNat_of_lt ha32, hnf] at hf; cases hf
        have hps : pcAfter s = s.regs.pc := pcAfter_exec (prog := prog) hph
        have hV := hk.2 _ voscr_not_periph
        refine ⟨(hk.2 _ State.eccdetr_not_periph).trans hs.ecc, hV ▸ hs.vos, hs.queue,
          ⟨.done _, rfl⟩, fun hw => ?_⟩
        replace hw : W (if f.get v = x then (⟨s.regs.pc + 1⟩ : Regs) else ⟨s.regs.pc⟩).pc =
          false := hw
        by_cases hget : f.get v = x
        · -- the poll succeeded
          simp only [hget, ite_true] at hw
          rcases hcont with (h1 | h1) | ⟨⟨⟨ha, hl⟩, hw1⟩, hx⟩
          · rw [h1] at hw; cases hw
          · obtain ⟨h1', hq⟩ := hs.safe (by rw [hps]; exact h1)
            exact ⟨by rw [hk.vcore, vos_eq hV]; exact h1', hq⟩
          · subst ha; subst hx
            obtain ⟨hv, hd⟩ := State.load_vossr (p := p) s.dev _ (toNat_ofNat_of_lt ha32) _ _ answer
            subst hd
            rw [hv] at hget
            refine ⟨settled_of_actvosrdy hs.vos hl hw1 hget, fun q hq a z v' he hav => ?_⟩
            subst he
            have := List.all_eq_true.mp clear _ hq
            simp only [config, platform, bne_iff_ne, ne_eq] at this
            apply this
            rw [hav, toNat_ofNat_of_lt ha32]
            decide
        · simp only [hget, ite_false] at hw
          obtain ⟨h1', hq⟩ := hs.safe (by rw [hps]; exact hw)
          exact ⟨by rw [hk.vcore, vos_eq hV]; exact h1', hq⟩
  | store asks clear answer =>
    rename_i a z v k es d
    rw [hph] at asks
    obtain ⟨rfl, i, a', v', hi, hb, rfl, rfl, rfl, rfl⟩ := phase_store asks
    obtain ⟨_, _, hop⟩ := ok.2 _ _ hi
    rw [hb] at hop
    simp only [opOk, Bool.and_eq_true, decide_eq_true_eq] at hop
    obtain ⟨ha32, hcont⟩ := hop
    have hecc := State.store_eccdetr (p := p) s.dev _ _ _ hs.ecc _ _ answer
    have hps : pcAfter s = s.regs.pc := pcAfter_exec (prog := prog) hph
    by_cases ha : a' = PWR.VOSCR.addr
    · simp only [ha, ite_true, Bool.and_eq_true, beq_iff_eq] at hcont
      obtain ⟨rfl, hw1⟩ := hcont
      obtain ⟨hV, hv⟩ := State.store_voscr (p := p) s.dev _ _ (by rw [toNat_ofNat_of_lt ha32, ha])
        _ _ answer
      refine ⟨hecc, Or.inr (hV.trans (voscr_write_vos0 hs.vos)), hs.queue, ⟨.done _, rfl⟩,
        fun hw => ?_⟩
      exact absurd hw1 (by simp only [pcAfter] at hw; rw [hw]; decide)
    · simp only [ha, ite_false, Bool.or_eq_true, Bool.not_eq_true'] at hcont
      obtain ⟨hv, hr⟩ := State.store_frame (p := p) s.dev _ _ _ _ _ answer
      replace hv : _ = _ := congrArg Prod.fst hv; dsimp only at hv
      have hV := hr PWR.VOSCR.addr voscr_not_periph (by rw [toNat_ofNat_of_lt ha32]; exact Ne.symm ha)
      refine ⟨hecc, hV ▸ hs.vos, hs.queue, ⟨.done _, rfl⟩, fun hw => ?_⟩
      have hw' : W (s.regs.pc + 1) = false := hw
      rcases hcont with h | h
      · rw [hw'] at h; cases h
      · obtain ⟨h1, hq⟩ := hs.safe (by rw [hps]; exact h)
        exact ⟨by rw [hv, vos_eq hV]; exact h1, hq⟩
  | storeLate asks device late =>
    rename_i a z v k
    rw [hph] at asks
    obtain ⟨rfl, i, a', v', hi, hb, rfl, rfl, rfl, rfl⟩ := phase_store asks
    obtain ⟨_, _, hop⟩ := ok.2 _ _ hi
    rw [hb] at hop
    simp only [opOk, Bool.and_eq_true, decide_eq_true_eq] at hop
    obtain ⟨ha32, hcont⟩ := hop
    have hps : pcAfter s = s.regs.pc := pcAfter_exec (prog := prog) hph
    refine ⟨hs.ecc, hs.vos, fun q hq => ?_, ⟨.done _, rfl⟩, fun hw => ?_⟩
    · rcases List.mem_append.mp hq with hq | hq
      · exact hs.queue q hq
      · rw [List.mem_singleton] at hq
        subst hq
        refine ⟨_, _, _, rfl, fun hav => ?_⟩
        rw [toNat_ofNat_of_lt ha32] at hav
        simp only [hav, ite_true, Bool.and_eq_true, beq_iff_eq] at hcont
        exact ⟨rfl, by rw [hcont.1]⟩
    · have hw' : W (s.regs.pc + 1) = false := hw
      by_cases ha : a' = PWR.VOSCR.addr
      · simp only [ha, ite_true, Bool.and_eq_true, beq_iff_eq] at hcont
        rw [hcont.2] at hw'; cases hw'
      · simp only [ha, ite_false, Bool.or_eq_true, Bool.not_eq_true'] at hcont
        rcases hcont with h | h
        · rw [hw'] at h; cases h
        · obtain ⟨h1, hq⟩ := hs.safe (by rw [hps]; exact h)
          refine ⟨h1, fun q hq' a z v he => ?_⟩
          rcases List.mem_append.mp hq' with hq' | hq'
          · exact hq q hq' a z v he
          · rw [List.mem_singleton] at hq'
            subst hq'
            cases he
            rw [toNat_ofNat_of_lt ha32]; exact ha
  | land oldest answer =>
    rename_i a z v rest es d
    obtain ⟨a₀, z₀, v₀, he, hvo⟩ := hs.queue _ (by rw [oldest]; exact List.mem_cons_self ..)
    cases he
    have hecc := State.store_eccdetr (p := p) s.dev _ _ _ hs.ecc _ _ answer
    have hrest : ∀ q ∈ rest, q ∈ s.queue := fun q h => by rw [oldest]; exact List.mem_cons_of_mem _ h
    by_cases ha : a.toNat = PWR.VOSCR.addr
    · obtain ⟨rfl, rfl⟩ := hvo ha
      obtain ⟨hV, hv⟩ := State.store_voscr (p := p) s.dev _ _ ha _ _ answer
      refine ⟨hecc, Or.inr (hV.trans (voscr_write_vos0 hs.vos)),
        fun q hq => hs.queue q (hrest q hq), ⟨ph, hph⟩, fun hw => ?_⟩
      obtain ⟨_, hq⟩ := hs.safe hw
      exact absurd ha (hq _ (by rw [oldest]; exact List.mem_cons_self ..) _ _ _ rfl)
    · obtain ⟨hv, hr⟩ := State.store_frame (p := p) s.dev _ _ _ _ _ answer
      replace hv : _ = _ := congrArg Prod.fst hv; dsimp only at hv
      have hV := hr PWR.VOSCR.addr voscr_not_periph (Ne.symm ha)
      refine ⟨hecc, hV ▸ hs.vos, fun q hq => hs.queue q (hrest q hq), ⟨ph, hph⟩, fun hw => ?_⟩
      obtain ⟨h1, hq⟩ := hs.safe hw
      exact ⟨by rw [hv, vos_eq hV]; exact h1, fun q h' => hq q (hrest q h')⟩
  | platform step =>
    rename_i es d
    have hst := State.step_ensures (p := p) s.dev _ _ step
    have hE := hst.1 FLASH.ECCDETR.addr State.eccdetr_not_periph (by decide) (by decide)
    have hV := hst.1 PWR.VOSCR.addr voscr_not_periph (by decide) (by decide)
    refine ⟨hE.trans hs.ecc, hV ▸ hs.vos, hs.queue, ⟨ph, hph⟩, fun hw => ?_⟩
    obtain ⟨hv, hq⟩ := hs.safe hw
    refine ⟨?_, hq⟩
    rw [vos_eq hV]
    rcases hst.2 with h | h <;> rw [h]
    · exact hv
  | input step =>
    exact hs.keeps (State.input_ensures (p := p) s.dev _ _ _ step) rfl ⟨ph, hph⟩ id
  | start idle =>
    have hrun : some ((config prog p).core.cycle s.regs ((config prog p).platform.irq s.dev)) =
        Phase.run prog s.regs .fetch := rfl
    refine ⟨hs.ecc, hs.vos, hs.queue, ⟨.fetch, hrun⟩, fun hw => hs.safe ?_⟩
    rw [pcAfter_none idle]
    rwa [pcAfter_cycle (prog := prog) hrun] at hw
  | commit done =>
    rename_i r
    refine ⟨hs.ecc, hs.vos, hs.queue, ⟨.idle, rfl⟩, fun hw => hs.safe ?_⟩
    simp only [pcAfter, done]
    exact hw
  | any asks =>
    rw [hph] at asks
    rcases phase_ask asks with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h
  | choice asks =>
    rw [hph] at asks
    rcases phase_ask asks with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h
  | dmb asks =>
    rw [hph] at asks
    rcases phase_ask asks with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h
  | dsb asks =>
    rw [hph] at asks
    rcases phase_ask asks with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h
  | unfence oldest =>
    obtain ⟨_, _, _, h, _⟩ := hs.queue _ (by rw [oldest]; exact List.mem_cons_self ..)
    cases h

/-- The invariant at power-on reset. -/
theorem inv_boot (prog : Prog) (W : Nat → Bool) (rev : Revision) (image ram : Nat → BitVec 8) :
    Inv prog W (boot rev image ram) where
  ecc := by
    show ((resetRegs.find? (·.1 == FLASH.ECCDETR.addr)).map (·.2)).getD 0 = 0
    decide
  vos := by
    left
    show ((resetRegs.find? (·.1 == PWR.VOSCR.addr)).map (·.2)).getD 0 = 0
    decide
  queue := fun _ h => by cases h
  phase := ⟨.idle, rfl⟩
  safe := fun _ => ⟨by
    show 0 = PWR.VOSCR.VOS.get (((resetRegs.find? (·.1 == PWR.VOSCR.addr)).map (·.2)).getD 0)
    decide, fun _ h => by cases h⟩

theorem irq_of_eccdetr {d : State} (h : d.reg FLASH.ECCDETR.addr = 0) :
    d.irq nmiLine = false := by
  simp [State.irq, State.get, h, Usart.all, Usart.usart2, Usart.usart3, nmiLine, State.timIrq, Tim.units,
    Tim.irqBrk, Tim.irqUp, Tim.irqCc, Adc.irq]
  decide

/-- A driver that keeps to the workaround never sees the 2.2.18 NMI, whatever the profile. -/
theorem noNmi_of_progOk {prog : Prog} {W : Nat → Bool} (ok : ProgOk prog W) (p : Profile Choice)
    (rev : Revision) (image ram : Nat → BitVec 8) :
    (machine (config prog p)).Always (boot rev image ram) fun t => t.dev.irq nmiLine = false :=
  Lts.Always.of_invariant (S := machine (config prog p)) (inv_boot prog W rev image ram)
    (fun _ _ _ hs st => inv_step ok hs st) fun _ hs => irq_of_eccdetr hs.ecc

end Stm32h5.Demo
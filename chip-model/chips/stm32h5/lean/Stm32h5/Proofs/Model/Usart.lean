module

public import Stm32h5.Proofs.Model.Rcc

/-! What `desc/model.json` says about USART2 and USART3 holds of the platform: `Model.usartAccepts`
says which claims the USART model meets, and `Model.usart_holds` proves that each one it accepts
holds. With the FIFO off, the control registers read back what is written, ISR and RDR only
read, RQR and ICR only take writes, and ICR's bits and RQR's RXFRQ and SBKRQ act on ISR. -/

-- Each proof runs one simp set over cases where different lemmas apply.
set_option linter.unusedSimpArgs false

@[expose] public section
namespace Stm32h5
open Chip Chip.Desc Chip.DevTree Stm32h5.Desc Stm32h5.Desc.USART3

namespace Model
open Usart

/-- The USART and the offset of the register at `a`, if `a` is a word that a register sits at. -/
def usart (a : Nat) : Option (Instance × Nat) :=
  if a % 4 == 0 && (State.register? a).isSome then Usart.locate a else none

/-- Registers whose word loads answer and that take writes. -/
def uOwned : List Nat := [cr1, cr2, cr3, brr, gtpr, rtor, tdr, presc]

/-- Registers that read back, in their fields, what is written. -/
def uLatched : List Nat := [cr1, cr2, cr3, brr, presc]

/-- The register description that a write to `off` goes through: CR1 has two views, and the model
writes through the FIFO-off one. -/
def latchReg (off : Nat) (r : Register) : Register := if off = cr1 then CR1_disabled else r

/-- The claims about the USARTs that the model meets. -/
def usartAccepts : Claim → Bool
  | .owned a => match usart a with
    | some (_, off) => uOwned.contains off
    | none => false
  | .readOnly a => match usart a with
    | some (_, off) => off == isr || off == rdr
    | none => false
  | .writeOnly a => match usart a with
    | some (_, off) => off == rqr || off == icr
    | none => false
  | .widths a bits => (usart a).isSome && bits == [32]
  | .latches a m => match usart a, State.register? a with
    | some (_, off), some (_, r) => uLatched.contains off &&
        (latchReg off r).fields.all Field.modifies &&
        (latchReg off r).fieldMask == BitVec.ofNat 32 m
    | _, _ => false
  | .effect src sb dst db does _ => match usart src, usart dst with
    | some (i, off), some (j, off') => i.base == j.base && off' == isr && match does with
      | .clear => (off == icr && db == sb && Claim.bit icrMask sb) || (off == rqr && sb == 3 && db == 5)
      | .set => off == rqr && sb == 1 && db == 18
      | .toggle => false
    | _, _ => false
  | _ => false

theorem usart_some {a : Nat} {i : Instance} {off : Nat} (h : usart a = some (i, off)) :
    a % 4 = 0 ∧ (State.register? a).isSome ∧ Usart.locate a = some (i, off) := by
  unfold usart at h
  split at h
  · rename_i c
    simp only [Bool.and_eq_true, beq_iff_eq] at c
    exact ⟨c.1, c.2, h⟩
  · cases h

theorem usart_facts {a : Nat} {i : Instance} {off : Nat} (hl : Usart.locate a = some (i, off))
    (z : Size) : State.inFlash a z = false ∧ State.inSram a z = false ∧
      (BitVec.ofNat 32 a).toNat = a ∧ (i = Usart.usart2 ∨ i = Usart.usart3) ∧ off < 0x400 ∧
      a = i.base + off := by
  obtain ⟨hi, ho, ha⟩ := State.usart_locate_some hl
  simp only [Usart.all, List.mem_cons, List.not_mem_nil, or_false] at hi
  have hb : 0x4000_0000 ≤ a ∧ a < 2 ^ 32 := by
    rcases hi with rfl | rfl <;> simp only [Usart.usart2, Usart.usart3] at ha <;> omega
  obtain ⟨f, sr, n⟩ := high hb.1 hb.2 z
  exact ⟨f, sr, n, hi, ho, ha⟩

theorem load_usart {a : Nat} {i : Instance} {off : Nat} (hl : Usart.locate a = some (i, off))
    (s : State) (z : Size) :
    s.load (BitVec.ofNat 32 a) z =
      if z != .word || a % 4 != 0 then .stuck .register
      else if !s.usartClocked i then .stuck .unclocked
      else s.usartLoad i off := by
  obtain ⟨f, sr, n, -⟩ := usart_facts hl z
  unfold State.load
  simp only [n, f, sr, hl, Bool.false_eq_true, ↓reduceIte]

theorem store_usart {a : Nat} {i : Instance} {off : Nat} (hl : Usart.locate a = some (i, off))
    {q r} (hr : State.register? a = some (q, r)) (s : State) (z : Size) (v : Word) :
    s.store (BitVec.ofNat 32 a) z v =
      if z != .word || a % 4 != 0 then .stuck .register
      else if !s.usartClocked i then .stuck .unclocked
      else s.usartStore i off r v := by
  obtain ⟨f, sr, n, -⟩ := usart_facts hl z
  unfold State.store
  simp only [n, f, sr, hl, hr, Bool.false_eq_true, ↓reduceIte]

section
variable {p : Profile Choice}

/-- A word load of a register that answers plainly reads it, if the USART is clocked. -/
theorem load_plain {a : Nat} {i : Instance} {off : Nat} (hl : Usart.locate a = some (i, off))
    (h4 : a % 4 = 0) (hoff : off ≠ rdr ∧ off ≠ rqr ∧ off ≠ icr ∧ off < 0x30) (t : State)
    {Q : Word → Prop} (h : Q (t.reg a)) :
    Ensures p (t.load (BitVec.ofNat 32 a) .word) fun x => Q x.1 := by
  obtain ⟨-, -, -, -, -, ha⟩ := usart_facts hl .word
  rw [load_usart hl]
  simp only [h4, bne_self_eq_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  split
  · exact Ensures.stuck
  · unfold State.usartLoad
    obtain ⟨h1, h2, h3, h5⟩ := hoff
    have h6 : ¬ off ≥ 0x30 := by omega
    simp only [h1, h2, h3, h6, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    exact Ensures.pure (by rw [State.uReg, ← ha]; exact h)

theorem owned_load {a : Nat} {i : Instance} {off : Nat} (hl : Usart.locate a = some (i, off))
    (h4 : a % 4 = 0) (hoff : off ≠ rqr ∧ off ≠ icr ∧ off < 0x30) (s : State) {w : Unmodelled}
    (hw : s.load (BitVec.ofNat 32 a) .word = .stuck w) : w = .unclocked := by
  rw [load_usart hl] at hw
  simp only [h4, bne_self_eq_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hw
  split at hw
  · cases hw
    rfl
  · unfold State.usartLoad at hw
    have h6 : ¬ off ≥ 0x30 := by omega
    simp only [hoff.1, hoff.2.1, h6, decide_false, Bool.or_self, Bool.false_eq_true,
      ↓reduceIte] at hw
    split at hw <;> cases hw

theorem bit_set {f : Field} (hw : f.width = 1) (hl : f.lsb < 32) (v : Word) (x : Nat) (n : Nat) :
    Claim.bit (f.set v x) n = if n = f.lsb then decide (x % 2 = 1) else Claim.bit v n := by
  rw [bit_eq, bit_eq]
  simp only [Field.set, Field.mask, hw, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_ofNat]
  split
  · subst_vars
    simp only [hl, decide_true, Bool.true_and, Nat.testBit_shiftLeft, ge_iff_le, Nat.le_refl,
      Nat.sub_self, Nat.pow_one, Nat.add_one_sub_one, Nat.testBit_zero]
    cases h : x % 2 <;> simp_all <;> omega
  · rename_i hn
    by_cases h32 : n < 32
    · simp only [h32, decide_true, Bool.true_and, Nat.testBit_shiftLeft, ge_iff_le]
      by_cases hle : f.lsb ≤ n
      · have h1 : Nat.testBit 1 (n - f.lsb) = false := by
          obtain ⟨k, hk⟩ : ∃ k, n - f.lsb = k + 1 := ⟨n - f.lsb - 1, by omega⟩
          rw [hk, Nat.testBit_succ]
          simp
        simp only [hle, decide_true, Bool.true_and, Nat.pow_one, Nat.add_one_sub_one, h1,
          Bool.and_false, Bool.not_false, Bool.and_true, Bool.or_false]
      · simp only [hle, decide_false, Bool.false_and, Bool.not_false, Bool.and_true,
          Bool.or_false]
    · simp only [h32, decide_false, Bool.false_and, Bool.and_false, Bool.or_false,
        BitVec.getLsbD_of_ge _ _ (by omega : 32 ≤ n)]

theorem field_bit' {f : Field} {n : Nat} (hw : f.width = 1) (hl : f.lsb = n) (v : Word) :
    (f.get v = 1) = (Claim.bit v n = true) := by
  subst hl
  rw [← field_bit hw, decide_eq_true_iff]

/-- What a store to ICR or RQR leaves in ISR, when it is not stuck. -/
theorem store_icr (s : State) (i : Instance) (r : Register) (w : Word) :
    Ensures p (s.usartStore i icr r w) fun t =>
      t.reg (i.base + isr) = s.uReg i isr &&& ~~~(w &&& icrMask) := by
  unfold State.usartStore
  simp (config := { decide := true }) only [cr1, cr2, cr3, brr, presc, gtpr, rtor, rqr, icr,
    ↓reduceIte, Bool.or_self, Bool.or_false]
  exact Ensures.pure (by simp [State.put_reg])

theorem store_rqr (s : State) (i : Instance) (r : Register) (w : Word) :
    Ensures p (s.usartStore i rqr r w) fun t =>
      (Claim.bit w 3 → Claim.bit (t.reg (i.base + isr)) 5 = false) ∧
      (Claim.bit w 1 → Claim.bit (t.reg (i.base + isr)) 18 = true) := by
  unfold State.usartStore
  simp (config := { decide := true }) only [cr1, cr2, cr3, brr, presc, gtpr, rtor, rqr, icr,
    ↓reduceIte, Bool.or_self, Bool.or_false]
  have rx : (RQR.RXFRQ.get w = 1) = (Claim.bit w 3 = true) := field_bit' (f := RQR.RXFRQ) rfl rfl w
  have sb : (RQR.SBKRQ.get w = 1) = (Claim.bit w 1 = true) := field_bit' (f := RQR.SBKRQ) rfl rfl w
  split
  · exact Ensures.stuck
  · simp only [rx, sb]
    have rxne : ∀ (u : State) (b : Bool), Claim.bit ((u.uSet i ISR_disabled.RXNE b).reg
        (i.base + isr)) 5 = b := by
      intro u b
      simp only [State.uSet, State.set_reg, ite_true]
      rw [bit_set (f := ISR_disabled.RXNE) rfl (by decide)]
      cases b <;> simp [ISR_disabled.RXNE]
    have sbkf : ∀ (u : State) (b : Bool) (n : Nat), Claim.bit ((u.uSet i ISR_disabled.SBKF b).reg
        (i.base + isr)) n = if n = 18 then b else Claim.bit (u.reg (i.base + isr)) n := by
      intro u b n
      simp only [State.uSet, State.set_reg, ite_true]
      rw [bit_set (f := ISR_disabled.SBKF) rfl (by decide)]
      cases b <;> simp [ISR_disabled.SBKF]
    repeat' (first | exact Ensures.stuck | refine State.ens_ite (fun _ => ?_) (fun _ => ?_))
    all_goals exact Ensures.pure ⟨fun h => by simp_all, fun h => by simp_all⟩

/-- What a store to a register of `uLatched` leaves in it, when it is not stuck. -/
theorem store_latched {off : Nat} (ho : off ∈ uLatched) (s : State) (i : Instance) (r : Register)
    (w : Word) : Ensures p (s.usartStore i off r w) fun t =>
      t.reg (i.base + off) = (latchReg off r).write (s.uReg i off) w := by
  simp only [uLatched, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl
  · unfold State.usartStore State.usartWriteCr1
    simp (config := { decide := true }) only [cr1, ↓reduceIte, latchReg]
    repeat' (first | exact Ensures.stuck | refine State.ens_ite (fun _ => ?_) (fun _ => ?_))
    all_goals exact Ensures.pure (by simp [State.put_reg, State.uWith, isr])
  all_goals
    unfold State.usartStore
    simp (config := { decide := true }) only [cr1, cr2, cr3, brr, presc, gtpr, rtor, rqr, icr,
      tdr, ↓reduceIte, Bool.or_self, Bool.or_false, Bool.or_true, Bool.true_or, latchReg]
    repeat' (first | exact Ensures.stuck | refine State.ens_ite (fun _ => ?_) (fun _ => ?_))
    all_goals exact Ensures.pure (by simp [State.put_reg, State.uReg])

end

theorem usart_owned {a : Nat} (hc : usartAccepts (.owned a)) (p : Profile Choice) :
    (Claim.owned a).Holds platform p := by
  simp only [usartAccepts] at hc
  split at hc
  · rename_i i off hu
    obtain ⟨h4, -, hl⟩ := usart_some hu
    simp only [uOwned, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
      beq_iff_eq] at hc
    have hoff : off ≠ rqr ∧ off ≠ icr ∧ off < 0x30 := by
      simp only [cr1, cr2, cr3, brr, gtpr, rtor, tdr, presc, rqr, icr] at hc ⊢
      omega
    exact fun s _ hw => owned_load hl h4 hoff s hw
  · cases hc

theorem usart_readOnly {a : Nat} (hc : usartAccepts (.readOnly a)) (p : Profile Choice) :
    (Claim.readOnly a).Holds platform p := by
  simp only [usartAccepts] at hc
  split at hc
  · rename_i i off hu
    obtain ⟨h4, hr, hl⟩ := usart_some hu
    obtain ⟨⟨q, r⟩, hr⟩ := Option.isSome_iff_exists.mp hr
    simp only [Bool.or_eq_true, beq_iff_eq] at hc
    have hoff : off ≠ rqr ∧ off ≠ icr ∧ off < 0x30 := by
      simp only [isr, rdr, rqr, icr] at hc ⊢
      omega
    refine ⟨fun s _ hw => owned_load hl h4 hoff s hw, fun s z v => ?_⟩
    change Claim.IsStuck (State.store _ _ _ _)
    rw [store_usart hl hr]
    split
    · exact ⟨_, rfl⟩
    split
    · exact ⟨_, rfl⟩
    rcases hc with rfl | rfl <;>
    · unfold State.usartStore
      simp (config := { decide := true }) only [cr1, cr2, cr3, brr, presc, gtpr, rtor, rqr, icr,
        tdr, isr, rdr, ↓reduceIte, Bool.or_self, Bool.or_false]
      exact ⟨_, rfl⟩
  · cases hc

theorem usart_writeOnly {a : Nat} (hc : usartAccepts (.writeOnly a)) (p : Profile Choice) :
    (Claim.writeOnly a).Holds platform p := by
  simp only [usartAccepts] at hc
  split at hc
  · rename_i i off hu
    obtain ⟨h4, -, hl⟩ := usart_some hu
    simp only [Bool.or_eq_true, beq_iff_eq] at hc
    intro s z
    change Claim.IsStuck (State.load _ _ _)
    rw [load_usart hl]
    split
    · exact ⟨_, rfl⟩
    split
    · exact ⟨_, rfl⟩
    unfold State.usartLoad
    rcases hc with rfl | rfl <;>
    · simp (config := { decide := true }) only [rdr, rqr, icr, ↓reduceIte, Bool.true_or,
        Bool.or_true]
      exact ⟨_, rfl⟩
  · cases hc

theorem usart_widths {a : Nat} {bits : List Nat} (hc : usartAccepts (.widths a bits))
    (p : Profile Choice) : (Claim.widths a bits).Holds platform p := by
  simp only [usartAccepts, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨hu, rfl⟩ := hc
  obtain ⟨⟨i, off⟩, hu⟩ := Option.isSome_iff_exists.mp hu
  obtain ⟨-, hr, hl⟩ := usart_some hu
  obtain ⟨⟨q, r⟩, hr⟩ := Option.isSome_iff_exists.mp hr
  intro s z hz
  have hw : (z != .word) = true := by cases z <;> simp_all [Size.bits, Size.bytes]
  refine ⟨?_, fun v => ?_⟩
  · change Claim.IsStuck (State.load _ _ _)
    rw [load_usart hl]
    simp only [hw, Bool.true_or, ↓reduceIte]
    exact ⟨_, rfl⟩
  · change Claim.IsStuck (State.store _ _ _ _)
    rw [store_usart hl hr]
    simp only [hw, Bool.true_or, ↓reduceIte]
    exact ⟨_, rfl⟩

theorem usart_latches {a m : Nat} (hc : usartAccepts (.latches a m)) (p : Profile Choice) :
    (Claim.latches a m).Holds platform p := by
  simp only [usartAccepts] at hc
  split at hc
  · rename_i i off q r hu hr
    obtain ⟨h4, -, hl⟩ := usart_some hu
    obtain ⟨-, -, -, -, -, ha⟩ := usart_facts hl .word
    simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hc
    obtain ⟨⟨ho, hm⟩, hmask⟩ := hc
    have hoff : off ≠ rdr ∧ off ≠ rqr ∧ off ≠ icr ∧ off < 0x30 := by
      simp only [uLatched, List.mem_cons, List.not_mem_nil, or_false] at ho
      simp only [cr1, cr2, cr3, brr, presc, rdr, rqr, icr] at ho ⊢
      omega
    intro s w
    change Ensures p (State.store _ _ _ _) fun t => Ensures p (State.load _ _ _) _
    rw [store_usart hl hr]
    simp only [h4, bne_self_eq_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    split
    · exact Ensures.stuck
    · refine (store_latched ho s i r w).mono fun t ht => ?_
      refine load_plain (Q := fun x => x &&& BitVec.ofNat 32 m = w &&& BitVec.ofNat 32 m)
        hl h4 hoff t ?_
      rw [ha, ht, ← hmask]
      exact Register.write_masked hm _ _
  · cases hc

theorem usart_effect {src sb dst db : Nat} {does : Does} {us : List Nat}
    (hc : usartAccepts (.effect src sb dst db does us)) (p : Profile Choice) :
    (Claim.effect src sb dst db does us).Holds platform p := by
  simp only [usartAccepts] at hc
  split at hc
  · rename_i i off j off' hs hd
    obtain ⟨hs4, hrs, hls⟩ := usart_some hs
    obtain ⟨h4, -, hld⟩ := usart_some hd
    obtain ⟨⟨q, r⟩, hrs⟩ := Option.isSome_iff_exists.mp hrs
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨hb, rfl⟩, hdoes⟩ := hc
    obtain ⟨-, -, -, hi, -, hsa⟩ := usart_facts hls .word
    obtain ⟨-, -, -, hj, -, hda⟩ := usart_facts hld .word
    have hij : j = i := by
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> first | rfl | cases hb
    subst hij
    have hoff : isr ≠ rdr ∧ isr ≠ rqr ∧ isr ≠ icr ∧ isr < 0x30 := by decide
    intro s w hw _ _ _ _
    change Ensures p (State.store _ _ _ _) _
    rw [store_usart hls hrs]
    simp only [hs4, bne_self_eq_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    split
    · exact Ensures.stuck
    cases does with
    | toggle => cases hdoes
    | set =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hdoes
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hdoes
      refine (store_rqr s j r w).mono fun t ht => ?_
      refine load_plain (Q := fun x => Claim.bit x 18 = true) hld h4 hoff t ?_
      rw [hda]
      exact ht.2 hw
    | clear =>
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hdoes
      rcases hdoes with ⟨⟨rfl, rfl⟩, hm⟩ | ⟨⟨rfl, rfl⟩, rfl⟩
      · refine (store_icr s j r w).mono fun t ht => ?_
        refine load_plain (Q := fun x => Claim.bit x db = false) hld h4 hoff t ?_
        rw [hda, ht]
        rw [bit_eq] at hw hm ⊢
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hw, hm, Bool.true_and, Bool.not_true,
          Bool.and_false]
      · refine (store_rqr s j r w).mono fun t ht => ?_
        refine load_plain (Q := fun x => Claim.bit x 5 = false) hld h4 hoff t ?_
        rw [hda]
        exact ht.1 hw
  · cases hc

theorem usart_holds {c : Claim} (hc : usartAccepts c) (p : Profile Choice) : c.Holds platform p := by
  cases c with
  | owned => exact usart_owned hc p
  | readOnly => exact usart_readOnly hc p
  | writeOnly => exact usart_writeOnly hc p
  | widths => exact usart_widths hc p
  | latches => exact usart_latches hc p
  | effect => exact usart_effect hc p
  | _ => simp [usartAccepts] at hc

end Model
end Stm32h5

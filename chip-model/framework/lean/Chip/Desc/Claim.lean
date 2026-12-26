module

public import Chip.Desc.Register
public import Chip.Machine.Ensures

/-! What a chip's reviewed model description (`desc/model.json`) says about its platform, as
statements that the chip proves. `tools/svd2model` turns each entry into a `Claim`; `Holds` is
what the entry means, stated through the platform's loads and stores alone, so a HAL generator
that reads the JSON relies only on what the model does. -/

@[expose] public section
namespace Chip.Desc
open Chip.DevTree

/-- What writing a 1 to a field does to a bit of another register. -/
inductive Does | set | clear | toggle
  deriving DecidableEq, Repr

inductive Claim
  /-- A word load from the register is stuck only while its peripheral's clock is off. -/
  | owned (addr : Nat)
  /-- Every load and store of the register is stuck. -/
  | stuck (addr : Nat)
  /-- A word load from the register is stuck only while its peripheral's clock is off, and every
  store to it is stuck: the model reads the register but leaves its writes out. -/
  | readOnly (addr : Nat)
  /-- Every load of the register is stuck: software only writes it. -/
  | writeOnly (addr : Nat)
  /-- A load or store of the register of a width, in bits, not in `bits` is stuck. -/
  | widths (addr : Nat) (bits : List Nat)
  /-- A word load of the register gives `value` in the field at `lsb` of `width` bits. -/
  | readsAs (addr lsb width value : Nat)
  /-- A word store to `src` with bit `srcBit` set, and none of the bits of `unlessSet`, leaves bit
  `dstBit` of the register at `dst` as `does` says, as a word load of it reads. -/
  | effect (src srcBit dst dstBit : Nat) (does : Does) (unlessSet : List Nat)
  /-- A word store to the register, then a word load of it, reads back the stored bits that are
  set in `mask`. -/
  | latches (addr mask : Nat)
  /-- Bit `bit` of the register at `en` gates the clock of the words from `lo` up to `hi`: while a
  word load of `en` reads it clear, every word load and store there is stuck; while it reads it
  set, no word load there is stuck for want of a clock. -/
  | gates (en bit lo hi : Nat)
  deriving DecidableEq, Repr

namespace Claim
variable {C E P S : Type}

def bit (w : Word) (n : Nat) : Bool := (w >>> n).toNat % 2 = 1

def IsStuck {α : Type} (t : DevTree C E α) : Prop := ∃ w, t = .stuck w

def Holds (pl : Platform C E P S) (p : Profile C) : Claim → Prop
  | owned a => ∀ s w, pl.load s (BitVec.ofNat 32 a) .word = .stuck w → w = .unclocked
  | stuck a => ∀ s z, IsStuck (pl.load s (BitVec.ofNat 32 a) z) ∧
      ∀ v, IsStuck (pl.store s (BitVec.ofNat 32 a) z v)
  | readOnly a => (∀ s w, pl.load s (BitVec.ofNat 32 a) .word = .stuck w → w = .unclocked) ∧
      ∀ s z v, IsStuck (pl.store s (BitVec.ofNat 32 a) z v)
  | writeOnly a => ∀ s z, IsStuck (pl.load s (BitVec.ofNat 32 a) z)
  | widths a bits => ∀ s z, z.bits ∉ bits → IsStuck (pl.load s (BitVec.ofNat 32 a) z) ∧
      ∀ v, IsStuck (pl.store s (BitVec.ofNat 32 a) z v)
  | readsAs a lsb width value => ∀ s,
      Ensures p (pl.load s (BitVec.ofNat 32 a) .word) fun r => (r.1 >>> lsb).toNat % 2 ^ width = value
  | effect src sb dst db does unlessSet => ∀ s w, bit w sb → (∀ b ∈ unlessSet, bit w b = false) →
      Ensures p (pl.load s (BitVec.ofNat 32 dst) .word) fun before =>
      Ensures p (pl.store s (BitVec.ofNat 32 src) .word w) fun t =>
      Ensures p (pl.load t (BitVec.ofNat 32 dst) .word) fun after =>
        bit after.1 db = match does with
          | .set => true
          | .clear => false
          | .toggle => !bit before.1 db
  | latches a mask => ∀ s w,
      Ensures p (pl.store s (BitVec.ofNat 32 a) .word w) fun t =>
      Ensures p (pl.load t (BitVec.ofNat 32 a) .word) fun r =>
        r.1 &&& BitVec.ofNat 32 mask = w &&& BitVec.ofNat 32 mask
  | gates en b lo hi => ∀ s,
      Ensures p (pl.load s (BitVec.ofNat 32 en) .word) fun r => ∀ a, lo ≤ a → a < hi → a % 4 = 0 →
        (bit r.1 b = false → IsStuck (pl.load r.2 (BitVec.ofNat 32 a) .word) ∧
          ∀ v, IsStuck (pl.store r.2 (BitVec.ofNat 32 a) .word v)) ∧
        (bit r.1 b = true → pl.load r.2 (BitVec.ofNat 32 a) .word ≠ .stuck .unclocked)

end Claim

/-- A write sets the field to the bits written. -/
def Field.modifies (f : Field) : Bool := f.access != .readOnly && f.write == .modify

theorem Field.written_modifies {f : Field} (h : f.modifies) (old w : Word) :
    f.written old w = w &&& f.mask := by
  simp only [Field.modifies, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
  obtain ⟨ha, hw⟩ := h
  unfold Field.written
  cases hc : f.access <;> simp_all

theorem Register.foldl_masked (old w : Word) : ∀ (fs : List Field) (acc m : Word),
    (∀ f ∈ fs, f.modifies) → acc &&& m = w &&& m →
    fs.foldl (fun acc f => (acc &&& ~~~f.mask) ||| f.written old w) acc &&&
      fs.foldl (fun m f => m ||| f.mask) m =
    w &&& fs.foldl (fun m f => m ||| f.mask) m
  | [], _, _, _, h => h
  | f :: fs, acc, m, hm, h => by
    refine Register.foldl_masked old w fs _ _ (fun g hg => hm g (List.mem_cons_of_mem _ hg)) ?_
    simp only [Field.written_modifies (hm f (List.mem_cons_self ..))]
    ext i
    have hi' := congrArg (·.getLsbD i) h
    simp only [BitVec.getLsbD_and] at hi' ⊢
    cases hmi : f.mask.getLsbD i <;> cases hai : acc.getLsbD i <;> cases hwi : w.getLsbD i <;>
      cases hmm : m.getLsbD i <;> simp_all

/-- A register whose fields all take the bits written reads back, in its fields, what was
written. -/
theorem Register.write_masked {r : Register} (h : r.fields.all Field.modifies) (old w : Word) :
    r.write old w &&& r.fieldMask = w &&& r.fieldMask :=
  Register.foldl_masked old w r.fields old 0 (fun f hf => List.all_eq_true.mp h f hf) (by simp)

end Chip.Desc

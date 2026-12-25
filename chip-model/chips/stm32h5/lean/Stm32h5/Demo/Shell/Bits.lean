module

public import Stm32h5.Demo.Shell.Protocol

/-! What `withField` and the other field updates of `Stm32h5.Shell` do to a register's bits, and
why the MODER and AFR writes that the protocol allows give no pin a function that the model
refuses. -/

@[expose] public section
namespace Stm32h5.Shell
open Chip Chip.Desc Stm32h5.Desc Stm32h5.State

namespace Bits

theorem testBit_bitNot32 (n i : Nat) :
    (bitNot32 n).testBit i = (decide (i < 32) && !n.testBit i) := by
  have h : bitNot32 n = (~~~(BitVec.ofNat 32 n)).toNat := by
    simp [bitNot32, BitVec.toNat_not]
  rw [h, BitVec.testBit_toNat, BitVec.getLsbD_not, BitVec.getLsbD_ofNat]
  by_cases hi : i < 32 <;> simp [hi]

theorem testBit_mask (width lsb i : Nat) :
    ((2 ^ width - 1) * 2 ^ lsb).testBit i = (decide (lsb ≤ i) && decide (i - lsb < width)) := by
  rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]

theorem testBit_withField (w lsb width x i : Nat) (hx : x < 2 ^ width) :
    (withField w lsb width x).testBit i =
      if lsb ≤ i ∧ i - lsb < width then x.testBit (i - lsb)
      else (decide (i < 32) && w.testBit i) := by
  unfold withField
  rw [Nat.testBit_or, Nat.testBit_and, testBit_bitNot32, testBit_mask, ← Nat.shiftLeft_eq,
    Nat.testBit_shiftLeft]
  by_cases h1 : lsb ≤ i <;> by_cases h2 : i - lsb < width <;> simp [h1, h2]
  all_goals try rw [Bool.and_comm]
  have : x.testBit (i - lsb) = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [this, Bool.or_false]

/-- The `k` bits of `n` from `s`, as a word's field reads them. -/
theorem field_ofNat (n s k : Nat) (h : s + k ≤ 32) :
    (BitVec.ofNat 32 n >>> s).toNat % 2 ^ k = n / 2 ^ s % 2 ^ k := by
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.shiftRight_eq_div_pow,
    Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow]
  by_cases hj : j < k
  · have : s + j < 32 := by omega
    simp [hj, Nat.add_comm j s, this]
  · simp [hj]

/-- The field that `withField` sets reads `x`. -/
theorem withField_same (w lsb width x : Nat) (hx : x < 2 ^ width) :
    withField w lsb width x / 2 ^ lsb % 2 ^ width = x := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, testBit_withField _ _ _ _ _ hx]
  by_cases hj : j < width
  · simp [hj, Nat.add_comm j lsb]
  · simp only [hj, decide_false, Bool.false_and]
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx
      (Nat.pow_le_pow_right (by decide) (by omega)))).symm

/-- A field apart from the one that `withField` sets reads as before, below bit 32. -/
theorem withField_apart (w lsb width x s k : Nat) (hx : x < 2 ^ width)
    (hd : s + k ≤ lsb ∨ lsb + width ≤ s) (h32 : s + k ≤ 32) :
    withField w lsb width x / 2 ^ s % 2 ^ k = w / 2 ^ s % 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
    Nat.testBit_div_two_pow, testBit_withField _ _ _ _ _ hx]
  by_cases hj : j < k
  · have h1 : ¬ (lsb ≤ j + s ∧ j + s - lsb < width) := by omega
    have h2 : j + s < 32 := by omega
    simp [hj, h1, h2]
  · simp [hj]

/-- A one-bit field set to 1 reads 1. -/
theorem withField_bit (w lsb : Nat) : (withField w lsb 1 1).testBit lsb = true := by
  rw [testBit_withField _ _ _ _ _ (by decide)]
  simp



theorem field_word (w : Word) (s k : Nat) : (w >>> s).toNat % 2 ^ k = w.toNat / 2 ^ s % 2 ^ k := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-- A one-bit field of a register, after a write of `v` to it, as bit `k` of `v` has it. -/
theorem written_bit (r : Register) (old : Word) (v k : Nat) (hk : k < 32)
    (hp : Stm32h5.Bits.plain r.fields k = true)
    (hc : r.fields.any (Stm32h5.Bits.covers · k) = true)
    (hv : v.testBit k = true) : (r.write old (BitVec.ofNat 32 v) >>> k).toNat % 2 = 1 := by
  rw [Stm32h5.Bits.bit_iff, Stm32h5.Bits.write_bit _ _ _ k hk hp hc, BitVec.getLsbD_ofNat]
  simp [hk, hv]

/-- A one-bit field read as `Field.get`, from the bit. -/
theorem get_bit (f : Field) (w : Word) (h1 : f.width = 1) (h : (w >>> f.lsb).toNat % 2 = 1) :
    f.get w = 1 := by
  unfold Field.get
  rw [h1, ← BitVec.toNat_ushiftRight]
  exact h

/-- `clocksOn` sets bits 2, 3, 10 and 11. -/
theorem testBit_clocksOn (was k : Nat) (hk : k = 2 ∨ k = 3 ∨ k = 10 ∨ k = 11) :
    (clocksOn was).testBit k = true := by
  unfold clocksOn
  rw [Nat.testBit_or]
  rcases hk with rfl | rfl | rfl | rfl <;> exact Bool.or_eq_true_iff.mpr (Or.inr (by decide))

/-- A 4-bit AF field of AFRH after `withField`: the field set reads `x`, the others as
before. -/
theorem afOf_set (afrl afrh : Word) (k x n : Nat) (hk : k < 8) (hx : x < 16) (hn : n < 16) :
    Gpio.afOf afrl (BitVec.ofNat 32 (withField afrh.toNat (4 * k) 4 x)) n =
      if n = 8 + k then x else Gpio.afOf afrl afrh n := by
  unfold Gpio.afOf
  have e16 : (16 : Nat) = 2 ^ 4 := rfl
  by_cases h8 : n < 8
  · have : n ≠ 8 + k := by omega
    simp [h8, this]
  · simp only [h8, ite_false]
    rw [e16, field_ofNat _ _ _ (by omega), field_word]
    by_cases hk' : n = 8 + k
    · simp only [hk', ite_true]
      have : (8 + k) % 8 = k := by omega
      rw [this, withField_same _ _ _ _ hx]
    · simp only [hk', ite_false]
      exact withField_apart _ _ _ _ _ _ hx (by omega) (by omega)

/-- A 4-bit AF field of AFRL after `withField`: the field set reads `x`, the others as
before. -/
theorem afOf_setL (afrl afrh : Word) (k x n : Nat) (hk : k < 8) (hx : x < 16) (hn : n < 16) :
    Gpio.afOf (BitVec.ofNat 32 (withField afrl.toNat (4 * k) 4 x)) afrh n =
      if n = k then x else Gpio.afOf afrl afrh n := by
  unfold Gpio.afOf
  have e16 : (16 : Nat) = 2 ^ 4 := rfl
  by_cases h8 : n < 8
  · simp only [h8, ite_true]
    rw [e16, field_ofNat _ _ _ (by omega), field_word]
    by_cases hk' : n = k
    · simp only [hk', ite_true]
      have : k % 8 = k := by omega
      rw [this, withField_same _ _ _ _ hx]
    · simp only [hk', ite_false]
      exact withField_apart _ _ _ _ _ _ hx (by omega) (by omega)
  · have : n ≠ k := by omega
    simp [h8, this]

/-- A 2-bit MODER field after `withField`: the field set reads `x`, the others as before. -/
theorem mode_set (moder : Word) (k x n : Nat) (hx : x < 4) (hn : n < 16) :
    (BitVec.ofNat 32 (withField moder.toNat (2 * k) 2 x) >>> (2 * n)).toNat % 4 =
      if n = k then x else (moder >>> (2 * n)).toNat % 4 := by
  have e4 : (4 : Nat) = 2 ^ 2 := rfl
  rw [e4, field_ofNat _ _ _ (by omega), field_word]
  by_cases h : n = k
  · subst h; simp only [ite_true]; exact withField_same _ _ _ _ hx
  · simp only [h, ite_false]
    exact withField_apart _ _ _ _ _ _ hx (by omega) (by omega)

end Bits

/-- An AFRH write that sets one pin's function to one that `afPins` lists. -/
theorem afrOk_set (port : Nat) (moder afrl afrh : Word) (k x : Nat) (hk : k < 8) (hx : x < 16)
    (hl : (port, 8 + k, x) ∈ Gpio.afPins) :
    afrOk port moder afrl afrh afrl (BitVec.ofNat 32 (withField afrh.toNat (4 * k) 4 x)) =
      true := by
  unfold afrOk
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false, List.mem_range]
  intro n hn
  rw [Bits.afOf_set _ _ _ _ _ hk hx hn]
  by_cases h : n = 8 + k
  · subst h; simp [hl]
  · simp [h]

/-- An AFRL write that sets one pin's function to one that `afPins` lists. -/
theorem afrOk_setL (port : Nat) (moder afrl afrh : Word) (k x : Nat) (hk : k < 8) (hx : x < 16)
    (hl : (port, k, x) ∈ Gpio.afPins) :
    afrOk port moder afrl afrh (BitVec.ofNat 32 (withField afrl.toNat (4 * k) 4 x)) afrh =
      true := by
  unfold afrOk
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false, List.mem_range]
  intro n hn
  rw [Bits.afOf_setL _ _ _ _ _ hk hx hn]
  by_cases h : n = k
  · subst h; simp [hl]
  · simp [h]

/-- A MODER write that sets one pin's mode, to alternate function only where that pin's
function is listed. -/
theorem moderOk_set (port : Nat) (moder afrl afrh : Word) (k x : Nat) (hk : k < 16) (hx : x < 4)
    (hl : x = 2 → (port, k, Gpio.afOf afrl afrh k) ∈ Gpio.afPins) :
    moderOk port moder afrl afrh (BitVec.ofNat 32 (withField moder.toNat (2 * k) 2 x)) =
      true := by
  unfold moderOk
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false, List.mem_range]
  intro n hn
  rw [Bits.mode_set _ _ _ _ hx hn]
  by_cases h : n = k
  · subst h
    by_cases h2 : x = 2
    · simp [hl h2]
    · simp [h2]
  · simp [h]

end Stm32h5.Shell

module

public import Stm32h5.Proofs.Model.Adc

/-! What `desc/model.json` says about PWR and FLASH holds of the platform: `Model.powerAccepts`
says which claims their model meets, and `Model.power_holds` proves that each one it accepts
holds. Their registers answer word loads, FLASH's only while its clock (FLITFEN) is on; the model
carries out writes to PWR_VOSCR, FLASH_ACR and FLASH_ECCDETR and leaves the others' writes out;
and VOSCR and ACR read back what is written. -/

-- Each proof runs one simp set over cases where different lemmas apply.
set_option linter.unusedSimpArgs false

@[expose] public section
namespace Stm32h5
open Chip Chip.Desc Chip.DevTree Stm32h5.Desc

namespace Model

def pwrBase : Nat := 0x4402_0800

def flashRegs : Nat := 0x4002_2000

/-- Whether `a` is in PWR's block or FLASH's. -/
def inPower (a : Nat) : Bool :=
  (pwrBase ≤ a && a < pwrBase + 0x400) || (flashRegs ≤ a && a < flashRegs + 0x400)

/-- The register at `a`, if `a` is a word of PWR's or FLASH's block that one sits at. -/
def power (a : Nat) : Option Register :=
  if inPower a && a % 4 == 0 then (State.register? a).map (·.2) else none

/-- The registers whose writes the model carries out. -/
def powerWritable : List Nat := [PWR.VOSCR.addr, FLASH.ACR.addr, FLASH.ECCDETR.addr]

/-- Those that read back what is written. -/
def powerLatches : List Nat := [PWR.VOSCR.addr, FLASH.ACR.addr]

/-- The claims about PWR and FLASH that the model meets. -/
def powerAccepts : Claim → Bool
  | .owned a => (power a).isSome
  | .readOnly a => (power a).isSome && !powerWritable.contains a
  | .widths a bits => (power a).isSome && bits == [32]
  | .latches a m => powerLatches.contains a && match power a with
    | some r => r.fields.all Field.modifies && r.fieldMask == BitVec.ofNat 32 m
    | none => false
  | _ => false

theorem inPower_bounds {a : Nat} (h : inPower a = true) :
    0x4000_0000 ≤ a ∧ a < 2 ^ 32 ∧
      ((0x4402_0800 ≤ a ∧ a < 0x4402_0C00) ∨ (0x4002_2000 ≤ a ∧ a < 0x4002_2400)) := by
  unfold inPower pwrBase flashRegs at h
  rcases Bool.or_eq_true_iff.mp h with h | h <;>
  · obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    have := of_decide_eq_true h1
    have := of_decide_eq_true h2
    omega

theorem power_some {a : Nat} {r : Register} (h : power a = some r) :
    a % 4 = 0 ∧ inPower a = true ∧ ∃ q, State.register? a = some (q, r) := by
  unfold power at h
  split at h
  · rename_i c
    simp only [Bool.and_eq_true, beq_iff_eq] at c
    obtain ⟨⟨q, r'⟩, hq, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    exact ⟨c.2, c.1, q, hq⟩
  · cases h

/-- Nothing but PWR and FLASH sits in their blocks. -/
theorem power_others {a : Nat} (h : inPower a = true) :
    Usart.locate a = none ∧ Tim.locate a = none ∧ Adc.locate a = none ∧
      (decide (Adc.common ≤ a) && decide (a < Adc.common + 0x100)) = false ∧
      Gpio.locate a = none ∧ Dac.locate a = none := by
  obtain ⟨-, -, hb⟩ := inPower_bounds h
  refine ⟨?_, ?_, ?_, ?_, ?_, Dac.locate_none (by unfold Dac.base; omega)⟩
  · unfold Usart.locate
    rw [Option.map_eq_none_iff, List.find?_eq_none]
    intro i hi
    simp only [Usart.all, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · simp only [Usart.usart2, Usart.usart3, Bool.and_eq_true, not_and]
      intro h3 h4
      have := of_decide_eq_true h3
      have := of_decide_eq_true h4
      omega
  · exact Tim.locate_none (by omega)
  · unfold Adc.locate Adc.base
    split
    · rename_i c
      simp only [Bool.and_eq_true, decide_eq_true_eq] at c
      omega
    · rfl
  · unfold Adc.common
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
    omega
  · unfold Gpio.locate gpioBase gpioPorts
    split
    · rename_i c
      simp only [Bool.and_eq_true, decide_eq_true_eq] at c
      omega
    · rfl

theorem load_power {a : Nat} (h : inPower a = true) {q r}
    (hr : State.register? a = some (q, r)) (s : State) (z : Size) :
    s.load (BitVec.ofNat 32 a) z =
      if z != .word || a % 4 != 0 then .stuck .register
      else if q.name = "FLASH" && !s.flashClocked then .stuck .unclocked
      else pure (s.readReg a, s) := by
  obtain ⟨hlo, hhi, -⟩ := inPower_bounds h
  obtain ⟨f, sr, n⟩ := high hlo hhi z
  obtain ⟨u, t, ad, c, g, dc⟩ := power_others h
  unfold State.load
  simp only [n, f, sr, u, t, dc, ad, c, g, hr, Bool.false_eq_true, ↓reduceIte]

theorem store_power {a : Nat} (h : inPower a = true) {q r}
    (hr : State.register? a = some (q, r)) (s : State) (z : Size) (v : Word) :
    s.store (BitVec.ofNat 32 a) z v =
      if z != .word || a % 4 != 0 then .stuck .register
      else if a = FLASH.ACR.addr || a = FLASH.ECCDETR.addr then
        if s.flashClocked then pure (s.put a (r.write (s.reg a) v)) else .stuck .unclocked
      else if a = PWR.VOSCR.addr then pure (s.put a (r.write (s.reg a) v))
      else .stuck .register := by
  obtain ⟨hlo, hhi, hb⟩ := inPower_bounds h
  obtain ⟨f, sr, n⟩ := high hlo hhi z
  obtain ⟨u, t, ad, c, g, dc⟩ := power_others h
  have r1 : a ≠ RCC.CR.addr := by unfold RCC.CR.addr; omega
  have r2 : a ≠ RCC.CFGR1.addr := by unfold RCC.CFGR1.addr; omega
  have r3 : a ≠ RCC.CFGR2.addr := by unfold RCC.CFGR2.addr; omega
  have r4 : a ≠ RCC.PLL1CFGR.addr := by unfold RCC.PLL1CFGR.addr; omega
  have r5 : a ≠ RCC.PLL1DIVR.addr := by unfold RCC.PLL1DIVR.addr; omega
  have r6 : a ≠ RCC.PLL1FRACR.addr := by unfold RCC.PLL1FRACR.addr; omega
  have r7 : a ≠ RCC.AHB1ENR.addr := by unfold RCC.AHB1ENR.addr; omega
  have r8 : a ≠ RCC.AHB2ENR.addr := by unfold RCC.AHB2ENR.addr; omega
  have r9 : a ≠ RCC.APB1LENR.addr := by unfold RCC.APB1LENR.addr; omega
  have r10 : a ≠ RCC.APB2ENR.addr := by unfold RCC.APB2ENR.addr; omega
  unfold State.store
  simp only [n, f, sr, u, t, dc, ad, c, g, hr, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, decide_false,
    Bool.or_self, Bool.false_eq_true, ↓reduceIte]

theorem power_load_ok {a : Nat} {r : Register} (h : power a = some r) (s : State) {w : Unmodelled}
    (hw : s.load (BitVec.ofNat 32 a) .word = .stuck w) : w = .unclocked := by
  obtain ⟨h4, hp, q, hr⟩ := power_some h
  rw [load_power hp hr] at hw
  simp only [h4, bne_self_eq_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hw
  split at hw
  · cases hw
    rfl
  · cases hw

theorem power_owned {a : Nat} (hc : powerAccepts (.owned a)) (p : Profile Choice) :
    (Claim.owned a).Holds platform p := by
  simp only [powerAccepts] at hc
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hc
  exact fun s _ hw => power_load_ok hr s hw

theorem power_readOnly {a : Nat} (hc : powerAccepts (.readOnly a)) (p : Profile Choice) :
    (Claim.readOnly a).Holds platform p := by
  simp only [powerAccepts, Bool.and_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨hs, hw⟩ := hc
  obtain ⟨r, hr0⟩ := Option.isSome_iff_exists.mp hs
  refine ⟨fun s _ hw => power_load_ok hr0 s hw, fun s z v => ?_⟩
  obtain ⟨-, hp, q, hr⟩ := power_some hr0
  change Claim.IsStuck (State.store _ _ _ _)
  rw [store_power hp hr]
  simp only [powerWritable, List.contains_cons, List.contains_nil, Bool.or_false,
    Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hw
  obtain ⟨w1, w2, w3⟩ := hw
  simp only [w1, w2, w3, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  split <;> exact ⟨_, rfl⟩

theorem power_widths {a : Nat} {bits : List Nat} (hc : powerAccepts (.widths a bits))
    (p : Profile Choice) : (Claim.widths a bits).Holds platform p := by
  simp only [powerAccepts, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨hs, rfl⟩ := hc
  obtain ⟨r, hr0⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨-, hp, q, hr⟩ := power_some hr0
  intro s z hz
  have hw : (z != .word) = true := by cases z <;> simp_all [Size.bits, Size.bytes]
  refine ⟨?_, fun v => ?_⟩
  · change Claim.IsStuck (State.load _ _ _)
    rw [load_power hp hr]
    simp only [hw, Bool.true_or, ↓reduceIte]
    exact ⟨_, rfl⟩
  · change Claim.IsStuck (State.store _ _ _ _)
    rw [store_power hp hr]
    simp only [hw, Bool.true_or, ↓reduceIte]
    exact ⟨_, rfl⟩

/-- VOSCR and ACR read what is stored in them. -/
theorem readReg_latches {a : Nat} (h : a ∈ powerLatches) (s : State) : s.readReg a = s.reg a := by
  simp only [powerLatches, List.mem_cons, List.not_mem_nil, or_false] at h
  unfold State.readReg
  rcases h with rfl | rfl <;> simp (config := { decide := true }) only [↓reduceIte]

theorem power_latches {a m : Nat} (hc : powerAccepts (.latches a m)) (p : Profile Choice) :
    (Claim.latches a m).Holds platform p := by
  simp only [powerAccepts, Bool.and_eq_true, List.contains_iff_mem] at hc
  obtain ⟨he, hc⟩ := hc
  split at hc
  · rename_i r hr0
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨hm, hmask⟩ := hc
    obtain ⟨h4, hp, q, hr⟩ := power_some hr0
    intro s w
    change Ensures p (State.store _ _ _ _) fun t => Ensures p (State.load _ _ _) _
    rw [store_power hp hr]
    have back : ∀ t : State, t = s.put a (r.write (s.reg a) w) →
        Ensures p (t.load (BitVec.ofNat 32 a) .word)
          (fun x => x.1 &&& BitVec.ofNat 32 m = w &&& BitVec.ofNat 32 m) := by
      intro t ht
      rw [load_power hp hr]
      simp only [h4, bne_self_eq_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      split
      · exact Ensures.stuck
      · refine Ensures.pure ?_
        rw [readReg_latches he, ht, State.put_reg, ite_eq_left rfl, ← hmask]
        exact Register.write_masked hm _ _
    have hv : a = PWR.VOSCR.addr ∨ a = FLASH.ACR.addr := by
      simpa [powerLatches] using he
    rcases hv with rfl | rfl
    · simp (config := { decide := true }) only [h4, bne_self_eq_false, Bool.or_false,
        Bool.false_eq_true, ↓reduceIte, Bool.or_self]
      exact Ensures.pure (back _ rfl)
    · simp (config := { decide := true }) only [h4, bne_self_eq_false, Bool.or_false,
        Bool.false_eq_true, ↓reduceIte, Bool.true_or]
      split
      · exact Ensures.pure (back _ rfl)
      · exact Ensures.stuck
  · cases hc

theorem power_holds {c : Claim} (hc : powerAccepts c) (p : Profile Choice) :
    c.Holds platform p := by
  cases c with
  | owned => exact power_owned hc p
  | readOnly => exact power_readOnly hc p
  | widths => exact power_widths hc p
  | latches => exact power_latches hc p
  | _ => simp [powerAccepts] at hc

end Model
end Stm32h5

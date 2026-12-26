module

public import Stm32h5.Proofs.Model.Gpio

/-! What `desc/model.json` says about RCC holds of the platform: `Model.rccAccepts` says which
claims the RCC model meets, and `Model.rcc_holds` proves that each one it accepts holds. RCC's
registers answer word loads; the model carries out writes to CR, CFGR1, CFGR2, the PLL1
registers and the four enable registers and leaves the others' writes out; and the enable bits
gate the clocks of the GPIO ports, USART2, USART3, TIM1 and ADC1. -/

-- Each proof runs one simp set over cases where different lemmas apply.
set_option linter.unusedSimpArgs false

@[expose] public section
namespace Stm32h5
open Chip Chip.Desc Chip.DevTree Stm32h5.Desc

namespace Model

def rccBase : Nat := 0x4402_0C00

/-- The register at `a`, if `a` is a word of RCC's block that one sits at. -/
def rcc (a : Nat) : Option Register :=
  if rccBase ≤ a && a < rccBase + 0x400 && a % 4 == 0 then (State.register? a).map (·.2) else none

/-- The RCC registers whose writes the model carries out. -/
def writable : List Nat :=
  [RCC.CR.addr, RCC.CFGR1.addr, RCC.CFGR2.addr, RCC.PLL1CFGR.addr, RCC.PLL1DIVR.addr,
    RCC.PLL1FRACR.addr, RCC.AHB1ENR.addr, RCC.AHB2ENR.addr, RCC.APB1LENR.addr, RCC.APB2ENR.addr]

/-- The enable registers: a write sets them to what is written. -/
def enables : List Nat := [RCC.AHB1ENR.addr, RCC.AHB2ENR.addr, RCC.APB1LENR.addr, RCC.APB2ENR.addr]

/-- The clock gates of the model: an enable register, its bit, and the block it clocks. -/
def gateBlocks : List (Nat × Nat × Nat × Nat) :=
  (List.range gpioPorts).map (fun n =>
    (RCC.AHB2ENR.addr, n, gpioBase + 0x400 * n, gpioBase + 0x400 * n + 0x400)) ++
  [(RCC.APB1LENR.addr, 17, Usart.usart2.base, Usart.usart2.base + 0x400),
    (RCC.APB1LENR.addr, 18, Usart.usart3.base, Usart.usart3.base + 0x400),
    (RCC.APB2ENR.addr, 11, Tim.base .one, Tim.base .one + 0x400),
    (RCC.APB2ENR.addr, 13, Tim.base .eight, Tim.base .eight + 0x400),
    (RCC.AHB2ENR.addr, 10, Adc.base, Adc.base + 0x100),
    (RCC.AHB2ENR.addr, 10, Adc.common, Adc.common + 0x100)]

/-- The claims about RCC that the model meets. -/
def rccAccepts : Claim → Bool
  | .owned a => (rcc a).isSome
  | .readOnly a => (rcc a).isSome && !writable.contains a
  | .widths a bits => (rcc a).isSome && bits == [32]
  | .latches a m => enables.contains a && match rcc a with
    | some r => r.fields.all Field.modifies && r.fieldMask == BitVec.ofNat 32 m
    | none => false
  | .gates en b lo hi => gateBlocks.any fun (e, n, l, h) => e == en && n == b && l ≤ lo && hi ≤ h
  | _ => false

theorem rcc_some {a : Nat} {r : Register} (h : rcc a = some r) :
    a % 4 = 0 ∧ rccBase ≤ a ∧ a < rccBase + 0x400 ∧ ∃ q, State.register? a = some (q, r) := by
  unfold rcc at h
  split at h
  · rename_i c
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at c
    obtain ⟨⟨q, r'⟩, hq, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    exact ⟨c.2, c.1.1, c.1.2, q, hq⟩
  · cases h

/-- The peripherals' blocks lie above flash and SRAM. -/
theorem high {a : Nat} (h1 : 0x4000_0000 ≤ a) (h2 : a < 2 ^ 32) (z : Size) :
    State.inFlash a z = false ∧ State.inSram a z = false ∧ (BitVec.ofNat 32 a).toNat = a := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [State.inFlash, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    unfold flashBase flashSize
    omega
  · simp only [State.inSram, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    unfold sram1Base sramEnd
    omega
  · rw [BitVec.toNat_ofNat]
    omega

/-- Nothing but RCC sits in its block. -/
theorem rcc_others {a : Nat} (h1 : rccBase ≤ a) (h2 : a < rccBase + 0x400) :
    Usart.locate a = none ∧ Tim.locate a = none ∧ Adc.locate a = none ∧
      (decide (Adc.common ≤ a) && decide (a < Adc.common + 0x100)) = false ∧
      Gpio.locate a = none ∧ Dac.locate a = none := by
  unfold rccBase at h1 h2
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

theorem load_rcc {a : Nat} (h1 : rccBase ≤ a) (h2 : a < rccBase + 0x400) {q r}
    (hr : State.register? a = some (q, r)) (s : State) (z : Size) :
    s.load (BitVec.ofNat 32 a) z =
      if z != .word || a % 4 != 0 then .stuck .register
      else if q.name = "FLASH" && !s.flashClocked then .stuck .unclocked
      else pure (s.readReg a, s) := by
  obtain ⟨f, sr, n⟩ := high (a := a) (by unfold rccBase at h1; omega)
    (by unfold rccBase at h2; omega) z
  obtain ⟨u, t, ad, c, g, dc⟩ := rcc_others h1 h2
  unfold State.load
  simp only [n, f, sr, u, t, dc, ad, c, g, hr, Bool.false_eq_true, ↓reduceIte]

theorem store_rcc {a : Nat} (h1 : rccBase ≤ a) (h2 : a < rccBase + 0x400) {q r}
    (hr : State.register? a = some (q, r)) (s : State) (z : Size) (v : Word) :
    s.store (BitVec.ofNat 32 a) z v =
      if z != .word || a % 4 != 0 then .stuck .register
      else if a = FLASH.ACR.addr || a = FLASH.ECCDETR.addr then
        if s.flashClocked then pure (s.put a (r.write (s.reg a) v)) else .stuck .unclocked
      else if a = PWR.VOSCR.addr then pure (s.put a (r.write (s.reg a) v))
      else if a = RCC.CR.addr then s.writeRcc v
      else if a = RCC.CFGR1.addr then pure (s.put a (r.write (s.reg a) v))
      else if a = RCC.CFGR2.addr then
        let new := r.write (s.reg a) v
        if RCC.CFGR2.AHB1DIS.get new = 1 || RCC.CFGR2.AHB2DIS.get new = 1 ||
            RCC.CFGR2.AHB4DIS.get new = 1 || RCC.CFGR2.APB1DIS.get new = 1 ||
            RCC.CFGR2.APB2DIS.get new = 1 || RCC.CFGR2.APB3DIS.get new = 1 then .stuck .feature
        else pure (s.put a new)
      else if a = RCC.PLL1CFGR.addr || a = RCC.PLL1DIVR.addr || a = RCC.PLL1FRACR.addr then
        s.writePll r a v
      else if a = RCC.AHB1ENR.addr || a = RCC.AHB2ENR.addr || a = RCC.APB1LENR.addr ||
          a = RCC.APB2ENR.addr then pure (s.put a (r.write (s.reg a) v))
      else .stuck .register := by
  obtain ⟨f, sr, n⟩ := high (a := a) (by unfold rccBase at h1; omega)
    (by unfold rccBase at h2; omega) z
  obtain ⟨u, t, ad, c, g, dc⟩ := rcc_others h1 h2
  unfold State.store
  simp only [n, f, sr, u, t, dc, ad, c, g, hr, Bool.false_eq_true, ↓reduceIte]

theorem readReg_plain {a : Nat} (h1 : rccBase ≤ a) (h2 : a < rccBase + 0x400) (h : a ≠ RCC.CR.addr)
    (s : State) : s.readReg a = s.reg a := by
  unfold State.readReg
  have hp : a ≠ PWR.VOSSR.addr := by unfold PWR.VOSSR.addr rccBase at *; omega
  have hd : a ≠ DBGMCU.IDCODE.addr := by unfold DBGMCU.IDCODE.addr rccBase at *; omega
  simp only [hp, h, hd, ↓reduceIte]

theorem rcc_load_ok {a : Nat} {r : Register} (h : rcc a = some r) (s : State) {w : Unmodelled}
    (hw : s.load (BitVec.ofNat 32 a) .word = .stuck w) : w = .unclocked := by
  obtain ⟨h4, h1, h2, q, hr⟩ := rcc_some h
  rw [load_rcc h1 h2 hr] at hw
  simp only [h4, bne_self_eq_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hw
  split at hw
  · cases hw
    rfl
  · cases hw

theorem rcc_owned {a : Nat} (hc : rccAccepts (.owned a)) (p : Profile Choice) :
    (Claim.owned a).Holds platform p := by
  simp only [rccAccepts] at hc
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hc
  exact fun s _ hw => rcc_load_ok hr s hw

theorem rcc_readOnly {a : Nat} (hc : rccAccepts (.readOnly a)) (p : Profile Choice) :
    (Claim.readOnly a).Holds platform p := by
  simp only [rccAccepts, Bool.and_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨hs, hw⟩ := hc
  obtain ⟨r, hr0⟩ := Option.isSome_iff_exists.mp hs
  refine ⟨fun s _ hw => rcc_load_ok hr0 s hw, fun s z v => ?_⟩
  obtain ⟨-, h1, h2, q, hr⟩ := rcc_some hr0
  change Claim.IsStuck (State.store _ _ _ _)
  rw [store_rcc h1 h2 hr]
  have f1 : a ≠ FLASH.ACR.addr := by unfold FLASH.ACR.addr rccBase at *; omega
  have f2 : a ≠ FLASH.ECCDETR.addr := by unfold FLASH.ECCDETR.addr rccBase at *; omega
  have f3 : a ≠ PWR.VOSCR.addr := by unfold PWR.VOSCR.addr rccBase at *; omega
  simp only [writable, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_false_iff,
    beq_eq_false_iff_ne, ne_eq] at hw
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10⟩ := hw
  simp only [f1, f2, f3, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, decide_false, Bool.or_self, Bool.false_eq_true,
    ↓reduceIte]
  split <;> exact ⟨_, rfl⟩

theorem rcc_widths {a : Nat} {bits : List Nat} (hc : rccAccepts (.widths a bits))
    (p : Profile Choice) : (Claim.widths a bits).Holds platform p := by
  simp only [rccAccepts, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨hs, rfl⟩ := hc
  obtain ⟨r, hr0⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨-, h1, h2, q, hr⟩ := rcc_some hr0
  intro s z hz
  have hw : (z != .word) = true := by cases z <;> simp_all [Size.bits, Size.bytes]
  refine ⟨?_, fun v => ?_⟩
  · change Claim.IsStuck (State.load _ _ _)
    rw [load_rcc h1 h2 hr]
    simp only [hw, Bool.true_or, ↓reduceIte]
    exact ⟨_, rfl⟩
  · change Claim.IsStuck (State.store _ _ _ _)
    rw [store_rcc h1 h2 hr]
    simp only [hw, Bool.true_or, ↓reduceIte]
    exact ⟨_, rfl⟩

theorem enables_in {a : Nat} (h : a ∈ enables) :
    rccBase ≤ a ∧ a < rccBase + 0x400 ∧ a % 4 = 0 ∧ a ≠ RCC.CR.addr ∧
      (State.register? a).isSome := by
  simp only [enables, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide, by decide, by decide, by decide +kernel⟩

theorem rcc_latches {a m : Nat} (hc : rccAccepts (.latches a m)) (p : Profile Choice) :
    (Claim.latches a m).Holds platform p := by
  simp only [rccAccepts, Bool.and_eq_true, List.contains_iff_mem] at hc
  obtain ⟨he, hc⟩ := hc
  split at hc
  · rename_i r hr0
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨hm, hmask⟩ := hc
    obtain ⟨h4, h1, h2, q, hr⟩ := rcc_some hr0
    obtain ⟨-, -, -, hcr, -⟩ := enables_in he
    intro s w
    change Ensures p (State.store _ _ _ _) fun t => Ensures p (State.load _ _ _) _
    rw [store_rcc h1 h2 hr]
    have hst : (if a = FLASH.ACR.addr || a = FLASH.ECCDETR.addr then
        (if s.flashClocked then pure (s.put a (r.write (s.reg a) w)) else .stuck .unclocked : Tree State)
      else if a = PWR.VOSCR.addr then pure (s.put a (r.write (s.reg a) w))
      else if a = RCC.CR.addr then s.writeRcc w
      else if a = RCC.CFGR1.addr then pure (s.put a (r.write (s.reg a) w))
      else if a = RCC.CFGR2.addr then
        let new := r.write (s.reg a) w
        if RCC.CFGR2.AHB1DIS.get new = 1 || RCC.CFGR2.AHB2DIS.get new = 1 ||
            RCC.CFGR2.AHB4DIS.get new = 1 || RCC.CFGR2.APB1DIS.get new = 1 ||
            RCC.CFGR2.APB2DIS.get new = 1 || RCC.CFGR2.APB3DIS.get new = 1 then .stuck .feature
        else pure (s.put a new)
      else if a = RCC.PLL1CFGR.addr || a = RCC.PLL1DIVR.addr || a = RCC.PLL1FRACR.addr then
        s.writePll r a w
      else if a = RCC.AHB1ENR.addr || a = RCC.AHB2ENR.addr || a = RCC.APB1LENR.addr ||
          a = RCC.APB2ENR.addr then pure (s.put a (r.write (s.reg a) w))
      else .stuck .register) = pure (s.put a (r.write (s.reg a) w)) := by
      simp only [enables, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl <;> simp (config := { decide := true }) only [↓reduceIte,
        Bool.or_false, Bool.false_or, Bool.or_true, Bool.true_or, decide_true, decide_false]
    simp only [h4, bne_self_eq_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hst]
    refine Ensures.pure ?_
    rw [load_rcc h1 h2 hr]
    simp only [h4, bne_self_eq_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    split
    · exact Ensures.stuck
    · refine Ensures.pure ?_
      rw [readReg_plain h1 h2 hcr, State.put_reg, ite_eq_left rfl, ← hmask]
      exact Register.write_masked hm _ _
  · cases hc

section Gates
variable {p : Profile Choice}

/-- A word load of an enable register reads it, if it answers. -/
theorem load_enable {en : Nat} (he : en ∈ enables) (s : State) {Q : Word × State → Prop}
    (h : Q (s.reg en, s)) : Ensures p (s.load (BitVec.ofNat 32 en) .word) Q := by
  obtain ⟨h1, h2, h4, hcr, hs⟩ := enables_in he
  obtain ⟨⟨q, r⟩, hr⟩ := Option.isSome_iff_exists.mp hs
  rw [load_rcc h1 h2 hr]
  simp only [h4, bne_self_eq_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  split
  · exact Ensures.stuck
  · exact Ensures.pure (by rw [readReg_plain h1 h2 hcr]; exact h)

theorem field_bit {f : Field} (hw : f.width = 1) (v : Word) :
    decide (f.get v = 1) = Claim.bit v f.lsb := by
  simp only [Field.get, Claim.bit, hw, BitVec.toNat_ushiftRight, Nat.pow_one]

theorem ret_ne {α : Type} {x : α} : (pure x : Tree α) ≠ .stuck .unclocked := nofun

/-- What a gate claim asks of the words of a block, given how loads and stores there go. -/
def GateOk (s : State) (on : Bool) (a : Nat) : Prop :=
  (on = false → Claim.IsStuck (s.load (BitVec.ofNat 32 a) .word) ∧
    ∀ v, Claim.IsStuck (s.store (BitVec.ofNat 32 a) .word v)) ∧
  (on = true → s.load (BitVec.ofNat 32 a) .word ≠ .stuck .unclocked)

theorem gpio_gate {n a : Nat} (hn : n < gpioPorts) (h1 : gpioBase + 0x400 * n ≤ a)
    (h2 : a < gpioBase + 0x400 * n + 0x400) (h4 : a % 4 = 0) (s : State) :
    GateOk s (Claim.bit (s.reg RCC.AHB2ENR.addr) n) a := by
  have hl : Gpio.locate a = some (n, a - (gpioBase + 0x400 * n)) := by
    unfold Gpio.locate
    unfold gpioBase gpioPorts at *
    rw [ite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)]
    simp only [Option.some.injEq, Prod.mk.injEq]
    omega
  have hb : s.gpioClocked n = Claim.bit (s.reg RCC.AHB2ENR.addr) n := by
    simp only [State.gpioClocked, Gpio.bit, Claim.bit]
  cases hreg : State.register? a with
  | none =>
    obtain ⟨f, sr, u, t, ad, c, nn⟩ := others hl .word
    have hl' : s.load (BitVec.ofNat 32 a) .word = .stuck .address := by
      unfold State.load
      simp only [nn, f, sr, u, t, dac_none hl, ad, hl, hreg, common_false hl, Bool.false_eq_true, ↓reduceIte]
    have hs' : ∀ v, s.store (BitVec.ofNat 32 a) .word v = .stuck .address := by
      intro v
      unfold State.store
      simp only [nn, f, sr, u, t, dac_none hl, ad, hl, hreg, common_false hl, Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun _ => ⟨⟨_, hl'⟩, fun v => ⟨_, hs' v⟩⟩, fun _ => by rw [hl']; nofun⟩
  | some pr =>
    obtain ⟨q, r⟩ := pr
    refine ⟨fun hoff => ⟨?_, fun v => ?_⟩, fun hon => ?_⟩
    · rw [load_gpio hl hreg]
      simp only [h4, hb, hoff, bne_self_eq_false, Bool.or_false, Bool.false_eq_true, Bool.not_false,
        ↓reduceIte]
      exact ⟨_, rfl⟩
    · rw [store_gpio hl hreg]
      simp only [h4, hb, hoff, bne_self_eq_false, Bool.or_false, Bool.false_eq_true, Bool.not_false,
        ↓reduceIte]
      exact ⟨_, rfl⟩
    · rw [load_gpio hl hreg]
      simp only [h4, hb, hon, bne_self_eq_false, Bool.or_false, Bool.false_eq_true, Bool.not_true,
        ↓reduceIte]
      repeat' split
      all_goals nofun

theorem usart_gate {i : Usart.Instance} (hi : i = Usart.usart2 ∨ i = Usart.usart3) {a : Nat}
    (h1 : i.base ≤ a) (h2 : a < i.base + 0x400) (h4 : a % 4 = 0) (s : State) :
    GateOk s (Claim.bit (s.reg RCC.APB1LENR.addr) i.clock.lsb) a := by
  have hl : Usart.locate a = some (i, a - i.base) := by
    unfold Usart.locate Usart.all
    rcases hi with rfl | rfl
    · rw [List.find?_cons_of_pos]
      · rfl
      · simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨h1, h2⟩
    · rw [List.find?_cons_of_neg, List.find?_cons_of_pos]
      · rfl
      · simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨h1, h2⟩
      · simp only [Usart.usart2, Bool.and_eq_true, not_and]
        intro _ h5
        have := of_decide_eq_true h5
        simp only [Usart.usart3] at h1
        omega
  have hw : i.clock.width = 1 := by rcases hi with rfl | rfl <;> rfl
  have hb : s.usartClocked i = Claim.bit (s.reg RCC.APB1LENR.addr) i.clock.lsb := by
    unfold State.usartClocked
    exact field_bit hw _
  have hbase : 0x4000_0000 ≤ i.base := by rcases hi with rfl | rfl <;> decide
  obtain ⟨f, sr, n⟩ := high (a := a) (by omega)
    (by rcases hi with rfl | rfl <;> simp only [Usart.usart2, Usart.usart3] at h2 <;> omega) .word
  refine ⟨fun hoff => ⟨?_, fun v => ?_⟩, fun hon => ?_⟩
  · unfold State.load
    simp only [n, f, sr, hl, h4, hb, hoff, bne_self_eq_false, Bool.or_false, Bool.false_eq_true,
      Bool.not_false, ↓reduceIte]
    exact ⟨_, rfl⟩
  · unfold State.store
    simp only [n, f, sr, hl, h4, hb, hoff, bne_self_eq_false, Bool.or_false, Bool.false_eq_true,
      Bool.not_false, ↓reduceIte]
    exact ⟨_, rfl⟩
  · unfold State.load
    simp only [n, f, sr, hl, h4, hb, hon, bne_self_eq_false, Bool.or_false, Bool.false_eq_true,
      Bool.not_true, ↓reduceIte]
    unfold State.usartLoad
    repeat' split
    all_goals nofun

theorem usart_none {a : Nat} (h : 0x4000_4C00 ≤ a) : Usart.locate a = none := by
  unfold Usart.locate
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  intro i hi
  simp only [Usart.all, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl <;>
  · simp only [Usart.usart2, Usart.usart3, Bool.and_eq_true, not_and]
    intro h3 h4
    have := of_decide_eq_true h4
    omega

/-- The bit of APB2ENR that clocks each timer. -/
def timBit : Tim.Unit → Nat
  | .one => 11
  | .eight => 13

theorem tim_gate (i : Tim.Unit) {a : Nat} (h1 : Tim.base i ≤ a) (h2 : a < Tim.base i + 0x400)
    (h4 : a % 4 = 0) (s : State) : GateOk s (Claim.bit (s.reg RCC.APB2ENR.addr) (timBit i)) a := by
  have ht := Tim.locate_of i h1 h2
  have hb : s.timClocked i = Claim.bit (s.reg RCC.APB2ENR.addr) (timBit i) := by
    cases i
    · unfold State.timClocked State.get
      exact field_bit (f := RCC.APB2ENR.TIM1EN) rfl _
    · unfold State.timClocked State.get
      exact field_bit (f := RCC.APB2ENR.TIM8EN) rfl _
  have hr : 0x4001_2C00 ≤ Tim.base i ∧ Tim.base i + 0x400 ≤ 0x4001_3800 := by
    cases i <;> simp only [Tim.base_one, Tim.base_eight] <;> omega
  have hu := usart_none (a := a) (by omega)
  obtain ⟨f, sr, n⟩ := high (a := a) (by omega) (by omega) .word
  refine ⟨fun hoff => ⟨?_, fun v => ?_⟩, fun hon => ?_⟩
  · unfold State.load
    simp only [n, f, sr, hu, ht, h4, hb, hoff, bne_self_eq_false, Bool.or_false, Bool.false_eq_true,
      Bool.not_false, ↓reduceIte]
    exact ⟨_, rfl⟩
  · unfold State.store
    simp only [n, f, sr, hu, ht, h4, hb, hoff, bne_self_eq_false, Bool.or_false, Bool.false_eq_true,
      Bool.not_false, ↓reduceIte]
    exact ⟨_, rfl⟩
  · unfold State.load
    simp only [n, f, sr, hu, ht, h4, hb, hon, bne_self_eq_false, Bool.or_false, Bool.false_eq_true,
      Bool.not_true, ↓reduceIte]
    unfold State.timLoad
    repeat' split
    all_goals nofun

theorem adc_bit (s : State) : s.adcClocked = Claim.bit (s.reg RCC.AHB2ENR.addr) 10 := by
  unfold State.adcClocked State.get
  exact field_bit (f := RCC.AHB2ENR.ADC12EN) rfl _

theorem adc_gate {a : Nat} (h1 : Adc.base ≤ a) (h2 : a < Adc.base + 0x100) (h4 : a % 4 = 0)
    (s : State) : GateOk s (Claim.bit (s.reg RCC.AHB2ENR.addr) 10) a := by
  have hd : Adc.locate a = some (a - Adc.base) := by
    unfold Adc.locate
    rw [ite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)]
  have hb := adc_bit s
  unfold Adc.base at h1 h2
  have hu := usart_none (a := a) (by omega)
  have ht : Tim.locate a = none := Tim.locate_none (by omega)
  have hdc : Dac.locate a = none := Dac.locate_none (Or.inl (by unfold Dac.base; omega))
  obtain ⟨f, sr, n⟩ := high (a := a) (by omega) (by omega) .word
  refine ⟨fun hoff => ⟨?_, fun v => ?_⟩, fun hon => ?_⟩
  · unfold State.load
    simp only [n, f, sr, hu, ht, hdc, hd, h4, hb, hoff, bne_self_eq_false, Bool.or_false,
      Bool.false_eq_true, Bool.not_false, ↓reduceIte]
    exact ⟨_, rfl⟩
  · unfold State.store
    simp only [n, f, sr, hu, ht, hdc, hd, h4, hb, hoff, bne_self_eq_false, Bool.or_false,
      Bool.false_eq_true, Bool.not_false, ↓reduceIte]
    exact ⟨_, rfl⟩
  · unfold State.load
    simp only [n, f, sr, hu, ht, hdc, hd, h4, hb, hon, bne_self_eq_false, Bool.or_false,
      Bool.false_eq_true, Bool.not_true, ↓reduceIte]
    unfold State.adcLoad
    repeat' split
    all_goals nofun

theorem adcc_gate {a : Nat} (h1 : Adc.common ≤ a) (h2 : a < Adc.common + 0x100) (h4 : a % 4 = 0)
    (s : State) : GateOk s (Claim.bit (s.reg RCC.AHB2ENR.addr) 10) a := by
  have hb := adc_bit s
  have hc : (decide (Adc.common ≤ a) && decide (a < Adc.common + 0x100)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h1, h2⟩
  unfold Adc.common at h1 h2
  have hu := usart_none (a := a) (by omega)
  have ht : Tim.locate a = none := Tim.locate_none (by omega)
  have hdc : Dac.locate a = none := Dac.locate_none (Or.inl (by unfold Dac.base; omega))
  have hd : Adc.locate a = none := by
    unfold Adc.locate Adc.base
    rw [ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)]
  obtain ⟨f, sr, n⟩ := high (a := a) (by omega) (by omega) .word
  refine ⟨fun hoff => ⟨?_, fun v => ?_⟩, fun hon => ?_⟩
  · unfold State.load
    simp only [n, f, sr, hu, ht, hdc, hd, hc, h4, hb, hoff, bne_self_eq_false, Bool.or_false,
      Bool.false_eq_true, Bool.not_false, ↓reduceIte]
    exact ⟨_, rfl⟩
  · unfold State.store
    simp only [n, f, sr, hu, ht, hdc, hd, hc, h4, hb, hoff, bne_self_eq_false, Bool.or_false,
      Bool.false_eq_true, Bool.not_false, ↓reduceIte]
    exact ⟨_, rfl⟩
  · unfold State.load
    simp only [n, f, sr, hu, ht, hdc, hd, hc, h4, hb, hon, bne_self_eq_false, Bool.or_false,
      Bool.false_eq_true, Bool.not_true, ↓reduceIte]
    repeat' split
    all_goals nofun

theorem rcc_gates {en b lo hi : Nat} (hc : rccAccepts (.gates en b lo hi)) (p : Profile Choice) :
    (Claim.gates en b lo hi).Holds platform p := by
  simp only [rccAccepts, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  obtain ⟨⟨e, n, l, h⟩, hm, ⟨⟨⟨he, hn⟩, hl⟩, hh⟩⟩ := hc
  subst he hn
  dsimp only at hl hh
  have go : e ∈ enables → (∀ s a, l ≤ a → a < h → a % 4 = 0 → GateOk s (Claim.bit (s.reg e) n) a) →
      (Claim.gates e n lo hi).Holds platform p := by
    intro hen hg s
    refine load_enable hen s ?_
    intro a h1 h2 h4
    exact hg s a (by omega) (by omega) h4
  simp only [gateBlocks, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  rcases hm with ⟨k, hk, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · exact go (by simp [enables]) fun s a h1 h2 h4 => gpio_gate hk h1 h2 h4 s
  · exact go (by simp [enables]) fun s a h1 h2 h4 => usart_gate (.inl rfl) h1 h2 h4 s
  · exact go (by simp [enables]) fun s a h1 h2 h4 => usart_gate (.inr rfl) h1 h2 h4 s
  · exact go (by simp [enables]) fun s a h1 h2 h4 => tim_gate .one h1 h2 h4 s
  · exact go (by simp [enables]) fun s a h1 h2 h4 => tim_gate .eight h1 h2 h4 s
  · exact go (by simp [enables]) fun s a h1 h2 h4 => adc_gate h1 h2 h4 s
  · exact go (by simp [enables]) fun s a h1 h2 h4 => adcc_gate h1 h2 h4 s

theorem rcc_holds {c : Claim} (hc : rccAccepts c) (p : Profile Choice) : c.Holds platform p := by
  cases c with
  | owned => exact rcc_owned hc p
  | readOnly => exact rcc_readOnly hc p
  | widths => exact rcc_widths hc p
  | latches => exact rcc_latches hc p
  | gates => exact rcc_gates hc p
  | _ => simp [rccAccepts] at hc

end Gates

end Model
end Stm32h5

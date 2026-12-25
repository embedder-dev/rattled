module

public import Chip.Desc.Claim
public import Stm32h5.Proofs.Frame

/-! What `desc/model.json` says about the GPIO ports holds of the platform: `Model.gpioAccepts`
says which claims the GPIO model meets, and `Model.gpio_holds` proves that each one it accepts
holds. -/

-- Each proof runs one simp set over cases where different lemmas apply.
set_option linter.unusedSimpArgs false

@[expose] public section
namespace Stm32h5
open Chip Chip.Desc Chip.DevTree Stm32h5.Desc

namespace Model

/-- GPIO registers that the model answers. LCKR and SECCFGR are stuck. -/
def ownedOffs : List Nat :=
  [Gpio.moder, Gpio.otyper, 0x08, 0x0C, Gpio.idr, Gpio.odr, Gpio.bsrr, Gpio.afrl, Gpio.afrh,
    Gpio.brr, 0x2C]

def gpio (a : Nat) : Option (Nat × Nat) :=
  if a % 4 == 0 && (State.register? a).isSome then Gpio.locate a else none

theorem gpio_some {a port off : Nat} (h : gpio a = some (port, off)) :
    a % 4 = 0 ∧ (State.register? a).isSome ∧ Gpio.locate a = some (port, off) := by
  unfold gpio at h
  split at h
  · rename_i c
    simp only [Bool.and_eq_true, beq_iff_eq] at c
    exact ⟨c.1, c.2, h⟩
  · cases h

/-- Nothing but the GPIO ports sits in their block. -/
theorem others {a port off : Nat} (h : Gpio.locate a = some (port, off)) (z : Size) :
    State.inFlash a z = false ∧ State.inSram a z = false ∧ Usart.locate a = none ∧
      Tim.locate a = none ∧ Adc.locate a = none ∧ ¬ (Adc.common ≤ a ∧ a < Adc.common + 0x100) ∧
      (BitVec.ofNat 32 a).toNat = a := by
  obtain ⟨rfl, hp, ho⟩ := State.locate_some h
  unfold gpioPorts at hp
  unfold gpioBase
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [State.inFlash, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    unfold flashBase flashSize
    omega
  · simp only [State.inSram, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    unfold sram1Base sramEnd
    omega
  · unfold Usart.locate
    rw [Option.map_eq_none_iff, List.find?_eq_none]
    intro i hi
    simp only [Usart.all, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · simp only [Usart.usart2, Usart.usart3, Bool.and_eq_true, not_and]
      intro h1 h2
      have := of_decide_eq_true h1
      have := of_decide_eq_true h2
      omega
  · unfold Tim.locate
    split
    · rename_i c
      simp only [Bool.and_eq_true] at c
      have := of_decide_eq_true c.1
      have := of_decide_eq_true c.2
      simp only [Tim.base] at *
      omega
    · split
      · rename_i c
        simp only [Bool.and_eq_true] at c
        have := of_decide_eq_true c.1
        have := of_decide_eq_true c.2
        simp only [Tim.base] at *
        omega
      · rfl
  · unfold Adc.locate
    split
    · rename_i c
      simp only [Bool.and_eq_true] at c
      have := of_decide_eq_true c.1
      have := of_decide_eq_true c.2
      unfold Adc.base at *
      omega
    · rfl
  · unfold Adc.common
    omega
  · rw [BitVec.toNat_ofNat]
    omega

theorem dac_none {a port off : Nat} (h : Gpio.locate a = some (port, off)) :
    Dac.locate a = none := by
  obtain ⟨rfl, hp, ho⟩ := State.locate_some h
  unfold gpioPorts at hp
  exact Dac.locate_none (by unfold gpioBase Dac.base; omega)

theorem common_false {a port off : Nat} (h : Gpio.locate a = some (port, off)) :
    (decide (Adc.common ≤ a) && decide (a < Adc.common + 0x100)) = false := by
  have c := (others h .word).2.2.2.2.2.1
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
  omega

theorem load_gpio {a port off : Nat} (h : Gpio.locate a = some (port, off)) {pr}
    (hr : State.register? a = some pr) (s : State) (z : Size) :
    s.load (BitVec.ofNat 32 a) z =
      if z != .word || a % 4 != 0 then .stuck .register
      else if !s.gpioClocked port then .stuck .unclocked
      else if off = Gpio.idr then pure (s.readIdr port, s)
      else if off = Gpio.bsrr || off = Gpio.brr then pure (0, s)
      else if off = Gpio.lckr || off = Gpio.seccfgr then .stuck .register
      else pure (s.reg a, s) := by
  obtain ⟨f, sr, u, t, ad, -, n⟩ := others h z
  unfold State.load
  simp only [n, f, sr, u, t, dac_none h, ad, h, hr, common_false h, Bool.false_eq_true, ↓reduceIte]

theorem store_gpio {a port off : Nat} (h : Gpio.locate a = some (port, off)) {q r}
    (hr : State.register? a = some (q, r)) (s : State) (z : Size) (v : Word) :
    s.store (BitVec.ofNat 32 a) z v =
      if z != .word || a % 4 != 0 then .stuck .register
      else if !s.gpioClocked port then .stuck .unclocked
      else s.writeGpio port off r v >>= s.timsAfterPin := by
  obtain ⟨f, sr, u, t, ad, -, n⟩ := others h z
  unfold State.store
  simp only [n, f, sr, u, t, dac_none h, ad, h, hr, common_false h, Bool.false_eq_true, ↓reduceIte]

/-- `u` has `t`'s registers outside TIM1's and TIM8's blocks. -/
def OutsideTim (t u : State) : Prop := ∀ b, ¬ State.inTim b → u.reg b = t.reg b

theorem outside_tSet {t u : State} {i : Tim.Unit} {off : Nat} (ho : off < 0x400) (f : Field)
    (x : Bool) (h : OutsideTim t u) : OutsideTim t (u.tSet i off f x) := by
  intro b hb
  simp only [State.tSet, State.set_reg]
  split
  · rename_i e
    subst e
    exact absurd (by cases i <;> simp only [State.inTim, Tim.base] <;> omega) hb
  · exact h b hb

section
variable {p : Profile Choice}

theorem timBreak_outside {t : State} {i : Tim.Unit} {Q : State → Prop}
    (hk : ∀ u, OutsideTim t u → Q u) : Ensures p (t.timBreak i) Q := by
  unfold State.timBreak
  extract_lets
  have h0 : OutsideTim t ((t.tSet i Tim.bdtr TIM1.BDTR.MOE false).tSet i Tim.sr TIM1.SR.BIF true) :=
    outside_tSet (by decide) _ _ (outside_tSet (by decide) _ _ fun _ _ => rfl)
  split
  · refine State.bind_all fun _ => ?_
    exact Ensures.pure (hk _ (by split <;> exact h0))
  · exact Ensures.pure (hk _ h0)

theorem timAfterPin_outside (s : State) (i : Tim.Unit) (t : State) :
    Ensures p (s.timAfterPin i t) (OutsideTim t) := by
  unfold State.timAfterPin
  extract_lets jp
  have hk : ∀ u, OutsideTim t u → Ensures p (jp u) (OutsideTim t) :=
    fun _ h => State.bind_all fun _ => State.bind_all fun _ => Ensures.pure h
  repeat' (first
    | split
    | exact Ensures.bind' (timBreak_outside hk)
    | exact Ensures.bind' (Ensures.pure (hk _ fun _ _ => rfl)))

theorem timsAfterPin_outside (s t : State) : Ensures p (s.timsAfterPin t) (OutsideTim t) := by
  unfold State.timsAfterPin
  exact Ensures.bind' ((timAfterPin_outside s .one t).mono fun a ha =>
    (timAfterPin_outside s .eight a).mono fun _ hd b hb => (hd b hb).trans (ha b hb))

end

end Model

namespace Model

/-- The claims about GPIO that the model meets. -/
def gpioAccepts : Claim → Bool
  | .owned a => match gpio a with
    | some (_, off) => ownedOffs.contains off
    | none => false
  | .stuck a => match gpio a with
    | some (_, off) => off == Gpio.lckr || off == Gpio.seccfgr
    | none => false
  | .widths a bits => (gpio a).isSome && bits == [32]
  | .readsAs a _ width value => match gpio a with
    | some (_, off) => (off == Gpio.bsrr || off == Gpio.brr) && value == 0 && width ≤ 32
    | none => false
  | .effect src sb dst db does unlessSet => match gpio src, gpio dst with
    | some (port, off), some (port', off') =>
      port == port' && off' == Gpio.odr && sb < 32 && match does with
        | .set => off == Gpio.bsrr && sb < 16 && db == sb
        | .clear => (off == Gpio.bsrr && 16 ≤ sb && db == sb - 16 && unlessSet == [db]) ||
            (off == Gpio.brr && sb < 16 && db == sb)
        | .toggle => false
    | _, _ => false
  | _ => false

theorem owned_holds {a : Nat} (hc : gpioAccepts (.owned a)) (p : Profile Choice) :
    (Claim.owned a).Holds platform p := by
  simp only [gpioAccepts] at hc
  split at hc
  · rename_i port off hg
    obtain ⟨h4, hr, hl⟩ := gpio_some hg
    obtain ⟨pr, hr⟩ := Option.isSome_iff_exists.mp hr
    intro s w hw
    change State.load _ _ _ = _ at hw
    rw [load_gpio hl hr] at hw
    simp only [ownedOffs, List.contains_eq_any_beq, List.any_cons, List.any_nil,
      Bool.or_eq_true, beq_iff_eq, Bool.or_false] at hc
    simp only [Gpio.moder, Gpio.otyper, Gpio.idr, Gpio.odr, Gpio.bsrr, Gpio.afrl, Gpio.afrh,
      Gpio.brr] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp (config := { decide := true }) only [Gpio.idr, Gpio.bsrr, Gpio.brr, Gpio.lckr,
        Gpio.seccfgr, h4] at hw
      repeat' split at hw
      all_goals simp_all
  · cases hc

theorem stuck_holds {a : Nat} (hc : gpioAccepts (.stuck a)) (p : Profile Choice) :
    (Claim.stuck a).Holds platform p := by
  simp only [gpioAccepts] at hc
  split at hc
  · rename_i port off hg
    obtain ⟨h4, hr, hl⟩ := gpio_some hg
    obtain ⟨⟨q, r⟩, hr⟩ := Option.isSome_iff_exists.mp hr
    simp only [Bool.or_eq_true, beq_iff_eq, Gpio.lckr, Gpio.seccfgr] at hc
    intro s z
    refine ⟨?_, fun v => ?_⟩
    · change Claim.IsStuck (State.load _ _ _)
      rw [load_gpio hl hr]
      rcases hc with rfl | rfl <;>
      · repeat' split
        all_goals first | exact ⟨_, rfl⟩ | simp_all [Gpio.idr, Gpio.bsrr, Gpio.brr, Gpio.lckr, Gpio.seccfgr]
    · change Claim.IsStuck (State.store _ _ _ _)
      rw [store_gpio hl hr]
      repeat' split
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · rcases hc with rfl | rfl <;>
        · unfold State.writeGpio
          simp (config := { decide := true }) only [Gpio.bsrr, Gpio.brr, Gpio.lckr, Gpio.seccfgr,
            Gpio.idr, Bool.or_true, Bool.true_or, ↓reduceIte]
          exact ⟨_, rfl⟩
  · cases hc

theorem widths_holds {a : Nat} {bits : List Nat} (hc : gpioAccepts (.widths a bits))
    (p : Profile Choice) : (Claim.widths a bits).Holds platform p := by
  simp only [gpioAccepts, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨hg, rfl⟩ := hc
  obtain ⟨⟨port, off⟩, hg⟩ := Option.isSome_iff_exists.mp hg
  obtain ⟨-, hr, hl⟩ := gpio_some hg
  obtain ⟨⟨q, r⟩, hr⟩ := Option.isSome_iff_exists.mp hr
  intro s z hz
  have hw : (z != .word) = true := by cases z <;> simp_all [Size.bits, Size.bytes]
  refine ⟨?_, fun v => ?_⟩
  · change Claim.IsStuck (State.load _ _ _)
    rw [load_gpio hl hr]
    simp only [hw, Bool.true_or, ↓reduceIte]
    exact ⟨_, rfl⟩
  · change Claim.IsStuck (State.store _ _ _ _)
    rw [store_gpio hl hr]
    simp only [hw, Bool.true_or, ↓reduceIte]
    exact ⟨_, rfl⟩

theorem readsAs_holds {a lsb width value : Nat} (hc : gpioAccepts (.readsAs a lsb width value))
    (p : Profile Choice) : (Claim.readsAs a lsb width value).Holds platform p := by
  simp only [gpioAccepts] at hc
  split at hc
  · rename_i port off hg
    obtain ⟨h4, hr, hl⟩ := gpio_some hg
    obtain ⟨pr, hr⟩ := Option.isSome_iff_exists.mp hr
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨⟨hoff, rfl⟩, -⟩ := hc
    intro s
    change Ensures p (State.load _ _ _) _
    rw [load_gpio hl hr]
    simp only [Gpio.bsrr, Gpio.brr] at hoff
    rcases hoff with rfl | rfl <;>
    · simp (config := { decide := true }) only [Gpio.idr, Gpio.bsrr, Gpio.brr, h4, bne_self_eq_false,
        Bool.false_or, Bool.or_true, Bool.true_or, ↓reduceIte]
      split
      · exact Ensures.stuck
      · exact Ensures.pure (by simp)
  · cases hc

theorem bit_eq (x : Word) (n : Nat) : Claim.bit x n = x.getLsbD n := by
  simp only [Claim.bit, BitVec.toNat_ushiftRight, BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq,
    Nat.shiftRight_eq_div_pow]

theorem low (n : Nat) (h : n < 16) : (BitVec.ofNat 32 65535).getLsbD n = true := by
  rw [BitVec.getLsbD_ofNat, show (65535 : Nat) = 2 ^ 16 - 1 from rfl, Nat.testBit_two_pow_sub_one]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- ODR after a write of `w` to BSRR. -/
def bsrrOdr (o w : Word) : Word := (o ||| (w &&& 0xFFFF)) &&& ~~~((w >>> 16) &&& ~~~(w &&& 0xFFFF))

theorem writeGpio_bsrr {p : Profile Choice} (s : State) (port : Nat) (r : Register) (w : Word) :
    Ensures p (s.writeGpio port Gpio.bsrr r w) fun t =>
      t.reg (gpioBase + 0x400 * port + Gpio.odr) = bsrrOdr (s.portReg port Gpio.odr) w := by
  unfold State.writeGpio
  simp only [↓reduceIte]
  exact State.bind_all fun _ => Ensures.pure (by simp [bsrrOdr, State.portReg])

theorem writeGpio_brr {p : Profile Choice} (s : State) (port : Nat) (r : Register) (w : Word) :
    Ensures p (s.writeGpio port Gpio.brr r w) fun t =>
      t.reg (gpioBase + 0x400 * port + Gpio.odr) = s.portReg port Gpio.odr &&& ~~~(w &&& 0xFFFF) := by
  unfold State.writeGpio
  simp (config := { decide := true }) only [Gpio.brr, Gpio.bsrr, ↓reduceIte]
  exact State.bind_all fun _ => Ensures.pure (by simp [State.portReg])

/-- A word load of a port's ODR reads it, if it answers. -/
theorem load_odr {p : Profile Choice} {dst port : Nat} (hl : Gpio.locate dst = some (port, Gpio.odr))
    (h4 : dst % 4 = 0) {pr} (hr : State.register? dst = some pr) (u : State) {Q : Word → Prop}
    (h : Q (u.reg dst)) : Ensures p (State.load u (BitVec.ofNat 32 dst) .word) fun x => Q x.1 := by
  rw [load_gpio hl hr]
  simp (config := { decide := true }) only [Gpio.odr, Gpio.idr, Gpio.bsrr, Gpio.brr, Gpio.lckr,
    Gpio.seccfgr, h4, bne_self_eq_false, Bool.false_or, ↓reduceIte, Bool.or_self]
  split
  · exact Ensures.stuck
  · exact Ensures.pure h

theorem effect_holds {src sb dst db : Nat} {does : Does} {us : List Nat}
    (hc : gpioAccepts (.effect src sb dst db does us)) (p : Profile Choice) :
    (Claim.effect src sb dst db does us).Holds platform p := by
  simp only [gpioAccepts] at hc
  split at hc
  · rename_i port off port' off' hs hd
    obtain ⟨-, hrs, hls⟩ := gpio_some hs
    obtain ⟨h4, hrd, hld⟩ := gpio_some hd
    obtain ⟨⟨q, r⟩, hrs⟩ := Option.isSome_iff_exists.mp hrs
    obtain ⟨pr, hrd⟩ := Option.isSome_iff_exists.mp hrd
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨rfl, rfl⟩, hlt⟩, hdoes⟩ := hc
    have hdst := (State.locate_some hld).1
    have tim : ¬ State.inTim dst := by
      obtain ⟨-, hp, ho⟩ := State.locate_some hld
      simp only [State.inTim, hdst, gpioBase]
      omega
    intro s w hb hu _ _ _
    change Ensures p (State.store _ _ _ _) _
    rw [store_gpio hls hrs]
    split
    · exact Ensures.stuck
    split
    · exact Ensures.stuck
    rw [bit_eq] at hb
    cases does with
    | toggle => cases hdoes
    | set =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hdoes
      obtain ⟨⟨rfl, hsb⟩, rfl⟩ := hdoes
      refine Ensures.bind' ((writeGpio_bsrr s port r w).mono fun t1 h1 =>
        (timsAfterPin_outside s t1).mono fun u hu => ?_)
      refine load_odr (Q := fun v => Claim.bit v db = true) hld h4 hrd u ?_
      rw [hu dst tim, hdst, h1, bit_eq]
      have h32 : db < 32 := by omega
      simp only [bsrrOdr, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not,
        BitVec.getLsbD_ushiftRight, h32, decide_true, Bool.true_and, BitVec.natCast_eq_ofNat,
        BitVec.ofNat_eq_ofNat, low db hsb, hb, Bool.or_true, Bool.not_true, Bool.and_false,
        Bool.not_false, Bool.and_true]
    | clear =>
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hdoes
      rcases hdoes with ⟨⟨⟨rfl, hsb⟩, rfl⟩, rfl⟩ | ⟨⟨rfl, hsb⟩, rfl⟩
      · have hn := hu _ (List.mem_singleton_self _)
        rw [bit_eq] at hn
        refine Ensures.bind' ((writeGpio_bsrr s port r w).mono fun t1 h1 =>
          (timsAfterPin_outside s t1).mono fun u hu => ?_)
        refine load_odr (Q := fun v => Claim.bit v (sb - 16) = false) hld h4 hrd u ?_
        rw [hu dst tim, hdst, h1, bit_eq]
        have h32 : sb - 16 < 32 := by omega
        have hsb' : 16 + (sb - 16) = sb := by omega
        simp only [bsrrOdr, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not,
          BitVec.getLsbD_ushiftRight, h32, decide_true, Bool.true_and, BitVec.natCast_eq_ofNat,
          BitVec.ofNat_eq_ofNat, low (sb - 16) (by omega), hn, hb, hsb', Bool.or_false,
          Bool.and_false, Bool.not_true, Bool.not_false, Bool.and_true, Bool.false_and,
          Bool.true_and, Bool.and_not_self, Bool.not_and_self]
      · refine Ensures.bind' ((writeGpio_brr s port r w).mono fun t1 h1 =>
          (timsAfterPin_outside s t1).mono fun u hu => ?_)
        refine load_odr (Q := fun v => Claim.bit v db = false) hld h4 hrd u ?_
        rw [hu dst tim, hdst, h1, bit_eq]
        have h32 : db < 32 := by omega
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, h32, decide_true, Bool.true_and,
          BitVec.natCast_eq_ofNat, BitVec.ofNat_eq_ofNat, low db hsb, hb, Bool.and_true,
          Bool.not_true, Bool.and_false]
  · cases hc

theorem gpio_holds {c : Claim} (hc : gpioAccepts c) (p : Profile Choice) : c.Holds platform p := by
  cases c with
  | owned => exact owned_holds hc p
  | stuck => exact stuck_holds hc p
  | widths => exact widths_holds hc p
  | readsAs => exact readsAs_holds hc p
  | effect => exact effect_holds hc p
  | _ => simp [gpioAccepts] at hc

end Model
end Stm32h5

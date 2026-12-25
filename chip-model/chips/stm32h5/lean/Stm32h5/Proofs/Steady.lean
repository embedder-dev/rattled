module

public import Stm32h5.Proofs.Frame

@[expose] public section
namespace Stm32h5
open Chip Chip.Desc Chip.DevTree Stm32h5.Desc

namespace Bits

theorem get_eq_of_bits {f : Field} {u v : Word}
    (h : ∀ k, f.lsb ≤ k → k < f.lsb + f.width → u.getLsbD k = v.getLsbD k) :
    f.get u = f.get v := by
  unfold Field.get
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hk : k < f.width
  · simp only [hk, decide_true, Bool.true_and]
    have := h (f.lsb + k) (by omega) (by omega)
    simpa [BitVec.getLsbD] using this
  · simp [hk]

theorem set_bit_apart (g : Field) (v : Word) (x : Nat) (k : Nat)
    (hk : k < g.lsb ∨ g.lsb + g.width ≤ k) : (g.set v x).getLsbD k = v.getLsbD k := by
  unfold Field.set Field.mask
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat,
    Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
  by_cases h32 : k < 32
  · simp only [h32, decide_true, Bool.true_and]
    rcases hk with hk | hk
    · have : ¬ (k ≥ g.lsb) := by omega
      simp [this]
    · have : ¬ (k - g.lsb < g.width) := by omega
      simp [this]
  · simp [h32, BitVec.getLsbD_of_ge v k (by omega)]

theorem get_set_apart (f g : Field) (v : Word) (x : Nat)
    (h : f.lsb + f.width ≤ g.lsb ∨ g.lsb + g.width ≤ f.lsb) : f.get (g.set v x) = f.get v :=
  get_eq_of_bits fun k h1 h2 => set_bit_apart g v x k (by omega)

end Bits

namespace State

/-! ## Changes local to a block -/

/-- `d` differs from `s` only in registers that `R` holds. -/
def Local (R : Nat → Prop) (s d : State) : Prop := ∀ b, ¬ R b → d.reg b = s.reg b

theorem Local.refl (R : Nat → Prop) (s : State) : Local R s s := fun _ _ => rfl

theorem Local.trans {R : Nat → Prop} {s t u : State} (h1 : Local R s t) (h2 : Local R t u) :
    Local R s u := fun b hb => (h2 b hb).trans (h1 b hb)

theorem local_put {R : Nat → Prop} {s t : State} {a : Nat} (ha : R a) (v : Word)
    (h : Local R s t) : Local R s (t.put a v) := by
  intro b hb
  simp only [put_reg]
  split
  · subst b; exact absurd ha hb
  · exact h b hb

theorem local_set {R : Nat → Prop} {s t : State} {a : Nat} (ha : R a) (f : Field) (x : Nat)
    (h : Local R s t) : Local R s (t.set a f x) := local_put ha _ h

theorem local_ite {R : Nat → Prop} {s a b : State} {c : Prop} [Decidable c] (ha : Local R s a)
    (hb : Local R s b) : Local R s (if c then a else b) := by split <;> assumption

section Tim
variable {p : Profile Choice} {s : State}

theorem local_tSet {s t : State} {i : Tim.Unit} {off : Nat} (ho : off < 0x400) (f : Field)
    (x : Bool) (h : Local inTim s t) : Local inTim s (t.tSet i off f x) :=
  local_set (by cases i <;> simp only [inTim, Tim.base] <;> omega) _ _ h

theorem local_tWith {s t : State} {i : Tim.Unit} (u : Tim.Hidden) (h : Local inTim s t) :
    Local inTim s (t.tWith i u) := h

theorem local_timDirect {s t : State} {i : Tim.Unit} (h : Local inTim s t) :
    Local inTim s (t.timDirect i) := h

theorem local_timUpdate {s t : State} {i : Tim.Unit} (q : Bool) (h : Local inTim s t) :
    Local inTim s (t.timUpdate i q) := by
  unfold timUpdate
  extract_lets
  repeat' (first
    | assumption
    | decide
    | (apply local_ite)
    | (apply local_tSet ?_)
    | (apply local_tWith))

macro "local_tim" : tactic => `(tactic| repeat' (first
  | (with_reducible apply local_ite)
  | (with_reducible apply local_timDirect)
  | (with_reducible apply local_timUpdate)
  | (with_reducible refine local_tSet (by first | decide | assumption) _ _ ?_)
  | (with_reducible apply local_tWith)
  | (with_reducible exact Local.refl _ _)
  | assumption))

theorem timBreak_local {t : State} {i : Tim.Unit} {Q : State → Prop} (ht : Local inTim s t)
    (hk : ∀ u, Local inTim s u → Q u) : Ensures p (t.timBreak i) Q := by
  unfold timBreak
  extract_lets
  split
  · refine bind_all fun _ => ?_
    exact Ensures.pure (hk _ (by local_tim))
  · exact Ensures.pure (hk _ (by local_tim))

theorem timLoad_local (i : Tim.Unit) (off : Nat) :
    Ensures p (s.timLoad i off) fun x => Local inTim s x.2 := by
  unfold timLoad
  repeat' (first
    | extract_lets
    | split
    | with_reducible exact Ensures.stuck
    | (refine bind_all fun _ => ?_)
    | (with_reducible exact Ensures.pure (Local.refl _ _)))

theorem timAfterPin_local (i : Tim.Unit) (t : State) : Ensures p (s.timAfterPin i t) (Local inTim t) := by
  unfold timAfterPin
  extract_lets jp
  have hk : ∀ u, Local inTim t u → Ensures p (jp u) (Local inTim t) :=
    fun _ h => bind_all fun _ => bind_all fun _ => Ensures.pure h
  repeat' (first
    | split
    | exact Ensures.bind' (timBreak_local (Local.refl _ t) hk)
    | exact Ensures.bind' (Ensures.pure (hk _ (local_tWith _ (Local.refl _ t))))
    | exact Ensures.bind' (Ensures.pure (hk _ (Local.refl _ t))))

theorem timsAfterPin_local (t : State) : Ensures p (s.timsAfterPin t) (Local inTim t) := by
  unfold timsAfterPin
  exact Ensures.bind' ((timAfterPin_local .one t).mono fun a ha =>
    (timAfterPin_local .eight a).mono fun _ hd => ha.trans hd)

theorem timSettling_local (i : Tim.Unit) : ∀ t ∈ s.timSettling i, Ensures p t (Local inTim s) := by
  intro t ht
  dsimp only [timSettling] at ht
  split at ht
  · cases ht
  simp only [List.mem_append] at ht
  rcases ht with ((h | h) | h) | h
  · split at h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      subst h
      exact timShow_ens (local_timUpdate false (Local.refl _ s))
    · cases h
  · split at h
    · obtain ⟨ch, _, hc⟩ := List.mem_filterMap.mp h
      split at hc
      · cases hc
        exact Ensures.pure (local_tSet (by decide) _ _ (Local.refl _ s))
      · cases hc
    · cases h
  · split at h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      subst h
      exact Ensures.bind' (timBreak_local (Local.refl _ s) fun _ h => timShow_ens h)
    · cases h
  · split at h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      subst h
      exact Ensures.pure (local_tSet (by decide) _ _ (Local.refl _ s))
    · cases h

end Tim

section Adc
variable {p : Profile Choice} {s : State}

theorem adc_off_in {c : Nat} (hc : c < 0x400) : inAdc (Adc.base + c) := by
  simp only [inAdc]; omega

theorem local_aSet {s t : State} {off : Nat} (ho : off < 0x400) (f : Field) (x : Bool)
    (h : Local inAdc s t) : Local inAdc s (t.aSet off f x) := local_set (adc_off_in ho) _ _ h

theorem local_aWith {s t : State} (u : Adc.Hidden) (h : Local inAdc s t) :
    Local inAdc s (t.aWith u) := h

macro "local_adc" : tactic => `(tactic| repeat' (first
  | (with_reducible apply local_ite)
  | (with_reducible refine local_aSet (by first | decide | omega) _ _ ?_)
  | (with_reducible apply local_aWith)
  | (with_reducible refine local_set (adc_off_in (by first | decide | omega)) _ _ ?_)
  | (with_reducible refine local_put (adc_off_in (by first | decide | omega)) _ ?_)
  | (with_reducible exact Local.refl _ _)
  | assumption))

macro "local_adc_tree" : tactic => `(tactic| repeat' (first
  | extract_lets
  | (with_reducible refine ens_ite (fun _ => ?_) (fun _ => ?_))
  | split
  | with_reducible exact Ensures.stuck
  | (with_reducible refine Ensures.bind' ?_)
  | (with_reducible refine ens_map ?_)
  | (with_reducible refine ens_any fun _ _ => ?_; try dsimp (config := { zeta := false }) only)
  | (with_reducible refine Ensures.pure ?_; try dsimp (config := { zeta := false }) only)
  | local_adc))

theorem adcLoad_local (off : Nat) : Ensures p (s.adcLoad off) fun x => Local inAdc s x.2 := by
  unfold adcLoad
  local_adc_tree

theorem adcConvert_local : Ensures p s.adcConvert (Local inAdc s) := by
  unfold adcConvert
  local_adc_tree

theorem adcSettling_local : ∀ t ∈ s.adcSettling, Ensures p t (Local inAdc s) := by
  intro t ht
  dsimp only [adcSettling] at ht
  split at ht
  · cases ht
  simp only [List.mem_append] at ht
  rcases ht with ((((h | h) | h) | h) | h)
  all_goals
    repeat' (first | (split at h) | (simp only [List.mem_cons, List.not_mem_nil, or_false] at h))
  all_goals subst h
  all_goals first
    | with_reducible exact adcConvert_local
    | local_adc_tree

end Adc

theorem dacSettling_local {p : Profile Choice} {s : State} :
    ∀ t ∈ s.dacSettling, Ensures p t (Local inDac s) := by
  intro t ht
  obtain ⟨ch, _, hc⟩ := List.mem_filterMap.mp ht
  dsimp only at hc
  split at hc
  · cases hc
    exact Ensures.pure
      (local_set (by unfold inDac Dac.base Dac.sr; omega) _ _ (Local.refl _ s))
  · cases hc

/-! ## What a driver counts on between its own accesses -/

/-- A GPIO port's configuration: MODER, OTYPER, OSPEEDR, PUPDR, AFRL and AFRH. -/
def gpioCfg : List Nat := [Gpio.moder, Gpio.otyper, 0x08, 0x0C, Gpio.afrl, Gpio.afrh]

/-- A USART's configuration: CR1, CR2, CR3, BRR, GTPR, RTOR and PRESC. -/
def usartCfg : List Nat :=
  [Usart.cr1, Usart.cr2, Usart.cr3, Usart.brr, Usart.gtpr, Usart.rtor, Usart.presc]

/-- TXE: the USART's TDR may take a write. -/
def txe (s : State) (i : Usart.Instance) : Bool := s.uIs i Usart.isr USART3.ISR_disabled.TXE

/-- What the chip keeps while a driver does nothing: the configuration of the GPIO ports and the
USARTs, and each USART's TXE once it is set. -/
def Steady (s d : State) : Prop :=
  (∀ port off, port < gpioPorts → off ∈ gpioCfg → d.portReg port off = s.portReg port off) ∧
  (∀ i ∈ Usart.all, ∀ off ∈ usartCfg, d.uReg i off = s.uReg i off) ∧
  (∀ i ∈ Usart.all, s.txe i = true → d.txe i = true)

theorem Steady.refl (s : State) : Steady s s :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ h => h⟩

theorem Steady.trans {s t u : State} (h1 : Steady s t) (h2 : Steady t u) : Steady s u :=
  ⟨fun port off hp ho => (h2.1 port off hp ho).trans (h1.1 port off hp ho),
   fun i hi off ho => (h2.2.1 i hi off ho).trans (h1.2.1 i hi off ho),
   fun i hi h => h2.2.2 i hi (h1.2.2 i hi h)⟩

theorem steady_ite {s a b : State} {c : Prop} [Decidable c] (ha : Steady s a) (hb : Steady s b) :
    Steady s (if c then a else b) := by split <;> assumption

theorem steady_of_reg {s t d : State} (h : Steady s t) (e : d.reg = t.reg) : Steady s d := by
  refine ⟨fun port off hp ho => ?_, fun i hi off ho => ?_, fun i hi hs => ?_⟩
  · simp only [portReg, e]; exact h.1 port off hp ho
  · simp only [uReg, e]; exact h.2.1 i hi off ho
  · simp only [txe, uIs, get, e]; exact h.2.2 i hi hs

theorem steady_uWith {s t : State} (i : Usart.Instance) (u : Usart.Hidden) (h : Steady s t) :
    Steady s (t.uWith i u) := steady_of_reg h rfl

theorem usart_cases {i : Usart.Instance} (hi : i ∈ Usart.all) :
    i = Usart.usart2 ∨ i = Usart.usart3 := by
  simpa only [Usart.all, List.mem_cons, List.not_mem_nil, or_false] using hi

theorem usart_base_in {i : Usart.Instance} (hi : i ∈ Usart.all) {c : Nat} (hc : c < 0x400) :
    inUsart (i.base + c) := by
  rcases usart_cases hi with rfl | rfl <;> simp only [inUsart, Usart.usart2, Usart.usart3] <;> omega

theorem usart_addr_eq {i j : Usart.Instance} (hi : i ∈ Usart.all) (hj : j ∈ Usart.all) {o o' : Nat}
    (ho : o < 0x400) (ho' : o' < 0x400) (h : i.base + o = j.base + o') : i = j ∧ o = o' := by
  rcases usart_cases hi with rfl | rfl <;> rcases usart_cases hj with rfl | rfl <;>
    simp only [Usart.usart2, Usart.usart3] at h <;>
    first | exact ⟨rfl, by omega⟩ | (exfalso; omega)

theorem gpio_not_usart {port off : Nat} (hp : port < gpioPorts) (ho : off < 0x400) :
    ¬ inUsart (gpioBase + 0x400 * port + off) := by
  simp only [inUsart, gpioBase, gpioPorts] at *; omega

theorem gpioCfg_lt {off : Nat} (h : off ∈ gpioCfg) : off < 0x400 := by
  simp only [gpioCfg, Gpio.moder, Gpio.otyper, Gpio.afrl, Gpio.afrh, List.mem_cons,
    List.not_mem_nil, or_false] at h
  omega

theorem usartCfg_lt {off : Nat} (h : off ∈ usartCfg) : off < 0x400 := by
  simp only [usartCfg, Usart.cr1, Usart.cr2, Usart.cr3, Usart.brr, Usart.gtpr, Usart.rtor,
    Usart.presc, List.mem_cons, List.not_mem_nil, or_false] at h
  omega

/-- A change local to a block outside the GPIO ports and the USARTs keeps what a driver counts
on. -/
theorem steady_of_local {R : Nat → Prop} (hR : ∀ b, R b → ¬ inGpio b ∧ ¬ inUsart b)
    {s d : State} (h : Local R s d) : Steady s d := by
  refine ⟨fun port off hp ho => ?_, fun i hi off ho => ?_, fun i hi hs => ?_⟩
  · refine h _ fun hr => (hR _ hr).1 ?_
    have := gpioCfg_lt ho
    simp only [inGpio, gpioBase, gpioPorts] at *; omega
  · exact h _ fun hr => (hR _ hr).2 (usart_base_in hi (usartCfg_lt ho))
  · have e := h _ fun hr => (hR _ hr).2 (usart_base_in hi (c := Usart.isr) (by decide))
    show decide (USART3.ISR_disabled.TXE.get (d.reg (i.base + Usart.isr)) = 1) = true
    rw [e]; exact hs

theorem steady_put_usart {s t : State} {i : Usart.Instance} (hi : i ∈ Usart.all) {off : Nat}
    (hoff : off < 0x400) (hc : off ∉ usartCfg) (hisr : off ≠ Usart.isr) (v : Word)
    (h : Steady s t) : Steady s (t.put (i.base + off) v) := by
  refine ⟨fun port o hp ho => ?_, fun j hj o ho => ?_, fun j hj hs => ?_⟩
  · simp only [portReg, put_reg]
    split
    · rename_i e
      exact absurd (e ▸ usart_base_in hi hoff) (gpio_not_usart hp (gpioCfg_lt ho))
    · exact h.1 port o hp ho
  · simp only [uReg, put_reg]
    split
    · rename_i e
      obtain ⟨rfl, rfl⟩ := usart_addr_eq hj hi (usartCfg_lt ho) hoff e; exact absurd ho hc
    · exact h.2.1 j hj o ho
  · have ht := h.2.2 j hj hs
    simp only [txe, uIs, get, put_reg] at *
    split
    · rename_i e
      exact absurd (usart_addr_eq hj hi (by decide) hoff e).2.symm hisr
    · exact ht

theorem steady_set_isr {s t : State} {i : Usart.Instance} (hi : i ∈ Usart.all) (w : Word)
    (htxe : USART3.ISR_disabled.TXE.get (t.uReg i Usart.isr) = 1 → USART3.ISR_disabled.TXE.get w = 1)
    (h : Steady s t) : Steady s (t.put (i.base + Usart.isr) w) := by
  refine ⟨fun port o hp ho => ?_, fun j hj o ho => ?_, fun j hj hs => ?_⟩
  · simp only [portReg, put_reg]
    split
    · rename_i e
      exact absurd (e ▸ usart_base_in hi (by decide)) (gpio_not_usart hp (gpioCfg_lt ho))
    · exact h.1 port o hp ho
  · simp only [uReg, put_reg]
    split
    · rename_i e
      obtain ⟨rfl, rfl⟩ := usart_addr_eq hj hi (usartCfg_lt ho) (by decide) e
      simp [usartCfg, Usart.isr, Usart.cr1, Usart.cr2, Usart.cr3, Usart.brr, Usart.gtpr,
        Usart.rtor, Usart.presc] at ho
    · exact h.2.1 j hj o ho
  · have ht := h.2.2 j hj hs
    simp only [txe, uIs, get, put_reg] at *
    split
    · rename_i e
      obtain ⟨rfl, -⟩ := usart_addr_eq hj hi (by decide) (by decide) e
      exact decide_eq_true (htxe (of_decide_eq_true ht))
    · exact ht

theorem steady_uSet_apart {s t : State} {i : Usart.Instance} (hi : i ∈ Usart.all) (f : Field)
    (x : Bool) (hf : 8 ≤ f.lsb ∨ f.lsb + f.width ≤ 7) (h : Steady s t) :
    Steady s (t.uSet i f x) :=
  steady_set_isr hi _ (fun hx => by
    rw [Bits.get_set_apart _ _ _ _ (by simp only [USART3.ISR_disabled.TXE]; omega)]; exact hx) h

theorem steady_uSet_txe {s t : State} {i : Usart.Instance} (hi : i ∈ Usart.all)
    (h : Steady s t) : Steady s (t.uSet i USART3.ISR_disabled.TXE true) :=
  steady_set_isr hi _ (fun _ => by
    rw [Bits.get_eq_of_bits (v := BitVec.ofNat 32 0x80) fun k h1 h2 => ?_]
    · decide
    · have : k = 7 := by simp only [USART3.ISR_disabled.TXE] at h1 h2; omega
      subst this
      simp [Field.set, Field.mask, USART3.ISR_disabled.TXE]) h

theorem steady_put_far {s t : State} {a : Nat} (ha : ¬ inGpio a ∧ ¬ inUsart a) (v : Word)
    (h : Steady s t) : Steady s (t.put a v) :=
  h.trans (steady_of_local (R := fun b => b = a) (fun _ hb => hb ▸ ha)
    (local_put (R := fun b => b = a) rfl v (Local.refl _ t)))

theorem steady_set_far {s t : State} {a : Nat} (ha : ¬ inGpio a ∧ ¬ inUsart a) (f : Field)
    (x : Nat) (h : Steady s t) : Steady s (t.set a f x) := steady_put_far ha _ h

theorem tim_apart : ∀ b, inTim b → ¬ inGpio b ∧ ¬ inUsart b := by
  intro b hb; simp only [inTim, inGpio, inUsart, gpioBase, gpioPorts] at *; omega

theorem adc_apart : ∀ b, inAdc b → ¬ inGpio b ∧ ¬ inUsart b := by
  intro b hb; simp only [inAdc, inGpio, inUsart, Adc.base, gpioBase, gpioPorts] at *; omega

theorem dac_apart : ∀ b, inDac b → ¬ inGpio b ∧ ¬ inUsart b := by
  intro b hb; simp only [inDac, inGpio, inUsart, Dac.base, gpioBase, gpioPorts] at *; omega

theorem rcc_apart : (¬ inGpio RCC.CR.addr ∧ ¬ inUsart RCC.CR.addr) ∧
    (¬ inGpio RCC.CFGR1.addr ∧ ¬ inUsart RCC.CFGR1.addr) := by
  simp only [inGpio, inUsart, gpioBase, gpioPorts, RCC.CR.addr, RCC.CFGR1.addr]; omega

section Usart
variable {p : Profile Choice} {s : State} {i : Usart.Instance}

/-- Shows `Steady s d` for a state `d` that the USART `hi` names builds from `s`. -/
macro "steady_state" hi:term : tactic => `(tactic| repeat' (first
  | assumption
  | exact Steady.refl _
  | (apply steady_ite)
  | (refine steady_uSet_apart $hi _ _ (by decide) ?_)
  | (apply steady_uSet_txe $hi)
  | (apply steady_uWith)
  | (refine steady_put_usart $hi (by decide) (by decide) (by decide) _ ?_)))

/-- Shows that every result of a USART's tree keeps what `Steady` asks. -/
macro "steady_tree" hi:term : tactic => `(tactic| repeat' (first
  | extract_lets
  | split
  | with_reducible exact Ensures.stuck
  | (refine bind_all fun _ => ?_)
  | (with_reducible apply Ensures.pure; steady_state $hi)
  | (with_reducible apply Ensures.ret; steady_state $hi)))

theorem usartReceive_steady (hi : i ∈ Usart.all) (v : Nat) (ne fe pe : Bool) :
    Ensures p (s.usartReceive i v ne fe pe) (Steady s) := by
  unfold usartReceive
  steady_tree hi

theorem usartLoad_steady (hi : i ∈ Usart.all) (off : Nat) :
    Ensures p (s.usartLoad i off) fun x => Steady s x.2 := by
  unfold usartLoad
  steady_tree hi

theorem usartGarbled_steady (hi : i ∈ Usart.all) : Ensures p (s.usartGarbled i) (Steady s) := by
  unfold usartGarbled
  extract_lets
  refine bind_all fun _ => bind_all fun _ => ?_
  exact (usartReceive_steady hi _ _ _ _).mono fun d hd =>
    (steady_uWith i _ (Steady.refl s)).trans hd

theorem usartIdle_steady (hi : i ∈ Usart.all) : Steady s (s.usartIdle i) := by
  unfold usartIdle
  steady_state hi

set_option maxHeartbeats 400000 in
theorem usartRx_steady (hi : i ∈ Usart.all) (f : Usart.Frame) :
    Ensures p (s.usartRx i f) (Steady s) := by
  unfold usartRx
  split
  · exact Ensures.ret (Steady.refl s)
  extract_lets c1 len oneBit fe h measured jpv jpr
  clear_value measured
  split <;> refine bind_all fun ready => ?_ <;> simp only [jpr]
  split
  · exact Ensures.ret (Steady.refl s)
  all_goals repeat' (first | (refine bind_all fun _ => ?_) | split)
  all_goals try simp only [jpv]
  all_goals cases f.noise <;> try dsimp only
  all_goals
    repeat' (first
      | split
      | with_reducible exact Ensures.stuck
      | with_reducible exact usartGarbled_steady hi
      | with_reducible exact usartReceive_steady hi _ _ _ _
      | (with_reducible apply Ensures.bind' (usartGarbled_steady hi |>.mono ?_); intro _ _)
      | (refine bind_all fun _ => ?_)
      | (with_reducible apply Ensures.pure; steady_state hi)
      | (with_reducible apply Ensures.ret; steady_state hi))

theorem usartSettling_steady (hi : i ∈ Usart.all) :
    ∀ t ∈ s.usartSettling i, Ensures p t (Steady s) := by
  intro t ht
  dsimp only [usartSettling] at ht
  split at ht
  · cases ht
  simp only [List.mem_append] at ht
  rcases ht with ((((h | h) | h) | h) | h) | h
  all_goals
    repeat' (first | (split at h) | (simp only [List.mem_cons, List.not_mem_nil, or_false] at h))
  all_goals subst h
  all_goals first
    | with_reducible exact usartGarbled_steady hi
    | steady_tree hi

end Usart

theorem settling_steady {p : Profile Choice} (s : State) :
    ∀ t ∈ s.settling, Ensures p t (Steady s) := by
  intro t ht
  simp only [settling, List.mem_append] at ht
  rcases ht with ht | ht
  rotate_left
  · exact (dacSettling_local t ht).mono fun _ h => steady_of_local dac_apart h
  rcases ht with ht | ht
  rotate_left
  · exact (adcSettling_local t ht).mono fun _ h => steady_of_local adc_apart h
  rcases ht with ht | ht
  rotate_left
  · exact (timSettling_local .eight t ht).mono fun _ h => steady_of_local tim_apart h
  rcases ht with ht | ht
  rotate_left
  · exact (timSettling_local .one t ht).mono fun _ h => steady_of_local tim_apart h
  rcases ht with ht | ht
  rotate_left
  · obtain ⟨i, hi, ht⟩ := List.mem_flatMap.mp ht
    exact usartSettling_steady hi t ht
  rcases ht with (((((h | h) | h) | h) | h) | h) | h
  all_goals
    repeat' (first | (split at h) | (simp only [List.mem_cons, List.not_mem_nil, or_false] at h))
  all_goals subst h
  all_goals first
    | exact Ensures.stuck
    | (apply Ensures.pure
       first
        | exact steady_of_reg (Steady.refl s) rfl
        | exact steady_set_far (a := RCC.CR.addr) rcc_apart.1 _ _ (Steady.refl s)
        | exact steady_set_far (a := RCC.CFGR1.addr) rcc_apart.2 _ _ (Steady.refl s))

/-- A step of the platform keeps what a driver counts on. -/
theorem step_steady {p : Profile Choice} (s : State) : Ensures p s.step (Steady s) := by
  dsimp only [State.step, Tree.bind_eq, DevTree.any]
  split
  · exact Ensures.stuck
  · apply Ensures.any
    intro i _
    show Ensures p (s.settling.getD i (pure s)) _
    rcases getD_mem s.settling i (pure s) with h | h
    · exact settling_steady s _ h
    · rw [h]; exact Ensures.ret (Steady.refl s)

/-- An event from outside keeps what a driver counts on. -/
theorem input_steady {p : Profile Choice} (s : State) (x : Input) :
    Ensures p (s.input x) (Steady s) := by
  cases x with
  | pin =>
    exact Ensures.bind' (Ensures.pure ((timsAfterPin_local _).mono fun _ hd =>
      (steady_of_reg (Steady.refl s) rfl).trans (steady_of_local tim_apart hd)))
  | serialRx n f =>
    dsimp only [State.input]
    split
    · rename_i i hf
      exact usartRx_steady (List.mem_of_find?_eq_some hf) f
    · exact Ensures.ret (Steady.refl s)
  | serialIdle n =>
    dsimp only [State.input]
    split
    · rename_i i hf
      exact Ensures.ret (usartIdle_steady (List.mem_of_find?_eq_some hf))
    · exact Ensures.ret (Steady.refl s)
  | analog ch code => exact Ensures.ret (steady_of_reg (Steady.refl s) rfl)

theorem eccdetr_apart : ¬ inGpio FLASH.ECCDETR.addr ∧ ¬ inUsart FLASH.ECCDETR.addr := by
  simp only [inGpio, inUsart, gpioBase, gpioPorts, FLASH.ECCDETR.addr]; omega

/-- A load keeps what a driver counts on. -/
theorem load_steady {p : Profile Choice} (s : State) (addr : Addr) (z : Size) :
    Ensures p (s.load addr z) fun x => Steady s x.2 := by
  dsimp only [State.load, flashRead, eccFail, DevTree.shows, DevTree.any]
  simp only [Tree.bind_eq, Tree.pure_eq, Tree.ret_bind]
  split
  · repeat' (first | exact Ensures.stuck | exact Ensures.ret (Steady.refl s) | split)
    · apply Ensures.choice
      intro b _
      cases b
      · exact Ensures.ret (Steady.refl s)
      · apply Ensures.any; intro _ _
        apply Ensures.any; intro _ _
        exact Ensures.ret (steady_put_far eccdetr_apart _ (Steady.refl s))
  split
  · repeat' (first | exact Ensures.stuck | exact Ensures.ret (Steady.refl s) | split)
  split
  · rename_i i off hu
    have hi := (usart_locate_some hu).1
    repeat' (first | with_reducible exact Ensures.stuck | split)
    exact usartLoad_steady hi off
  split
  · repeat' (first | with_reducible exact Ensures.stuck | split)
    exact (timLoad_local _ _).mono fun _ h => steady_of_local tim_apart h
  split
  · repeat' (first | with_reducible exact Ensures.stuck | split)
    unfold dacLoad
    split
    · exact Ensures.pure (Steady.refl s)
    · exact Ensures.stuck
  split
  · repeat' (first | with_reducible exact Ensures.stuck | split)
    exact (adcLoad_local _).mono fun _ h => steady_of_local adc_apart h
  · repeat' (first | exact Ensures.stuck | exact Ensures.ret (Steady.refl s) | split)

end State
end Stm32h5

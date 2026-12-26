module

public import Stm32h5.Demo.Shell.Reads

/-! Why each write that the protocol allows can't get stuck, nor can the load at its address, and
leaves `Inv` holding of the record that `track` gives. -/

@[expose] public section
namespace Stm32h5.Shell
open Chip Chip.Desc Chip.DevTree Stm32h5.Desc Stm32h5.State

/-! ## What a write does to the record -/

theorem track_w_ahb2 (b : Bus) (v : Nat) :
    track b (.write atAhb2enr v) = { b with rccAhb2 := none, gpioc := true, gpiod := true, adc := true, dac := true } := by
  have := order
  simp (disch := omega) only [track, cond_ne, cond_self]
theorem track_w_apb1 (b : Bus) (v : Nat) :
    track b (.write atApb1lenr v) = { b with rccApb1 := none, usart := true } := by
  have := order
  simp (disch := omega) only [track, cond_ne, cond_self]
theorem track_w_dModer (b : Bus) (v : Nat) :
    track b (.write atGpiodModer v) = { b with moder := none } := by
  have := order
  simp (disch := omega) only [track, cond_ne, cond_self]
theorem track_w_uBrr (b : Bus) (v : Nat) :
    track b (.write atUsart3Brr v) = { b with brr := true } := by
  have := order
  simp (disch := omega) only [track, cond_ne, cond_self]
theorem track_w_uCr1 (b : Bus) (v : Nat) :
    track b (.write atUsart3Cr1 v) = { b with cr1 := true } := by
  have := order
  simp (disch := omega) only [track, cond_ne, cond_self]
theorem track_w_uTdr (b : Bus) (v : Nat) :
    track b (.write atUsart3Tdr v) = { b with txe := false } := by
  have := order
  simp (disch := omega) only [track, cond_ne, cond_self]
theorem track_w_apb2 (b : Bus) (v : Nat) :
    track b (.write atApb2enr v) = { b with rccApb2 := none, tim8 := true } := by
  have := order
  simp (disch := omega) only [track, cond_ne, cond_self]
theorem track_w_cModer (b : Bus) (v : Nat) :
    track b (.write atGpiocModer v) = { b with moderC := none } := by
  have := order
  simp (disch := omega) only [track, cond_ne, cond_self]
theorem track_w_cPupdr (b : Bus) (v : Nat) :
    track b (.write atGpiocPupdr v) = { b with pupdrC := none } := by
  have := order
  simp (disch := omega) only [track, cond_ne, cond_self]
theorem track_w_cAfrl (b : Bus) (v : Nat) :
    track b (.write atGpiocAfrl v) = { b with afrlC := none, afPc6 := true } := by
  have := order
  simp (disch := omega) only [track, cond_ne, cond_self]
theorem track_w_dacMcr (b : Bus) (v : Nat) :
    track b (.write atDacMcr v) = { b with dacMode := true } := by
  have := order
  simp (disch := omega) only [track, cond_ne, cond_self]
theorem track_w_aCr (b : Bus) (v : Nat) :
    track b (.write atAdcCr v) = { b with phase := b.phase + 1 } := by
  have := order
  simp (disch := omega) only [track, cond_ne, cond_self]
theorem track_w_pllCfgr (b : Bus) (v : Nat) :
    track b (.write atPll1cfgr v) = { b with pllCfg := true } := by
  have := order
  simp (disch := omega) only [track, cond_ne, cond_self]
theorem track_w_pllDivr (b : Bus) (v : Nat) :
    track b (.write atPll1divr v) = { b with pllDiv := true } := by
  have := order
  simp (disch := omega) only [track, cond_ne, cond_self]
theorem track_w_rccCr (b : Bus) (v : Nat) :
    track b (.write atRccCr v) = { b with cr := none, pllOn := true } := by
  have := order
  simp (disch := omega) only [track, cond_ne, cond_self]
theorem track_w_cfgr1 (b : Bus) (v : Nat) :
    track b (.write atRccCfgr1 v) = { b with cfgr1 := none } := by
  have := order
  simp (disch := omega) only [track, cond_ne, cond_self]
theorem track_w_dAfrh (b : Bus) (v : Nat) : track b (.write atGpiodAfrh v) =
    { b with
      afrh := none
      af8 := changes b.afrh pd8Af7 v || (b.af8 && changes b.afrh pd9Af7 v)
      af9 := changes b.afrh pd9Af7 v || (b.af9 && changes b.afrh pd8Af7 v) } := by
  have := order
  simp (disch := omega) only [track, cond_ne, cond_self]
theorem track_w_dBsrr (b : Bus) (v : Nat) : track b (.write atGpiodBsrr v) = b := by
  have := order
  simp (disch := omega) only [track, cond_ne]
theorem track_w_dacDhr (b : Bus) (v : Nat) : track b (.write atDacDhr12r2 v) = b := by
  have := order
  simp (disch := omega) only [track, cond_ne]
theorem track_w_dacCr (b : Bus) (v : Nat) : track b (.write atDacCr v) = b := by
  have := order
  simp (disch := omega) only [track, cond_ne]
theorem track_w_aIsr (b : Bus) (v : Nat) : track b (.write atAdcIsr v) = b := by
  have := order
  simp (disch := omega) only [track, cond_ne]
theorem track_w_aSqr1 (b : Bus) (v : Nat) : track b (.write atAdcSqr1 v) = b := by
  have := order
  simp (disch := omega) only [track, cond_ne]
theorem track_w_aCcr (b : Bus) (v : Nat) : track b (.write atAdcCcr v) = b := by
  have := order
  simp (disch := omega) only [track, cond_ne]
theorem track_w_acr (b : Bus) (v : Nat) : track b (.write atFlashAcr v) = b := by
  have := order
  simp (disch := omega) only [track, cond_ne]

/-- TIM8's registers are outside what `track` follows. -/
theorem track_w_tim (b : Bus) {a : Nat} (v : Nat) (h : atTim8Cr1 ≤ a ∧ a ≤ atTim8Bdtr) :
    track b (.write a v) = b := by
  have := order
  simp (disch := omega) only [track, cond_ne]

/-! ## What lets a write through -/

theorem changes_some {o : Option Nat} {f : Nat → Nat} {v : Nat} (h : changes o f v = true) :
    ∃ was, o = some was ∧ v = f was := by
  cases o with
  | none => simp [changes] at h
  | some was => exact ⟨was, rfl, by simpa [changes] using h⟩

theorem gate_w_ahb2 {b : Bus} {v : Nat} (h : mayWrite b atAhb2enr v = true) :
    changes b.rccAhb2 clocksOn v = true := by
  have := order
  simpa (disch := omega) only [mayWrite, cond_ne, cond_self] using h
theorem gate_w_apb1 {b : Bus} {v : Nat} (h : mayWrite b atApb1lenr v = true) :
    changes b.rccApb1 usart3On v = true := by
  have := order
  simpa (disch := omega) only [mayWrite, cond_ne, cond_self] using h
theorem gate_w_dAfrh {b : Bus} {v : Nat} (h : mayWrite b atGpiodAfrh v = true) :
    (b.gpiod && (changes b.afrh pd8Af7 v || changes b.afrh pd9Af7 v)) = true := by
  have := order
  simpa (disch := omega) only [mayWrite, cond_ne, cond_self] using h
theorem gate_w_dModer {b : Bus} {v : Nat} (h : mayWrite b atGpiodModer v = true) :
    (b.gpiod && ((b.af8 && changes b.moder pd8Af v)
      || ((b.af9 && changes b.moder pd9Af v) || changes b.moder pd14Out v))) = true := by
  have := order
  simpa (disch := omega) only [mayWrite, cond_ne, cond_self] using h
theorem gate_w_uBrr {b : Bus} {v : Nat} (h : mayWrite b atUsart3Brr v = true) :
    (b.usart && (!b.cr1 && divisor v)) = true := by
  have := order
  simpa (disch := omega) only [mayWrite, cond_ne, cond_self] using h
theorem gate_w_uCr1 {b : Bus} {v : Nat} (h : mayWrite b atUsart3Cr1 v = true) :
    (b.usart && (b.brr && (!b.cr1 && v == 13))) = true := by
  have := order
  simpa (disch := omega) only [mayWrite, cond_ne, cond_self] using h
theorem gate_w_uTdr {b : Bus} {v : Nat} (h : mayWrite b atUsart3Tdr v = true) :
    (b.usart && (b.cr1 && (b.txe && byte v))) = true := by
  have := order
  simpa (disch := omega) only [mayWrite, cond_ne, cond_self] using h
theorem gate_w_apb2 {b : Bus} {v : Nat} (h : mayWrite b atApb2enr v = true) :
    changes b.rccApb2 tim8On v = true := by
  have := order
  simpa (disch := omega) only [mayWrite, cond_ne, cond_self] using h
theorem gate_w_cModer {b : Bus} {v : Nat} (h : mayWrite b atGpiocModer v = true) :
    (b.gpioc && (changes b.moderC pc13In v || (b.afPc6 && changes b.moderC pc6Af v))) =
      true := by
  have := order
  simpa (disch := omega) only [mayWrite, cond_ne, cond_self] using h
theorem gate_w_cPupdr {b : Bus} {v : Nat} (h : mayWrite b atGpiocPupdr v = true) :
    (b.gpioc && changes b.pupdrC pc13Down v) = true := by
  have := order
  simpa (disch := omega) only [mayWrite, cond_ne, cond_self] using h
theorem gate_w_cAfrl {b : Bus} {v : Nat} (h : mayWrite b atGpiocAfrl v = true) :
    (b.gpioc && changes b.afrlC pc6Af3 v) = true := by
  have := order
  simpa (disch := omega) only [mayWrite, cond_ne, cond_self] using h
theorem gate_w_dBsrr {b : Bus} {v : Nat} (h : mayWrite b atGpiodBsrr v = true) :
    (b.gpiod && (v == 16384 || v == 1073741824)) = true := by
  have := order
  simpa (disch := omega) only [mayWrite, cond_ne, cond_self] using h
theorem gate_w_dacMcr {b : Bus} {v : Nat} (h : mayWrite b atDacMcr v = true) :
    (b.dac && v == 147456) = true := by
  have := order
  simpa (disch := omega) only [mayWrite, cond_ne, cond_self] using h
theorem gate_w_dacDhr {b : Bus} {v : Nat} (h : mayWrite b atDacDhr12r2 v = true) :
    (b.dac && code12 v) = true := by
  have := order
  simpa (disch := omega) only [mayWrite, cond_ne, cond_self] using h
theorem gate_w_dacCr {b : Bus} {v : Nat} (h : mayWrite b atDacCr v = true) :
    (b.dac && (b.dacMode && v == 65536)) = true := by
  have := order
  simpa (disch := omega) only [mayWrite, cond_ne, cond_self] using h
theorem gate_w_aCr {b : Bus} {v : Nat} (h : mayWrite b atAdcCr v = true) :
    (b.adc && command b.phase v) = true := by
  have := order
  simpa (disch := omega) only [mayWrite, cond_ne, cond_self] using h
theorem gate_w_aIsr {b : Bus} {v : Nat} (h : mayWrite b atAdcIsr v = true) :
    (b.adc && (b.phase == 4 && v == 1)) = true := by
  have := order
  simpa (disch := omega) only [mayWrite, cond_ne, cond_self] using h
theorem gate_w_aSqr1 {b : Bus} {v : Nat} (h : mayWrite b atAdcSqr1 v = true) :
    (b.adc && (b.phase == 6 && v == 1216)) = true := by
  have := order
  simpa (disch := omega) only [mayWrite, cond_ne, cond_self] using h
theorem gate_w_aCcr {b : Bus} {v : Nat} (h : mayWrite b atAdcCcr v = true) :
    (b.adc && (b.phase == 0 && v == 131072)) = true := by
  have := order
  simpa (disch := omega) only [mayWrite, cond_ne, cond_self] using h
theorem gate_w_acr {b : Bus} {v : Nat} (h : mayWrite b atFlashAcr v = true) :
    (v == flash100mhz) = true := by
  have := order
  simpa (disch := omega) only [mayWrite, cond_ne, cond_self] using h
theorem gate_w_pllCfgr {b : Bus} {v : Nat} (h : mayWrite b atPll1cfgr v = true) :
    (!b.pllOn && v == pll1Source) = true := by
  have := order
  simpa (disch := omega) only [mayWrite, cond_ne, cond_self] using h
theorem gate_w_pllDivr {b : Bus} {v : Nat} (h : mayWrite b atPll1divr v = true) :
    (!b.pllOn && v == pll1Dividers) = true := by
  have := order
  simpa (disch := omega) only [mayWrite, cond_ne, cond_self] using h
theorem gate_w_rccCr {b : Bus} {v : Nat} (h : mayWrite b atRccCr v = true) :
    (b.pllCfg && (b.pllDiv && changes b.cr pll1On v)) = true := by
  have := order
  simpa (disch := omega) only [mayWrite, cond_ne, cond_self] using h
theorem gate_w_cfgr1 {b : Bus} {v : Nat} (h : mayWrite b atRccCfgr1 v = true) :
    (b.acr4 && (b.pllRdy && changes b.cfgr1 sysPll1 v)) = true := by
  have := order
  simpa (disch := omega) only [mayWrite, cond_ne, cond_self] using h
theorem gate_w_tCr1 {b : Bus} {v : Nat} (h : mayWrite b atTim8Cr1 v = true) :
    (b.tim8 && v == 129) = true := by
  have := order
  simpa (disch := omega) only [mayWrite, timer, cond_ne, cond_self] using h
theorem gate_w_tSr {b : Bus} {v : Nat} (h : mayWrite b atTim8Sr v = true) :
    (b.tim8 && v == 4294967294) = true := by
  have := order
  simpa (disch := omega) only [mayWrite, timer, cond_ne, cond_self] using h
theorem gate_w_tEgr {b : Bus} {v : Nat} (h : mayWrite b atTim8Egr v = true) :
    (b.tim8 && v == 1) = true := by
  have := order
  simpa (disch := omega) only [mayWrite, timer, cond_ne, cond_self] using h
theorem gate_w_tCcmr1 {b : Bus} {v : Nat} (h : mayWrite b atTim8Ccmr1 v = true) :
    (b.tim8 && (v == 104 || v == 72)) = true := by
  have := order
  simpa (disch := omega) only [mayWrite, timer, cond_ne, cond_self] using h
theorem gate_w_tCcer {b : Bus} {v : Nat} (h : mayWrite b atTim8Ccer v = true) :
    (b.tim8 && (v == 0 || v == 1)) = true := by
  have := order
  simpa (disch := omega) only [mayWrite, timer, cond_ne, cond_self] using h
theorem gate_w_tPsc {b : Bus} {v : Nat} (h : mayWrite b atTim8Psc v = true) :
    (b.tim8 && half v) = true := by
  have := order
  simpa (disch := omega) only [mayWrite, timer, cond_ne, cond_self] using h
theorem gate_w_tArr {b : Bus} {v : Nat} (h : mayWrite b atTim8Arr v = true) :
    (b.tim8 && half v) = true := by
  have := order
  simpa (disch := omega) only [mayWrite, timer, cond_ne, cond_self] using h
theorem gate_w_tCcr1 {b : Bus} {v : Nat} (h : mayWrite b atTim8Ccr1 v = true) :
    (b.tim8 && half v) = true := by
  have := order
  simpa (disch := omega) only [mayWrite, timer, cond_ne, cond_self] using h
theorem gate_w_tBdtr {b : Bus} {v : Nat} (h : mayWrite b atTim8Bdtr v = true) :
    (b.tim8 && v == 32768) = true := by
  have := order
  simpa (disch := omega) only [mayWrite, timer, cond_ne, cond_self] using h

/-! ## What the stores come to -/

theorem put_tReg (s : State) (i : Tim.Unit) {a : Nat} (h : a ≠ Tim.base i + Tim.bdtr) (x : Word) :
    (s.put a x).tReg i Tim.bdtr = s.tReg i Tim.bdtr := by
  unfold tReg State.put
  simp [Ne.symm h]

/-- A GPIO write that lands while no break can come, and leaves a view that the new record
holds of. -/
theorem gpio_write {p : Profile Choice} {b b' : Bus} (s : State) (addr : Addr) (v : Word)
    {port off : Nat} {pp : Peripheral} {r : Register} {es : List Event} {t : State}
    (hp : portPlace addr.toNat port off = true) (hr : register? addr.toNat = some (pp, r))
    (hc : s.gpioClocked port = true) (hi : Inv b s)
    (hw : s.writeGpio port off r v = (do emitAll es; pure t))
    (ht1 : t.tReg .one Tim.bdtr = s.tReg .one Tim.bdtr)
    (ht8 : t.tReg .eight Tim.bdtr = s.tReg .eight Tim.bdtr) (h : Holds b' (view t)) :
    Total p (s.store addr .word v) ∧ Ensures p (s.store addr .word v) (Inv b') := by
  have q := store_port_quiet (p := p) s addr v hp hr hc (bdtr_bits (Or.inl hi.holds.t1Bdtr)).1
    (bdtr_bits hi.holds.tBdtr).1 hw ht1 ht8
  refine ⟨q.1, q.2.mono fun d hd => ?_⟩
  show Holds _ (view d)
  rw [hd]
  exact h

theorem writeGpio_pupdr (s : State) (port : Nat) (r : Register) (v : Word) :
    s.writeGpio port 0x0C r v =
      (do emitAll (s.pinEvents (s.put (gpioBase + 0x400 * port + 0x0C)
            (r.write (s.reg (gpioBase + 0x400 * port + 0x0C)) v)) port)
          pure (s.put (gpioBase + 0x400 * port + 0x0C)
            (r.write (s.reg (gpioBase + 0x400 * port + 0x0C)) v))) := by
  unfold writeGpio
  simp (config := { decide := true }) only [ite_false]

theorem writeGpio_bsrr (s : State) (port : Nat) (r : Register) (v : Word) :
    ∃ x, s.writeGpio port Gpio.bsrr r v =
      (do emitAll (s.pinEvents (s.put (gpioBase + 0x400 * port + Gpio.odr) x) port)
          pure (s.put (gpioBase + 0x400 * port + Gpio.odr) x)) := by
  unfold writeGpio
  simp (config := { decide := true }) only [ite_true]
  exact ⟨_, rfl⟩

theorem load_bsrr (s : State) (addr : Addr) {port : Nat}
    (hp : portPlace addr.toNat port Gpio.bsrr = true) (hr : (register? addr.toNat).isSome = true)
    (hc : s.gpioClocked port = true) :
    s.load addr .word = pure (0, s) := by
  simp only [portPlace, adcPlace, dacPlace, outside, Bool.and_eq_true, Bool.not_eq_true',
    Option.isNone_iff_eq_none, beq_iff_eq] at hp
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hfl, hsr⟩, hu⟩, hal⟩, ht⟩, hd⟩, had⟩, hcom⟩, hl⟩ := hp
  obtain ⟨⟨pp, r⟩, hr⟩ := Option.isSome_iff_exists.mp hr
  have h1 : Gpio.bsrr ≠ Gpio.idr := by decide
  unfold State.load
  simp only [hfl, hsr, hu, ht, hd, had, hcom, hl, hr, hal, hc, h1, Bool.false_eq_true, ite_false,
    bne_self_eq_false, Bool.not_true, ite_true, Bool.or_self, decide_true, Bool.true_or]

/-! ### TIM8 -/

theorem timLocked_free (s : State) (off : Nat) (r : Register) (w : Word)
    (h : TIM1.BDTR.LOCK.get (s.tReg .eight Tim.bdtr) = 0) :
    s.timLocked .eight off r w = r.write (s.tReg .eight off) w := by
  unfold timLocked
  simp only [h, Tim.lockedMask, ite_true]
  rw [show (0 : Word) = 0#32 from rfl, BitVec.not_zero, BitVec.and_allOnes, BitVec.and_zero,
    BitVec.or_zero]

theorem view_timDirect (s : State) : view (s.timDirect .eight) = view s := rfl

/-- A TIM8 write that lands: the store leaves what the write gives. -/
theorem store_tim_lands {p : Profile Choice} (s : State) (addr : Addr) (v : Word) {off : Nat}
    {pp : Peripheral} {r : Register} {t : State} (hp : outside addr.toNat = true)
    (hl : Tim.locate addr.toNat = some (.eight, off)) (hr : register? addr.toNat = some (pp, r))
    (hc : s.timClocked .eight = true) (hw : s.timWrite .eight off r v = pure t) :
    Total p (s.store addr .word v) ∧
      Ensures p (s.store addr .word v) fun d => view d = view t := by
  rw [store_tim s addr v hp hl hr hc]
  unfold timStore
  rw [hw]
  refine ⟨Totals.bind .ret fun _ => ?_, Ensures.bind' (Ensures.pure (timShow_ens rfl))⟩
  unfold timShow
  exact Totals.bind (emitAll_total _) fun _ => Totals.bind (emitAll_total _) fun _ => .ret

theorem tim_write {p : Profile Choice} {b : Bus} (s : State) (addr : Addr) (v : Word) {off : Nat}
    {pp : Peripheral} {r : Register} {t : State} (hp : outside addr.toNat = true)
    (hl : Tim.locate addr.toNat = some (.eight, off)) (hr : register? addr.toNat = some (pp, r))
    (hc : s.timClocked .eight = true) (hw : s.timWrite .eight off r v = pure t)
    (h : Holds b (view t)) :
    Total p (s.store addr .word v) ∧ Ensures p (s.store addr .word v) (Inv b) := by
  have q := store_tim_lands (p := p) s addr v hp hl hr hc hw
  refine ⟨q.1, q.2.mono fun d hd => ?_⟩
  show Holds _ (view d)
  rw [hd]
  exact h

theorem timWrite_cr1 (s : State) (hb : TIM1.BDTR.LOCK.get (s.tReg .eight Tim.bdtr) = 0)
    (hc : s.tReg .eight Tim.cr1 = 0 ∨ s.tReg .eight Tim.cr1 = 129) :
    s.timWrite .eight Tim.cr1 TIM8.CR1 129#32 =
      pure ((s.put (Tim.base .eight + Tim.cr1) 129).timDirect .eight) := by
  have w0 : TIM8.CR1.write 0#32 129#32 = 129#32 := by decide
  have w1 : TIM8.CR1.write 129#32 129#32 = 129#32 := by decide
  unfold timWrite
  rw [timLocked_free s _ _ _ hb]
  unfold tIs State.get
  unfold tReg at hc ⊢
  rcases hc with h | h <;> rw [h] <;> simp (config := { decide := true }) [w0, w1]

theorem timWrite_ccer (s : State) (hb : TIM1.BDTR.LOCK.get (s.tReg .eight Tim.bdtr) = 0) (v : Word)
    (hc : s.tReg .eight Tim.ccer = 0 ∨ s.tReg .eight Tim.ccer = 1) (hv : v = 0 ∨ v = 1) :
    s.timWrite .eight Tim.ccer TIM8.CCER v = pure (s.put (Tim.base .eight + Tim.ccer) v) := by
  have w0 : TIM8.CCER.write 0#32 0#32 = 0#32 := by decide
  have w1 : TIM8.CCER.write 0#32 1#32 = 1#32 := by decide
  have w2 : TIM8.CCER.write 1#32 0#32 = 0#32 := by decide
  have w3 : TIM8.CCER.write 1#32 1#32 = 1#32 := by decide
  unfold timWrite
  rw [timLocked_free s _ _ _ hb]
  unfold tReg at hc ⊢
  rcases hc with h | h <;> rcases hv with rfl | rfl <;> rw [h] <;>
    simp (config := { decide := true }) [w0, w1, w2, w3]

theorem timWrite_ccmr1 (s : State) (hb : TIM1.BDTR.LOCK.get (s.tReg .eight Tim.bdtr) = 0)
    (hc : s.tReg .eight Tim.ccmr1 = 0 ∨ s.tReg .eight Tim.ccmr1 = 104 ∨
      s.tReg .eight Tim.ccmr1 = 72) {x : Word} (hx : x = 104 ∨ x = 72) :
    s.timWrite .eight Tim.ccmr1 TIM8.CCMR1_Input x =
      pure ((s.put (Tim.base .eight + Tim.ccmr1) x).timDirect .eight) := by
  unfold timWrite
  rw [timLocked_free s _ _ _ hb]
  unfold tReg at hc ⊢
  have e : TIM8.CCMR1_Input.write (s.reg (Tim.base .eight + Tim.ccmr1)) x = x := by
    rcases hc with h | h | h <;> rcases hx with rfl | rfl <;> rw [h] <;> decide
  have o2 : ∀ y, Tim.ocMode (s.reg (Tim.base .eight + Tim.ccmr1)) y 2 = 0 := fun _ => by
    rcases hc with h | h | h <;> rw [h] <;> simp only [Tim.ocMode] <;> decide
  simp only [e]
  rcases hx with rfl | rfl
  · have o1 : ∀ y, Tim.ocMode 104#32 y 1 = 6 := fun _ => by simp only [Tim.ocMode]; decide
    simp (config := { decide := true }) [o1, o2]
  · have o1 : ∀ y, Tim.ocMode 72#32 y 1 = 4 := fun _ => by simp only [Tim.ocMode]; decide
    simp (config := { decide := true }) [o1, o2]

theorem timWrite_sr (s : State) (v : Word) :
    ∃ x, s.timWrite .eight Tim.sr TIM8.SR v = pure (s.put (Tim.base .eight + Tim.sr) x) := by
  unfold timWrite
  simp (config := { decide := true }) only [ite_false, ite_true]
  exact ⟨_, rfl⟩

theorem timWrite_psc (s : State) (v : Word) :
    ∃ x, s.timWrite .eight Tim.psc TIM8.PSC v = pure (s.put (Tim.base .eight + Tim.psc) x) := by
  unfold timWrite
  simp (config := { decide := true }) only [ite_false, ite_true]
  exact ⟨_, rfl⟩

theorem timWrite_arr (s : State) (hb : TIM1.BDTR.LOCK.get (s.tReg .eight Tim.bdtr) = 0) (v : Word)
    (hv : v.toNat < 65536) :
    ∃ x, s.timWrite .eight Tim.arr TIM8.ARR v =
      pure ((s.put (Tim.base .eight + Tim.arr) x).timDirect .eight) := by
  have hp : ∀ k, k < 20 → Bits.plain TIM8.ARR.fields k = true := by decide
  have hcv : ∀ k, k < 20 → TIM8.ARR.fields.any (Bits.covers · k) = true := by decide
  have e : TIM1.ARR.ARR.get (TIM8.ARR.write (s.tReg .eight Tim.arr) v) = TIM1.ARR.ARR.get v :=
    Bits.get_eq_of_bits fun k h1 h2 => by
      have hk : k < 20 := by simp only [TIM1.ARR.ARR] at h1 h2; omega
      exact Bits.write_bit _ _ _ k (by omega) (hp k hk) (hcv k hk)
  have hl : TIM1.ARR.ARR.get v < 2 ^ 16 := by
    unfold Field.get
    simp only [TIM1.ARR.ARR]
    omega
  refine ⟨TIM8.ARR.write (s.tReg .eight Tim.arr) v, ?_⟩
  unfold timWrite
  rw [timLocked_free s _ _ _ hb]
  simp (config := { decide := true }) [e, Nat.not_le.mpr hl]

theorem timWrite_ccr1 (s : State) (hb : TIM1.BDTR.LOCK.get (s.tReg .eight Tim.bdtr) = 0) (v : Word)
    (hv : v.toNat < 65536) :
    ∃ x, s.timWrite .eight (Tim.ccr 1) TIM8.CCR1 v =
      pure ((s.put (Tim.base .eight + Tim.ccr 1) x).timDirect .eight) := by
  have hp : ∀ k, k < 20 → Bits.plain TIM8.CCR1.fields k = true := by decide
  have hcv : ∀ k, k < 20 → TIM8.CCR1.fields.any (Bits.covers · k) = true := by decide
  have e : TIM1.CCR1.CCR1.get (TIM8.CCR1.write (s.tReg .eight (Tim.ccr 1)) v) =
      TIM1.CCR1.CCR1.get v :=
    Bits.get_eq_of_bits fun k h1 h2 => by
      have hk : k < 20 := by simp only [TIM1.CCR1.CCR1] at h1 h2; omega
      exact Bits.write_bit _ _ _ k (by omega) (hp k hk) (hcv k hk)
  have hl : TIM1.CCR1.CCR1.get v < 2 ^ 16 := by
    unfold Field.get
    simp only [TIM1.CCR1.CCR1]
    omega
  refine ⟨TIM8.CCR1.write (s.tReg .eight (Tim.ccr 1)) v, ?_⟩
  unfold timWrite
  rw [timLocked_free s _ _ _ hb]
  simp (config := { decide := true }) [e, Nat.not_le.mpr hl]

theorem timWrite_egr (s : State) (hc : s.tReg .eight Tim.cr1 = 0 ∨ s.tReg .eight Tim.cr1 = 129) :
    s.timWrite .eight Tim.egr TIM8.EGR 1#32 =
      pure ((s.put (Tim.base .eight + Tim.cnt) 0).timUpdate .eight false) := by
  unfold timWrite
  unfold tIs State.get
  unfold tReg at hc
  rcases hc with h | h <;> rw [h] <;> simp (config := { decide := true }) [Tim.channels]

theorem timWrite_bdtr (s : State) (hc : s.tReg .eight Tim.bdtr = 0 ∨ s.tReg .eight Tim.bdtr = 32768) :
    ∃ t, s.timWrite .eight Tim.bdtr TIM8.BDTR 32768#32 = pure t ∧
      t.reg = (s.put (Tim.base .eight + Tim.bdtr) 32768#32).reg ∧ t.adc1 = s.adc1 ∧
      t.hsiDiv = s.hsiDiv := by
  have hb := bdtr_bits hc
  have ho : s.breakActive .eight = false := breakActive_off hb.1
  have w0 : TIM8.BDTR.write 0#32 32768#32 = 32768#32 := by decide
  have w1 : TIM8.BDTR.write 32768#32 32768#32 = 32768#32 := by decide
  have w2 : TIM1.BDTR.BKDSRM.set 32768#32 0 = 32768#32 := by decide
  have w3 : TIM1.BDTR.LOCK.set 32768#32 (TIM1.BDTR.LOCK.get 0#32) = 32768#32 := by decide
  have w4 : TIM1.BDTR.LOCK.set 32768#32 (TIM1.BDTR.LOCK.get 32768#32) = 32768#32 := by decide
  unfold timWrite
  simp (config := { decide := true }) only [ite_false, ite_true]
  unfold timWriteBdtr
  rw [timLocked_free s _ _ _ hb.2.2.2, ho]
  cases hl : (s.tim .eight).locked <;> rcases hc with h | h <;> rw [h] <;>
    simp (config := { decide := true }) [w0, w1, w2, w3, w4, breakActive, tIs, State.get,
      State.put, tWith, tSet, State.set] <;>
    exact funext fun a => by split <;> rfl

/-! ### ADC1 -/

theorem adcStore_cr (s : State) (r : Register) (w : Word) :
    s.adcStore Adc.cr r w = s.adcWriteCr w := by
  unfold adcStore; simp

theorem adcStore_isr (s : State) (r : Register) (w : Word) :
    s.adcStore Adc.isr r w =
      pure (s.put (Adc.base + Adc.isr) (s.aReg Adc.isr &&& ~~~(w &&& Adc.isrFlags))) := by
  unfold adcStore; simp (config := { decide := true })

theorem adcStore_sqr1 (s : State) (h : s.aReg 0x30 = 0 ∨ s.aReg 0x30 = 1216)
    (hc : s.aReg Adc.cr = 268435457) :
    s.adcStore 0x30 ADC1.SQR1 1216#32 = pure (s.put (Adc.base + 0x30) 1216) := by
  have w0 : ADC1.SQR1.write 0#32 1216#32 = 1216#32 := by decide
  have w1 : ADC1.SQR1.write 1216#32 1216#32 = 1216#32 := by decide
  unfold adcStore adcBusy aIs State.get aReg
  unfold aReg at hc h
  rw [hc]
  rcases h with h | h <;> rw [h] <;> simp (config := { decide := true }) [w0, w1]

theorem cr_phase0 (s : State) (h : s.aReg Adc.cr = 536870912) (hon : s.adc1.on = false) :
    s.adcWriteCr 0#32 = pure (s.put (Adc.base + Adc.cr) 0) := by
  unfold adcWriteCr
  rw [h, hon]
  simp (config := { decide := true }) only [ite_false]
  rfl

theorem cr_phase1 (s : State) (h : s.aReg Adc.cr = 0) (hon : s.adc1.on = false) :
    s.adcWriteCr 268435456#32 = pure (s.put (Adc.base + Adc.cr) 268435456) := by
  unfold adcWriteCr
  rw [h, hon]
  simp (config := { decide := true }) only [ite_false]
  rfl

theorem cr_phase2 (s : State) (h : s.aReg Adc.cr = 268435456) (hon : s.adc1.on = false) :
    s.adcWriteCr 2415919104#32 = pure (s.put (Adc.base + Adc.cr) 2415919104) := by
  unfold adcWriteCr
  rw [h, hon]
  simp (config := { decide := true }) only [ite_false]
  rfl

theorem cr_phase4 (s : State) (h : s.aReg Adc.cr = 268435456) (hon : s.adc1.on = false) :
    s.adcWriteCr 268435457#32 = pure (s.put (Adc.base + Adc.cr) 268435457) := by
  unfold adcWriteCr
  rw [h, hon]
  simp (config := { decide := true }) only [ite_false]
  rfl

theorem cr_phase6 (s : State) (h : s.aReg Adc.cr = 268435457) (hon : s.adc1.on = true) :
    s.adcWriteCr 268435461#32 =
      pure ((s.put (Adc.base + Adc.cr) 268435461).aWith { s.adc1 with rank := 0 }) := by
  unfold adcWriteCr
  rw [h, hon]
  simp (config := { decide := true }) only [ite_false, ite_true]
  rfl

theorem adrdy_clear (w : Word) : ADC1.ISR.ADRDY.get (w &&& ~~~(1#32 &&& Adc.isrFlags)) = 0 := by
  rw [Bits.get_eq_of_bits (v := 0) fun k h1 h2 => ?_]
  · decide
  · have : k = 0 := by simp only [ADC1.ISR.ADRDY] at h1 h2; omega
    subst this
    simp [Adc.isrFlags]

theorem eoc_keep (w : Word) :
    ADC1.ISR.EOC.get (w &&& ~~~(1#32 &&& Adc.isrFlags)) = ADC1.ISR.EOC.get w := by
  refine Bits.get_eq_of_bits fun k h1 h2 => ?_
  have : k = 2 := by simp only [ADC1.ISR.EOC] at h1 h2; omega
  subst this
  simp [Adc.isrFlags]

/-- A word load of ADC_CCR, with ADC1 clocked, reads it and changes nothing. -/
theorem load_adcc (s : State) (hc : s.adcClocked = true) :
    s.load (BitVec.ofNat 32 atAdcCcr) .word = pure (s.reg (Adc.common + 0x08), s) := by
  have hn : (BitVec.ofNat 32 atAdcCcr).toNat = Adc.common + 0x08 := by decide
  have hu : Usart.locate (Adc.common + 0x08) = none := by decide
  have ht : Tim.locate (Adc.common + 0x08) = none := by decide
  have hd : Dac.locate (Adc.common + 0x08) = none := by decide
  have hal : Adc.locate (Adc.common + 0x08) = none := by decide
  unfold State.load
  rw [hn]
  simp (config := { decide := true }) only [hu, ht, hd, hal, hc, ite_false, ite_true,
    Bool.false_eq_true, Bool.not_true]

theorem adcCommonStore_ccr (s : State)
    (hc : s.reg (Adc.common + 0x08) = 0 ∨ s.reg (Adc.common + 0x08) = 131072)
    (hcr : s.aReg Adc.cr = 536870912) (hon : s.adc1.on = false) :
    s.adcCommonStore 0x08 ADCC.CCR 131072#32 = pure (s.put (Adc.common + 0x08) 131072) := by
  unfold adcCommonStore aIs State.get
  unfold aReg at hcr
  rw [hcr, hon]
  have w0 : ADCC.CCR.write 0#32 131072#32 = 131072#32 := by decide
  have w1 : ADCC.CCR.write 131072#32 131072#32 = 131072#32 := by decide
  rcases hc with h | h <;> rw [h] <;> simp (config := { decide := true }) [w0, w1]

/-! ### DAC1 -/

theorem dacLoad_reg (s : State) {off : Nat} (h : off = Dac.cr ∨ off = Dac.dhr12r2 ∨ off = Dac.mcr) :
    s.dacLoad off = pure (s.dReg off, s) := by
  unfold dacLoad
  rcases h with rfl | rfl | rfl <;> simp (config := { decide := true })

theorem dac_write {p : Profile Choice} {b : Bus} (s : State) (addr : Addr) (v : Word) {off : Nat}
    {pp : Peripheral} {r : Register} {t : State} (hp : dacPlace addr.toNat = true)
    (hl : Dac.locate addr.toNat = some off) (hr : register? addr.toNat = some (pp, r))
    (hc : s.dacClocked = true) (hw : s.dacWrite off r v = pure t) (h : Holds b (view t)) :
    Total p (s.store addr .word v) ∧ Ensures p (s.store addr .word v) (Inv b) := by
  rw [store_dac s addr v hp hl hr hc]
  unfold dacStore
  rw [hw]
  refine ⟨Totals.bind .ret fun _ => ?_, Ensures.bind' (Ensures.pure (dacShow_ens h))⟩
  unfold dacShow
  exact Totals.bind (emitAll_total _) fun _ => .ret

theorem dacWrite_cr (s : State) (hc : s.dReg Dac.cr = 0 ∨ s.dReg Dac.cr = 65536) :
    s.dacWrite Dac.cr DAC.CR 65536#32 = pure (s.put (Dac.base + Dac.cr) 65536) := by
  unfold dacWrite
  unfold dReg at hc ⊢
  have w0 : DAC.CR.write 0#32 65536#32 = 65536#32 := by decide
  have w1 : DAC.CR.write 65536#32 65536#32 = 65536#32 := by decide
  rcases hc with h | h <;> rw [h] <;> simp (config := { decide := true }) [w0, w1]

theorem dacWrite_mcr (s : State) (hm : s.dReg Dac.mcr = 0 ∨ s.dReg Dac.mcr = 147456)
    (hc : s.dReg Dac.cr = 0 ∨ s.dReg Dac.cr = 65536)
    (hon : s.dReg Dac.cr = 65536 → s.dReg Dac.mcr = 147456) :
    s.dacWrite Dac.mcr DAC.MCR 147456#32 = pure (s.put (Dac.base + Dac.mcr) 147456) := by
  unfold dacWrite dIs State.get
  unfold dReg at hm hc hon ⊢
  have w0 : DAC.MCR.write 0#32 147456#32 = 147456#32 := by decide
  have w1 : DAC.MCR.write 147456#32 147456#32 = 147456#32 := by decide
  rcases hc with h | h
  · rw [h]
    rcases hm with h' | h' <;> rw [h'] <;> simp (config := { decide := true }) [w0, w1]
  · rw [h, hon h]
    simp (config := { decide := true }) [w1]

theorem dacWrite_dhr2 (s : State) (w : Word) :
    ∃ x, s.dacWrite Dac.dhr12r2 DAC.DHR12R2 w =
      pure ((s.put (Dac.base + Dac.dhr12r2) x).put (Dac.base + Dac.dor2) x) := by
  unfold dacWrite
  simp (config := { decide := true }) only [ite_false, ite_true]
  exact ⟨_, rfl⟩

/-! ### FLASH and RCC -/

theorem writePll_off (s : State) (r : Register) (a : Nat) (w : Word)
    (hcr : s.reg RCC.CR.addr = 43#32) :
    s.writePll r a w = pure (s.put a (r.write (s.reg a) w)) := by
  unfold writePll State.get
  rw [hcr]
  simp (config := { decide := true })

theorem cr_reset {b : Bus} {s : State} (hi : Inv b s) (h : b.pllOn = false) :
    s.reg RCC.CR.addr = 43#32 :=
  BitVec.eq_of_toNat_eq (hi.holds.pllOff h)

theorem writeRcc_on (s : State) {v : Nat} (hv : v = crOn ∨ v = crLocked)
    (hcr : s.reg RCC.CR.addr = 43#32 ∨ s.reg RCC.CR.addr = 16777259#32 ∨
      s.reg RCC.CR.addr = 50331691#32)
    (hcf : s.reg RCC.CFGR1.addr = 0#32 ∨ s.reg RCC.CFGR1.addr = 3#32 ∨
      s.reg RCC.CFGR1.addr = 27#32)
    (hp : s.reg RCC.PLL1CFGR.addr = 66573#32) :
    ∃ x, s.writeRcc (BitVec.ofNat 32 v) = pure (s.put RCC.CR.addr x) ∧
      (x = 16777259#32 ∨ x = 50331691#32) := by
  refine ⟨RCC.CR.write (s.reg RCC.CR.addr) (BitVec.ofNat 32 v), ?_, ?_⟩
  · unfold writeRcc State.get
    rw [hp]
    rcases hv with rfl | rfl <;> rcases hcr with h | h | h <;> rw [h] <;>
      rcases hcf with h' | h' | h' <;> rw [h'] <;> simp (config := { decide := true })
  · rcases hv with rfl | rfl <;> rcases hcr with h | h | h <;> rw [h] <;> decide

/-! ## Each write that `allows` lets through -/

section
variable {p : Profile Choice} {b : Bus} {s : State} {v : Nat}

theorem write_ahb2 (hok : mayWrite b atAhb2enr v = true) (hi : Inv b s) :
    Total p (s.load (BitVec.ofNat 32 atAhb2enr) .word) ∧
      Total p (s.store (BitVec.ofNat 32 atAhb2enr) .word (BitVec.ofNat 32 v)) ∧
      Ensures p (s.store (BitVec.ofNat 32 atAhb2enr) .word (BitVec.ofNat 32 v))
        (Inv (track b (.write atAhb2enr v))) := by
  obtain ⟨was, -, rfl⟩ := changes_some (gate_w_ahb2 hok)
  have ha := toNat_ofNat_word (a := atAhb2enr) (by decide)
  refine ⟨by rw [load_enr s _ ha (Or.inr (Or.inl rfl))]; exact Totals.pure,
    of_pure (store_ahb2enr s _ _ ha) ?_⟩
  show Holds _ (view _)
  rw [view_put_rccAhb2, track_w_ahb2]
  have h2 := Bits.written_bit RCC.AHB2ENR (s.reg RCC.AHB2ENR.addr) _ 2 (by decide) (by decide)
    (by decide) (Bits.testBit_clocksOn was 2 (by simp))
  have h3 := Bits.written_bit RCC.AHB2ENR (s.reg RCC.AHB2ENR.addr) _ 3 (by decide) (by decide)
    (by decide) (Bits.testBit_clocksOn was 3 (by simp))
  have h10 := Bits.written_bit RCC.AHB2ENR (s.reg RCC.AHB2ENR.addr) _ 10 (by decide) (by decide)
    (by decide) (Bits.testBit_clocksOn was 10 (by simp))
  have h11 := Bits.written_bit RCC.AHB2ENR (s.reg RCC.AHB2ENR.addr) _ 11 (by decide) (by decide)
    (by decide) (Bits.testBit_clocksOn was 11 (by simp))
  exact { hi.holds with
    gpioc := fun _ => decide_eq_true h2
    gpiod := fun _ => decide_eq_true h3
    adc := fun _ => Bits.get_bit RCC.AHB2ENR.ADC12EN _ rfl h10
    dac := fun _ => Bits.get_bit RCC.AHB2ENR.DAC12EN _ rfl h11 }

theorem write_apb1 (hok : mayWrite b atApb1lenr v = true) (hi : Inv b s) :
    Total p (s.load (BitVec.ofNat 32 atApb1lenr) .word) ∧
      Total p (s.store (BitVec.ofNat 32 atApb1lenr) .word (BitVec.ofNat 32 v)) ∧
      Ensures p (s.store (BitVec.ofNat 32 atApb1lenr) .word (BitVec.ofNat 32 v))
        (Inv (track b (.write atApb1lenr v))) := by
  obtain ⟨was, -, rfl⟩ := changes_some (gate_w_apb1 hok)
  have ha := toNat_ofNat_word (a := atApb1lenr) (by decide)
  refine ⟨by rw [load_enr s _ ha (Or.inr (Or.inr (Or.inl rfl)))]; exact Totals.pure,
    of_pure (store_apb1lenr s _ _ ha) ?_⟩
  show Holds _ (view _)
  rw [view_put_rccApb1, track_w_apb1]
  have h18 := Bits.written_bit RCC.APB1LENR (s.reg RCC.APB1LENR.addr) _ 18 (by decide)
    (by decide) (by decide) (Bits.withField_bit was 18)
  exact { hi.holds with usart := fun _ => Bits.get_bit RCC.APB1LENR.USART3EN _ rfl h18 }

theorem write_apb2 (hok : mayWrite b atApb2enr v = true) (hi : Inv b s) :
    Total p (s.load (BitVec.ofNat 32 atApb2enr) .word) ∧
      Total p (s.store (BitVec.ofNat 32 atApb2enr) .word (BitVec.ofNat 32 v)) ∧
      Ensures p (s.store (BitVec.ofNat 32 atApb2enr) .word (BitVec.ofNat 32 v))
        (Inv (track b (.write atApb2enr v))) := by
  obtain ⟨was, -, rfl⟩ := changes_some (gate_w_apb2 hok)
  have ha := toNat_ofNat_word (a := atApb2enr) (by decide)
  refine ⟨by rw [load_enr s _ ha (Or.inr (Or.inr (Or.inr rfl)))]; exact Totals.pure,
    of_pure (store_apb2enr s _ _ ha) ?_⟩
  show Holds _ (view _)
  rw [view_put_rccApb2, track_w_apb2]
  have h13 := Bits.written_bit RCC.APB2ENR (s.reg RCC.APB2ENR.addr) _ 13 (by decide)
    (by decide) (by decide) (Bits.withField_bit was 13)
  exact { hi.holds with tim8 := fun _ => Bits.get_bit RCC.APB2ENR.TIM8EN _ rfl h13 }

theorem write_dAfrh (hok : mayWrite b atGpiodAfrh v = true) (hi : Inv b s) :
    Total p (s.load (BitVec.ofNat 32 atGpiodAfrh) .word) ∧
      Total p (s.store (BitVec.ofNat 32 atGpiodAfrh) .word (BitVec.ofNat 32 v)) ∧
      Ensures p (s.store (BitVec.ofNat 32 atGpiodAfrh) .word (BitVec.ofNat 32 v))
        (Inv (track b (.write atGpiodAfrh v))) := by
  have hg := gate_w_dAfrh hok
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hg
  obtain ⟨hgd, hc⟩ := hg
  have hcl : s.gpioClocked 3 = true := hi.holds.gpiod hgd
  have hk : ∃ k, k < 2 ∧ v = withField (s.portReg 3 Gpio.afrh).toNat (4 * k) 4 7 := by
    rcases hc with h | h
    · obtain ⟨was, hb, e⟩ := changes_some h
      rw [← hi.holds.afrh was hb] at e
      exact ⟨0, by decide, e⟩
    · obtain ⟨was, hb, e⟩ := changes_some h
      rw [← hi.holds.afrh was hb] at e
      exact ⟨1, by decide, e⟩
  obtain ⟨k, hk, hv⟩ := hk
  have hwr : GPIOD.AFRH.write (s.portReg 3 Gpio.afrh) (BitVec.ofNat 32 v) = BitVec.ofNat 32 v :=
    Bits.write_all _ _ _ (by decide)
  have hok' : afrOk 3 (s.portReg 3 Gpio.moder) (s.portReg 3 Gpio.afrl) (s.portReg 3 Gpio.afrh)
      (s.portReg 3 Gpio.afrl) (BitVec.ofNat 32 v) = true := by
    rw [hv]
    exact afrOk_set _ _ _ _ k 7 (by omega) (by decide)
      (by rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> decide)
  refine ⟨by
      rw [load_port s (BitVec.ofNat 32 atGpiodAfrh) (a := gpioBase + 0x400 * 3 + Gpio.afrh)
        (port := 3) (off := Gpio.afrh) (toNat_ofNat_word (by decide)) (by decide) (by decide) hcl
        (by decide)]
      exact Totals.pure,
    gpio_write s _ _ (port := 3) (off := Gpio.afrh) (by decide) rfl hcl hi
      (writeGpio_afrh s 3 _ _ hwr hok') (put_tReg s .one (by decide) _)
      (put_tReg s .eight (by decide) _) ?_⟩
  rw [view_put_dAfrh, track_w_dAfrh]
  have a0 := Bits.afOf_set (view s).dAfrl (view s).dAfrh 0 7 8 (by decide)
    (by decide) (by decide)
  have a1 := Bits.afOf_set (view s).dAfrl (view s).dAfrh 1 7 8 (by decide)
    (by decide) (by decide)
  have b0 := Bits.afOf_set (view s).dAfrl (view s).dAfrh 0 7 9 (by decide)
    (by decide) (by decide)
  have b1 := Bits.afOf_set (view s).dAfrl (view s).dAfrh 1 7 9 (by decide)
    (by decide) (by decide)
  simp only [Nat.mul_zero, Nat.mul_one] at a0 a1 b0 b1
  have h8 := hi.holds.af8
  have h9 := hi.holds.af9
  have hw := hi.holds.afrh
  refine { hi.holds with afrh := fun _ e => (by cases e), af8 := fun h => ?_, af9 := fun h => ?_ }
  · simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h', h⟩ <;> obtain ⟨was, hb, e⟩ := changes_some h <;>
      rw [← hw was hb] at e <;> subst e <;> dsimp only [pd8Af7, pd9Af7]
    · rw [a0]; simp
    · rw [a1]; simpa using h8 h'
  · simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h', h⟩ <;> obtain ⟨was, hb, e⟩ := changes_some h <;>
      rw [← hw was hb] at e <;> subst e <;> dsimp only [pd8Af7, pd9Af7]
    · rw [b1]; simp
    · rw [b0]; simpa using h9 h'

theorem write_dModer (hok : mayWrite b atGpiodModer v = true) (hi : Inv b s) :
    Total p (s.load (BitVec.ofNat 32 atGpiodModer) .word) ∧
      Total p (s.store (BitVec.ofNat 32 atGpiodModer) .word (BitVec.ofNat 32 v)) ∧
      Ensures p (s.store (BitVec.ofNat 32 atGpiodModer) .word (BitVec.ofNat 32 v))
        (Inv (track b (.write atGpiodModer v))) := by
  have hg := gate_w_dModer hok
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hg
  obtain ⟨hgd, hc⟩ := hg
  have hcl : s.gpioClocked 3 = true := hi.holds.gpiod hgd
  have hwr : GPIOD.MODER.write (s.portReg 3 Gpio.moder) (BitVec.ofNat 32 v) = BitVec.ofNat 32 v :=
    Bits.write_all _ _ _ (by decide)
  have hok' : moderOk 3 (s.portReg 3 Gpio.moder) (s.portReg 3 Gpio.afrl) (s.portReg 3 Gpio.afrh)
      (BitVec.ofNat 32 v) = true := by
    rcases hc with ⟨h8, h⟩ | ⟨h9, h⟩ | h
    · obtain ⟨was, hb, e⟩ := changes_some h
      rw [← hi.holds.moder was hb] at e
      have haf : Gpio.afOf (s.portReg 3 Gpio.afrl) (s.portReg 3 Gpio.afrh) 8 = 7 := hi.holds.af8 h8
      rw [e]
      refine moderOk_set _ _ _ _ 8 2 (by decide) (by decide) fun _ => ?_
      rw [haf]
      decide
    · obtain ⟨was, hb, e⟩ := changes_some h
      rw [← hi.holds.moder was hb] at e
      have haf : Gpio.afOf (s.portReg 3 Gpio.afrl) (s.portReg 3 Gpio.afrh) 9 = 7 := hi.holds.af9 h9
      rw [e]
      refine moderOk_set _ _ _ _ 9 2 (by decide) (by decide) fun _ => ?_
      rw [haf]
      decide
    · obtain ⟨was, hb, e⟩ := changes_some h
      rw [← hi.holds.moder was hb] at e
      rw [e]
      exact moderOk_set _ _ _ _ 14 1 (by decide) (by decide) fun h => absurd h (by decide)
  refine ⟨by
      rw [load_port s (BitVec.ofNat 32 atGpiodModer) (a := gpioBase + 0x400 * 3 + Gpio.moder)
        (port := 3) (off := Gpio.moder) (toNat_ofNat_word (by decide)) (by decide) (by decide) hcl
        (by decide)]
      exact Totals.pure,
    gpio_write s _ _ (port := 3) (off := Gpio.moder) (by decide) rfl hcl hi
      (writeGpio_moder s 3 _ _ hwr hok') (put_tReg s .one (by decide) _)
      (put_tReg s .eight (by decide) _) ?_⟩
  rw [view_put_dModer, track_w_dModer]
  exact { hi.holds with moder := fun _ e => (by cases e) }

theorem write_dBsrr (hok : mayWrite b atGpiodBsrr v = true) (hi : Inv b s) :
    Total p (s.load (BitVec.ofNat 32 atGpiodBsrr) .word) ∧
      Total p (s.store (BitVec.ofNat 32 atGpiodBsrr) .word (BitVec.ofNat 32 v)) ∧
      Ensures p (s.store (BitVec.ofNat 32 atGpiodBsrr) .word (BitVec.ofNat 32 v))
        (Inv (track b (.write atGpiodBsrr v))) := by
  have hg := gate_w_dBsrr hok
  simp only [Bool.and_eq_true] at hg
  have hcl : s.gpioClocked 3 = true := hi.holds.gpiod hg.1
  obtain ⟨x, hx⟩ := writeGpio_bsrr s 3 GPIOD.BSRR (BitVec.ofNat 32 v)
  refine ⟨by
      rw [load_bsrr s (BitVec.ofNat 32 atGpiodBsrr) (port := 3) (by decide) (by decide) hcl]
      exact Totals.pure,
    gpio_write s _ _ (port := 3) (off := Gpio.bsrr) (by decide) rfl hcl hi hx
      (put_tReg s .one (by decide) _) (put_tReg s .eight (by decide) _) ?_⟩
  rw [view_put_out s (by decide), track_w_dBsrr]
  exact hi

theorem write_cModer (hok : mayWrite b atGpiocModer v = true) (hi : Inv b s) :
    Total p (s.load (BitVec.ofNat 32 atGpiocModer) .word) ∧
      Total p (s.store (BitVec.ofNat 32 atGpiocModer) .word (BitVec.ofNat 32 v)) ∧
      Ensures p (s.store (BitVec.ofNat 32 atGpiocModer) .word (BitVec.ofNat 32 v))
        (Inv (track b (.write atGpiocModer v))) := by
  have hg := gate_w_cModer hok
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hg
  obtain ⟨hgc, hc⟩ := hg
  have hcl : s.gpioClocked 2 = true := hi.holds.gpioc hgc
  have hwr : GPIOC.MODER.write (s.portReg 2 Gpio.moder) (BitVec.ofNat 32 v) = BitVec.ofNat 32 v :=
    Bits.write_all _ _ _ (by decide)
  have hok' : moderOk 2 (s.portReg 2 Gpio.moder) (s.portReg 2 Gpio.afrl) (s.portReg 2 Gpio.afrh)
      (BitVec.ofNat 32 v) = true := by
    rcases hc with h | ⟨h6, h⟩
    · obtain ⟨was, hb, e⟩ := changes_some h
      rw [← hi.holds.moderC was hb] at e
      rw [e]
      exact moderOk_set _ _ _ _ 13 0 (by decide) (by decide) fun h => absurd h (by decide)
    · obtain ⟨was, hb, e⟩ := changes_some h
      rw [← hi.holds.moderC was hb] at e
      have haf : Gpio.afOf (s.portReg 2 Gpio.afrl) (s.portReg 2 Gpio.afrh) 6 = 3 :=
        hi.holds.afPc6 h6
      rw [e]
      refine moderOk_set _ _ _ _ 6 2 (by decide) (by decide) fun _ => ?_
      rw [haf]
      decide
  refine ⟨by
      rw [load_port s (BitVec.ofNat 32 atGpiocModer) (a := gpioBase + 0x400 * 2 + Gpio.moder)
        (port := 2) (off := Gpio.moder) (toNat_ofNat_word (by decide)) (by decide) (by decide) hcl
        (by decide)]
      exact Totals.pure,
    gpio_write s _ _ (port := 2) (off := Gpio.moder) (by decide) rfl hcl hi
      (writeGpio_moder s 2 _ _ hwr hok') (put_tReg s .one (by decide) _)
      (put_tReg s .eight (by decide) _) ?_⟩
  rw [view_put_cModer, track_w_cModer]
  exact { hi.holds with moderC := fun _ e => (by cases e) }

theorem write_cPupdr (hok : mayWrite b atGpiocPupdr v = true) (hi : Inv b s) :
    Total p (s.load (BitVec.ofNat 32 atGpiocPupdr) .word) ∧
      Total p (s.store (BitVec.ofNat 32 atGpiocPupdr) .word (BitVec.ofNat 32 v)) ∧
      Ensures p (s.store (BitVec.ofNat 32 atGpiocPupdr) .word (BitVec.ofNat 32 v))
        (Inv (track b (.write atGpiocPupdr v))) := by
  have hg := gate_w_cPupdr hok
  simp only [Bool.and_eq_true] at hg
  have hcl : s.gpioClocked 2 = true := hi.holds.gpioc hg.1
  refine ⟨by
      rw [load_port s (BitVec.ofNat 32 atGpiocPupdr) (a := gpioBase + 0x400 * 2 + 0x0C)
        (port := 2) (off := 0x0C) (toNat_ofNat_word (by decide)) (by decide) (by decide) hcl
        (by decide)]
      exact Totals.pure,
    gpio_write s _ _ (port := 2) (off := 0x0C) (by decide) rfl hcl hi
      (writeGpio_pupdr s 2 _ _) (put_tReg s .one (by decide) _) (put_tReg s .eight (by decide) _)
      ?_⟩
  rw [view_put_out s (by decide), track_w_cPupdr]
  exact { hi.holds with }

theorem write_cAfrl (hok : mayWrite b atGpiocAfrl v = true) (hi : Inv b s) :
    Total p (s.load (BitVec.ofNat 32 atGpiocAfrl) .word) ∧
      Total p (s.store (BitVec.ofNat 32 atGpiocAfrl) .word (BitVec.ofNat 32 v)) ∧
      Ensures p (s.store (BitVec.ofNat 32 atGpiocAfrl) .word (BitVec.ofNat 32 v))
        (Inv (track b (.write atGpiocAfrl v))) := by
  have hg := gate_w_cAfrl hok
  simp only [Bool.and_eq_true] at hg
  obtain ⟨hgc, h⟩ := hg
  have hcl : s.gpioClocked 2 = true := hi.holds.gpioc hgc
  obtain ⟨was, hb, hv⟩ := changes_some h
  rw [← hi.holds.afrlC was hb] at hv
  have hwr : GPIOC.AFRL.write (s.portReg 2 Gpio.afrl) (BitVec.ofNat 32 v) = BitVec.ofNat 32 v :=
    Bits.write_all _ _ _ (by decide)
  have hok' : afrOk 2 (s.portReg 2 Gpio.moder) (s.portReg 2 Gpio.afrl) (s.portReg 2 Gpio.afrh)
      (BitVec.ofNat 32 v) (s.portReg 2 Gpio.afrh) = true := by
    rw [hv]
    exact afrOk_setL _ _ _ _ 6 3 (by decide) (by decide) (by decide)
  refine ⟨by
      rw [load_port s (BitVec.ofNat 32 atGpiocAfrl) (a := gpioBase + 0x400 * 2 + Gpio.afrl)
        (port := 2) (off := Gpio.afrl) (toNat_ofNat_word (by decide)) (by decide) (by decide) hcl
        (by decide)]
      exact Totals.pure,
    gpio_write s _ _ (port := 2) (off := Gpio.afrl) (by decide) rfl hcl hi
      (writeGpio_afrl s 2 _ _ hwr hok') (put_tReg s .one (by decide) _)
      (put_tReg s .eight (by decide) _) ?_⟩
  rw [view_put_cAfrl, track_w_cAfrl]
  have a6 := Bits.afOf_setL (view s).cAfrl (view s).cAfrh 6 3 6 (by decide) (by decide) (by decide)
  refine { hi.holds with afrlC := fun _ e => (by cases e), afPc6 := fun _ => ?_ }
  show Gpio.afOf (BitVec.ofNat 32 v) (view s).cAfrh 6 = 3
  rw [hv]
  exact a6.trans (by simp)

theorem write_uBrr (hok : mayWrite b atUsart3Brr v = true) (hi : Inv b s) :
    Total p (s.load (BitVec.ofNat 32 atUsart3Brr) .word) ∧
      Total p (s.store (BitVec.ofNat 32 atUsart3Brr) .word (BitVec.ofNat 32 v)) ∧
      Ensures p (s.store (BitVec.ofNat 32 atUsart3Brr) .word (BitVec.ofNat 32 v))
        (Inv (track b (.write atUsart3Brr v))) := by
  have hg := gate_w_uBrr hok
  simp only [divisor, Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq, Nat.blt_eq] at hg
  obtain ⟨hu, hcr, h16, h65⟩ := hg
  have hc := usart_clocked hi hu
  have h0 : s.reg (Usart.usart3.base + Usart.cr1) = 0 := hi.holds.cr1Off hcr
  have hue : s.uIs Usart.usart3 Usart.cr1 USART3.CR1_disabled.UE = false := by
    unfold uIs State.get; rw [h0]; decide
  have ha : (BitVec.ofNat 32 atUsart3Brr).toNat = Usart.usart3.base + Usart.brr :=
    toNat_ofNat_word (by decide)
  have hv : (BitVec.ofNat 32 v).toNat = v := toNat_ofNat_word (by omega)
  refine ⟨by rw [load_ucfg s _ (Or.inr (Or.inl rfl)) ha hc]; exact Totals.pure,
    of_pure (store_brr s _ _ ha hc hue) ?_⟩
  show Holds _ (view _)
  rw [view_put_uBrr, track_w_uBrr]
  refine { hi.holds with brr := fun _ => ?_ }
  show 16 ≤ USART3.BRR.BRR.get (USART3.BRR.write (s.uReg Usart.usart3 Usart.brr) _)
  rw [brr_get _ _ (by omega), hv]
  exact h16

theorem write_uCr1 (hok : mayWrite b atUsart3Cr1 v = true) (hi : Inv b s) :
    Total p (s.load (BitVec.ofNat 32 atUsart3Cr1) .word) ∧
      Total p (s.store (BitVec.ofNat 32 atUsart3Cr1) .word (BitVec.ofNat 32 v)) ∧
      Ensures p (s.store (BitVec.ofNat 32 atUsart3Cr1) .word (BitVec.ofNat 32 v))
        (Inv (track b (.write atUsart3Cr1 v))) := by
  have hg := gate_w_uCr1 hok
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hg
  obtain ⟨hu, hbr, hcr, rfl⟩ := hg
  have hc := usart_clocked hi hu
  have ha : (BitVec.ofNat 32 atUsart3Cr1).toNat = Usart.usart3.base + Usart.cr1 :=
    toNat_ofNat_word (by decide)
  refine ⟨by rw [load_ucfg s _ (Or.inl rfl) ha hc]; exact Totals.pure,
    of_pure (store_cr1_on s _ ha hc (hi.holds.cr1Off hcr) (hi.holds.brr hbr)) ?_⟩
  show Holds _ (view _)
  rw [view_put_uCr1, track_w_uCr1]
  exact { hi.holds with cr1Off := nofun, cr1On := fun _ => rfl }

theorem write_uTdr (hok : mayWrite b atUsart3Tdr v = true) (hi : Inv b s) :
    Total p (s.load (BitVec.ofNat 32 atUsart3Tdr) .word) ∧
      Total p (s.store (BitVec.ofNat 32 atUsart3Tdr) .word (BitVec.ofNat 32 v)) ∧
      Ensures p (s.store (BitVec.ofNat 32 atUsart3Tdr) .word (BitVec.ofNat 32 v))
        (Inv (track b (.write atUsart3Tdr v))) := by
  have hg := gate_w_uTdr hok
  simp only [Bool.and_eq_true] at hg
  obtain ⟨hu, hcr, htx, _⟩ := hg
  have hc := usart_clocked hi hu
  have h13 : s.reg (Usart.usart3.base + Usart.cr1) = 13 := hi.holds.cr1On hcr
  have hue : s.uIs Usart.usart3 Usart.cr1 USART3.CR1_disabled.UE = true := by
    unfold uIs State.get; rw [h13]; decide
  have hte : s.uIs Usart.usart3 Usart.cr1 USART3.CR1_disabled.TE = true := by
    unfold uIs State.get; rw [h13]; decide
  have htxe : s.uIs Usart.usart3 Usart.isr USART3.ISR_disabled.TXE = true := by
    unfold uIs State.get; exact decide_eq_true (hi.holds.txe htx)
  have ha : (BitVec.ofNat 32 atUsart3Tdr).toNat = Usart.usart3.base + Usart.tdr :=
    toNat_ofNat_word (by decide)
  refine ⟨by rw [load_ucfg s _ (Or.inr (Or.inr rfl)) ha hc]; exact Totals.pure,
    of_pure (store_tdr s _ _ ha hc hue hte htxe) ?_⟩
  show Holds _ (view _)
  unfold uSet State.set
  rw [view_put_uIsr, view_put_uIsr, view_put_out s (by decide), track_w_uTdr]
  exact { hi.holds with txe := nofun }

theorem write_tCr1 (hok : mayWrite b atTim8Cr1 v = true) (hi : Inv b s) :
    Total p (s.load (BitVec.ofNat 32 atTim8Cr1) .word) ∧
      Total p (s.store (BitVec.ofNat 32 atTim8Cr1) .word (BitVec.ofNat 32 v)) ∧
      Ensures p (s.store (BitVec.ofNat 32 atTim8Cr1) .word (BitVec.ofNat 32 v))
        (Inv (track b (.write atTim8Cr1 v))) := by
  have hg := gate_w_tCr1 hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hg
  obtain ⟨ht, rfl⟩ := hg
  have hc := tim_clocked hi ht
  have hl : Tim.locate (BitVec.ofNat 32 atTim8Cr1).toNat = some (.eight, Tim.cr1) := by decide
  refine ⟨by
      rw [load_tim s _ (by decide) hl hc, timLoad_plain s (by decide) (by decide) (by decide)]
      exact Totals.pure, ?_⟩
  rw [track_w_tim b _ (by have := order; omega)]
  refine tim_write s _ _ (by decide) hl rfl hc
    (timWrite_cr1 s (bdtr_bits hi.holds.tBdtr).2.2.2 hi.holds.tCr1) ?_
  rw [view_timDirect, view_put_tCr1]
  exact { hi.holds with tCr1 := Or.inr rfl }

theorem write_tSr (hok : mayWrite b atTim8Sr v = true) (hi : Inv b s) :
    Total p (s.load (BitVec.ofNat 32 atTim8Sr) .word) ∧
      Total p (s.store (BitVec.ofNat 32 atTim8Sr) .word (BitVec.ofNat 32 v)) ∧
      Ensures p (s.store (BitVec.ofNat 32 atTim8Sr) .word (BitVec.ofNat 32 v))
        (Inv (track b (.write atTim8Sr v))) := by
  have hg := gate_w_tSr hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hg
  have hc := tim_clocked hi hg.1
  have hl : Tim.locate (BitVec.ofNat 32 atTim8Sr).toNat = some (.eight, Tim.sr) := by decide
  refine ⟨by
      rw [load_tim s _ (by decide) hl hc, timLoad_plain s (by decide) (by decide) (by decide)]
      exact Totals.pure, ?_⟩
  rw [track_w_tim b _ (by have := order; omega)]
  obtain ⟨x, hx⟩ := timWrite_sr s (BitVec.ofNat 32 v)
  refine tim_write s _ _ (by decide) hl rfl hc hx ?_
  rw [view_put_out s (by decide)]
  exact hi

theorem write_tEgr (hok : mayWrite b atTim8Egr v = true) (hi : Inv b s) :
    Total p (s.load (BitVec.ofNat 32 atTim8Egr) .word) ∧
      Total p (s.store (BitVec.ofNat 32 atTim8Egr) .word (BitVec.ofNat 32 v)) ∧
      Ensures p (s.store (BitVec.ofNat 32 atTim8Egr) .word (BitVec.ofNat 32 v))
        (Inv (track b (.write atTim8Egr v))) := by
  have hg := gate_w_tEgr hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hg
  obtain ⟨ht, rfl⟩ := hg
  have hc := tim_clocked hi ht
  have hl : Tim.locate (BitVec.ofNat 32 atTim8Egr).toNat = some (.eight, Tim.egr) := by decide
  refine ⟨by rw [load_tim s _ (by decide) hl hc, timLoad_egr s]; exact Totals.pure, ?_⟩
  rw [track_w_tim b _ (by have := order; omega)]
  have ha : TIM1.BDTR.AOE.get ((s.put (Tim.base .eight + Tim.cnt) 0).tReg .eight Tim.bdtr) = 0 := by
    rw [put_tReg s .eight (by decide)]; exact (bdtr_bits hi.holds.tBdtr).2.1
  refine tim_write s _ _ (by decide) hl rfl hc (timWrite_egr s hi.holds.tCr1) ?_
  rw [view_quiet (timUpdate_quiet ha false), view_put_out s (by decide)]
  exact hi

theorem write_tCcmr1 (hok : mayWrite b atTim8Ccmr1 v = true) (hi : Inv b s) :
    Total p (s.load (BitVec.ofNat 32 atTim8Ccmr1) .word) ∧
      Total p (s.store (BitVec.ofNat 32 atTim8Ccmr1) .word (BitVec.ofNat 32 v)) ∧
      Ensures p (s.store (BitVec.ofNat 32 atTim8Ccmr1) .word (BitVec.ofNat 32 v))
        (Inv (track b (.write atTim8Ccmr1 v))) := by
  have hg := gate_w_tCcmr1 hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hg
  obtain ⟨ht, hv⟩ := hg
  have hc := tim_clocked hi ht
  have hv' : BitVec.ofNat 32 v = 104 ∨ BitVec.ofNat 32 v = 72 := by
    rcases hv with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hl : Tim.locate (BitVec.ofNat 32 atTim8Ccmr1).toNat = some (.eight, Tim.ccmr1) := by
    decide
  refine ⟨by
      rw [load_tim s _ (by decide) hl hc, timLoad_plain s (by decide) (by decide) (by decide)]
      exact Totals.pure, ?_⟩
  rw [track_w_tim b _ (by have := order; omega)]
  refine tim_write s _ _ (by decide) hl rfl hc
    (timWrite_ccmr1 s (bdtr_bits hi.holds.tBdtr).2.2.2 hi.holds.tCcmr1 hv') ?_
  rw [view_timDirect, view_put_tCcmr1]
  exact { hi.holds with tCcmr1 := hv'.elim (fun e => Or.inr (Or.inl e)) (fun e => Or.inr (Or.inr e)) }

theorem write_tCcer (hok : mayWrite b atTim8Ccer v = true) (hi : Inv b s) :
    Total p (s.load (BitVec.ofNat 32 atTim8Ccer) .word) ∧
      Total p (s.store (BitVec.ofNat 32 atTim8Ccer) .word (BitVec.ofNat 32 v)) ∧
      Ensures p (s.store (BitVec.ofNat 32 atTim8Ccer) .word (BitVec.ofNat 32 v))
        (Inv (track b (.write atTim8Ccer v))) := by
  have hg := gate_w_tCcer hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hg
  obtain ⟨ht, hv⟩ := hg
  have hc := tim_clocked hi ht
  have hv' : BitVec.ofNat 32 v = 0 ∨ BitVec.ofNat 32 v = 1 := by
    rcases hv with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hl : Tim.locate (BitVec.ofNat 32 atTim8Ccer).toNat = some (.eight, Tim.ccer) := by decide
  refine ⟨by
      rw [load_tim s _ (by decide) hl hc, timLoad_plain s (by decide) (by decide) (by decide)]
      exact Totals.pure, ?_⟩
  rw [track_w_tim b _ (by have := order; omega)]
  refine tim_write s _ _ (by decide) hl rfl hc
    (timWrite_ccer s (bdtr_bits hi.holds.tBdtr).2.2.2 _ hi.holds.tCcer hv') ?_
  rw [view_put_tCcer]
  exact { hi.holds with tCcer := hv' }

theorem write_tPsc (hok : mayWrite b atTim8Psc v = true) (hi : Inv b s) :
    Total p (s.load (BitVec.ofNat 32 atTim8Psc) .word) ∧
      Total p (s.store (BitVec.ofNat 32 atTim8Psc) .word (BitVec.ofNat 32 v)) ∧
      Ensures p (s.store (BitVec.ofNat 32 atTim8Psc) .word (BitVec.ofNat 32 v))
        (Inv (track b (.write atTim8Psc v))) := by
  have hg := gate_w_tPsc hok
  simp only [Bool.and_eq_true] at hg
  have hc := tim_clocked hi hg.1
  have hl : Tim.locate (BitVec.ofNat 32 atTim8Psc).toNat = some (.eight, Tim.psc) := by decide
  refine ⟨by
      rw [load_tim s _ (by decide) hl hc, timLoad_plain s (by decide) (by decide) (by decide)]
      exact Totals.pure, ?_⟩
  rw [track_w_tim b _ (by have := order; omega)]
  obtain ⟨x, hx⟩ := timWrite_psc s (BitVec.ofNat 32 v)
  refine tim_write s _ _ (by decide) hl rfl hc hx ?_
  rw [view_put_out s (by decide)]
  exact hi

theorem write_tArr (hok : mayWrite b atTim8Arr v = true) (hi : Inv b s) :
    Total p (s.load (BitVec.ofNat 32 atTim8Arr) .word) ∧
      Total p (s.store (BitVec.ofNat 32 atTim8Arr) .word (BitVec.ofNat 32 v)) ∧
      Ensures p (s.store (BitVec.ofNat 32 atTim8Arr) .word (BitVec.ofNat 32 v))
        (Inv (track b (.write atTim8Arr v))) := by
  have hg := gate_w_tArr hok
  simp only [half, Bool.and_eq_true, Nat.blt_eq] at hg
  obtain ⟨ht, hv⟩ := hg
  have hc := tim_clocked hi ht
  have hl : Tim.locate (BitVec.ofNat 32 atTim8Arr).toNat = some (.eight, Tim.arr) := by decide
  refine ⟨by
      rw [load_tim s _ (by decide) hl hc, timLoad_plain s (by decide) (by decide) (by decide)]
      exact Totals.pure, ?_⟩
  rw [track_w_tim b _ (by have := order; omega)]
  obtain ⟨x, hx⟩ := timWrite_arr s (bdtr_bits hi.holds.tBdtr).2.2.2 (BitVec.ofNat 32 v)
    (by rw [toNat_ofNat_word (by omega)]; exact hv)
  refine tim_write s _ _ (by decide) hl rfl hc hx ?_
  rw [view_timDirect, view_put_out s (by decide)]
  exact hi

theorem write_tCcr1 (hok : mayWrite b atTim8Ccr1 v = true) (hi : Inv b s) :
    Total p (s.load (BitVec.ofNat 32 atTim8Ccr1) .word) ∧
      Total p (s.store (BitVec.ofNat 32 atTim8Ccr1) .word (BitVec.ofNat 32 v)) ∧
      Ensures p (s.store (BitVec.ofNat 32 atTim8Ccr1) .word (BitVec.ofNat 32 v))
        (Inv (track b (.write atTim8Ccr1 v))) := by
  have hg := gate_w_tCcr1 hok
  simp only [half, Bool.and_eq_true, Nat.blt_eq] at hg
  obtain ⟨ht, hv⟩ := hg
  have hc := tim_clocked hi ht
  have hl : Tim.locate (BitVec.ofNat 32 atTim8Ccr1).toNat = some (.eight, Tim.ccr 1) := by decide
  refine ⟨by
      rw [load_tim s _ (by decide) hl hc, timLoad_plain s (by decide) (by decide) (by decide)]
      exact Totals.pure, ?_⟩
  rw [track_w_tim b _ (by have := order; omega)]
  obtain ⟨x, hx⟩ := timWrite_ccr1 s (bdtr_bits hi.holds.tBdtr).2.2.2 (BitVec.ofNat 32 v)
    (by rw [toNat_ofNat_word (by omega)]; exact hv)
  refine tim_write s _ _ (by decide) hl rfl hc hx ?_
  rw [view_timDirect, view_put_out s (by decide)]
  exact hi

theorem write_tBdtr (hok : mayWrite b atTim8Bdtr v = true) (hi : Inv b s) :
    Total p (s.load (BitVec.ofNat 32 atTim8Bdtr) .word) ∧
      Total p (s.store (BitVec.ofNat 32 atTim8Bdtr) .word (BitVec.ofNat 32 v)) ∧
      Ensures p (s.store (BitVec.ofNat 32 atTim8Bdtr) .word (BitVec.ofNat 32 v))
        (Inv (track b (.write atTim8Bdtr v))) := by
  have hg := gate_w_tBdtr hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hg
  obtain ⟨ht, rfl⟩ := hg
  have hc := tim_clocked hi ht
  have hl : Tim.locate (BitVec.ofNat 32 atTim8Bdtr).toNat = some (.eight, Tim.bdtr) := by decide
  refine ⟨by
      rw [load_tim s _ (by decide) hl hc, timLoad_plain s (by decide) (by decide) (by decide)]
      exact Totals.pure, ?_⟩
  rw [track_w_tim b _ (by have := order; omega)]
  obtain ⟨t, hw, hr, ha, hh⟩ := timWrite_bdtr s hi.holds.tBdtr
  refine tim_write s _ _ (by decide) hl rfl hc hw ?_
  rw [view_of hr ha hh, view_put_tBdtr]
  exact { hi.holds with tBdtr := Or.inr rfl }

theorem write_aCr (hok : mayWrite b atAdcCr v = true) (hi : Inv b s) :
    Total p (s.load (BitVec.ofNat 32 atAdcCr) .word) ∧
      Total p (s.store (BitVec.ofNat 32 atAdcCr) .word (BitVec.ofNat 32 v)) ∧
      Ensures p (s.store (BitVec.ofNat 32 atAdcCr) .word (BitVec.ofNat 32 v))
        (Inv (track b (.write atAdcCr v))) := by
  have hg := gate_w_aCr hok
  simp only [Bool.and_eq_true] at hg
  obtain ⟨ha, hcmd⟩ := hg
  have hc := adc_clocked hi ha
  have hl : Adc.locate (BitVec.ofNat 32 atAdcCr).toNat = some Adc.cr := by decide
  refine ⟨by rw [load_adc s _ (by decide) hl hc, adcLoad_plain s (by decide)]; exact Totals.pure,
    ?_⟩
  rw [(store_adc s _ _ (by decide) hl rfl hc).trans (adcStore_cr s _ _), track_w_aCr]
  have hph := hi.holds.phase
  simp only [command, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcmd
  rcases hcmd with ((((⟨h0, rfl⟩ | ⟨h1, rfl⟩) | ⟨h2, rfl⟩) | ⟨h4, rfl⟩) | ⟨h6, rfl⟩)
  · rw [h0] at hph ⊢
    obtain ⟨hcr, hon, hrdy, heoc⟩ := hph
    refine of_pure (cr_phase0 s hcr hon) ?_
    show Holds _ (view _)
    rw [view_put_aCr]
    exact { hi.holds with phase := ⟨rfl, hon, hrdy, heoc⟩ }
  · rw [h1] at hph ⊢
    obtain ⟨hcr, hon, hrdy, heoc⟩ := hph
    refine of_pure (cr_phase1 s hcr hon) ?_
    show Holds _ (view _)
    rw [view_put_aCr]
    exact { hi.holds with phase := ⟨rfl, hon, hrdy, heoc⟩ }
  · rw [h2] at hph ⊢
    obtain ⟨hcr, hon, hrdy, heoc⟩ := hph
    refine of_pure (cr_phase2 s hcr hon) ?_
    show Holds _ (view _)
    rw [view_put_aCr]
    exact { hi.holds with phase := ⟨Or.inl rfl, hon, hrdy, heoc⟩ }
  · rw [h4] at hph ⊢
    obtain ⟨hcr, hon, hrdy, heoc⟩ := hph
    refine of_pure (cr_phase4 s hcr hon) ?_
    show Holds _ (view _)
    rw [view_put_aCr]
    exact { hi.holds with
      phase := ⟨rfl, fun h => absurd (hrdy.symm.trans h) (by decide), heoc⟩ }
  · rw [h6] at hph ⊢
    obtain ⟨hcr, hon, heoc⟩ := hph
    refine of_pure (cr_phase6 s hcr hon) ?_
    show Holds _ (view _)
    rw [view_aWith, view_put_aCr]
    exact { hi.holds with adcRank := rfl, phase := ⟨hon, Or.inr ⟨rfl, heoc⟩⟩ }

theorem write_aIsr (hok : mayWrite b atAdcIsr v = true) (hi : Inv b s) :
    Total p (s.load (BitVec.ofNat 32 atAdcIsr) .word) ∧
      Total p (s.store (BitVec.ofNat 32 atAdcIsr) .word (BitVec.ofNat 32 v)) ∧
      Ensures p (s.store (BitVec.ofNat 32 atAdcIsr) .word (BitVec.ofNat 32 v))
        (Inv (track b (.write atAdcIsr v))) := by
  have hg := gate_w_aIsr hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hg
  obtain ⟨ha, h4, rfl⟩ := hg
  have hc := adc_clocked hi ha
  have hl : Adc.locate (BitVec.ofNat 32 atAdcIsr).toNat = some Adc.isr := by decide
  refine ⟨by rw [load_adc s _ (by decide) hl hc, adcLoad_plain s (by decide)]; exact Totals.pure,
    ?_⟩
  rw [(store_adc s _ _ (by decide) hl rfl hc).trans (adcStore_isr s _ _), track_w_aIsr]
  have hph := hi.holds.phase
  rw [h4] at hph
  obtain ⟨hcr, hon, -, heoc⟩ := hph
  refine of_pure rfl ?_
  show Holds _ (view _)
  rw [view_put_aIsr]
  refine { hi.holds with phase := ?_ }
  rw [h4]
  exact ⟨hcr, hon, adrdy_clear _, (eoc_keep _).trans heoc⟩

theorem write_aSqr1 (hok : mayWrite b atAdcSqr1 v = true) (hi : Inv b s) :
    Total p (s.load (BitVec.ofNat 32 atAdcSqr1) .word) ∧
      Total p (s.store (BitVec.ofNat 32 atAdcSqr1) .word (BitVec.ofNat 32 v)) ∧
      Ensures p (s.store (BitVec.ofNat 32 atAdcSqr1) .word (BitVec.ofNat 32 v))
        (Inv (track b (.write atAdcSqr1 v))) := by
  have hg := gate_w_aSqr1 hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hg
  obtain ⟨ha, h6, rfl⟩ := hg
  have hc := adc_clocked hi ha
  have hl : Adc.locate (BitVec.ofNat 32 atAdcSqr1).toNat = some 0x30 := by decide
  refine ⟨by rw [load_adc s _ (by decide) hl hc, adcLoad_plain s (by decide)]; exact Totals.pure,
    ?_⟩
  have hph := hi.holds.phase
  rw [h6] at hph
  rw [(store_adc s _ _ (by decide) hl rfl hc).trans (adcStore_sqr1 s hi.holds.aSqr1 hph.1),
    track_w_aSqr1]
  refine of_pure rfl ?_
  show Holds _ (view _)
  rw [view_put_aSqr1]
  exact { hi.holds with aSqr1 := Or.inr rfl }

theorem write_aCcr (hok : mayWrite b atAdcCcr v = true) (hi : Inv b s) :
    Total p (s.load (BitVec.ofNat 32 atAdcCcr) .word) ∧
      Total p (s.store (BitVec.ofNat 32 atAdcCcr) .word (BitVec.ofNat 32 v)) ∧
      Ensures p (s.store (BitVec.ofNat 32 atAdcCcr) .word (BitVec.ofNat 32 v))
        (Inv (track b (.write atAdcCcr v))) := by
  have hg := gate_w_aCcr hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hg
  obtain ⟨ha, h0, rfl⟩ := hg
  have hc := adc_clocked hi ha
  refine ⟨by rw [load_adcc s hc]; exact Totals.pure, ?_⟩
  have hph := hi.holds.phase
  rw [h0] at hph
  have hn : (BitVec.ofNat 32 atAdcCcr).toNat - Adc.common = 0x08 := by decide
  rw [store_adcc s _ _ (by decide) (by decide) (by decide) (by decide) rfl hc, hn,
    adcCommonStore_ccr s hi.holds.aCcr hph.1 hph.2.1, track_w_aCcr]
  refine of_pure rfl ?_
  show Holds _ (view _)
  rw [view_put_aCcr]
  exact { hi.holds with aCcr := Or.inr rfl }

theorem write_dacMcr (hok : mayWrite b atDacMcr v = true) (hi : Inv b s) :
    Total p (s.load (BitVec.ofNat 32 atDacMcr) .word) ∧
      Total p (s.store (BitVec.ofNat 32 atDacMcr) .word (BitVec.ofNat 32 v)) ∧
      Ensures p (s.store (BitVec.ofNat 32 atDacMcr) .word (BitVec.ofNat 32 v))
        (Inv (track b (.write atDacMcr v))) := by
  have hg := gate_w_dacMcr hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hg
  obtain ⟨hd, rfl⟩ := hg
  have hc := dac_clocked hi hd
  have hl : Dac.locate (BitVec.ofNat 32 atDacMcr).toNat = some Dac.mcr := by decide
  refine ⟨by
      rw [load_dac s _ (by decide) hl hc, dacLoad_reg s (Or.inr (Or.inr rfl))]
      exact Totals.pure, ?_⟩
  rw [track_w_dacMcr]
  refine dac_write s _ _ (by decide) hl rfl hc
    (dacWrite_mcr s hi.holds.dacMcr hi.holds.dacCr hi.holds.dacOn) ?_
  rw [view_put_dacMcr]
  exact { hi.holds with dacMcr := Or.inr rfl, dacOn := fun _ => rfl, dacMode := fun _ => rfl }

theorem write_dacDhr (hok : mayWrite b atDacDhr12r2 v = true) (hi : Inv b s) :
    Total p (s.load (BitVec.ofNat 32 atDacDhr12r2) .word) ∧
      Total p (s.store (BitVec.ofNat 32 atDacDhr12r2) .word (BitVec.ofNat 32 v)) ∧
      Ensures p (s.store (BitVec.ofNat 32 atDacDhr12r2) .word (BitVec.ofNat 32 v))
        (Inv (track b (.write atDacDhr12r2 v))) := by
  have hg := gate_w_dacDhr hok
  simp only [Bool.and_eq_true] at hg
  have hc := dac_clocked hi hg.1
  have hl : Dac.locate (BitVec.ofNat 32 atDacDhr12r2).toNat = some Dac.dhr12r2 := by decide
  refine ⟨by
      rw [load_dac s _ (by decide) hl hc, dacLoad_reg s (Or.inr (Or.inl rfl))]
      exact Totals.pure, ?_⟩
  rw [track_w_dacDhr]
  obtain ⟨x, hx⟩ := dacWrite_dhr2 s (BitVec.ofNat 32 v)
  refine dac_write s _ _ (by decide) hl rfl hc hx ?_
  rw [view_put_out _ (by decide), view_put_out s (by decide)]
  exact hi

theorem write_dacCr (hok : mayWrite b atDacCr v = true) (hi : Inv b s) :
    Total p (s.load (BitVec.ofNat 32 atDacCr) .word) ∧
      Total p (s.store (BitVec.ofNat 32 atDacCr) .word (BitVec.ofNat 32 v)) ∧
      Ensures p (s.store (BitVec.ofNat 32 atDacCr) .word (BitVec.ofNat 32 v))
        (Inv (track b (.write atDacCr v))) := by
  have hg := gate_w_dacCr hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hg
  obtain ⟨hd, hm, rfl⟩ := hg
  have hc := dac_clocked hi hd
  have hl : Dac.locate (BitVec.ofNat 32 atDacCr).toNat = some Dac.cr := by decide
  refine ⟨by
      rw [load_dac s _ (by decide) hl hc, dacLoad_reg s (Or.inl rfl)]
      exact Totals.pure, ?_⟩
  rw [track_w_dacCr]
  refine dac_write s _ _ (by decide) hl rfl hc (dacWrite_cr s hi.holds.dacCr) ?_
  rw [view_put_dacCr]
  exact { hi.holds with dacCr := Or.inr rfl, dacOn := fun _ => hi.holds.dacMode hm }

theorem write_acr (_hok : mayWrite b atFlashAcr v = true) (hi : Inv b s) :
    Total p (s.load (BitVec.ofNat 32 atFlashAcr) .word) ∧
      Total p (s.store (BitVec.ofNat 32 atFlashAcr) .word (BitVec.ofNat 32 v)) ∧
      Ensures p (s.store (BitVec.ofNat 32 atFlashAcr) .word (BitVec.ofNat 32 v))
        (Inv (track b (.write atFlashAcr v))) := by
  have hc := flash_clocked hi
  refine ⟨by rw [load_acr s hc]; exact Totals.pure, of_pure (store_acr s _ hc) ?_⟩
  show Holds _ (view _)
  rw [view_put_out s (by decide), track_w_acr]
  exact hi

theorem write_pllCfgr (hok : mayWrite b atPll1cfgr v = true) (hi : Inv b s) :
    Total p (s.load (BitVec.ofNat 32 atPll1cfgr) .word) ∧
      Total p (s.store (BitVec.ofNat 32 atPll1cfgr) .word (BitVec.ofNat 32 v)) ∧
      Ensures p (s.store (BitVec.ofNat 32 atPll1cfgr) .word (BitVec.ofNat 32 v))
        (Inv (track b (.write atPll1cfgr v))) := by
  have hg := gate_w_pllCfgr hok
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hg
  obtain ⟨hoff, rfl⟩ := hg
  have hw : RCC.PLL1CFGR.write (s.reg RCC.PLL1CFGR.addr) (BitVec.ofNat 32 pll1Source) =
      66573#32 := by
    have h : s.reg RCC.PLL1CFGR.addr = 0#32 ∨ s.reg RCC.PLL1CFGR.addr = 66573#32 :=
      hi.holds.pllCfgr
    rcases h with h | h <;> rw [h] <;> decide
  refine ⟨by
      rw [load_other s (BitVec.ofNat 32 atPll1cfgr) (p := rcc) (r := RCC.PLL1CFGR) (by decide)
        (by rw [toNat_ofNat_word (by decide)]; exact pll1cfgr_reg) (by decide)]
      exact Totals.pure, ?_⟩
  rw [store_pll1cfgr, writePll_off s _ _ _ (cr_reset hi hoff), track_w_pllCfgr]
  refine of_pure rfl ?_
  show Holds _ (view _)
  rw [show atPll1cfgr = RCC.PLL1CFGR.addr from rfl, hw, view_put_pllCfgr]
  exact { hi.holds with pllCfgr := Or.inr rfl, pllSrc := fun _ => rfl }

theorem write_pllDivr (hok : mayWrite b atPll1divr v = true) (hi : Inv b s) :
    Total p (s.load (BitVec.ofNat 32 atPll1divr) .word) ∧
      Total p (s.store (BitVec.ofNat 32 atPll1divr) .word (BitVec.ofNat 32 v)) ∧
      Ensures p (s.store (BitVec.ofNat 32 atPll1divr) .word (BitVec.ofNat 32 v))
        (Inv (track b (.write atPll1divr v))) := by
  have hg := gate_w_pllDivr hok
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hg
  obtain ⟨hoff, rfl⟩ := hg
  refine ⟨by
      rw [load_other s (BitVec.ofNat 32 atPll1divr) (p := rcc) (r := RCC.PLL1DIVR) (by decide)
        (by rw [toNat_ofNat_word (by decide)]; exact pll1divr_reg) (by decide)]
      exact Totals.pure, ?_⟩
  rw [store_pll1divr, writePll_off s _ _ _ (cr_reset hi hoff), track_w_pllDivr]
  refine of_pure rfl ?_
  show Holds _ (view _)
  rw [view_put_out s (by decide)]
  exact { hi.holds with pllSrc := hi.holds.pllSrc }

theorem write_rccCr (hok : mayWrite b atRccCr v = true) (hi : Inv b s) :
    Total p (s.load (BitVec.ofNat 32 atRccCr) .word) ∧
      Total p (s.store (BitVec.ofNat 32 atRccCr) .word (BitVec.ofNat 32 v)) ∧
      Ensures p (s.store (BitVec.ofNat 32 atRccCr) .word (BitVec.ofNat 32 v))
        (Inv (track b (.write atRccCr v))) := by
  have hg := gate_w_rccCr hok
  simp only [Bool.and_eq_true] at hg
  obtain ⟨hcfg, -, h⟩ := hg
  obtain ⟨was, hb, rfl⟩ := changes_some h
  have hv : pll1On was = crOn ∨ pll1On was = crLocked := by
    rcases hi.holds.crRead was hb with rfl | rfl | rfl
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inr (by decide)
  have hcr : s.reg RCC.CR.addr = 43#32 ∨ s.reg RCC.CR.addr = 16777259#32 ∨
      s.reg RCC.CR.addr = 50331691#32 := cr_cases hi.holds.rccCr
  have hcf : s.reg RCC.CFGR1.addr = 0#32 ∨ s.reg RCC.CFGR1.addr = 3#32 ∨
      s.reg RCC.CFGR1.addr = 27#32 := hi.holds.cfgr1
  have hp : s.reg RCC.PLL1CFGR.addr = 66573#32 := hi.holds.pllSrc hcfg
  obtain ⟨x, hw, hx⟩ := writeRcc_on s hv hcr hcf hp
  refine ⟨by
      rw [load_other s (BitVec.ofNat 32 atRccCr) (p := rcc) (r := RCC.CR) (by decide)
        (by rw [toNat_ofNat_word (by decide)]; exact rcc_cr_reg) (by decide)]
      exact Totals.pure, ?_⟩
  rw [store_rcc_cr, hw, track_w_rccCr]
  refine of_pure rfl ?_
  show Holds _ (view _)
  rw [view_put_rccCr]
  refine { hi.holds with rccCr := ?_, pllOff := nofun, crRead := nofun }
  rcases hx with rfl | rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

theorem write_cfgr1 (hok : mayWrite b atRccCfgr1 v = true) (hi : Inv b s) :
    Total p (s.load (BitVec.ofNat 32 atRccCfgr1) .word) ∧
      Total p (s.store (BitVec.ofNat 32 atRccCfgr1) .word (BitVec.ofNat 32 v)) ∧
      Ensures p (s.store (BitVec.ofNat 32 atRccCfgr1) .word (BitVec.ofNat 32 v))
        (Inv (track b (.write atRccCfgr1 v))) := by
  have hg := gate_w_cfgr1 hok
  simp only [Bool.and_eq_true] at hg
  obtain ⟨-, -, h⟩ := hg
  obtain ⟨was, hb, rfl⟩ := changes_some h
  have hcf : s.reg RCC.CFGR1.addr = 0#32 ∨ s.reg RCC.CFGR1.addr = 3#32 ∨
      s.reg RCC.CFGR1.addr = 27#32 := hi.holds.cfgr1
  have hw : RCC.CFGR1.write (s.reg RCC.CFGR1.addr) (BitVec.ofNat 32 (sysPll1 was)) = 3#32 ∨
      RCC.CFGR1.write (s.reg RCC.CFGR1.addr) (BitVec.ofNat 32 (sysPll1 was)) = 27#32 := by
    rcases hi.holds.cfgr1Read was hb with rfl | rfl | rfl <;>
      rcases hcf with e | e | e <;> rw [e] <;> decide
  refine ⟨by
      rw [load_other s (BitVec.ofNat 32 atRccCfgr1) (p := rcc) (r := RCC.CFGR1) (by decide)
        (by rw [toNat_ofNat_word (by decide)]; exact cfgr1_reg) (by decide)]
      exact Totals.pure, of_pure (store_cfgr1 s _) ?_⟩
  show Holds _ (view _)
  rw [track_w_cfgr1, show atRccCfgr1 = RCC.CFGR1.addr from rfl, view_put_cfgr1]
  refine { hi.holds with cfgr1 := ?_, cfgr1Read := nofun }
  rcases hw with e | e
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr e)

end

/-- Every write that `allows` lets through can't get stuck, nor can the load at its address, and
it leaves `Inv` holding of the record that `track` gives. -/
theorem write_inv {p : Profile Choice} (b : Bus) (s : State) (a v : Nat)
    (hok : allows b (.write a v) = true) (hi : Inv b s) :
    Total p (s.load (BitVec.ofNat 32 a) .word) ∧
      Total p (s.store (BitVec.ofNat 32 a) .word (BitVec.ofNat 32 v)) ∧
      Ensures p (s.store (BitVec.ofNat 32 a) .word (BitVec.ofNat 32 v))
        (Inv (track b (.write a v))) := by
  have h : mayWrite b a v = true := by
    have : writes b a v = true := hok
    simp only [writes, Bool.and_eq_true] at this
    exact this.2
  by_cases h1 : a = atAhb2enr
  · subst h1; exact write_ahb2 h hi
  by_cases h2 : a = atApb1lenr
  · subst h2; exact write_apb1 h hi
  by_cases h3 : a = atGpiodAfrh
  · subst h3; exact write_dAfrh h hi
  by_cases h4 : a = atGpiodModer
  · subst h4; exact write_dModer h hi
  by_cases h5 : a = atUsart3Brr
  · subst h5; exact write_uBrr h hi
  by_cases h6 : a = atUsart3Cr1
  · subst h6; exact write_uCr1 h hi
  by_cases h7 : a = atUsart3Tdr
  · subst h7; exact write_uTdr h hi
  by_cases h8 : a = atApb2enr
  · subst h8; exact write_apb2 h hi
  by_cases h9 : a = atGpiocModer
  · subst h9; exact write_cModer h hi
  by_cases h10 : a = atGpiocPupdr
  · subst h10; exact write_cPupdr h hi
  by_cases h11 : a = atGpiocAfrl
  · subst h11; exact write_cAfrl h hi
  by_cases h12 : a = atGpiodBsrr
  · subst h12; exact write_dBsrr h hi
  by_cases h13 : a = atDacMcr
  · subst h13; exact write_dacMcr h hi
  by_cases h14 : a = atDacDhr12r2
  · subst h14; exact write_dacDhr h hi
  by_cases h15 : a = atDacCr
  · subst h15; exact write_dacCr h hi
  by_cases h16 : a = atAdcCr
  · subst h16; exact write_aCr h hi
  by_cases h17 : a = atAdcIsr
  · subst h17; exact write_aIsr h hi
  by_cases h18 : a = atAdcSqr1
  · subst h18; exact write_aSqr1 h hi
  by_cases h19 : a = atAdcCcr
  · subst h19; exact write_aCcr h hi
  by_cases h20 : a = atFlashAcr
  · subst h20; exact write_acr h hi
  by_cases h21 : a = atPll1cfgr
  · subst h21; exact write_pllCfgr h hi
  by_cases h22 : a = atPll1divr
  · subst h22; exact write_pllDivr h hi
  by_cases h23 : a = atRccCr
  · subst h23; exact write_rccCr h hi
  by_cases h24 : a = atRccCfgr1
  · subst h24; exact write_cfgr1 h hi
  by_cases h25 : a = atTim8Cr1
  · subst h25; exact write_tCr1 h hi
  by_cases h26 : a = atTim8Sr
  · subst h26; exact write_tSr h hi
  by_cases h27 : a = atTim8Egr
  · subst h27; exact write_tEgr h hi
  by_cases h28 : a = atTim8Ccmr1
  · subst h28; exact write_tCcmr1 h hi
  by_cases h29 : a = atTim8Ccer
  · subst h29; exact write_tCcer h hi
  by_cases h30 : a = atTim8Psc
  · subst h30; exact write_tPsc h hi
  by_cases h31 : a = atTim8Arr
  · subst h31; exact write_tArr h hi
  by_cases h32 : a = atTim8Ccr1
  · subst h32; exact write_tCcr1 h hi
  by_cases h33 : a = atTim8Bdtr
  · subst h33; exact write_tBdtr h hi
  simp [mayWrite, timer, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
    h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33] at h

end Stm32h5.Shell

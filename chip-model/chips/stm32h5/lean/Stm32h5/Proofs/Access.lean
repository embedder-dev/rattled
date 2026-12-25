module

public import Stm32h5.Proofs.Steady

/-! What a driver's accesses do, and when they can't get stuck: loads and stores of RCC's clock
enables, DBGMCU_IDCODE, a GPIO port's configuration and a USART's registers. Each access comes as
an equation for its tree, so whether it may stick and what it leaves follow by computation, or as
`Total` and `Ensures` where the tree also runs TIM1's pin logic. -/

@[expose] public section
namespace Stm32h5
open Chip Chip.Desc Chip.DevTree Stm32h5.Desc

/-! ## Total trees -/

namespace Totals
variable {C E α : Type} {p : Profile C}

theorem not_stuck {w : Unmodelled} (h : Total p (.stuck w : DevTree C E α)) : False := by
  cases h

theorem any {bound : Nat} {k : Nat → DevTree C E α}
    (h : Total p (.ask (S := devSig C E) (.any bound) k)) : ∀ n, n ≤ bound → Total p (k n) := by
  cases h with | any h => exact h

theorem choice {c : C} {k : Bool → DevTree C E α}
    (h : Total p (.ask (S := devSig C E) (.choice c) k)) :
    ∀ b, (p c).admits b = true → Total p (k b) := by
  cases h with | choice h => exact h

theorem emit {e : E} {k : Unit → DevTree C E α}
    (h : Total p (.ask (S := devSig C E) (.emit e) k)) : Total p (k ()) := by
  cases h with | emit h => exact h

theorem pure {a : α} : Total p (Pure.pure a : DevTree C E α) := .ret

theorem bind {β : Type} {t : DevTree C E α} {f : α → DevTree C E β} (ht : Total p t)
    (hf : ∀ a, Total p (f a)) : Total p (t >>= f) := by
  show Total p (t.bind f)
  induction ht with
  | ret => exact hf _
  | any _ ih => exact .any fun n le => ih n le
  | choice _ ih => exact .choice fun b ok => ih b ok
  | emit _ ih => exact .emit ih

end Totals

/-! ## Bits of a register write -/

namespace Bits

/-- Whether field `f` holds bit `k`. -/
def covers (f : Field) (k : Nat) : Bool := decide (f.lsb ≤ k ∧ k < f.lsb + f.width)

/-- Every field of `fs` that holds bit `k` takes the written bit as it is. -/
def plain (fs : List Field) (k : Nat) : Bool :=
  fs.all fun f => !covers f k || (f.access != .readOnly && f.write == .modify)

theorem bit_iff (v : Word) (n : Nat) : ((v >>> n).toNat % 2 = 1) ↔ v.getLsbD n = true := by
  rw [BitVec.toNat_ushiftRight, BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow]
  simp [Nat.one_and_eq_mod_two]

theorem mask_bit (f : Field) (k : Nat) (hk : k < 32) : f.mask.getLsbD k = covers f k := by
  unfold Field.mask covers
  simp only [BitVec.getLsbD_ofNat, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
  by_cases h1 : f.lsb ≤ k <;> by_cases h2 : k < f.lsb + f.width <;> simp [hk, h1, h2] <;> omega

theorem or_bit (acc bits m : Word) (k : Nat) (hk : k < 32) :
    ((acc &&& ~~~m) ||| (bits &&& m)).getLsbD k =
      if m.getLsbD k then bits.getLsbD k else acc.getLsbD k := by
  rw [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_not]
  cases m.getLsbD k <;> simp [hk]

theorem written_and (f : Field) (old w : Word) :
    ∃ bits, f.written old w = bits &&& f.mask := ⟨_, rfl⟩

theorem written_modify (f : Field) (old w : Word) (ha : f.access ≠ .readOnly)
    (hw : f.write = .modify) : f.written old w = w &&& f.mask := by
  unfold Field.written
  cases hacc : f.access <;> simp_all

theorem step_bit (f : Field) (acc old w : Word) (k : Nat) (hk : k < 32)
    (hp : (!covers f k || (f.access != .readOnly && f.write == .modify)) = true) :
    ((acc &&& ~~~f.mask) ||| f.written old w).getLsbD k =
      if covers f k then w.getLsbD k else acc.getLsbD k := by
  have hm := mask_bit f k hk
  cases hc : covers f k
  · obtain ⟨bits, hb⟩ := written_and f old w
    rw [hb, or_bit acc bits f.mask k hk, hm, hc]
    all_goals first | rfl | skip
  · simp only [hc, Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne, ne_eq,
      beq_iff_eq] at hp
    rw [written_modify f old w hp.1 hp.2, or_bit acc w f.mask k hk, hm, hc]
    all_goals first | rfl | skip

theorem foldl_bit (old w : Word) (k : Nat) (hk : k < 32) :
    ∀ (fs : List Field) (acc : Word), plain fs k = true →
      (fs.foldl (fun acc f => (acc &&& ~~~f.mask) ||| f.written old w) acc).getLsbD k =
        if fs.any (covers · k) then w.getLsbD k else acc.getLsbD k
  | [], acc, _ => by simp
  | f :: fs, acc, h => by
    simp only [plain, List.all_cons, Bool.and_eq_true] at h
    simp only [List.foldl_cons, List.any_cons]
    rw [foldl_bit old w k hk fs _ h.2, step_bit f acc old w k hk h.1]
    by_cases h1 : covers f k = true <;> by_cases h2 : fs.any (covers · k) = true <;>
      simp [h1, h2]

/-- A bit that some field holds, all of whose holders take the written bit, is the written bit. -/
theorem write_bit (r : Register) (old w : Word) (k : Nat) (hk : k < 32)
    (hp : plain r.fields k = true) (hc : r.fields.any (covers · k) = true) :
    (r.write old w).getLsbD k = w.getLsbD k := by
  unfold Register.write
  rw [foldl_bit old w k hk r.fields old hp, hc]
  rfl

/-- A register whose every bit some field holds and takes as written becomes the written value. -/
theorem write_all (r : Register) (old w : Word)
    (h : (List.range 32).all fun k => plain r.fields k && r.fields.any (covers · k)) :
    r.write old w = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have := List.all_eq_true.mp h k (List.mem_range.mpr hk)
  simp only [Bool.and_eq_true] at this
  exact write_bit r old w k hk this.1 this.2

end Bits

namespace State

/-! ## RCC's clock enables and DBGMCU_IDCODE -/

/-- After a store of `v` to RCC_AHB2ENR, GPIO port `port` is clocked when `v` sets its bit. -/
theorem gpioClocked_ahb2 (s : State) (v : Word) {port : Nat} (hp : port < gpioPorts) :
    (s.put RCC.AHB2ENR.addr (RCC.AHB2ENR.write (s.reg RCC.AHB2ENR.addr) v)).gpioClocked port =
      Gpio.bit v port := by
  unfold gpioClocked
  simp only [put_reg, ite_true]
  unfold Gpio.bit
  have hd : ∀ k, k < 9 → Bits.plain RCC.AHB2ENR.fields k = true ∧
      RCC.AHB2ENR.fields.any (Bits.covers · k) = true := by decide
  have hp' : port < 9 := hp
  have h : (RCC.AHB2ENR.write (s.reg RCC.AHB2ENR.addr) v).getLsbD port = v.getLsbD port :=
    Bits.write_bit RCC.AHB2ENR _ v port (by omega) (hd port hp').1 (hd port hp').2
  by_cases hv : v.getLsbD port = true
  · rw [(Bits.bit_iff _ _).mpr (h.trans hv), (Bits.bit_iff _ _).mpr hv]
  · have h1 : ¬ ((RCC.AHB2ENR.write (s.reg RCC.AHB2ENR.addr) v >>> port).toNat % 2 = 1) :=
      fun e => hv (h ▸ (Bits.bit_iff _ _).mp e)
    have h2 : ¬ ((v >>> port).toNat % 2 = 1) := fun e => hv ((Bits.bit_iff _ _).mp e)
    simp only [h1, h2, decide_false]

/-- After a store of `v` to RCC_APB1LENR, USART `i` is clocked when `v` sets its enable. -/
theorem usartClocked_apb1l (s : State) (v : Word) {i : Usart.Instance} (hi : i ∈ Usart.all) :
    (s.put RCC.APB1LENR.addr (RCC.APB1LENR.write (s.reg RCC.APB1LENR.addr) v)).usartClocked i =
      decide (i.clock.get v = 1) := by
  unfold usartClocked
  simp only [put_reg, ite_true]
  have hl : i.clock.width = 1 ∧ i.clock.lsb < 32 := by
    rcases usart_cases hi with rfl | rfl <;> decide
  have h : (RCC.APB1LENR.write (s.reg RCC.APB1LENR.addr) v).getLsbD i.clock.lsb =
      v.getLsbD i.clock.lsb :=
    Bits.write_bit _ _ _ _ hl.2 (by rcases usart_cases hi with rfl | rfl <;> decide)
      (by rcases usart_cases hi with rfl | rfl <;> decide)
  have e : ∀ u : Word, i.clock.get u = (u >>> i.clock.lsb).toNat % 2 := by
    intro u; unfold Field.get; rw [hl.1, BitVec.toNat_ushiftRight]
  rw [e, e]
  by_cases hv : v.getLsbD i.clock.lsb = true
  · rw [(Bits.bit_iff _ _).mpr (h.trans hv), (Bits.bit_iff _ _).mpr hv]
  · have h1 : ¬ ((RCC.APB1LENR.write (s.reg RCC.APB1LENR.addr) v >>> i.clock.lsb).toNat % 2 = 1) :=
      fun e => hv (h ▸ (Bits.bit_iff _ _).mp e)
    have h2 : ¬ ((v >>> i.clock.lsb).toNat % 2 = 1) := fun e => hv ((Bits.bit_iff _ _).mp e)
    simp only [h1, h2, decide_false]

/-- Where a register outside the memories, the USARTs, TIM1, the ADC and the GPIO ports falls:
in no block that `load` tries before the plain registers'. -/
def otherPlace (a : Nat) : Bool :=
  !inFlash a .word && !inSram a .word && (Usart.locate a).isNone && (Tim.locate a).isNone &&
    (Dac.locate a).isNone && (Adc.locate a).isNone && !(Adc.common ≤ a && a < Adc.common + 0x100) &&
    (Gpio.locate a).isNone && a % 4 == 0

/-- A word load of a plain register reads what `readReg` gives and changes nothing. -/
theorem load_other (s : State) (addr : Addr) {p : Peripheral} {r : Register}
    (hplace : otherPlace addr.toNat = true) (hr : register? addr.toNat = some (p, r))
    (hn : (p.name == "FLASH") = false) : s.load addr .word = pure (s.readReg addr.toNat, s) := by
  simp only [otherPlace, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none,
    beq_iff_eq] at hplace
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hfl, hsr⟩, hu⟩, htim⟩, hdac⟩, hadc⟩, hcom⟩, hl⟩, hal⟩ := hplace
  have hn' : (p.name = "FLASH") = False := by simpa using hn
  unfold State.load
  simp only [hfl, hsr, hu, htim, hdac, hadc, hcom, hl, hr, hal, hn', Bool.false_eq_true, ite_false,
    bne_self_eq_false, decide_false, Bool.false_and, Bool.or_self]

/-- A word load of RCC_AHB1ENR, RCC_AHB2ENR, RCC_APB1LENR or RCC_APB2ENR reads the register and
changes nothing. -/
theorem load_enr (s : State) (addr : Addr) {a : Nat} (ha : addr.toNat = a)
    (hr : a = RCC.AHB1ENR.addr ∨ a = RCC.AHB2ENR.addr ∨ a = RCC.APB1LENR.addr ∨
      a = RCC.APB2ENR.addr) :
    s.load addr .word = pure (s.reg a, s) := by
  have hn : (Desc.rcc.name == "FLASH") = false := by decide
  have hread : s.readReg a = s.reg a := by
    unfold readReg
    rcases hr with rfl | rfl | rfl | rfl <;>
    · split
      · rename_i h; exact absurd h (by decide)
      split
      · rename_i h; exact absurd h (by decide)
      split
      · rename_i h; exact absurd h (by decide)
      rfl
  rw [← hread, ← ha]
  rcases hr with h | h | h | h <;> rw [h] at ha
  · exact load_other s addr (by rw [ha]; decide) (r := RCC.AHB1ENR) (by rw [ha]; rfl) hn
  · exact load_other s addr (by rw [ha]; decide) (r := RCC.AHB2ENR) (by rw [ha]; rfl) hn
  · exact load_other s addr (by rw [ha]; decide) (r := RCC.APB1LENR) (by rw [ha]; rfl) hn
  · exact load_other s addr (by rw [ha]; decide) (r := RCC.APB2ENR) (by rw [ha]; rfl) hn

/-- A word load of DBGMCU_IDCODE reads the device and revision and changes nothing. -/
theorem load_idcode (s : State) (addr : Addr) (ha : addr.toNat = DBGMCU.IDCODE.addr) :
    s.load addr .word = pure (BitVec.ofNat 32 (s.rev.revId * 0x1_0000 + 0x6484), s) := by
  have hn : (Desc.dbgmcu.name == "FLASH") = false := by decide
  have hread : s.readReg addr.toNat = BitVec.ofNat 32 (s.rev.revId * 0x1_0000 + 0x6484) := by
    unfold readReg; rw [ha]
    simp only [show ¬ DBGMCU.IDCODE.addr = PWR.VOSSR.addr by decide,
      show ¬ DBGMCU.IDCODE.addr = RCC.CR.addr by decide, ite_false, ite_true]
  rw [← hread]
  exact load_other s addr (by rw [ha]; decide) (r := DBGMCU.IDCODE) (by rw [ha]; rfl) hn

theorem store_ahb1enr (s : State) (addr : Addr) (v : Word) (ha : addr.toNat = RCC.AHB1ENR.addr) :
    s.store addr .word v =
      pure (s.put RCC.AHB1ENR.addr (RCC.AHB1ENR.write (s.reg RCC.AHB1ENR.addr) v)) := by
  unfold State.store; rw [ha]; rfl

theorem store_ahb2enr (s : State) (addr : Addr) (v : Word) (ha : addr.toNat = RCC.AHB2ENR.addr) :
    s.store addr .word v =
      pure (s.put RCC.AHB2ENR.addr (RCC.AHB2ENR.write (s.reg RCC.AHB2ENR.addr) v)) := by
  unfold State.store; rw [ha]; rfl

theorem store_apb1lenr (s : State) (addr : Addr) (v : Word)
    (ha : addr.toNat = RCC.APB1LENR.addr) :
    s.store addr .word v =
      pure (s.put RCC.APB1LENR.addr (RCC.APB1LENR.write (s.reg RCC.APB1LENR.addr) v)) := by
  unfold State.store; rw [ha]; rfl

theorem store_apb2enr (s : State) (addr : Addr) (v : Word) (ha : addr.toNat = RCC.APB2ENR.addr) :
    s.store addr .word v =
      pure (s.put RCC.APB2ENR.addr (RCC.APB2ENR.write (s.reg RCC.APB2ENR.addr) v)) := by
  unfold State.store; rw [ha]; rfl

/-! ## GPIO -/

/-- A MODER write of `new` over `old` switches no pin to an alternate function that `afPins` does
not list, with AFRL and AFRH as given. -/
def moderOk (port : Nat) (old afrl afrh new : Word) : Bool :=
  !((List.range 16).any fun n =>
    (new >>> (2 * n)).toNat % 4 = 2 && (old >>> (2 * n)).toNat % 4 != 2 &&
      !Gpio.afPins.contains (port, n, Gpio.afOf afrl afrh n))

/-- An AFRL or AFRH write that leaves the two as `lo` and `hi` gives no pin in alternate-function
mode, by MODER as given, a function that `afPins` does not list. -/
def afrOk (port : Nat) (moder afrl afrh lo hi : Word) : Bool :=
  !((List.range 16).any fun n =>
    (moder >>> (2 * n)).toNat % 4 = 2 && Gpio.afOf lo hi n != Gpio.afOf afrl afrh n &&
      !Gpio.afPins.contains (port, n, Gpio.afOf lo hi n))

theorem emitAll_total {p : Profile Choice} : ∀ es, Total p (emitAll es)
  | [] => .ret
  | e :: es => by
    simp only [emitAll, Tree.bind_eq]
    exact Totals.bind (.emit .ret) fun _ => emitAll_total es

theorem timBreak_total {p : Profile Choice} (t : State) (i : Tim.Unit) : Total p (t.timBreak i) := by
  unfold timBreak
  extract_lets
  split
  · exact Totals.bind (.choice fun _ _ => .ret) fun _ => .ret
  · exact .ret

theorem timAfterPin_total {p : Profile Choice} (s : State) (i : Tim.Unit) (t : State) :
    Total p (s.timAfterPin i t) := by
  unfold timAfterPin
  extract_lets jp
  have hk : ∀ u, Total p (jp u) := fun _ =>
    Totals.bind (emitAll_total _) fun _ => Totals.bind (emitAll_total _) fun _ => .ret
  repeat' (first
    | split
    | exact Totals.bind (timBreak_total _ _) hk
    | exact Totals.bind .ret hk)

theorem timsAfterPin_total {p : Profile Choice} (s t : State) : Total p (s.timsAfterPin t) := by
  unfold timsAfterPin
  exact Totals.bind (timAfterPin_total _ _ _) fun _ => timAfterPin_total _ _ _

theorem gpio_offsets :
    (Gpio.moder ≠ Gpio.bsrr ∧ Gpio.moder ≠ Gpio.brr ∧ Gpio.moder ≠ Gpio.lckr ∧
      Gpio.moder ≠ Gpio.seccfgr ∧ Gpio.moder ≠ Gpio.idr) ∧
    (Gpio.afrl ≠ Gpio.bsrr ∧ Gpio.afrl ≠ Gpio.brr ∧ Gpio.afrl ≠ Gpio.lckr ∧
      Gpio.afrl ≠ Gpio.seccfgr ∧ Gpio.afrl ≠ Gpio.idr ∧ Gpio.afrl ≠ Gpio.moder ∧
      Gpio.afrl ≠ Gpio.afrh) ∧
    (Gpio.afrh ≠ Gpio.bsrr ∧ Gpio.afrh ≠ Gpio.brr ∧ Gpio.afrh ≠ Gpio.lckr ∧
      Gpio.afrh ≠ Gpio.seccfgr ∧ Gpio.afrh ≠ Gpio.idr ∧ Gpio.afrh ≠ Gpio.moder) := by decide

theorem writeGpio_moder (s : State) (port : Nat) (r : Register) (v : Word)
    (hw : r.write (s.portReg port Gpio.moder) v = v)
    (hok : moderOk port (s.portReg port Gpio.moder) (s.portReg port Gpio.afrl)
      (s.portReg port Gpio.afrh) v = true) :
    s.writeGpio port Gpio.moder r v =
      (do emitAll (s.pinEvents (s.put (gpioBase + 0x400 * port + Gpio.moder) v) port)
          pure (s.put (gpioBase + 0x400 * port + Gpio.moder) v)) := by
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, -, -⟩ := gpio_offsets
  unfold moderOk at hok
  unfold writeGpio
  unfold portReg at hw hok
  simp only [h1, h2, h3, h4, h5, ite_false, Bool.or_false, decide_false, ite_true,
    Bool.false_eq_true, hw, afNum, portReg]
  rw [Bool.not_eq_true'] at hok
  simp only [hok, Bool.false_eq_true, ite_false]

theorem writeGpio_afrh (s : State) (port : Nat) (r : Register) (v : Word)
    (hw : r.write (s.portReg port Gpio.afrh) v = v)
    (hok : afrOk port (s.portReg port Gpio.moder) (s.portReg port Gpio.afrl)
      (s.portReg port Gpio.afrh) (s.portReg port Gpio.afrl) v = true) :
    s.writeGpio port Gpio.afrh r v =
      (do emitAll (s.pinEvents (s.put (gpioBase + 0x400 * port + Gpio.afrh) v) port)
          pure (s.put (gpioBase + 0x400 * port + Gpio.afrh) v)) := by
  obtain ⟨-, -, ⟨h1, h2, h3, h4, h5, h6⟩⟩ := gpio_offsets
  have h7 : Gpio.afrh ≠ Gpio.afrl := by decide
  have hw' : r.write (s.reg (gpioBase + 0x400 * port + Gpio.afrh)) v = v := hw
  have hok' : ((List.range 16).any fun n => s.pinMode port n = 2 &&
      Gpio.afOf (s.portReg port Gpio.afrl) v n != s.afNum port n &&
      !Gpio.afPins.contains (port, n, Gpio.afOf (s.portReg port Gpio.afrl) v n)) = false := by
    unfold afrOk at hok; rw [Bool.not_eq_true'] at hok; exact hok
  unfold writeGpio
  simp only [h1, h2, h3, h4, h5, h6, h7, ite_false, Bool.or_false, Bool.false_or, decide_false,
    decide_true, ite_true, Bool.false_eq_true, hw', hok']

theorem writeGpio_afrl (s : State) (port : Nat) (r : Register) (v : Word)
    (hw : r.write (s.portReg port Gpio.afrl) v = v)
    (hok : afrOk port (s.portReg port Gpio.moder) (s.portReg port Gpio.afrl)
      (s.portReg port Gpio.afrh) v (s.portReg port Gpio.afrh) = true) :
    s.writeGpio port Gpio.afrl r v =
      (do emitAll (s.pinEvents (s.put (gpioBase + 0x400 * port + Gpio.afrl) v) port)
          pure (s.put (gpioBase + 0x400 * port + Gpio.afrl) v)) := by
  obtain ⟨-, ⟨h1, h2, h3, h4, h5, h6, h7⟩, -⟩ := gpio_offsets
  have hw' : r.write (s.reg (gpioBase + 0x400 * port + Gpio.afrl)) v = v := hw
  have hok' : ((List.range 16).any fun n => s.pinMode port n = 2 &&
      Gpio.afOf v (s.portReg port Gpio.afrh) n != s.afNum port n &&
      !Gpio.afPins.contains (port, n, Gpio.afOf v (s.portReg port Gpio.afrh) n)) = false := by
    unfold afrOk at hok; rw [Bool.not_eq_true'] at hok; exact hok
  unfold writeGpio
  simp only [h1, h2, h3, h4, h5, h6, h7, ite_false, Bool.or_false, decide_false,
    decide_true, ite_true, Bool.false_eq_true, hw', hok']

theorem ports (port : Nat) (hp : port < gpioPorts) :
    port = 0 ∨ port = 1 ∨ port = 2 ∨ port = 3 ∨ port = 4 ∨ port = 5 ∨ port = 6 ∨ port = 7 ∨
      port = 8 := by
  simp only [gpioPorts] at hp; omega

/-- Where a GPIO register's address falls: in no block that `load` and `store` try before the
GPIO's, and at a register whose every bit a field holds and takes as written. -/
def gpioPlace (a port off : Nat) : Bool :=
  !inFlash a .word && !inSram a .word && (Usart.locate a).isNone && (Tim.locate a).isNone &&
    (Dac.locate a).isNone && (Adc.locate a).isNone && !(Adc.common ≤ a && a < Adc.common + 0x100) &&
    Gpio.locate a == some (port, off) && a % 4 == 0 &&
    (register? a).all fun x => (List.range 32).all fun k =>
      Bits.plain x.2.fields k && x.2.fields.any (Bits.covers · k)

theorem gpio_place {port off : Nat} (hp : port < gpioPorts)
    (ho : off = Gpio.moder ∨ off = Gpio.afrl ∨ off = Gpio.afrh) :
    gpioPlace (gpioBase + 0x400 * port + off) port off = true := by
  rcases ports port hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases ho with rfl | rfl | rfl <;> decide

/-- A word store to a clocked port's MODER, AFRL or AFRH runs the port's write of the whole value,
then TIM1's pin logic. -/
theorem store_gpio (s : State) (addr : Addr) (v : Word) {port off : Nat} (hp : port < gpioPorts)
    (ho : off = Gpio.moder ∨ off = Gpio.afrl ∨ off = Gpio.afrh)
    (ha : addr.toNat = gpioBase + 0x400 * port + off) (hc : s.gpioClocked port = true)
    (hsome : (register? addr.toNat).isSome = true) :
    ∃ r : Register, (∀ old, r.write old v = v) ∧
      s.store addr .word v = (s.writeGpio port off r v >>= s.timsAfterPin) := by
  have hplace := gpio_place hp ho
  rw [← ha] at hplace
  obtain ⟨⟨pp, r⟩, hr⟩ := Option.isSome_iff_exists.mp hsome
  simp only [gpioPlace, hr, Option.all_some, Bool.and_eq_true, Bool.not_eq_true',
    Option.isNone_iff_eq_none, beq_iff_eq] at hplace
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hfl, hsr⟩, hu⟩, htim⟩, hdac⟩, hadc⟩, hcom⟩, hl⟩, hal⟩, hall⟩ := hplace
  refine ⟨r, fun old => Bits.write_all r old v hall, ?_⟩
  unfold State.store
  simp only [hfl, hsr, hu, htim, hdac, hadc, hcom, hl, hr, hal, hc, Bool.false_eq_true, ite_false,
    bne_self_eq_false, Bool.or_false, Bool.not_true]

/-- GPIOD's MODER, AFRL and AFRH are registers of the model. -/
theorem gpiod_registers {off : Nat} (ho : off = Gpio.moder ∨ off = Gpio.afrl ∨ off = Gpio.afrh) :
    (register? (gpioBase + 0x400 * 3 + off)).isSome = true := by
  rcases ho with rfl | rfl | rfl <;> decide

/-- A word load of a clocked port's MODER, AFRL or AFRH reads it and changes nothing. -/
theorem load_gpio (s : State) (addr : Addr) {port off : Nat} (hp : port < gpioPorts)
    (ho : off = Gpio.moder ∨ off = Gpio.afrl ∨ off = Gpio.afrh)
    (ha : addr.toNat = gpioBase + 0x400 * port + off) (hc : s.gpioClocked port = true)
    (hsome : (register? addr.toNat).isSome = true) :
    s.load addr .word = pure (s.portReg port off, s) := by
  have hplace := gpio_place hp ho
  rw [← ha] at hplace
  obtain ⟨⟨pp, r⟩, hr⟩ := Option.isSome_iff_exists.mp hsome
  simp only [gpioPlace, hr, Option.all_some, Bool.and_eq_true, Bool.not_eq_true',
    Option.isNone_iff_eq_none, beq_iff_eq] at hplace
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hfl, hsr⟩, hu⟩, htim⟩, hdac⟩, hadc⟩, hcom⟩, hl⟩, hal⟩, -⟩ := hplace
  have hoff : off ≠ Gpio.idr ∧ off ≠ Gpio.bsrr ∧ off ≠ Gpio.brr ∧ off ≠ Gpio.lckr ∧
      off ≠ Gpio.seccfgr := by
    rcases ho with rfl | rfl | rfl <;> decide
  unfold State.load
  simp only [hfl, hsr, hu, htim, hdac, hadc, hcom, hl, hr, hal, hc, hoff, Bool.false_eq_true,
    ite_false, bne_self_eq_false, Bool.not_true, decide_false, Bool.or_self]
  unfold portReg; rw [ha]

theorem gpio_not_tim {port off : Nat} (hp : port < gpioPorts) (ho : off < 0x400) :
    ¬ inTim (gpioBase + 0x400 * port + off) := by
  simp only [inTim, gpioBase, gpioPorts] at *; omega

/-- What a GPIO write that lands leaves, after TIM1's pin logic: the register holds the value,
and nothing else changes but TIM1's block. -/
theorem gpio_lands {p : Profile Choice} (s : State) (a : Nat) (v : Word) (ha : ¬ inTim a)
    (es : List Event) :
    Total p ((do emitAll es; pure (s.put a v)) >>= s.timsAfterPin) ∧
      Ensures p ((do emitAll es; pure (s.put a v)) >>= s.timsAfterPin) fun d =>
        d.reg a = v ∧ Local (fun b => b = a ∨ inTim b) s d := by
  refine ⟨Totals.bind (Totals.bind (emitAll_total es) fun _ => .ret) fun _ =>
    timsAfterPin_total _ _, ?_⟩
  refine Ensures.bind' (Ensures.bind' (ens_emitAll (Ensures.pure ?_) es))
  refine (timsAfterPin_local _).mono fun d hd => ⟨?_, fun b hb => ?_⟩
  · rw [hd a ha]; simp
  · rw [hd b fun h => hb (Or.inr h)]
    have hne : b ≠ a := fun e => hb (Or.inl e)
    simp [hne]

/-- A word store to a clocked port's MODER that switches no pin to an unlisted alternate
function can't stick, and leaves MODER holding the value. -/
theorem store_moder {p : Profile Choice} (s : State) (addr : Addr) (v : Word) {port : Nat}
    (hp : port < gpioPorts) (ha : addr.toNat = gpioBase + 0x400 * port + Gpio.moder)
    (hc : s.gpioClocked port = true) (hsome : (register? addr.toNat).isSome = true)
    (hok : moderOk port (s.portReg port Gpio.moder) (s.portReg port Gpio.afrl)
      (s.portReg port Gpio.afrh) v = true) :
    Total p (s.store addr .word v) ∧ Ensures p (s.store addr .word v) fun d =>
      d.portReg port Gpio.moder = v ∧
        Local (fun b => b = gpioBase + 0x400 * port + Gpio.moder ∨ inTim b) s d := by
  obtain ⟨r, hw, he⟩ := store_gpio s addr v hp (Or.inl rfl) ha hc hsome
  rw [he, writeGpio_moder s port r v (hw _) hok]
  exact gpio_lands s _ v (gpio_not_tim hp (by decide)) _

/-- The same for AFRH: no pin in alternate-function mode moves to an unlisted function. -/
theorem store_afrh {p : Profile Choice} (s : State) (addr : Addr) (v : Word) {port : Nat}
    (hp : port < gpioPorts) (ha : addr.toNat = gpioBase + 0x400 * port + Gpio.afrh)
    (hc : s.gpioClocked port = true) (hsome : (register? addr.toNat).isSome = true)
    (hok : afrOk port (s.portReg port Gpio.moder) (s.portReg port Gpio.afrl)
      (s.portReg port Gpio.afrh) (s.portReg port Gpio.afrl) v = true) :
    Total p (s.store addr .word v) ∧ Ensures p (s.store addr .word v) fun d =>
      d.portReg port Gpio.afrh = v ∧
        Local (fun b => b = gpioBase + 0x400 * port + Gpio.afrh ∨ inTim b) s d := by
  obtain ⟨r, hw, he⟩ := store_gpio s addr v hp (Or.inr (Or.inr rfl)) ha hc hsome
  rw [he, writeGpio_afrh s port r v (hw _) hok]
  exact gpio_lands s _ v (gpio_not_tim hp (by decide)) _

/-- The same for AFRL. -/
theorem store_afrl {p : Profile Choice} (s : State) (addr : Addr) (v : Word) {port : Nat}
    (hp : port < gpioPorts) (ha : addr.toNat = gpioBase + 0x400 * port + Gpio.afrl)
    (hc : s.gpioClocked port = true) (hsome : (register? addr.toNat).isSome = true)
    (hok : afrOk port (s.portReg port Gpio.moder) (s.portReg port Gpio.afrl)
      (s.portReg port Gpio.afrh) v (s.portReg port Gpio.afrh) = true) :
    Total p (s.store addr .word v) ∧ Ensures p (s.store addr .word v) fun d =>
      d.portReg port Gpio.afrl = v ∧
        Local (fun b => b = gpioBase + 0x400 * port + Gpio.afrl ∨ inTim b) s d := by
  obtain ⟨r, hw, he⟩ := store_gpio s addr v hp (Or.inr (Or.inl rfl)) ha hc hsome
  rw [he, writeGpio_afrl s port r v (hw _) hok]
  exact gpio_lands s _ v (gpio_not_tim hp (by decide)) _

/-! ## USART3 -/

/-- Where USART3's registers fall: in no block that `load` and `store` try before the USART's. -/
def usartPlace (a off : Nat) : Bool :=
  !inFlash a .word && !inSram a .word && a % 4 == 0 && decide (off < 0x400)

theorem usart_place {off : Nat} (ho : off = Usart.cr1 ∨ off = Usart.brr ∨ off = Usart.isr ∨
    off = Usart.rdr ∨ off = Usart.tdr) : usartPlace (Usart.usart3.base + off) off = true := by
  rcases ho with rfl | rfl | rfl | rfl | rfl <;> decide

theorem usart_locate {off : Nat} (ho : off < 0x400) :
    Usart.locate (Usart.usart3.base + off) = some (Usart.usart3, off) := by
  unfold Usart.locate
  have h2 : (decide (Usart.usart2.base ≤ Usart.usart3.base + off) &&
      decide (Usart.usart3.base + off < Usart.usart2.base + 0x400)) = false := by
    rw [Bool.and_eq_false_iff]; right
    exact decide_eq_false (by simp only [Usart.usart2, Usart.usart3]; omega)
  have h3 : (decide (Usart.usart3.base ≤ Usart.usart3.base + off) &&
      decide (Usart.usart3.base + off < Usart.usart3.base + 0x400)) = true := by
    simp; omega
  simp only [Usart.all, List.find?, h3, h2]
  simp

theorem load_usart3 (s : State) (addr : Addr) {off : Nat}
    (ho : off = Usart.cr1 ∨ off = Usart.brr ∨ off = Usart.isr ∨ off = Usart.rdr ∨ off = Usart.tdr)
    (ha : addr.toNat = Usart.usart3.base + off) (hc : s.usartClocked Usart.usart3 = true) :
    s.load addr .word = s.usartLoad Usart.usart3 off := by
  have hplace := usart_place (off := off) (by omega)
  rw [← ha] at hplace
  simp only [usartPlace, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
    decide_eq_true_eq] at hplace
  obtain ⟨⟨⟨hfl, hsr⟩, hal⟩, hlt⟩ := hplace
  have hl : Usart.locate addr.toNat = some (Usart.usart3, off) := ha ▸ usart_locate hlt
  unfold State.load
  simp only [hfl, hsr, hl, hal, hc, Bool.false_eq_true, ite_false, bne_self_eq_false,
    Bool.or_false, Bool.not_true]

/-- A word load of USART3_ISR reads it and changes nothing. -/
theorem load_isr (s : State) (addr : Addr) (ha : addr.toNat = Usart.usart3.base + Usart.isr)
    (hc : s.usartClocked Usart.usart3 = true) :
    s.load addr .word = pure (s.uReg Usart.usart3 Usart.isr, s) := by
  rw [load_usart3 s addr (Or.inr (Or.inr (Or.inl rfl))) ha hc]; rfl

/-- A word load of USART3_RDR reads it and clears RXNE. -/
theorem load_rdr (s : State) (addr : Addr) (ha : addr.toNat = Usart.usart3.base + Usart.rdr)
    (hc : s.usartClocked Usart.usart3 = true) :
    s.load addr .word = pure (s.uReg Usart.usart3 Usart.rdr,
      s.uSet Usart.usart3 USART3.ISR_disabled.RXNE false) := by
  rw [load_usart3 s addr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) ha hc]; rfl

/-- A word load of USART3's CR1, BRR or TDR reads it and changes nothing. -/
theorem load_ucfg (s : State) (addr : Addr) {off : Nat}
    (ho : off = Usart.cr1 ∨ off = Usart.brr ∨ off = Usart.tdr)
    (ha : addr.toNat = Usart.usart3.base + off) (hc : s.usartClocked Usart.usart3 = true) :
    s.load addr .word = pure (s.uReg Usart.usart3 off, s) := by
  rw [load_usart3 s addr (by omega) ha hc]
  rcases ho with rfl | rfl | rfl <;> rfl

theorem store_usart3 (s : State) (addr : Addr) (v : Word) {off : Nat} {r : Register}
    (ho : off = Usart.cr1 ∧ r = USART3.CR1_enabled ∨ off = Usart.brr ∧ r = USART3.BRR ∨
      off = Usart.tdr ∧ r = USART3.TDR)
    (ha : addr.toNat = Usart.usart3.base + off) (hc : s.usartClocked Usart.usart3 = true) :
    s.store addr .word v = s.usartStore Usart.usart3 off r v := by
  have hr : register? addr.toNat = some (Desc.usart3, r) := by
    rw [ha]; rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hplace := usart_place (off := off) (by omega)
  rw [← ha] at hplace
  simp only [usartPlace, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
    decide_eq_true_eq] at hplace
  obtain ⟨⟨⟨hfl, hsr⟩, hal⟩, hlt⟩ := hplace
  have hl : Usart.locate addr.toNat = some (Usart.usart3, off) := ha ▸ usart_locate hlt
  unfold State.store
  simp only [hfl, hsr, hl, hal, hc, hr, Bool.false_eq_true, ite_false, bne_self_eq_false,
    Bool.or_false, Bool.not_true]

/-- A word store to USART3_BRR while UE is clear writes it. -/
theorem store_brr (s : State) (addr : Addr) (v : Word)
    (ha : addr.toNat = Usart.usart3.base + Usart.brr) (hc : s.usartClocked Usart.usart3 = true)
    (hu : s.uIs Usart.usart3 Usart.cr1 USART3.CR1_disabled.UE = false) :
    s.store addr .word v = pure (s.put (Usart.usart3.base + Usart.brr)
      (USART3.BRR.write (s.uReg Usart.usart3 Usart.brr) v)) := by
  rw [store_usart3 s addr v (Or.inr (Or.inl ⟨rfl, rfl⟩)) ha hc]
  unfold usartStore
  simp only [hu, Bool.false_and, Bool.false_eq_true, ite_false]
  rfl

/-- BRR's field holds the value written, when it fits. -/
theorem brr_get (old v : Word) (hv : v.toNat < 65536) :
    USART3.BRR.BRR.get (USART3.BRR.write old v) = v.toNat := by
  have hd : ∀ k, k < 16 → Bits.plain USART3.BRR.fields k = true ∧
      USART3.BRR.fields.any (Bits.covers · k) = true := by decide
  have hf : USART3.BRR.BRR.lsb = 0 ∧ USART3.BRR.BRR.width = 16 := by decide
  rw [Bits.get_eq_of_bits (v := v) fun k h1 h2 => by
    rw [hf.1, hf.2] at *
    exact Bits.write_bit _ old v k (by omega) (hd k (by omega)).1 (hd k (by omega)).2]
  unfold Field.get; rw [hf.1, hf.2]; simp only [Nat.shiftRight_zero]; omega

/-- Turning USART3 on with CR1 = UE | RE | TE, from CR1 = 0 and a BRR of at least 16, writes CR1
and nothing else. -/
theorem store_cr1_on (s : State) (addr : Addr)
    (ha : addr.toNat = Usart.usart3.base + Usart.cr1) (hc : s.usartClocked Usart.usart3 = true)
    (h0 : s.uReg Usart.usart3 Usart.cr1 = 0)
    (hb : 16 ≤ USART3.BRR.BRR.get (s.uReg Usart.usart3 Usart.brr)) :
    s.store addr .word 13 = pure (s.put (Usart.usart3.base + Usart.cr1) 13) := by
  rw [store_usart3 s addr 13 (Or.inl ⟨rfl, rfl⟩) ha hc]
  unfold usartStore
  simp only [ite_true]
  unfold usartWriteCr1
  have hb' : Usart.brrOk 13 (s.uReg Usart.usart3 Usart.brr) = true := by
    simp only [Usart.brrOk, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true]
    exact ⟨hb, Or.inl (by decide)⟩
  have hw : USART3.CR1_disabled.write 0 13 = 13 := by decide
  simp only [h0, hw]
  split
  · rename_i h; exact absurd h (by decide)
  split
  · rename_i h; exact absurd h (by decide)
  split
  · rename_i h
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩ <;> exact absurd h1 (by decide)
  split
  · rename_i h; simp only [hb', Bool.not_true, Bool.and_false, Bool.false_eq_true] at h
  split
  · rename_i h; exact absurd h (by decide)
  · rfl

/-- A word store to USART3_TDR while UE, TE and TXE are set takes the byte and clears TXE and
TC. -/
theorem store_tdr (s : State) (addr : Addr) (v : Word)
    (ha : addr.toNat = Usart.usart3.base + Usart.tdr) (hc : s.usartClocked Usart.usart3 = true)
    (hue : s.uIs Usart.usart3 Usart.cr1 USART3.CR1_disabled.UE = true)
    (hte : s.uIs Usart.usart3 Usart.cr1 USART3.CR1_disabled.TE = true)
    (htxe : s.uIs Usart.usart3 Usart.isr USART3.ISR_disabled.TXE = true) :
    s.store addr .word v = pure (((s.put (Usart.usart3.base + Usart.tdr) (v &&& 0x1FF)).uSet
      Usart.usart3 USART3.ISR_disabled.TXE false).uSet Usart.usart3 USART3.ISR_disabled.TC
        false) := by
  rw [store_usart3 s addr v (Or.inr (Or.inr ⟨rfl, rfl⟩)) ha hc]
  unfold usartStore
  simp only [hue, hte, htxe, Bool.not_true, Bool.or_false, Bool.false_eq_true, ite_false]
  rfl

end State
end Stm32h5

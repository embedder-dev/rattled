module

public import Stm32h5.Proofs.Frame

/-! Where flash and SRAM are plain memory. In a state where `flashOk` holds, every load from
flash reads its bytes and changes nothing: no clock gate, wait state or ES0565 2.2.18 failure gets
in the way. Where `sramOk` holds, every load from SRAM reads its bytes and every store writes them,
whatever flash's state, so code can run from SRAM while a VOS change is pending. `memOk` is both.
A core model can then keep memory as bytes of its own and ask the platform only for device
accesses.

`plain` adds that nothing the clock tree settles on its own can change this: VCORE has reached
the range selected, the clock switch is done, and the HSI divider is in effect. It holds after a
power-on reset, and every step of the platform, input, output and access that writes none of
RCC, PWR and FLASH keeps it. -/

@[expose] public section
namespace Stm32h5
open Chip Chip.Desc Chip.DevTree Stm32h5.Desc

namespace State

/-- The registers that `plain` reads: those of RCC, PWR and FLASH that the model has. -/
def inClockRegs (a : Nat) : Bool :=
  a = RCC.CR.addr || a = RCC.CFGR1.addr || a = RCC.CFGR2.addr || a = RCC.PLL1CFGR.addr ||
    a = RCC.PLL1DIVR.addr || a = RCC.PLL1FRACR.addr || a = RCC.AHB1ENR.addr ||
    a = RCC.AHB2ENR.addr || a = PWR.VOSCR.addr || a = FLASH.ACR.addr

/-- Flash answers as plain memory: it is clocked, its wait states suit the AHB clock and VCORE,
and no VOS range or change lets ES0565 2.2.18 fail a read. -/
def flashOk (s : State) : Bool := s.flashClocked && s.latencyOk && !s.vosRisky

/-- SRAM1 to SRAM3 answer as plain memory: their clocks are on. -/
def sramOk (s : State) : Bool :=
  s.get RCC.AHB1ENR.addr RCC.AHB1ENR.SRAM1EN = 1 && s.get RCC.AHB2ENR.addr RCC.AHB2ENR.SRAM2EN = 1 &&
    s.get RCC.AHB2ENR.addr RCC.AHB2ENR.SRAM3EN = 1

/-- Flash and SRAM answer as plain memory. -/
def memOk (s : State) : Bool := s.flashOk && s.sramOk

theorem flashOk_of_memOk {s : State} (h : s.memOk = true) : s.flashOk = true := by
  simp only [memOk, Bool.and_eq_true] at h
  exact h.1

theorem sramOk_of_memOk {s : State} (h : s.memOk = true) : s.sramOk = true := by
  simp only [memOk, Bool.and_eq_true] at h
  exact h.2

/-- Nothing that the clock tree settles on its own is pending: every oscillator and PLL1 is ready
exactly when it is on, the HSI divider is in effect, the clock switch is done and VCORE has
reached the range selected. Then a step of the platform changes no clock. -/
def settled (s : State) : Bool :=
  let cr := s.reg RCC.CR.addr
  RCC.CR.HSION.get cr == RCC.CR.HSIRDY.get cr && RCC.CR.CSION.get cr == RCC.CR.CSIRDY.get cr &&
    RCC.CR.HSEON.get cr == RCC.CR.HSERDY.get cr &&
    RCC.CR.PLL1ON.get cr == RCC.CR.PLL1RDY.get cr && s.hsiDiv == RCC.CR.HSIDIV.get cr &&
    s.get RCC.CFGR1.addr RCC.CFGR1.SW == s.get RCC.CFGR1.addr RCC.CFGR1.SWS && s.vcore == s.vos

def plain (s : State) : Bool := s.memOk && s.settled

theorem memOk_of_plain {s : State} (h : s.plain = true) : s.memOk = true := by
  simp only [plain, Bool.and_eq_true] at h
  exact h.1

theorem sramClocked_of_sramOk {s : State} (h : s.sramOk = true) (a : Nat) :
    s.sramClocked a = true := by
  simp only [sramOk, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  unfold sramClocked
  split
  · exact h1
  · split
    · exact h2
    · exact h3

theorem sramClocked_of_memOk {s : State} (h : s.memOk = true) (a : Nat) :
    s.sramClocked a = true :=
  sramClocked_of_sramOk (sramOk_of_memOk h) a

theorem lt_of_inFlash {a : Nat} {z : Size} (h : inFlash a z = true) : a < 2 ^ 32 := by
  simp only [inFlash, flashBase, flashSize, Bool.and_eq_true] at h
  have := of_decide_eq_true h.2
  omega

theorem lt_of_inSram {a : Nat} {z : Size} (h : inSram a z = true) : a < 2 ^ 32 := by
  simp only [inSram, sram1Base, sramEnd, Bool.and_eq_true] at h
  have := of_decide_eq_true h.2
  omega

theorem toNat_ofNat {a : Nat} (h : a < 2 ^ 32) : (BitVec.ofNat 32 a).toNat = a := by
  simp only [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt h

theorem not_inFlash_of_inSram {a : Nat} {z : Size} (h : inSram a z = true) :
    inFlash a z = false := by
  simp only [inSram, sram1Base, sramEnd, Bool.and_eq_true] at h
  have h1 := of_decide_eq_true h.1
  cases hf : inFlash a z
  · rfl
  · simp only [inFlash, flashBase, flashSize, Bool.and_eq_true] at hf
    have := of_decide_eq_true hf.2
    omega

/-- In a state where `flashOk` holds, a load from flash reads its bytes and changes nothing. -/
theorem load_flash (s : State) (a : Nat) (z : Size) (h : s.flashOk = true)
    (ha : inFlash a z = true) : s.load (BitVec.ofNat 32 a) z = .ret (s.read a z, s) := by
  have h' := h
  simp only [flashOk, Bool.and_eq_true, Bool.not_eq_true'] at h'
  obtain ⟨⟨hf, hl⟩, hr⟩ := h'
  unfold State.load
  simp only [toNat_ofNat (lt_of_inFlash ha), ha, ite_true]
  unfold flashRead
  simp [hf, hl, hr]

/-- In a state where `sramOk` holds, a load from SRAM reads its bytes and changes nothing. -/
theorem load_sram (s : State) (a : Nat) (z : Size) (h : s.sramOk = true)
    (ha : inSram a z = true) : s.load (BitVec.ofNat 32 a) z = .ret (s.read a z, s) := by
  unfold State.load
  simp only [toNat_ofNat (lt_of_inSram ha), not_inFlash_of_inSram ha, ha,
    sramClocked_of_sramOk h a, Bool.false_eq_true, ite_true, ite_false]
  rfl

/-- In a state where `sramOk` holds, a store to SRAM writes its bytes and nothing else. -/
theorem store_sram (s : State) (a : Nat) (z : Size) (v : Word) (h : s.sramOk = true)
    (ha : inSram a z = true) : s.store (BitVec.ofNat 32 a) z v = .ret (s.write a z v) := by
  unfold State.store
  simp only [toNat_ofNat (lt_of_inSram ha), not_inFlash_of_inSram ha, ha,
    sramClocked_of_sramOk h a, Bool.false_eq_true, ite_true, ite_false]
  rfl

/-- The bytes that a core may write as plain memory, one at a time: SRAM. -/
def writableMem (a : Nat) : Bool := Nat.ble sram1Base a && Nat.blt a sramEnd

/-- The bytes that a core may read as plain memory: flash and SRAM. -/
def readableMem (a : Nat) : Bool :=
  (Nat.ble flashBase a && Nat.blt a (flashBase + flashSize)) || writableMem a

theorem readableMem_of_writableMem {a : Nat} (h : writableMem a = true) : readableMem a = true := by
  simp only [readableMem, h, Bool.or_true]

/-- No byte of memory is a device's. -/
theorem device_of_readableMem {a : Nat} (h : readableMem a = true) :
    platform.device (BitVec.ofNat 32 a) = false := by
  simp only [readableMem, writableMem, flashBase, flashSize, sram1Base, sramEnd, Bool.or_eq_true,
    Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  have hlt : a < 2 ^ 32 := by omega
  simp only [platform, toNat_ofNat hlt, Bool.and_eq_false_iff, decide_eq_false_iff_not,
    Nat.not_le, Nat.not_lt]
  omega

/-- Writing memory keeps `plain`, which reads only registers. -/
theorem plain_write (s : State) (a : Nat) (z : Size) (v : Word) :
    (s.write a z v).plain = s.plain := rfl

theorem plain_reset (rev : Revision) (image ram : Nat → BitVec 8) (lines : Nat → Bool) :
    (reset rev image ram lines).plain = true := by
  show (reset rev (fun _ => 0) (fun _ => 0) (fun _ => false)).plain = true
  cases rev <;> decide +kernel

/-- `plain` reads only VCORE, the HSI divider and the registers of `inClockRegs`, none of them in
a peripheral's block. -/
def clockView (s : State) : State :=
  { reset .x (fun _ => 0) (fun _ => 0) with
    reg := fun b => if inClockRegs b then s.reg b else 0, vcore := s.vcore, hsiDiv := s.hsiDiv }

theorem plain_clockView (s : State) : s.clockView.plain = s.plain := rfl

theorem clockRegs_not_periph {b : Nat} (h : inClockRegs b = true) : ¬ inPeriph b := by
  simp only [inClockRegs, Bool.or_eq_true, decide_eq_true_eq] at h
  intro hp
  simp only [inPeriph, inGpio, inUsart, inTim, inAdc, inDac, gpioBase, gpioPorts,
    Adc.base, Dac.base] at hp
  rcases h with (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h)
  all_goals (subst h; revert hp; decide)

theorem clockView_eq {s d : State} (hv : d.vcore = s.vcore) (hh : d.hsiDiv = s.hsiDiv)
    (hr : ∀ b, inClockRegs b = true → d.reg b = s.reg b) :
    d.clockView = s.clockView := by
  simp only [clockView, hv, hh]
  congr 1
  funext b
  split
  · exact hr b (by assumption)
  · rfl

theorem plain_of_regs {s d : State} (hv : d.vcore = s.vcore) (hh : d.hsiDiv = s.hsiDiv)
    (hr : ∀ b, inClockRegs b = true → d.reg b = s.reg b) :
    d.plain = s.plain := by
  rw [← plain_clockView d, ← plain_clockView s, clockView_eq hv hh hr]

theorem plain_of_keeps {s d : State} (h : Keeps s d) : d.plain = s.plain :=
  plain_of_regs h.vcore h.hsiDiv (fun b hb => h.2 b (clockRegs_not_periph hb))

theorem plain_of_frame {s d : State} {a : Nat} (h : Frame s d a) (ha : inClockRegs a = false) :
    d.plain = s.plain :=
  plain_of_regs h.vcore h.hsiDiv fun b hb =>
    h.2 b (clockRegs_not_periph hb) (by rintro rfl; rw [hb] at ha; cases ha)

variable {p : Profile Choice}

theorem settling_plain {s : State} (h : s.plain = true) :
    ∀ t ∈ s.settling, Ensures p t fun d => d.plain = true := by
  have hs : s.settled = true := by
    simp only [plain, Bool.and_eq_true] at h
    exact h.2
  simp only [settled, Bool.and_eq_true, beq_iff_eq] at hs
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hs
  intro t ht
  simp only [settling, h1, h2, h3, h4, h5, h6, h7, bne_self_eq_false, Bool.false_eq_true,
    ite_false, List.nil_append, List.mem_append] at ht
  have keep : ∀ t : Tree State, Ensures p t (Keeps s) → Ensures p t fun d => d.plain = true :=
    fun t ht => ht.mono fun d hd => (plain_of_keeps hd).trans h
  simp only [Bool.false_and, Bool.false_eq_true, ite_false, List.not_mem_nil, or_false] at ht
  rcases ht with ((((ht | ht) | ht) | ht) | ht) | ht
  · exfalso
    split at ht
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      omega
    split at ht
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      omega
    · exact List.not_mem_nil ht
  · obtain ⟨i, hi, ht⟩ := List.mem_flatMap.mp ht
    exact keep t (usartSettling_keeps hi t ht)
  · exact keep t (timSettling_keeps .one t ht)
  · exact keep t (timSettling_keeps .eight t ht)
  · exact keep t (adcSettling_keeps t ht)
  · exact keep t (dacSettling_keeps t ht)

/-- Every step of the platform from a plain state lands in a plain one. -/
theorem step_plain {s : State} (h : s.plain = true) : Ensures p s.step fun d => d.plain = true := by
  dsimp only [State.step, Tree.bind_eq, DevTree.any]
  split
  · exact Ensures.stuck
  · apply Ensures.any
    intro i _
    show Ensures p (s.settling.getD i (pure s)) _
    rcases getD_mem s.settling i (pure s) with hm | hm
    · exact settling_plain h _ hm
    · rw [hm]; exact Ensures.ret h

/-- So does every input from outside. -/
theorem input_plain {s : State} (h : s.plain = true) (x : Input) :
    Ensures p (s.input x) fun d => d.plain = true :=
  (input_ensures s x).mono fun _ hd => (plain_of_keeps hd).trans h

/-- And every store outside the registers that `plain` reads. -/
theorem store_plain {s : State} (h : s.plain = true) (addr : Addr) (z : Size) (v : Word)
    (ha : inClockRegs addr.toNat = false) :
    Ensures p (s.store addr z v) fun d => d.plain = true :=
  (store_frame s addr z v).mono fun _ hd => (plain_of_frame hd ha).trans h

/-- And every load: none changes those registers, and a flash read cannot fail in a plain
state. -/
theorem load_plain {s : State} (h : s.plain = true) (addr : Addr) (z : Size) :
    Ensures p (s.load addr z) fun x => x.2.plain = true := by
  refine (load_ensures s addr z).mono fun x hx => ?_
  rcases hx with hk | ⟨_, hr, _⟩
  · exact (plain_of_keeps hk).trans h
  · have hm := flashOk_of_memOk (memOk_of_plain h)
    simp only [flashOk, Bool.and_eq_true, Bool.not_eq_true'] at hm
    rw [hm.2] at hr
    cases hr

end State
end Stm32h5

module

public import Stm32h5.Platform.Gpio

/-! TIM1 and TIM8 (RM0481 43), the two advanced-control timers, each as a PWM generator with a break input: an edge-aligned up-counter, channels
1 to 4 as outputs in frozen, forced or PWM mode 1 and 2 with preload, the main output enable and
its off states, the break input BKIN with its polarity, filter, bidirectional mode and disarming,
software breaks, the write lock, and the update, compare and break interrupts. TIM1's channel outputs
are events on PE9, PE11, PE13 and PE14 and its BKIN is PE15, each only while the pin is on AF1;
TIM8's are PC6, PC7, PC8 and PC9 and its BKIN PG2, on AF3 (DS14258 table 15). The two have the
same registers at their own bases (RM0481 43.6), so TIM1's field descriptions serve both.

The model is untimed: the counter's overflow (an update event) and each compare match are steps
of the platform's own, in any order, and a running counter reads as any value up to ARR. An
output is shown as its shape (`Tim.Out`): released to GPIO, a level, or a PWM wave high for so
many counts of each period. EGR is write-only and reads 0, the reset value that RM0481 gives
write-only bits.

Stuck: input capture, the complementary outputs, centre-aligned and down counting, one-pulse
and retriggerable modes, slave modes, the encoder interface, dithering, OCxREF clearing, the
match-driven, toggle, combined and asymmetric compare modes, channels 5 and 6 as outputs, break2,
the comparator break sources, and DMA.

Erratum ES0565 2.10.1 (`breakPinMissesShortPulse`, every revision): in bidirectional mode
(BKBID = 1) a break pulse shorter than two kernel clocks, or a software break, may leave BKIN
undriven, though the break still happens inside the timer. The model is untimed, so it lets any
break in that mode leave the pin undriven. -/

@[expose] public section
namespace Stm32h5
open Chip Chip.Desc Stm32h5.Desc

namespace Tim

def base : Unit → Nat
  | .one => 0x4001_2C00
  | .eight => 0x4001_3400

def cr1 : Nat := 0x00
def cr2 : Nat := 0x04
def smcr : Nat := 0x08
def dier : Nat := 0x0C
def sr : Nat := 0x10
def egr : Nat := 0x14
def ccmr1 : Nat := 0x18
def ccmr2 : Nat := 0x1C
def ccer : Nat := 0x20
def cnt : Nat := 0x24
def psc : Nat := 0x28
def arr : Nat := 0x2C
def rcr : Nat := 0x30
def bdtr : Nat := 0x44
def ccmr3 : Nat := 0x50
def dtr2 : Nat := 0x54
def ecr : Nat := 0x58
def tisel : Nat := 0x5C
def af1 : Nat := 0x60
def af2 : Nat := 0x64

/-- CCRx's offset, for channels 1 to 4. -/
def ccr (ch : Nat) : Nat := 0x30 + 4 * ch

/-- The pins that channels 1 to 4 reach: TIM1's PE9, PE11, PE13 and PE14 on AF1, and TIM8's PC6
to PC9 on AF3 (DS14258 table 15). -/
def chPin : Unit → Nat → Nat
  | .one, 1 => 9
  | .one, 2 => 11
  | .one, 3 => 13
  | .one, _ => 14
  | .eight, 1 => 6
  | .eight, 2 => 7
  | .eight, 3 => 8
  | .eight, _ => 9

def chPort : Unit → Nat
  | .one => 4
  | .eight => 2

def af : Unit → Nat
  | .one => 1
  | .eight => 3

def channels : List Nat := [1, 2, 3, 4]

/-- A one-bit field at `lsb`, for the per-channel bits of CCER, CR2 and SR. -/
def bit (lsb : Nat) : Field := { name := "", lsb, width := 1 }

/-- The interrupt lines: TIM1's (RM0481 Table 146) and TIM8's. -/
def irqBrk : Unit → Nat
  | .one => 41
  | .eight => 65

def irqUp : Unit → Nat
  | .one => 42
  | .eight => 66

def irqTrgCom : Unit → Nat
  | .one => 43
  | .eight => 67

def irqCc : Unit → Nat
  | .one => 44
  | .eight => 68

/-- The timer whose registers `a` is in, and the offset. -/
def locate (a : Nat) : Option (Unit × Nat) :=
  if base .one ≤ a && a < base .one + 0x400 then some (.one, a - base .one)
  else if base .eight ≤ a && a < base .eight + 0x400 then some (.eight, a - base .eight)
  else none

theorem base_one : base .one = 0x4001_2C00 := rfl
theorem base_eight : base .eight = 0x4001_3400 := rfl

theorem locate_of (i : Unit) {a : Nat} (h1 : base i ≤ a) (h2 : a < base i + 0x400) :
    locate a = some (i, a - base i) := by
  unfold locate
  cases i
  · rw [base_one] at h1 h2 ⊢
    rw [ite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)]
  · rw [base_eight] at h1 h2 ⊢
    rw [base_one, ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega),
      ite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)]

/-- Outside both blocks: below TIM1's, between them, or above TIM8's. -/
theorem locate_none {a : Nat}
    (h : a < 0x4001_2C00 ∨ (0x4001_3000 ≤ a ∧ a < 0x4001_3400) ∨ 0x4001_3800 ≤ a) :
    locate a = none := by
  unfold locate
  rw [base_one, base_eight, ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega),
    ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)]

/-- Channel `ch`'s compare mode, OCxM[3:0], from CCMR1 or CCMR2. -/
def ocMode (ccmr1 ccmr2 : Word) (ch : Nat) : Nat :=
  let (r, f, hi) : Word × Field × Field := match ch with
    | 1 => (ccmr1, TIM1.CCMR1_Output.OC1M, TIM1.CCMR1_Output.OC1M_1)
    | 2 => (ccmr1, TIM1.CCMR1_Output.OC2M, TIM1.CCMR1_Output.OC2M_1)
    | 3 => (ccmr2, TIM1.CCMR2_Output.OC3M, TIM1.CCMR2_Output.OC3M_1)
    | _ => (ccmr2, TIM1.CCMR2_Output.OC4M, TIM1.CCMR2_Output.OC4M_1)
  f.get r + 8 * hi.get r

/-- Channel `ch`'s preload enable, OCxPE. -/
def ocPreload (ccmr1 ccmr2 : Word) (ch : Nat) : Bool :=
  let (r, f) : Word × Field := match ch with
    | 1 => (ccmr1, TIM1.CCMR1_Output.OC1PE)
    | 2 => (ccmr1, TIM1.CCMR1_Output.OC2PE)
    | 3 => (ccmr2, TIM1.CCMR2_Output.OC3PE)
    | _ => (ccmr2, TIM1.CCMR2_Output.OC4PE)
  f.get r = 1

/-- The compare modes the model covers: frozen, forced inactive, forced active, PWM 1 and 2. -/
def modeModelled (m : Nat) : Bool := m = 0 || m = 4 || m = 5 || m = 6 || m = 7

/-- A CCMR1 or CCMR2 value the model covers: both channels outputs (CCxS = 00), in a modelled
mode, without OCxREF clearing. Fast enable and preload are free. -/
def ccmrModelled (v : Word) : Bool :=
  let m (lo hi : Nat) := (v.toNat >>> lo) % 8 + 8 * ((v.toNat >>> hi) % 2)
  v.toNat % 4 = 0 && (v.toNat >>> 8) % 4 = 0 && (v.toNat >>> 7) % 2 = 0 &&
    (v.toNat >>> 15) % 2 = 0 && modeModelled (m 4 16) && modeModelled (m 12 24)

/-- Bits of each register that are free or covered. -/
def cr1Free : Word :=
  TIM1.CR1.CEN.mask ||| TIM1.CR1.UDIS.mask ||| TIM1.CR1.URS.mask ||| TIM1.CR1.ARPE.mask |||
    TIM1.CR1.CKD.mask ||| TIM1.CR1.UIFREMAP.mask

/-- CR2: the idle levels and the master mode (TRGO goes to no modelled peripheral). -/
def cr2Free : Word :=
  0xFF00 ||| TIM1.CR2.OIS5.mask ||| TIM1.CR2.OIS6.mask ||| TIM1.CR2.MMS.mask |||
    TIM1.CR2.MMS2.mask ||| TIM1.CR2.MMS_1.mask

/-- DIER: every interrupt enable, no DMA request. -/
def dierFree : Word := 0x00F0_00FF

/-- CCER: CC1E to CC4E and their polarities; no complementary output, no channel 5 or 6. -/
def ccerFree : Word := 0x3333

/-- BDTR without break2. -/
def bdtrFree : Word := 0x140F_FFFF

/-- AF1: the BKIN input and its polarity, no comparator. -/
def af1Free : Word := TIM1.AF1.BKINE.mask ||| TIM1.AF1.BKINP.mask

/-- SR's flags that the model sets. -/
def srFlags : Word :=
  TIM1.SR.UIF.mask ||| TIM1.SR.CC1IF.mask ||| TIM1.SR.CC2IF.mask ||| TIM1.SR.CC3IF.mask |||
    TIM1.SR.CC4IF.mask ||| TIM1.SR.BIF.mask

/-- Fields that LOCK level `l` keeps from being written, by register offset (RM0481 43.6.20). -/
def lockedMask (l off : Nat) : Word :=
  if l = 0 then 0
  else if off = bdtr then
    TIM1.BDTR.DTG.mask ||| TIM1.BDTR.BKE.mask ||| TIM1.BDTR.BKP.mask ||| TIM1.BDTR.AOE.mask |||
      TIM1.BDTR.BKF.mask ||| TIM1.BDTR.BKBID.mask ||| TIM1.BDTR.BK2E.mask |||
      TIM1.BDTR.BK2P.mask ||| TIM1.BDTR.BK2F.mask ||| TIM1.BDTR.BK2BID.mask |||
      (if l ≥ 2 then TIM1.BDTR.OSSI.mask ||| TIM1.BDTR.OSSR.mask else 0)
  else if off = cr2 then 0xFF00 ||| TIM1.CR2.OIS5.mask ||| TIM1.CR2.OIS6.mask
  else if off = af1 then 0x3_FFFE
  else if off = ccer then if l ≥ 2 then 0xAAAA else 0
  else if off = ccmr1 || off = ccmr2 then if l ≥ 3 then 0x0101_7878 else 0
  else 0

/-- What OCxREF and the output polarity make of a channel while the timer drives it. -/
def shape (ref : Option Bool) (activeCounts period : Nat) (activeLow : Bool) : Out :=
  match ref with
  | some l => .level (l != activeLow)
  | none =>
    let high := if activeLow then period - activeCounts else activeCounts
    .pwm high period

end Tim

namespace State
open Tim

def tReg (s : State) (i : Tim.Unit) (off : Nat) : Word := s.reg (Tim.base i + off)

def tIs (s : State) (i : Tim.Unit) (off : Nat) (f : Field) : Bool := s.get (Tim.base i + off) f = 1

def tSet (s : State) (i : Tim.Unit) (off : Nat) (f : Field) (b : Bool) : State :=
  s.set (Tim.base i + off) f (if b then 1 else 0)

def tWith (s : State) (i : Tim.Unit) (h : Tim.Hidden) : State :=
  { s with tim := fun v => if v = i then h else s.tim v }

def timClocked (s : State) (i : Tim.Unit) : Bool :=
  s.get RCC.APB2ENR.addr (match i with | .one => RCC.APB2ENR.TIM1EN | .eight => RCC.APB2ENR.TIM8EN) = 1

/-- The counter counts: CEN set and ARR not zero (RM0481 43.3.3). -/
def timRunning (s : State) (i : Tim.Unit) : Bool := s.tIs i cr1 TIM1.CR1.CEN && (s.tim i).arr != 0

/-- Whether the break input is at its active level: BKE and BKINE set, PE15 on AF1, and the
line at the level BKP and BKINP select. -/
def breakActive (s : State) (i : Tim.Unit) : Bool :=
  s.tIs i bdtr TIM1.BDTR.BKE && s.tIs i af1 TIM1.AF1.BKINE && s.routed (Tim.bkinPort i) (Tim.bkinPin i) (Tim.af i) &&
    s.level (Tim.bkinPort i) (Tim.bkinPin i) == (s.tIs i bdtr TIM1.BDTR.BKP != s.tIs i af1 TIM1.AF1.BKINP)

/-- Bidirectional mode is on: BKBID with BKE, and the polarity active low (RM0481 43.3.19). -/
def bidirectional (s : State) (i : Tim.Unit) : Bool :=
  s.tIs i bdtr TIM1.BDTR.BKBID && s.tIs i bdtr TIM1.BDTR.BKE && !s.tIs i bdtr TIM1.BDTR.BKP &&
    !s.tIs i af1 TIM1.AF1.BKINP

/-- OCxREF as a level, or `none` while it is a PWM wave; and the counts of each period it is
active for. -/
def timRef (s : State) (i : Tim.Unit) (ch : Nat) : Option Bool × Nat :=
  let period := (s.tim i).arr + 1
  let c := min ((s.tim i).ccr ch) period
  let m := ocMode (s.tReg i ccmr1) (s.tReg i ccmr2) ch
  let active := if m = 6 then c else period - c
  if m = 4 then (some false, 0)
  else if m = 5 then (some true, 0)
  else if m = 6 || m = 7 then
    if !s.timRunning i then
      let below := (s.tReg i cnt).toNat % 2 ^ 16 < (s.tim i).ccr ch
      (some (if m = 6 then below else !below), 0)
    else if active = 0 then (some false, 0)
    else if active = period then (some true, 0)
    else (none, active)
  else (some ((s.tim i).frozen ch), 0)

/-- What channel `ch` drives its pin with (RM0481 Table 471, without complementary outputs). -/
def timOut (s : State) (i : Tim.Unit) (ch : Nat) : Out :=
  let ccE := s.tIs i ccer (bit (4 * (ch - 1)))
  let ccP := s.tIs i ccer (bit (4 * (ch - 1) + 1))
  if !ccE then .released
  else if s.tIs i bdtr TIM1.BDTR.MOE then
    let (ref, active) := s.timRef i ch
    shape ref active ((s.tim i).arr + 1) ccP
  else if s.tIs i bdtr TIM1.BDTR.OSSI then
    .level (s.tIs i cr2 (bit (8 + 2 * (ch - 1))))
  else .released

/-- The channel outputs whose pins are on AF1 and differ between `s` and `t`, as events. -/
def timEvents (s : State) (i : Tim.Unit) (t : State) : List Event :=
  channels.filterMap fun ch =>
    if t.routed (Tim.chPort i) (chPin i ch) (Tim.af i) &&
        (!s.routed (Tim.chPort i) (chPin i ch) (Tim.af i) || s.timOut i ch != t.timOut i ch) then
      some (.timOut i ch (t.timOut i ch))
    else none

/-- `t`, after showing what changed on the timer's pins since `s`: the channel outputs, and BKIN
when the timer pulls it low or lets it go. -/
def timShow (s : State) (i : Tim.Unit) (t : State) : Tree State := do
  emitAll (s.timEvents i t)
  emitAll (s.pinEvents t (Tim.bkinPort i))
  pure t

/-- A break: MOE clears and BIF sets; in bidirectional mode the timer pulls BKIN low, unless
ES0565 2.10.1 leaves it undriven. -/
def timBreak (s : State) (i : Tim.Unit) : Tree State := do
  let t := (s.tSet i bdtr TIM1.BDTR.MOE false).tSet i sr TIM1.SR.BIF true
  let t := t.tWith i { (t.tim i) with pending := false }
  if s.bidirectional i then
    let missed ← DevTree.shows .breakPinMissesShortPulse
    pure (if missed then t else t.tWith i { (t.tim i) with bkinLow := true })
  else pure t

/-- An update event: the preloaded registers take effect, and with AOE, MOE sets again unless a
break is active. UIF sets unless `quiet` (UG with URS). -/
def timUpdate (s : State) (i : Tim.Unit) (quiet : Bool) : State :=
  let h := (s.tim i)
  let h := { h with
    arr := TIM1.ARR.ARR.get (s.tReg i arr)
    ccr := fun ch => if channels.contains ch then TIM1.CCR1.CCR1.get (s.tReg i (Tim.ccr ch)) else h.ccr ch }
  let t := s.tWith i h
  let t := if quiet then t else t.tSet i sr TIM1.SR.UIF true
  if t.tIs i bdtr TIM1.BDTR.AOE && !t.breakActive i then t.tSet i bdtr TIM1.BDTR.MOE true else t

/-- The CCR and ARR values in effect once a write lands: straight away without preload. -/
def timDirect (s : State) (i : Tim.Unit) : State :=
  let h := (s.tim i)
  s.tWith i { h with
    arr := if s.tIs i cr1 TIM1.CR1.ARPE then h.arr else TIM1.ARR.ARR.get (s.tReg i arr)
    ccr := fun ch =>
      if channels.contains ch && !ocPreload (s.tReg i ccmr1) (s.tReg i ccmr2) ch then
        TIM1.CCR1.CCR1.get (s.tReg i (Tim.ccr ch))
      else h.ccr ch }

def timLoad (s : State) (i : Tim.Unit) (off : Nat) : Tree (Word × State) :=
  if off ≥ 0x68 then .stuck .register
  else if off = egr then pure (0, s)
  else if off = cnt && s.timRunning i then do
    let v ← DevTree.any (s.tim i).arr
    let uif := if s.tIs i cr1 TIM1.CR1.UIFREMAP && s.tIs i sr TIM1.SR.UIF then 0x8000_0000 else 0
    pure (BitVec.ofNat 32 v ||| uif, s)
  else if off = cnt then
    let uif := if s.tIs i cr1 TIM1.CR1.UIFREMAP && s.tIs i sr TIM1.SR.UIF then 0x8000_0000 else 0
    pure (s.tReg i cnt ||| uif, s)
  else pure (s.tReg i off, s)

/-- The register after a write of `w`, keeping the fields that LOCK protects. -/
def timLocked (s : State) (i : Tim.Unit) (off : Nat) (r : Register) (w : Word) : Word :=
  let old := s.tReg i off
  let new := r.write old w
  let m := lockedMask (TIM1.BDTR.LOCK.get (s.tReg i bdtr)) off
  (new &&& ~~~m) ||| (old &&& m)

/-- A write to BDTR. LOCK takes its value at the first write after reset. MOE cannot be set
while a break is active; BKDSRM releases BKIN only while MOE is clear. -/
def timWriteBdtr (s : State) (i : Tim.Unit) (r : Register) (w : Word) : Tree State :=
  let old := s.tReg i bdtr
  let new := s.timLocked i bdtr r w
  let new := if (s.tim i).locked then TIM1.BDTR.LOCK.set new (TIM1.BDTR.LOCK.get old) else new
  if (new &&& ~~~bdtrFree) != 0 then .stuck .feature
  else
    let t := (s.put (Tim.base i + bdtr) new).tWith i { (s.tim i) with locked := true }
    let t := if TIM1.BDTR.MOE.get new = 1 && t.breakActive i then t.tSet i bdtr TIM1.BDTR.MOE false
      else t
    let t := if TIM1.BDTR.BKDSRM.get new = 1 && TIM1.BDTR.MOE.get old = 0 then
        t.tWith i { (t.tim i) with bkinLow := false }
      else t.tSet i bdtr TIM1.BDTR.BKDSRM (TIM1.BDTR.BKDSRM.get old = 1)
    if !s.breakActive i && t.breakActive i then
      if TIM1.BDTR.BKF.get new = 0 then t.timBreak i else pure (t.tWith i { (t.tim i) with pending := true })
    else pure t

/-- A write to one of the timer's registers. -/
def timWrite (s : State) (i : Tim.Unit) (off : Nat) (r : Register) (w : Word) : Tree State :=
  let new := s.timLocked i off r w
  let put (t : State) := t.put (Tim.base i + off) new
  let within (free : Word) := (new &&& ~~~free) = 0
  if off = cr1 then
    if !within cr1Free then .stuck .feature
    else if s.tIs i cr1 TIM1.CR1.CEN && TIM1.CR1.CEN.get new = 0 then do
      let c ← DevTree.any (s.tim i).arr
      pure (((put s).put (Tim.base i + cnt) (BitVec.ofNat 32 c)).timDirect i)
    else pure ((put s).timDirect i)
  else if off = cr2 then if within cr2Free then pure (put s) else .stuck .feature
  else if off = smcr || off = ccmr3 || off = dtr2 || off = ecr then
    if new = 0 then pure (put s) else .stuck .feature
  else if off = dier then if within dierFree then pure (put s) else .stuck .feature
  else if off = sr then
    let keep := ~~~srFlags ||| w ||| (if s.breakActive i then TIM1.SR.BIF.mask else 0)
    pure (s.put (Tim.base i + sr) (s.tReg i sr &&& keep))
  else if off = egr then
    if (w &&& ~~~0x9F) != 0 then .stuck .feature
    else
      let t := if TIM1.EGR.UG.get w = 1 && !s.tIs i cr1 TIM1.CR1.UDIS then
          (s.put (Tim.base i + cnt) 0).timUpdate i (s.tIs i cr1 TIM1.CR1.URS)
        else if TIM1.EGR.UG.get w = 1 then s.put (Tim.base i + cnt) 0 else s
      let t := channels.foldl (fun t ch =>
        if (w.toNat >>> ch) % 2 = 1 then t.tSet i sr (bit ch) true
        else t) t
      if TIM1.EGR.BG.get w = 1 then t.timBreak i else pure t
  else if off = ccmr1 || off = ccmr2 then
    if !ccmrModelled new then .stuck .feature
    else do
      let t := put s
      -- Entering frozen mode keeps OCxREF's level; from a PWM wave that is either level.
      let chs := if off = ccmr1 then [1, 2] else [3, 4]
      let u ← chs.foldlM (fun (t : State) ch =>
        if ocMode (t.tReg i ccmr1) (t.tReg i ccmr2) ch = 0 &&
            ocMode (s.tReg i ccmr1) (s.tReg i ccmr2) ch != 0 then do
          let l ← match s.timRef i ch with
            | (some l, _) => pure l
            | (none, _) => do let n ← DevTree.any 1; pure (n = 1)
          pure (t.tWith i { (t.tim i) with frozen := fun c => if c = ch then l else (t.tim i).frozen c })
        else pure t) t
      pure (u.timDirect i)
  else if off = ccer then if within ccerFree then pure (put s) else .stuck .feature
  else if off = cnt then pure (put s)
  else if off = psc || off = rcr then pure (put s)
  else if off = arr then
    if TIM1.ARR.ARR.get new ≥ 2 ^ 16 then .stuck .feature else pure ((put s).timDirect i)
  else if off ≥ ccr 1 && off ≤ ccr 4 then
    if TIM1.CCR1.CCR1.get new ≥ 2 ^ 16 then .stuck .feature else pure ((put s).timDirect i)
  else if off = 0x48 || off = 0x4C then pure (put s)
  else if off = bdtr then s.timWriteBdtr i r w
  else if off = af1 then if within af1Free then pure (put s) else .stuck .feature
  else if off = af2 then if within TIM1.AF2.BK2INE.mask then pure (put s) else .stuck .feature
  else if off = tisel then pure (put s)
  else .stuck .register

def timStore (s : State) (i : Tim.Unit) (off : Nat) (r : Register) (w : Word) : Tree State := do
  let t ← s.timWrite i off r w
  s.timShow i t

/-- After a level comes in on a line, or GPIO changes, from `s` to `t` (which has shown its own
pin events): a break starts when BKIN becomes active, at once without
the filter and in a later step with it. -/
def timAfterPin (s : State) (i : Tim.Unit) (t : State) : Tree State := do
  let u ← if !s.breakActive i && t.breakActive i then
      if t.get (Tim.base i + bdtr) TIM1.BDTR.BKF = 0 then t.timBreak i
      else pure (t.tWith i { (t.tim i) with pending := true })
    else if !t.breakActive i then pure (t.tWith i { (t.tim i) with pending := false })
    else pure t
  emitAll (s.timEvents i u)
  emitAll (t.pinEvents u (Tim.bkinPort i))
  pure u

/-- After a pin change: each timer's break input, TIM1's first. -/
def timsAfterPin (s t : State) : Tree State := do
  let a ← s.timAfterPin Tim.Unit.one t
  s.timAfterPin Tim.Unit.eight a

/-- What the timer may do next on its own, each one step of the platform: an update event when the
counter overflows, a compare match on a channel whose CCR is within ARR, the filter confirming a
break, and BKDSRM clearing once no break is active. -/
def timSettling (s : State) (i : Tim.Unit) : List (Tree State) :=
  if !s.timClocked i then [] else
  let upd := if s.timRunning i && !s.tIs i cr1 TIM1.CR1.UDIS then
      [s.timShow i (s.timUpdate i false)] else []
  let cmp := if s.timRunning i then
      channels.filterMap fun ch =>
        if (s.tim i).ccr ch ≤ (s.tim i).arr &&
            !s.tIs i sr (bit ch) then
          some (pure (s.tSet i sr (bit ch) true))
        else none
    else []
  let brk := if (s.tim i).pending && s.breakActive i then [do let t ← s.timBreak i; s.timShow i t] else []
  let disarm := if s.tIs i bdtr TIM1.BDTR.BKDSRM && !s.breakActive i then
      [pure (s.tSet i bdtr TIM1.BDTR.BKDSRM false)] else []
  upd ++ cmp ++ brk ++ disarm

/-- The timer's interrupt line `line` (RM0481 43.5). -/
def timIrq (s : State) (i : Tim.Unit) (line : Nat) : Bool :=
  let on (f g : Field) := s.tIs i sr f && s.tIs i dier g
  if line = irqBrk i then on TIM1.SR.BIF TIM1.DIER.BIE
  else if line = irqUp i then on TIM1.SR.UIF TIM1.DIER.UIE
  else if line = irqCc i then
    on TIM1.SR.CC1IF TIM1.DIER.CC1IE || on TIM1.SR.CC2IF TIM1.DIER.CC2IE ||
      on TIM1.SR.CC3IF TIM1.DIER.CC3IE || on TIM1.SR.CC4IF TIM1.DIER.CC4IE
  else false

end State
end Stm32h5

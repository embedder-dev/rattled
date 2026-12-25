module

public import Stm32h5.Platform.Gpio

/-! ADC1 (RM0481 28) converting a regular sequence on software trigger: leaving deep power-down,
the voltage regulator, calibration, enabling and disabling, single and continuous conversion of
up to 16 ranks of the external channels 0 to 15, 18 and 19 (ADC1_INP18 on PA4 and ADC1_INP19
on PA5, RM0481 28.4.4), resolution and alignment, overrun with OVRMOD, analog
watchdog 1, and the interrupts of that mode. The common registers (ADCC) take the clock mode and
prescaler.

The model is untimed: ADRDY, the end of calibration, each conversion and the end of a stop are
steps of the platform's own. A channel converts to the 12-bit code that last came in for it
(`Input.analog`); the model says nothing of accuracy, and the regulator's start-up time, which
software must wait (RM0481 28.4.6), is a timing assumption outside it.

Stuck: injected conversions, hardware triggers, discontinuous mode, auto-delay, oversampling,
offsets, differential inputs, the internal channels 16 (VSENSE) and 17 (VREFINT), analog watchdogs 2 and 3 and the
watchdog filter, DMA, dual modes, and what RM0481 28.4.10 forbids: changing the configuration
while a regular conversion may run, starting a conversion before ADRDY, and setting ADDIS, ADSTP
or ADCAL when the ADC is not in the state they need. RM0481 says the configuration may be
written only with ADEN = 1; ST's own HAL writes it with the ADC disabled too, so the model allows
both and stops only writes while ADSTART = 1.

Erratum ES0565 2.7.4 (`awdOutResetByUnguarded`) is subsumed: it concerns the ADC_AWDy_OUT
signals, which reach only the timers' ETR inputs (RM0481 43.3.2) and PLAY (22.3), and both are
stuck. -/

@[expose] public section
namespace Stm32h5
open Chip Chip.Desc Stm32h5.Desc

namespace Adc

def base : Nat := 0x4202_8000
def common : Nat := 0x4202_8300

def isr : Nat := 0x00
def ier : Nat := 0x04
def cr : Nat := 0x08
def cfgr : Nat := 0x0C
def cfgr2 : Nat := 0x10
def tr1 : Nat := 0x20
def dr : Nat := 0x40
def difsel : Nat := 0xB0

def irq : Nat := 37

/-- The ISR flags of the regular group: ADRDY, EOSMP, EOC, EOS, OVR, AWD1. -/
def isrFlags : Word := 0x9F

/-- CFGR bits the model covers: RES, OVRMOD, CONT, ALIGN, AWD1SGL, AWD1EN, AWD1CH, and the
injected-queue bits, which act on nothing here, and EXTSEL, which acts only with EXTEN. -/
def cfgrFree : Word :=
  ADC1.CFGR.RES.mask ||| ADC1.CFGR.EXTSEL.mask ||| ADC1.CFGR.OVRMOD.mask |||
    ADC1.CFGR.CONT.mask ||| ADC1.CFGR.ALIGN.mask ||| ADC1.CFGR.DISCNUM.mask |||
    ADC1.CFGR.JQM.mask ||| ADC1.CFGR.AWD1SGL.mask ||| ADC1.CFGR.AWD1EN.mask |||
    ADC1.CFGR.AWD1CH.mask ||| ADC1.CFGR.JQDIS.mask

/-- The channel at rank `k` (0 to 15) of the regular sequence. -/
def seqChannel (sqr : Nat → Word) (k : Nat) : Nat :=
  let i := (k + 1) / 5
  let j := (k + 1) % 5
  ((sqr i).toNat >>> (6 * j)) % 32

/-- What ADC_DR holds for a 12-bit code: cut to the resolution (12, 10, 8 or 6 bits) and
aligned (RM0481 28.4.26). -/
def data (res : Nat) (align : Bool) (code : Nat) : Nat :=
  let bits := 12 - 2 * res
  let v := code / 2 ^ (12 - bits)
  if !align then v else if bits = 6 then v * 4 else v * 2 ^ (16 - bits)

def locate (a : Nat) : Option Nat :=
  if base ≤ a && a < base + 0x100 then some (a - base) else none

end Adc

namespace State
open Adc

def aReg (s : State) (off : Nat) : Word := s.reg (Adc.base + off)

def aIs (s : State) (off : Nat) (f : Field) : Bool := s.get (Adc.base + off) f = 1

def aSet (s : State) (off : Nat) (f : Field) (b : Bool) : State :=
  s.set (Adc.base + off) f (if b then 1 else 0)

def aWith (s : State) (h : Adc.Hidden) : State := { s with adc1 := h }

def adcClocked (s : State) : Bool := s.get RCC.AHB2ENR.addr RCC.AHB2ENR.ADC12EN = 1

/-- A regular conversion may be running. -/
def adcBusy (s : State) : Bool := s.aIs cr ADC1.CR.ADSTART

def adcLoad (s : State) (off : Nat) : Tree (Word × State) :=
  if off = dr then
    let v := s.aReg dr
    if s.adc1.fifo then do
      -- Older data from ADC_DR's FIFO may come next (RM0481 28.4.26, OVRMOD = 0).
      let more ← DevTree.any 1
      if more = 1 then
        let d ← DevTree.any 0xFFFF
        pure (v, s.put (Adc.base + dr) (BitVec.ofNat 32 d))
      else pure (v, (s.aSet isr ADC1.ISR.EOC false).aWith { s.adc1 with fifo := false })
    else pure (v, s.aSet isr ADC1.ISR.EOC false)
  else pure (s.aReg off, s)

/-- A write to ADC_CR. Its command bits are set by software and cleared by hardware, so writing
0 to them does nothing; each may be set only in the state RM0481 28.4.10 gives. -/
def adcWriteCr (s : State) (w : Word) : Tree State :=
  let old := s.aReg cr
  let set (f : Field) := f.get w = 1
  let was (f : Field) := f.get old = 1
  let enabled := was ADC1.CR.ADEN || s.adc1.on
  let power := ADC1.CR.DEEPPWD.mask ||| ADC1.CR.ADVREGEN.mask ||| ADC1.CR.ADCALDIF.mask
  if set ADC1.CR.JADSTART || set ADC1.CR.JADSTP then .stuck .feature
  else if (w &&& power) != (old &&& power) && enabled then .stuck .unpredictable
  else
    let deep := ADC1.CR.DEEPPWD.get w = 1
    let reg := ADC1.CR.ADVREGEN.get w = 1 && !deep
    let powered := !deep && reg
    if set ADC1.CR.ADCAL && (enabled || !powered) then .stuck .unpredictable
    else if set ADC1.CR.ADEN && (!powered || was ADC1.CR.ADCAL || set ADC1.CR.ADCAL) then
      .stuck .unpredictable
    else if set ADC1.CR.ADDIS && (!was ADC1.CR.ADEN || was ADC1.CR.ADSTART) then
      .stuck .unpredictable
    else if set ADC1.CR.ADSTART && (!s.adc1.on || !was ADC1.CR.ADEN || was ADC1.CR.ADDIS) then
      .stuck .unpredictable
    else if set ADC1.CR.ADSTP && (!was ADC1.CR.ADSTART || was ADC1.CR.ADDIS) then
      .stuck .unpredictable
    else
      let new := (old &&& ~~~power) ||| (w &&& power)
      let new := if deep then ADC1.CR.ADVREGEN.set new 0 else new
      let cmds := ADC1.CR.ADEN.mask ||| ADC1.CR.ADDIS.mask ||| ADC1.CR.ADSTART.mask |||
        ADC1.CR.ADSTP.mask ||| ADC1.CR.ADCAL.mask
      let t := s.put (Adc.base + cr) (new ||| (w &&& cmds))
      let t := if set ADC1.CR.ADSTART then t.aWith { t.adc1 with rank := 0 } else t
      pure t

def adcStore (s : State) (off : Nat) (r : Register) (w : Word) : Tree State :=
  let old := s.aReg off
  let new := r.write old w
  let put := s.put (Adc.base + off) new
  let within (free : Word) := (new &&& ~~~free) = 0
  let config := off = ier || off = cfgr || off = cfgr2 || (off ≥ 0x14 && off ≤ 0x18) ||
    (off ≥ 0x30 && off ≤ 0x3C) || (off ≥ 0x60 && off ≤ 0x6C) || off = 0xA0 || off = 0xA4
  if off = cr then s.adcWriteCr w
  else if off = isr then pure (s.put (Adc.base + isr) (old &&& ~~~(w &&& isrFlags)))
  else if config && s.adcBusy then .stuck .unpredictable
  else if off = cfgr then
    if within cfgrFree && ADC1.CFGR.AWD1CH.get new < 16 then pure put else .stuck .feature
  else if off = cfgr2 || off = 0xA0 || off = 0xA4 || off = difsel || off = 0xC8 then
    if new = 0 then pure put else .stuck .feature
  else if off ≥ 0x60 && off ≤ 0x6C then
    if ADC1.OFR1.OFFSET_EN.get new = 0 then pure put else .stuck .feature
  else if off = tr1 then if ADC1.TR1.AWDFILT.get new = 0 then pure put else .stuck .feature
  else if off = ier || (off ≥ 0x14 && off ≤ 0x18) || (off ≥ 0x24 && off ≤ 0x3C) ||
      off = 0x4C || off = 0xB4 then pure put
  else .stuck .register

/-- One regular conversion: its data reach ADC_DR (or are lost to an overrun), EOSMP and EOC
set, analog watchdog 1 checks it, and the end of the sequence sets EOS and, in single mode,
clears ADSTART. -/
def adcConvert (s : State) : Tree State :=
  let c := s.aReg cfgr
  let sqr (i : Nat) := s.aReg (0x30 + 4 * i)
  let len := ADC1.SQR1.L.get (sqr 0) + 1
  let ch := seqChannel sqr s.adc1.rank
  if ch = 16 || ch = 17 || ch ≥ 20 then .stuck .feature
  else do
    let res := ADC1.CFGR.RES.get c
    let code := min (s.adc1.analog ch) 4095
    let raw := code / 2 ^ (2 * res) * 2 ^ (2 * res)
    let d := data res (ADC1.CFGR.ALIGN.get c = 1) code
    let t := s.aSet isr ADC1.ISR.EOSMP true
    let unread := t.aIs isr ADC1.ISR.EOC
    let keep := unread && ADC1.CFGR.OVRMOD.get c = 0
    -- With OVRMOD = 0 RM0481 28.4.26 gives ADC_DR a three-stage FIFO and also says it is
    -- disabled, so an unread conversion may or may not count as an overrun yet.
    let overrun ← if keep then (· == 1) <$> DevTree.any 1 else pure unread
    let t := if keep then t.aWith { t.adc1 with fifo := true }
      else t.put (Adc.base + dr) (BitVec.ofNat 32 d)
    let t := (if overrun then t.aSet isr ADC1.ISR.OVR true else t).aSet isr ADC1.ISR.EOC true
    let guarded := ADC1.CFGR.AWD1EN.get c = 1 &&
      (ADC1.CFGR.AWD1SGL.get c = 0 || ADC1.CFGR.AWD1CH.get c = ch)
    let tr := s.aReg tr1
    let t := if guarded && (raw < ADC1.TR1.LT1.get tr || raw > ADC1.TR1.HT1.get tr) then
      t.aSet isr ADC1.ISR.AWD1 true else t
    let last := s.adc1.rank + 1 ≥ len
    let t := t.aWith { t.adc1 with rank := if last then 0 else s.adc1.rank + 1 }
    let t := if last then t.aSet isr ADC1.ISR.EOS true else t
    pure (if last && ADC1.CFGR.CONT.get c = 0 then t.aSet cr ADC1.CR.ADSTART false else t)

/-- What ADC1 may do next on its own, each one step of the platform: finish a calibration, become
ready after ADEN, turn off after ADDIS, finish a stop, or finish a conversion. -/
def adcSettling (s : State) : List (Tree State) :=
  if !s.adcClocked then [] else
  let c := s.aReg cr
  let is (f : Field) := f.get c = 1
  let cal := if is ADC1.CR.ADCAL then
    [do
      let f ← DevTree.any 0x7F
      let t := s.aSet cr ADC1.CR.ADCAL false
      let fld := if is ADC1.CR.ADCALDIF then ADC1.CALFACT.CALFACT_D else ADC1.CALFACT.CALFACT_S
      pure (t.set (Adc.base + 0xB4) fld f)] else []
  let rdy := if is ADC1.CR.ADEN && !is ADC1.CR.ADDIS && !s.adc1.on then
    [pure ((s.aWith { s.adc1 with on := true }).aSet isr ADC1.ISR.ADRDY true)] else []
  let off := if is ADC1.CR.ADDIS then
    [pure (((s.aWith { s.adc1 with on := false }).aSet cr ADC1.CR.ADDIS false).aSet cr
      ADC1.CR.ADEN false)] else []
  let stop := if is ADC1.CR.ADSTP then
    [pure (((s.aSet cr ADC1.CR.ADSTP false).aSet cr ADC1.CR.ADSTART false).aWith
      { s.adc1 with rank := 0 })] else []
  let conv := if s.adc1.on && is ADC1.CR.ADSTART && !is ADC1.CR.ADSTP then [s.adcConvert]
    else []
  cal ++ rdy ++ off ++ stop ++ conv

/-- A write to the common registers: CCR's clock mode and prescaler, while ADC1 is off; the
internal channels and dual modes are stuck. -/
def adcCommonStore (s : State) (off : Nat) (r : Register) (w : Word) : Tree State :=
  let new := r.write (s.reg (Adc.common + off)) w
  if off != 0x08 then .stuck .register
  else if (new &&& ~~~(ADCC.CCR.CKMODE.mask ||| ADCC.CCR.PRESC.mask)) != 0 then .stuck .feature
  else if s.aIs cr ADC1.CR.ADEN || s.adc1.on then .stuck .unpredictable
  else pure (s.put (Adc.common + off) new)

def adcIrq (s : State) : Bool :=
  let on (f g : Field) := s.aIs isr f && s.aIs ier g
  on ADC1.ISR.ADRDY ADC1.IER.ADRDYIE || on ADC1.ISR.EOSMP ADC1.IER.EOSMPIE ||
    on ADC1.ISR.EOC ADC1.IER.EOCIE || on ADC1.ISR.EOS ADC1.IER.EOSIE ||
    on ADC1.ISR.OVR ADC1.IER.OVRIE || on ADC1.ISR.AWD1 ADC1.IER.AWD1IE

def adcAnalog (s : State) (ch code : Nat) : State :=
  s.aWith { s.adc1 with analog := fun c => if c = ch then code else s.adc1.analog c }

end State
end Stm32h5

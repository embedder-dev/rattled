module

public import Stm32h5.Platform.Gpio

/-! DAC1 (RM0481 30) as two static outputs: each channel converts the 12-bit right-aligned value
written to its DHR12Rx, without a trigger, to its pin (DAC1_OUT1 on PA4, DAC1_OUT2 on PA5), with
the output buffer on or off (MCR's MODEx at 000 or 010). HFSEL is free: it only sets the AHB
interface's timing. A channel shows as an event: the code it drives its pin to, or `none` while
it is off.

The model is untimed: with TENx = 0, DHR moves to DOR one AHB clock after the write (RM0481
30.4.5), which the model takes as at once. DACxRDY in SR follows ENx in a step of the platform's
own.

Stuck: triggers, noise and triangle waves, DMA, the calibration, sample-and-hold, the internal
connections (MODEx other than 000 and 010), signed format, the other data holding registers, and
what RM0481 forbids: changing MODEx while ENx = 1 (30.7.16). -/

@[expose] public section
namespace Stm32h5
open Chip Chip.Desc Stm32h5.Desc

namespace Dac

def base : Nat := 0x4202_8400

def cr : Nat := 0x00
def dhr12r1 : Nat := 0x08
def dhr12r2 : Nat := 0x14
def dor1 : Nat := 0x2C
def dor2 : Nat := 0x30
def sr : Nat := 0x34
def mcr : Nat := 0x3C

def locate (a : Nat) : Option Nat := if base ≤ a && a < base + 0x400 then some (a - base) else none

theorem locate_none {a : Nat} (h : a < base ∨ base + 0x400 ≤ a) : locate a = none := by
  unfold locate
  split
  · rename_i c
    simp only [Bool.and_eq_true, decide_eq_true_eq] at c
    omega
  · rfl

/-- CR: EN1 and EN2 alone. -/
def crFree : Word := 0x0001_0001

/-- MCR: MODE1, MODE2 and HFSEL. -/
def mcrFree : Word := 0x0007_C007

/-- A channel's mode the model covers: connected to its pin, buffer on (000) or off (010). -/
def modeModelled (m : Nat) : Bool := m = 0 || m = 2

/-- ENx's bit in CR, MODEx's lowest bit in MCR, DACxRDY's bit in SR, and its DOR and DHR12R. -/
def enBit (ch : Nat) : Nat := if ch = 1 then 0 else 16
def modeLsb (ch : Nat) : Nat := if ch = 1 then 0 else 16
def rdyBit (ch : Nat) : Nat := if ch = 1 then 11 else 27
def dorOf (ch : Nat) : Nat := if ch = 1 then dor1 else dor2

def channels : List Nat := [1, 2]

/-- One-bit and three-bit fields at `lsb`. -/
def bit (lsb : Nat) : Field := { name := "", lsb, width := 1 }
def mode (ch : Nat) : Field := { name := "", lsb := modeLsb ch, width := 3 }

end Dac

namespace State
open Dac

def dReg (s : State) (off : Nat) : Word := s.reg (Dac.base + off)

def dIs (s : State) (off : Nat) (f : Field) : Bool := s.get (Dac.base + off) f = 1

def dacClocked (s : State) : Bool := s.get RCC.AHB2ENR.addr RCC.AHB2ENR.DAC12EN = 1

/-- What channel `ch` drives its pin to: DOR's code while ENx is set. -/
def dacOut (s : State) (ch : Nat) : Option Nat :=
  if s.dIs cr (Dac.bit (enBit ch)) then some ((s.dReg (dorOf ch)).toNat % 2 ^ 12) else none

/-- The channels whose output differs between `s` and `t`, as events. -/
def dacEvents (s t : State) : List Event :=
  Dac.channels.filterMap fun ch =>
    if s.dacOut ch != t.dacOut ch then some (.dacOut ch (t.dacOut ch)) else none

def dacShow (s t : State) : Tree State := do
  emitAll (s.dacEvents t)
  pure t

def dacLoad (s : State) (off : Nat) : Tree (Word × State) :=
  if off = cr || off = dhr12r1 || off = dhr12r2 || off = dor1 || off = dor2 || off = sr ||
      off = mcr then pure (s.dReg off, s)
  else .stuck .register

/-- A write to one of DAC1's registers. -/
def dacWrite (s : State) (off : Nat) (r : Register) (w : Word) : Tree State :=
  let new := r.write (s.dReg off) w
  let put := s.put (Dac.base + off) new
  let within (free : Word) := (new &&& ~~~free) = 0
  if off = cr then if within crFree then pure put else .stuck .feature
  else if off = mcr then
    if !within mcrFree || (DAC.MCR.HFSEL0.get new = 1 && DAC.MCR.HFSEL1.get new = 1) then
      .stuck .feature
    else if !Dac.channels.all (fun ch => modeModelled ((mode ch).get new)) then .stuck .feature
    else if Dac.channels.any (fun ch =>
        s.dIs cr (Dac.bit (enBit ch)) && (mode ch).get new != (mode ch).get (s.dReg mcr)) then
      .stuck .unpredictable
    else pure put
  else if off = dhr12r1 || off = dhr12r2 then
    let code := BitVec.ofNat 32 ((new.toNat) % 2 ^ 12)
    let dor := if off = dhr12r1 then dor1 else dor2
    pure ((s.put (Dac.base + off) code).put (Dac.base + dor) code)
  else .stuck .feature

def dacStore (s : State) (off : Nat) (r : Register) (w : Word) : Tree State := do
  let t ← s.dacWrite off r w
  s.dacShow t

/-- DACxRDY follows ENx, one channel at a time. -/
def dacSettling (s : State) : List (Tree State) :=
  Dac.channels.filterMap fun ch =>
    let en := s.dIs cr (Dac.bit (enBit ch))
    if en != s.dIs sr (Dac.bit (rdyBit ch)) then
      some (pure (s.set (Dac.base + sr) (Dac.bit (rdyBit ch)) (if en then 1 else 0)))
    else none

end State
end Stm32h5

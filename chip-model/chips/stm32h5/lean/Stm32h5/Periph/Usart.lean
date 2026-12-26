module

public import Stm32h5.Platform.Gpio

/-! The USART (RM0481 56) in asynchronous mode with the FIFO off: 7, 8 or 9 data bits, parity,
1 or 2 stop bits, oversampling by 16 or 8, one-bit sampling, overrun detection or not, the
character match flag and every interrupt of that mode. It is untimed: a frame leaves the shift
register, and TEACK and REACK follow TE and RE, each in a step of the platform's own, and a frame
comes in whole (`Usart.Frame`). The baud rate is not modelled beyond the rules on BRR.

Everything else is stuck: the FIFO, synchronous, smartcard, IrDA, LIN, mute and Modbus modes,
hardware flow control, driver enable, DMA, auto baud rate, the receiver timeout, pin swapping and
inversion, MSB first, the 0.5 and 1.5 stop bits, and the transmit flush request. So is what
RM0481 forbids: changing a field that "can only be written when UE = 0" while UE = 1, writing TDR
while TE = 0 or TXE = 0 (56.8.14), clearing TE or UE while a frame is going out (56.5.6), and
enabling the USART with a BRR below 16 or with BRR[3] set when oversampling by 8 (56.5.8).

Errata (ES0565 2.16):
- 2.16.1 (`rxStopBitGlitch`, revisions Z, X and W): after a glitch to 0 shorter than half a bit in
  the second half of a stop bit, the frame may be received as its data shifted down one bit with
  the top bit set, `(d >> 1) | 0x80`, and no error flag; the next frame is unharmed. That is what
  the bench measured on our revision X (`validation/errata/es0565-2.16.1`: 8 data bits, no parity, with
  and without OVER8 and ONEBIT; it needs an idle line after the glitch, which a whole-frame model
  cannot see, so the corruption is a choice). ES0565 says only that "the received data may be
  corrupted", so outside what was measured (other word lengths, parity, a frame with its own
  noise or framing error) and on Z and W (`rxStopBitGlitchUnmeasured`) the overlay keeps the
  erratum's wide reading: that frame and the next may be received with any data and any of NE,
  FE and PE, the next may be lost, and a frame never sent may arrive.
- 2.16.5 (`noiseFlagWithOneBit`, every revision): with ONEBIT = 1, noise on the start bit may set
  NE, which RM0481 says never happens in that mode. -/

@[expose] public section
namespace Stm32h5
open Chip Chip.Desc Stm32h5.Desc Stm32h5.Desc.USART3

namespace Usart

/-- One USART: its number, where its registers sit, its interrupt line, its clock gate in
RCC_APB1LENR, and the pins (port, pin) its TX and RX reach with alternate function `af`. Every
instance has USART3's register layout (RM0481 Table 634), so the model reads fields through
`Desc.USART3`. -/
structure Instance where
  num : Nat
  base : Nat
  irq : Nat
  clock : Field
  tx : Nat × Nat
  rx : Nat × Nat
  af : Nat

/-- USART2, the receiver of the ES0565 2.16.1 reproducer: TX on PD5, RX on PD6. -/
def usart2 : Instance :=
  { num := 2, base := 0x4000_4400, irq := 59, clock := RCC.APB1LENR.USART2EN, tx := (3, 5),
    rx := (3, 6), af := 7 }

/-- USART3, ST-LINK's virtual COM port on the NUCLEO-H563ZI (UM3115 11.5): TX on PD8, RX on
PD9. -/
def usart3 : Instance :=
  { num := 3, base := 0x4000_4800, irq := 60, clock := RCC.APB1LENR.USART3EN, tx := (3, 8),
    rx := (3, 9), af := 7 }

def all : List Instance := [usart2, usart3]

def cr1 : Nat := 0x00
def cr2 : Nat := 0x04
def cr3 : Nat := 0x08
def brr : Nat := 0x0C
def gtpr : Nat := 0x10
def rtor : Nat := 0x14
def rqr : Nat := 0x18
def isr : Nat := 0x1C
def icr : Nat := 0x20
def rdr : Nat := 0x24
def tdr : Nat := 0x28
def presc : Nat := 0x2C

/-- The instance whose registers hold `a`, and the register's offset. -/
def locate (a : Nat) : Option (Instance × Nat) :=
  (all.find? fun i => i.base ≤ a && a < i.base + 0x400).map fun i => (i, a - i.base)

/-- The word length that CR1's M1 and M0 select: 8, 9 or 7 data bits; `none` for the reserved
M = 11. -/
def wordLen (c1 : Word) : Option Nat :=
  match CR1_disabled.M1.get c1, CR1_disabled.M0.get c1 with
  | 0, 0 => some 8
  | 0, _ => some 9
  | _, 0 => some 7
  | _, _ => none

def ones (v : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => v % 2 + ones (v / 2) n

/-- The parity bit for the `n` bits of `v`: even parity makes the ones even, odd parity odd. -/
def parity (odd : Bool) (v n : Nat) : Nat := (ones v n + if odd then 1 else 0) % 2

/-- The frame that leaves for TDR's value: the word length's bits, with the parity bit in place
of the top one when PCE = 1 (RM0481 56.8.14). -/
def txFrame (c1 : Word) (tdr : Nat) : Nat :=
  let len := (wordLen c1).getD 8
  let v := tdr % 2 ^ len
  if CR1_disabled.PCE.get c1 = 1 then
    let data := v % 2 ^ (len - 1)
    data + 2 ^ (len - 1) * parity (CR1_disabled.PS.get c1 = 1) data (len - 1)
  else v

/-- Whether a received frame's parity bit is wrong. -/
def parityWrong (c1 : Word) (v : Nat) : Bool :=
  let len := (wordLen c1).getD 8
  CR1_disabled.PCE.get c1 = 1 &&
    parity (CR1_disabled.PS.get c1 = 1) (v % 2 ^ (len - 1)) (len - 1) != v / 2 ^ (len - 1) % 2

/-- CR1's fields that "can only be written when the USART is disabled (UE = 0)". -/
def cr1Locked : List Field :=
  [CR1_disabled.FIFOEN, CR1_disabled.M1, CR1_disabled.M0, CR1_disabled.DEAT, CR1_disabled.DEDT,
    CR1_disabled.OVER8, CR1_disabled.WAKE, CR1_disabled.PCE, CR1_disabled.PS]

/-- CR1 selects a mode outside the model: the FIFO, mute mode, the receiver timeout or end of
block interrupts, driver enable times, or the reserved word length. -/
def cr1Unmodelled (c1 : Word) : Bool :=
  CR1_disabled.FIFOEN.get c1 = 1 || CR1_disabled.MME.get c1 = 1 ||
    CR1_disabled.RTOIE.get c1 = 1 || CR1_disabled.EOBIE.get c1 = 1 ||
    CR1_disabled.DEAT.get c1 != 0 || CR1_disabled.DEDT.get c1 != 0 || (wordLen c1).isNone

/-- CR2 selects only what the model covers: 1 or 2 stop bits, and the character to match. -/
def cr2Modelled (c2 : Word) : Bool :=
  (CR2.STOP.get c2 = 0 || CR2.STOP.get c2 = 2) &&
    (c2 &&& ~~~(CR2.STOP.mask ||| CR2.ADD.mask ||| CR2.ADDM7.mask)) = 0

/-- CR3 selects only what the model covers: the error interrupt, one-bit sampling, overrun
detection and DDRE (which acts on DMA only, so does nothing here). -/
def cr3Modelled (c3 : Word) : Bool :=
  (c3 &&& ~~~(CR3.EIE.mask ||| CR3.ONEBIT.mask ||| CR3.OVRDIS.mask ||| CR3.DDRE.mask)) = 0

/-- The baud rate rules of RM0481 56.5.8: USARTDIV at least 16, and BRR[3] clear when
oversampling by 8. -/
def brrOk (c1 b : Word) : Bool :=
  BRR.BRR.get b ≥ 16 && (CR1_disabled.OVER8.get c1 = 0 || BRR.BRR.get b / 8 % 2 = 0)

/-- The ISR flags that ICR's bits clear, in place: PE, FE, NE, ORE, IDLE, TC, LBDF, CTSIF,
RTOF, EOBF, UDR, CMF and WUF. ICR's TXFECF and TCBGTCF clear flags that never set here (TXFE,
TCBGT), since the FIFO and smartcard mode are stuck. -/
def icrMask : Word := 0x0012_3B5F

def isrReset : Word := 0xC0

/-- Either answer, as the hardware picks. -/
def coin : Tree Bool := do
  let n ← DevTree.any 1
  pure (n = 1)

end Usart

namespace State
open Usart

def uReg (s : State) (i : Instance) (off : Nat) : Word := s.reg (i.base + off)

def uIs (s : State) (i : Instance) (off : Nat) (f : Field) : Bool := s.get (i.base + off) f = 1

def uSet (s : State) (i : Instance) (f : Field) (b : Bool) : State :=
  s.set (i.base + isr) f (if b then 1 else 0)

def uHid (s : State) (i : Instance) : Hidden := s.usart i.num

def uWith (s : State) (i : Instance) (h : Hidden) : State :=
  { s with usart := fun n => if n = i.num then h else s.usart n }

def usartClocked (s : State) (i : Instance) : Bool := i.clock.get (s.reg RCC.APB1LENR.addr) = 1

/-- A frame or a break is on its way out. -/
def usartSending (s : State) (i : Instance) : Bool :=
  !s.uIs i isr ISR_disabled.TXE || (s.uHid i).shift.isSome || s.uIs i isr ISR_disabled.SBKF

def usartLoad (s : State) (i : Instance) (off : Nat) : Tree (Word × State) :=
  if off = rdr then pure (s.uReg i rdr, s.uSet i ISR_disabled.RXNE false)
  else if off = rqr || off = icr || off ≥ 0x30 then .stuck .register
  else pure (s.uReg i off, s)

def usartWriteCr1 (s : State) (i : Instance) (w : Word) : Tree State :=
  let old := s.uReg i cr1
  let new := CR1_disabled.write old w
  let was (f : Field) := f.get old = 1
  let now (f : Field) := f.get new = 1
  if cr1Unmodelled new then .stuck .feature
  else if was CR1_disabled.UE && cr1Locked.any (fun f => f.get old != f.get new) then
    .stuck .unpredictable
  else if s.usartSending i && ((was CR1_disabled.TE && !now CR1_disabled.TE) ||
      (was CR1_disabled.UE && !now CR1_disabled.UE)) then .stuck .unpredictable
  else if now CR1_disabled.UE && (now CR1_disabled.TE || now CR1_disabled.RE) &&
      !brrOk new (s.uReg i brr) then .stuck .unpredictable
  else
    let t := s.put (i.base + cr1) new
    if was CR1_disabled.UE && !now CR1_disabled.UE then
      pure ((t.put (i.base + isr) isrReset).uWith i {})
    else pure t

def usartStore (s : State) (i : Instance) (off : Nat) (r : Register) (w : Word) : Tree State :=
  let old := s.uReg i off
  let new := r.write old w
  let enabled := s.uIs i cr1 CR1_disabled.UE
  if off = cr1 then s.usartWriteCr1 i w
  else if off = cr2 then
    if !cr2Modelled new then .stuck .feature
    else if enabled && new != old then .stuck .unpredictable
    else pure (s.put (i.base + off) new)
  else if off = cr3 then
    if !cr3Modelled new then .stuck .feature
    else if enabled && (new &&& ~~~CR3.EIE.mask) != (old &&& ~~~CR3.EIE.mask) then
      .stuck .unpredictable
    else pure (s.put (i.base + off) new)
  else if off = brr || off = presc then
    if enabled && new != old then .stuck .unpredictable
    else if off = presc && PRESC.PRESCALER.get new > 11 then .stuck .register
    else pure (s.put (i.base + off) new)
  else if off = gtpr || off = rtor then
    if new != 0 then .stuck .feature else pure (s.put (i.base + off) new)
  else if off = rqr then
    if (w &&& ~~~(RQR.RXFRQ.mask ||| RQR.SBKRQ.mask)) != 0 then .stuck .feature
    else
      let t := if RQR.RXFRQ.get w = 1 then s.uSet i ISR_disabled.RXNE false else s
      if RQR.SBKRQ.get w = 1 then
        if !enabled || !s.uIs i cr1 CR1_disabled.TE then .stuck .unpredictable
        else pure (t.uSet i ISR_disabled.SBKF true)
      else pure t
  else if off = icr then pure (s.put (i.base + isr) (s.uReg i isr &&& ~~~(w &&& icrMask)))
  else if off = tdr then
    if !enabled || !s.uIs i cr1 CR1_disabled.TE || !s.uIs i isr ISR_disabled.TXE then
      .stuck .unpredictable
    else
      let t := s.put (i.base + tdr) (w &&& 0x1FF)
      pure ((t.uSet i ISR_disabled.TXE false).uSet i ISR_disabled.TC false)
  else .stuck .register

/-- A received frame with data `v` and its error flags reaches RDR, or is lost to an overrun
(RM0481 56.5.7). The flags set; they never clear here. CMF sets when the character's low eight
bits equal CR2.ADD; with ADDM7 = 0 RM0481 does not say how many bits the match compares, so a
match of the low four bits may set it too. -/
def usartReceive (s : State) (i : Instance) (v : Nat) (ne fe pe : Bool) : Tree State :=
  if s.uIs i isr ISR_disabled.RXNE && !s.uIs i cr3 CR3.OVRDIS then
    pure (s.uSet i ISR_disabled.ORE true)
  else do
    let c2 := s.uReg i cr2
    let add := CR2.ADD.get c2
    let cm ← if add = v % 256 then pure true
      else if CR2.ADDM7.get c2 = 0 && add % 16 = v % 16 then coin else pure false
    let t := (s.put (i.base + rdr) (BitVec.ofNat 32 v)).uSet i ISR_disabled.RXNE true
    let t := if ne then t.uSet i ISR_disabled.NE true else t
    let t := if fe then t.uSet i ISR_disabled.FE true else t
    let t := if pe then t.uSet i ISR_disabled.PE true else t
    let t := if cm then t.uSet i ISR_disabled.CMF true else t
    pure (t.uWith i { t.uHid i with idleArmed := true })

/-- A frame that the receiver takes after ES0565 2.16.1 upset it: any data, any of NE, FE and
PE. It ends the upset. -/
def usartGarbled (s : State) (i : Instance) : Tree State := do
  let len := (wordLen (s.uReg i cr1)).getD 8
  let v ← DevTree.any (2 ^ len - 1)
  let e ← DevTree.any 7
  let t := s.uWith i { s.uHid i with glitched := false }
  t.usartReceive i v (e % 2 = 1) (e / 2 % 2 = 1) (e / 4 % 2 = 1)

/-- What a USART may do next on its own, each one step of the platform: TEACK and REACK follow
TE and RE; TDR moves to the shift register once the idle preamble is out; the shift register's
frame, or a requested break, leaves on TX; after a stop-bit glitch (ES0565 2.16.1) a frame
that was never sent may arrive; and while RE is set but the RX pin is not on the USART's
alternate function, the receiver may take any frame. In analog mode, the reset state, RM0481's
GPIO chapter forces the pin's input to 0; in output mode the bench measured that USART2 hears a constant
0 too, a break, which RM0481 does not describe. -/
def usartSettling (s : State) (i : Instance) : List (Tree State) :=
  if !s.usartClocked i || !s.uIs i cr1 CR1_disabled.UE then [] else
  let h := s.uHid i
  let c1 := s.uReg i cr1
  let follow (en ack : Field) : List (Tree State) :=
    if en.get c1 != ack.get (s.uReg i isr) then [pure (s.uSet i ack (en.get c1 = 1))] else []
  let txOut := s.routed i.tx.1 i.tx.2 i.af
  let emitIf (e : Event) : Tree Unit := if txOut then DevTree.emit e else pure ()
  let load :=
    if s.uIs i isr ISR_disabled.TEACK && !s.uIs i isr ISR_disabled.TXE && h.shift.isNone &&
        !s.uIs i isr ISR_disabled.SBKF then
      [pure ((s.uSet i ISR_disabled.TXE true).uWith i
        { h with shift := some (txFrame c1 (s.uReg i tdr).toNat) })]
    else []
  let out := match h.shift with
    | some f => [do
        emitIf (.serialTx i.num f)
        pure ((s.uWith i { h with shift := none }).uSet i ISR_disabled.TC
          (s.uIs i isr ISR_disabled.TXE))]
    | none =>
      if s.uIs i isr ISR_disabled.SBKF && s.uIs i isr ISR_disabled.TEACK then
        [do emitIf (.serialBreak i.num); pure (s.uSet i ISR_disabled.SBKF false)]
      else []
  let spurious := if h.glitched then [s.usartGarbled i] else []
  let stray :=
    if s.uIs i cr1 CR1_disabled.RE && !s.routed i.rx.1 i.rx.2 i.af then [s.usartGarbled i]
    else []
  follow CR1_disabled.TE ISR_disabled.TEACK ++ follow CR1_disabled.RE ISR_disabled.REACK ++
    load ++ out ++ spurious ++ stray

/-- A frame on RX. It reaches the receiver only when UE and RE are set and the RX pin is routed
to the USART; until REACK shows that RE has been taken into account, it may be missed. -/
def usartRx (s : State) (i : Instance) (f : Usart.Frame) : Tree State :=
  if !s.usartClocked i || !s.uIs i cr1 CR1_disabled.UE || !s.uIs i cr1 CR1_disabled.RE ||
      !s.routed i.rx.1 i.rx.2 i.af then pure s
  else do
    let ready ← if s.uIs i isr ISR_disabled.REACK then pure true else coin
    if !ready then pure s else
    let c1 := s.uReg i cr1
    let len := (wordLen c1).getD 8
    let oneBit := s.uIs i cr3 CR3.ONEBIT
    let v ← if f.brk then pure 0
      else if f.noise = .dataBit && oneBit then DevTree.any (2 ^ len - 1)
      else pure (f.bits % 2 ^ len)
    let ne ← match f.noise with
      | .none => pure false
      | .dataBit => pure !oneBit
      | .startBit => if oneBit then DevTree.shows .noiseFlagWithOneBit else pure true
    let fe := f.brk || f.badStop
    let h := s.uHid i
    if h.glitched then
      let lost ← coin
      if lost then pure (s.uWith i { h with glitched := false })
      else s.usartGarbled i
    else
      let upset ← if f.stopGlitch then DevTree.shows .rxStopBitGlitch else pure false
      if !upset then s.usartReceive i v ne fe (!f.brk && parityWrong c1 v)
      else
        let measured := len = 8 && CR1_disabled.PCE.get c1 = 0 && f.noise = .none &&
          !f.badStop && !f.brk
        let wide ← if measured then DevTree.shows .rxStopBitGlitchUnmeasured else pure true
        if wide then
          let t ← s.usartGarbled i
          pure (t.uWith i { t.uHid i with glitched := true })
        else s.usartReceive i (v / 2 + 0x80) false false false

/-- A whole idle frame on RX sets IDLE, once per RXNE (RM0481 56.8.11). -/
def usartIdle (s : State) (i : Instance) : State :=
  if s.usartClocked i && s.uIs i cr1 CR1_disabled.UE && s.uIs i cr1 CR1_disabled.RE &&
      s.routed i.rx.1 i.rx.2 i.af && (s.uHid i).idleArmed then
    (s.uSet i ISR_disabled.IDLE true).uWith i { s.uHid i with idleArmed := false }
  else s

/-- The USART's interrupt line (RM0481 Table 633, and CR3.EIE for FE, ORE and NE). -/
def usartIrq (s : State) (i : Instance) : Bool :=
  let flag (f : Field) := s.uIs i isr f
  let en (f : Field) := s.uIs i cr1 f
  (flag ISR_disabled.TXE && en CR1_disabled.TXEIE) || (flag ISR_disabled.TC && en CR1_disabled.TCIE) ||
    ((flag ISR_disabled.RXNE || flag ISR_disabled.ORE) && en CR1_disabled.RXNEIE) ||
    (flag ISR_disabled.PE && en CR1_disabled.PEIE) ||
    (flag ISR_disabled.IDLE && en CR1_disabled.IDLEIE) ||
    (flag ISR_disabled.CMF && en CR1_disabled.CMIE) ||
    (s.uIs i cr3 CR3.EIE && (flag ISR_disabled.FE || flag ISR_disabled.ORE || flag ISR_disabled.NE))

end State
end Stm32h5

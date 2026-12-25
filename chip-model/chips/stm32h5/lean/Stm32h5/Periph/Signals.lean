module

/-! What the modelled peripherals take from outside the chip and keep between bus accesses,
beyond their registers. The platform's `Input`, `Event` and `State` carry these. -/

@[expose] public section
namespace Stm32h5

namespace Usart

/-- Where a receiver's samples disagree within a frame (RM0481 56.5.7, Table 628). -/
inductive Noise
  | none
  /-- On the start bit: two of the three samples in a group agree, so the start bit is still
  confirmed. -/
  | startBit
  /-- On a data, parity or stop bit: the three centre samples of a bit disagree. -/
  | dataBit
  deriving DecidableEq, Repr

/-- A frame on a receive line, as a receiver that samples each bit at its centre sees it. The
model is untimed: a frame arrives whole, at the baud rate the sender and the receiver agree on. -/
structure Frame where
  /-- The bits after the start bit, least significant first: as many as the word length,
  parity included. Bits beyond the word length are ignored. -/
  bits : Nat
  noise : Noise := .none
  /-- The stop bit is low at its centre: a framing error. -/
  badStop : Bool := false
  /-- A break: the line stays low for the whole frame. -/
  brk : Bool := false
  /-- A glitch to 0, shorter than half a bit, in the second half of the stop bit, after the
  centre sample (ES0565 2.16.1). A receiver as RM0481 describes it ignores it. -/
  stopGlitch : Bool := false
  deriving DecidableEq, Repr

/-- What a USART keeps beyond its registers. -/
structure Hidden where
  /-- The frame in the transmit shift register, on its way out. -/
  shift : Option Nat := none
  /-- RXNE has been set since IDLE was last set, so an idle line sets IDLE again. -/
  idleArmed : Bool := false
  /-- A glitch in a stop bit has upset the receiver (ES0565 2.16.1): the next frame, or one
  that never came, may be received wrong. -/
  glitched : Bool := false
  deriving DecidableEq, Repr

end Usart
end Stm32h5

namespace Stm32h5

namespace Tim

/-- What a timer channel's output does, as its pin would show it. The model is untimed, so a
PWM wave is its shape, not its phase. -/
inductive Out
  /-- The timer does not drive the pin; the GPIO controller has it (Hi-Z in alternate-function
  mode). -/
  | released
  | level (high : Bool)
  /-- High for `high` of every `period` counts of the timer, `0 < high < period`. -/
  | pwm (high period : Nat)
  deriving DecidableEq, Repr

/-- The advanced-control timers: TIM1 and TIM8. -/
inductive Unit
  | one
  | eight
  deriving DecidableEq, Repr

def units : List Unit := [.one, .eight]

/-- BKIN: TIM1's on PE15, TIM8's on PG2. -/
def bkinPort : Unit → Nat
  | .one => 4
  | .eight => 6

def bkinPin : Unit → Nat
  | .one => 15
  | .eight => 2

/-- What an advanced-control timer keeps beyond its registers. -/
structure Hidden where
  /-- The auto-reload value in effect (the shadow register). -/
  arr : Nat := 0xFFFF
  /-- The compare values in effect, by channel (1 to 4). -/
  ccr : Nat → Nat := fun _ => 0
  /-- OCxREF's level kept in frozen mode, by channel. -/
  frozen : Nat → Bool := fun _ => false
  /-- In bidirectional break mode, the timer pulls its BKIN pin low. -/
  bkinLow : Bool := false
  /-- A break that the BKIN filter has yet to confirm. -/
  pending : Bool := false
  /-- BDTR has been written since reset, which fixes LOCK. -/
  locked : Bool := false

end Tim
end Stm32h5

namespace Stm32h5

namespace Adc

/-- What ADC1 keeps beyond its registers. -/
structure Hidden where
  /-- What each channel converts to now, as a 12-bit code: the analog level, which comes from
  outside. -/
  analog : Nat → Nat := fun _ => 0
  /-- The analog ADC is enabled (ADEN has taken effect). -/
  on : Bool := false
  /-- The rank of the next conversion in the regular sequence, from 0. -/
  rank : Nat := 0
  /-- An overrun with OVRMOD = 0 left older data in ADC_DR's FIFO. -/
  fifo : Bool := false
  deriving Inhabited

end Adc
end Stm32h5

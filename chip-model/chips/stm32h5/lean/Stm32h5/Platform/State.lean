module

public import Chip.Machine.Request
public import Stm32h5.Config
public import Stm32h5.Desc.Registers
public import Stm32h5.Periph.Signals

/-! The STM32H563ZI's memories and the state the platform model keeps. Addresses are the
Non-secure aliases: TrustZone is off (TZEN = 0), so the core runs in Non-secure state only. -/

@[expose] public section
namespace Stm32h5
open Chip Chip.Desc Stm32h5.Desc

/-- Main flash: two banks of 1 Mbyte (RM0481 2.3.4). -/
def flashBase : Nat := 0x0800_0000
def flashSize : Nat := 0x20_0000

/-- SRAM1 (256 Kbytes), SRAM2 (64 Kbytes) and SRAM3 (320 Kbytes), one after another
(RM0481 2.3.3). -/
def sram1Base : Nat := 0x2000_0000
def sram2Base : Nat := 0x2004_0000
def sram3Base : Nat := 0x2005_0000
def sramEnd : Nat := 0x200A_0000

/-- GPIO ports A to I: port `i` sits at `gpioBase + 0x400 * i`, and pin `n` of it is line
`16 * i + n`. -/
def gpioBase : Nat := 0x4202_0000
def gpioPorts : Nat := 9

/-- Peripherals whose registers the platform answers. The rest of `Desc.all` is stuck until
its model comes. -/
def modelled : List Peripheral :=
  [flash, pwr, rcc, dbgmcu, gpioa, gpiob, gpioc, gpiod, gpioe, gpiof, gpiog, gpioh, gpioi,
    usart2, usart3, tim1, tim8, adc1, adcc, dac]

/-- What the chip shows outside: the level a pin is driven to, each time it changes. -/
inductive Event
  | pin (line : Nat) (high : Bool)
  /-- USART `n` sent a frame on its TX pin: the bits after the start bit, parity included. -/
  | serialTx (n : Nat) (frame : Nat)
  /-- USART `n` sent a break on its TX pin. -/
  | serialBreak (n : Nat)
  /-- Timer `t`'s channel `ch` (1 to 4) changed what it drives its pin with. -/
  | timOut (t : Tim.Unit) (ch : Nat) (o : Tim.Out)
  /-- DAC1's channel `ch` (1 or 2) drives its pin to a 12-bit code, or no longer drives it. -/
  | dacOut (ch : Nat) (code : Option Nat)
  deriving DecidableEq, Repr

/-- What comes in from outside: the level on a pin's line. -/
inductive Input
  | pin (line : Nat) (high : Bool)
  /-- A frame on the RX pin of USART `n`. -/
  | serialRx (n : Nat) (f : Usart.Frame)
  /-- A whole idle frame on the RX pin of USART `n`. -/
  | serialIdle (n : Nat)
  /-- The analog level on ADC1's channel `ch`, as the 12-bit code a conversion gives. -/
  | analog (ch : Nat) (code : Nat)
  deriving DecidableEq, Repr

abbrev Tree := DevTree Choice Event

/-- What the platform keeps between bus accesses. -/
structure State where
  /-- The revision of the silicon: DBGMCU_IDCODE reads it. -/
  rev : Revision
  /-- Bytes of flash and SRAM, by address. -/
  mem : Nat → BitVec 8
  /-- Registers of the modelled peripherals, by address, as software reads them back. Status
  bits that the hardware computes (VOSRDY, HSIDIVF) are read from the fields below instead. -/
  reg : Nat → Word
  /-- The VCORE level reached, coded as PWR_VOSCR.VOS: 0 is VOS3, 3 is VOS0. -/
  vcore : Nat
  /-- The HSI divider in effect, coded as RCC_CR.HSIDIV. -/
  hsiDiv : Nat
  /-- The level on each pin's line from outside, by line. -/
  lines : Nat → Bool
  /-- What each USART keeps beyond its registers, by its number. -/
  usart : Nat → Usart.Hidden
  /-- What TIM1 and TIM8 keep beyond their registers. -/
  tim : Tim.Unit → Tim.Hidden
  /-- What ADC1 keeps beyond its registers. -/
  adc1 : Adc.Hidden

namespace State

def get (s : State) (r : Nat) (f : Field) : Nat := f.get (s.reg r)

def put (s : State) (r : Nat) (v : Word) : State :=
  { s with reg := fun a => if a = r then v else s.reg a }

def set (s : State) (r : Nat) (f : Field) (x : Nat) : State := s.put r (f.set (s.reg r) x)

/-- `z` bytes from `a`, the lowest first. -/
def read (s : State) (a : Nat) (z : Size) : Word :=
  (List.range z.bytes).foldr (fun i v => (v <<< 8) ||| (s.mem (a + i)).zeroExtend 32) 0

def write (s : State) (a : Nat) (z : Size) (v : Word) : State :=
  { s with mem := fun b =>
      if a ≤ b ∧ b < a + z.bytes then (v >>> (8 * (b - a))).truncate 8 else s.mem b }

end State

/-- The reset values of the modelled registers. -/
def resetRegs : List (Nat × Word) :=
  modelled.flatMap fun p => p.registers.map fun r => (p.base + r.offset, r.resetValue)

/-- The state after a power-on reset, with `image` in flash, `ram` in SRAM (a power-on reset
does not clear it) and `lines` on the pins. -/
def reset (rev : Revision) (image ram : Nat → BitVec 8) (lines : Nat → Bool := fun _ => false) :
    State where
  rev
  mem a := if flashBase ≤ a ∧ a < flashBase + flashSize then image a else ram a
  reg a := ((resetRegs.find? (·.1 == a)).map (·.2)).getD 0
  vcore := 0
  hsiDiv := 1
  lines
  usart _ := {}
  tim _ := {}
  adc1 := {}

end Stm32h5

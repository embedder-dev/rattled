module

public import Stm32h5.Platform.State

/-! GPIO ports A to I (RM0481 13). A pin in output mode drives its line to ODR's bit (open
drain releases it on a 1); the chip shows each change of a driven level as an event. IDR reads
the level on the line: the driven one, or the one from outside. BSRR and BRR, write-only, read
0. Alternate functions belong to peripherals: a pin may take one only where `afPins` lists it
for a modelled peripheral, and switching to any other is stuck. The debug pins that reset leaves
in alternate-function mode read their line. The lock sequence (LCKR) and the secure
configuration are stuck too, and so is any access narrower than a word. -/

@[expose] public section
namespace Stm32h5
open Chip Chip.Desc

namespace Gpio

def moder : Nat := 0x00
def otyper : Nat := 0x04
def idr : Nat := 0x10
def odr : Nat := 0x14
def bsrr : Nat := 0x18
def lckr : Nat := 0x1C
def afrl : Nat := 0x20
def afrh : Nat := 0x24
def brr : Nat := 0x28
def seccfgr : Nat := 0x30

/-- The port and register offset of an address in the GPIO block. -/
def locate (a : Nat) : Option (Nat × Nat) :=
  if gpioBase ≤ a && a < gpioBase + 0x400 * gpioPorts then
    some ((a - gpioBase) / 0x400, (a - gpioBase) % 0x400)
  else none

def bit (v : Word) (n : Nat) : Bool := (v >>> n).toNat % 2 = 1

/-- The alternate functions that modelled peripherals take, as (port, pin, AF number), from
DS14258's alternate-function table: USART2 TX and RX on PD5 and PD6, USART3 TX and RX on PD8 and
PD9 (ST-LINK's virtual COM port, UM3115 11.5), all AF7; TIM1's CH1 to CH4 on PE9, PE11, PE13
and PE14 and its BKIN on PE15, all AF1; TIM8's CH1 to CH4 on PC6 to PC9 and its BKIN on PG2,
all AF3. -/
def afPins : List (Nat × Nat × Nat) :=
  [(3, 5, 7), (3, 6, 7), (3, 8, 7), (3, 9, 7),
    (4, 9, 1), (4, 11, 1), (4, 13, 1), (4, 14, 1), (4, 15, 1),
    (2, 6, 3), (2, 7, 3), (2, 8, 3), (2, 9, 3), (6, 2, 3)]

/-- The AF number that AFRL or AFRH, read as `afr`, gives pin `n`. -/
def afOf (afrl afrh : Word) (n : Nat) : Nat :=
  ((if n < 8 then afrl else afrh) >>> (4 * (n % 8))).toNat % 16

end Gpio

namespace State
open Gpio

def portReg (s : State) (port off : Nat) : Word := s.reg (gpioBase + 0x400 * port + off)

def gpioClocked (s : State) (port : Nat) : Bool := Gpio.bit (s.reg Desc.RCC.AHB2ENR.addr) port

/-- The mode of a pin: 0 input, 1 output, 2 alternate function, 3 analog. -/
def pinMode (s : State) (port n : Nat) : Nat := ((s.portReg port moder) >>> (2 * n)).toNat % 4

/-- The alternate function a pin selects in AFRL or AFRH. -/
def afNum (s : State) (port n : Nat) : Nat :=
  Gpio.afOf (s.portReg port afrl) (s.portReg port afrh) n

/-- Whether a pin is in alternate-function mode with function `af`: a peripheral's signal then
reaches it. -/
def routed (s : State) (port n af : Nat) : Bool := s.pinMode port n = 2 && s.afNum port n = af

/-- The level the chip drives a pin's line to, if it drives it: an output's ODR bit, or the low
level TIM1 or TIM8 pulls its BKIN pin (PE15, PG2) to in bidirectional break mode. -/
def driven (s : State) (port n : Nat) : Option Bool :=
  if Tim.units.any (fun i => port = Tim.bkinPort i && n = Tim.bkinPin i && s.pinMode port n = 2 &&
      (s.tim i).bkinLow) then some false
  else if s.pinMode port n = 1 then
    let high := Gpio.bit (s.portReg port odr) n
    if high && Gpio.bit (s.portReg port otyper) n then none else some high
  else none

/-- The level on a pin's line. -/
def level (s : State) (port n : Nat) : Bool := (s.driven port n).getD (s.lines (16 * port + n))

/-- IDR: the level on each line, and 0 for a pin in analog mode. -/
def readIdr (s : State) (port : Nat) : Word :=
  (List.range 16).foldl (fun v n =>
    if s.pinMode port n != 3 && s.level port n then v ||| BitVec.ofNat 32 (2 ^ n) else v) 0

/-- The events of the driven levels that differ between `s` and `t`, pin by pin. -/
def pinEvents (s t : State) (port : Nat) : List Event :=
  (List.range 16).filterMap fun n =>
    match s.driven port n, t.driven port n with
    | x, some h => if x = some h then none else some (.pin (16 * port + n) h)
    | some _, none => some (.pin (16 * port + n) (t.lines (16 * port + n)))
    | none, none => none

def emitAll : List Event → Tree Unit
  | [] => pure ()
  | e :: es => do DevTree.emit e; emitAll es

/-- A write to a port's register `off` with value `w`, given its register description. -/
def writeGpio (s : State) (port off : Nat) (r : Register) (w : Word) : Tree State :=
  let a := gpioBase + 0x400 * port + off
  let old := s.reg a
  let odrOld := s.portReg port odr
  let next : Option State :=
    if off = bsrr then
      some (s.put (gpioBase + 0x400 * port + odr)
        ((odrOld ||| (w &&& 0xFFFF)) &&& ~~~((w >>> 16) &&& ~~~(w &&& 0xFFFF))))
    else if off = brr then some (s.put (gpioBase + 0x400 * port + odr) (odrOld &&& ~~~(w &&& 0xFFFF)))
    else if off = lckr || off = seccfgr || off = idr then none
    else if off = moder then
      let new := r.write old w
      let toAf := (List.range 16).any fun n =>
        (new >>> (2 * n)).toNat % 4 = 2 && (old >>> (2 * n)).toNat % 4 != 2 &&
          !afPins.contains (port, n, s.afNum port n)
      if toAf then none else some (s.put a new)
    else if off = afrl || off = afrh then
      let new := r.write old w
      let lo := if off = afrl then new else s.portReg port afrl
      let hi := if off = afrh then new else s.portReg port afrh
      let moved := (List.range 16).any fun n =>
        s.pinMode port n = 2 && afOf lo hi n != s.afNum port n &&
          !afPins.contains (port, n, afOf lo hi n)
      if moved then none else some (s.put a new)
    else some (s.put a (r.write old w))
  match next with
  | none => .stuck .register
  | some t => do emitAll (s.pinEvents t port); pure t

/-- A level from outside on a line: a pin that the chip drives shows no change. -/
def pinInput (s : State) (line : Nat) (high : Bool) : Tree State :=
  pure { s with lines := fun l => if l = line then high else s.lines l }

end State
end Stm32h5

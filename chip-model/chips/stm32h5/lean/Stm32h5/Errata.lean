module

public import Stm32h5.Config

/-! What WS5's HAL generator needs to know about each erratum overlay, beside its profile in
`Config`: which ES0565 limitation it is, the peripherals it touches, and what software does about
it. `errata` prints all of it as `desc/errata.json` (docs/ws5/halgen-input.md), so the revisions
and profiles there are `Config`'s own. The texts paraphrase ES0565 and `errata/survey.md`. -/

@[expose] public section
namespace Stm32h5
open Chip

/-- What software does about an erratum: a driver step, a rule for the application, or nothing. -/
inductive Workaround
  | step (text : String)
  | avoid (text : String)
  | none (text : String)
  deriving DecidableEq, Repr

namespace Revision

def name : Revision → String
  | a => "A"
  | z => "Z"
  | x => "X"
  | w => "W"

end Revision

namespace Choice

def all : List Choice :=
  [flashReadFailsMidVos, pll1pUnguarded, hseOscillatorDead, breakPinMissesShortPulse,
    rxStopBitGlitch, rxStopBitGlitchUnmeasured, noiseFlagWithOneBit, awdOutResetByUnguarded,
    deviceWriteLate]

theorem mem_all (c : Choice) : c ∈ all := by cases c <;> decide

def name : Choice → String
  | flashReadFailsMidVos => "flashReadFailsMidVos"
  | pll1pUnguarded => "pll1pUnguarded"
  | hseOscillatorDead => "hseOscillatorDead"
  | breakPinMissesShortPulse => "breakPinMissesShortPulse"
  | rxStopBitGlitch => "rxStopBitGlitch"
  | rxStopBitGlitchUnmeasured => "rxStopBitGlitchUnmeasured"
  | noiseFlagWithOneBit => "noiseFlagWithOneBit"
  | awdOutResetByUnguarded => "awdOutResetByUnguarded"
  | deviceWriteLate => "deviceWriteLate"

/-- The ES0565 section of an erratum overlay. `deviceWriteLate` is the architecture's, not an
erratum, so it has none and the HAL makes no token for it. -/
def erratum : Choice → Option String
  | flashReadFailsMidVos => some "2.2.18"
  | pll1pUnguarded => some "2.2.27"
  | hseOscillatorDead => some "2.2.3"
  | breakPinMissesShortPulse => some "2.10.1"
  | rxStopBitGlitch | rxStopBitGlitchUnmeasured => some "2.16.1"
  | noiseFlagWithOneBit => some "2.16.5"
  | awdOutResetByUnguarded => some "2.7.4"
  | deviceWriteLate => none

/-- The modelled peripherals, by their names in `desc/registers.json`, whose handles carry it. -/
def peripherals : Choice → List String
  | flashReadFailsMidVos => ["FLASH", "PWR"]
  | pll1pUnguarded | hseOscillatorDead => ["RCC"]
  | breakPinMissesShortPulse => ["TIM1"]
  | rxStopBitGlitch | rxStopBitGlitchUnmeasured | noiseFlagWithOneBit => ["USART2", "USART3"]
  | awdOutResetByUnguarded => ["ADC1"]
  | deviceWriteLate => []

def workaround : Choice → Workaround
  | flashReadFailsMidVos => .step "Run from flash only in VOS3 or VOS0, and switch VOS from code in SRAM."
  | pll1pUnguarded => .avoid "Never clear PLL1PEN while PLL1's P output is the system clock."
  | hseOscillatorDead => .avoid "Drive OSC_IN with an external clock (HSE bypass), not a crystal."
  | breakPinMissesShortPulse =>
    .avoid "In bidirectional break mode, don't rely on the BKIN pin being driven for a software break or one shorter than two kernel clocks."
  | rxStopBitGlitch | rxStopBitGlitchUnmeasured =>
    .none "Only the hardware helps: a clean or filtered RX line."
  | noiseFlagWithOneBit => .none "NE may set on start-bit noise even with ONEBIT = 1."
  | awdOutResetByUnguarded =>
    .avoid "If an analog watchdog output feeds TIM1's break, guard every converted channel or use only its rising edge."
  | deviceWriteLate => .none ""

end Choice

namespace Errata

/-- `s` as a JSON string. -/
def quote (s : String) : String :=
  "\"" ++ String.join (s.toList.map fun
    | '"' => "\\\""
    | '\\' => "\\\\"
    | c => c.toString) ++ "\""

def list (xs : List String) : String := "[" ++ ", ".intercalate xs ++ "]"

def policy : Policy → String
  | .never => quote "never"
  | .may => quote "may"
  | .always => quote "always"

def workaround : Workaround → String
  | .step t => "{\"kind\": \"step\", \"text\": " ++ quote t ++ "}"
  | .avoid t => "{\"kind\": \"avoid\", \"text\": " ++ quote t ++ "}"
  | .none t => "{\"kind\": \"none\", \"text\": " ++ quote t ++ "}"

def revision (r : Revision) : String :=
  "    {\"name\": " ++ quote r.name ++ ", \"revId\": " ++ toString r.revId ++ "}"

def choice (c : Choice) (erratum : String) : String :=
  let profile := ", ".intercalate (Revision.all.map fun r => quote r.name ++ ": " ++ policy (r.profile c))
  "    {\"choice\": " ++ quote c.name ++ ", \"erratum\": " ++ quote erratum ++
    ", \"peripherals\": " ++ list (c.peripherals.map quote) ++
    ",\n     \"profile\": {" ++ profile ++ "}" ++
    ",\n     \"workaround\": " ++ workaround c.workaround ++ "}"

/-- `desc/errata.json`. -/
def json : String :=
  let choices := Choice.all.filterMap fun c => c.erratum.map (choice c)
  "{\n  \"device\": \"STM32H563\",\n  \"revisions\": [\n" ++
    ",\n".intercalate (Revision.all.map revision) ++ "\n  ],\n  \"choices\": [\n" ++
    ",\n".intercalate choices ++ "\n  ]\n}\n"

end Errata

end Stm32h5

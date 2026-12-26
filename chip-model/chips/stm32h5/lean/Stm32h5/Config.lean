module

public import Chip.Config.Profile

/-! The STM32H563's choices and its silicon revisions. Each erratum of ES0565 that touches a
modelled part is a choice that adds behaviour (`errata/survey.md`); a revision is the profile that
allows the errata ES0565 lists for it. -/

@[expose] public section
namespace Stm32h5
open Chip

inductive Choice
  /-- ES0565 2.2.18: in VOS1 or VOS2, a flash read or fetch may fail with an ECC double error and
  take the NMI. -/
  | flashReadFailsMidVos
  /-- ES0565 2.2.27: clearing PLL1PEN while PLL1 P is the system clock is not refused. -/
  | pll1pUnguarded
  /-- ES0565 2.2.3: with the HSE as a crystal oscillator, HSERDY may never set. -/
  | hseOscillatorDead
  /-- ES0565 2.10.1: a short or software break may leave a bidirectional break pin undriven. -/
  | breakPinMissesShortPulse
  /-- ES0565 2.16.1: a glitch in the second half of the stop bit may corrupt the received byte,
  in the way the bench measured on revision X. -/
  | rxStopBitGlitch
  /-- ES0565 2.16.1 on the revisions no bench has measured: the corruption may take any form the
  erratum's wording allows. -/
  | rxStopBitGlitchUnmeasured
  /-- ES0565 2.16.5: with ONEBIT set, start-bit noise may still set NE. -/
  | noiseFlagWithOneBit
  /-- ES0565 2.7.4: the end of conversion of an unguarded channel may reset the analog watchdog
  output. -/
  | awdOutResetByUnguarded
  /-- A store to a peripheral may land after later instructions, until a barrier. -/
  | deviceWriteLate
  deriving DecidableEq, Repr

/-- The silicon revisions ES0565 covers, by the letter on the package. -/
inductive Revision | a | z | x | w
  deriving DecidableEq, Repr

namespace Revision

/-- DBGMCU_IDCODE.REV_ID. -/
def revId : Revision → Nat
  | a => 0x1000
  | z => 0x1001
  | x => 0x1007
  | w => 0x100F

def all : List Revision := [a, z, x, w]

/-- ES0565 Table 3, for the errata the model overlays: `may` where the revision has the
limitation (workaround or not), `never` where ES0565 marks it not applicable. -/
def profile : Revision → Profile Choice
  | r, .flashReadFailsMidVos => if r = a ∨ r = z then .may else .never
  | r, .hseOscillatorDead => if r = a then .may else .never
  | r, .rxStopBitGlitch => if r = a then .never else .may
  | r, .rxStopBitGlitchUnmeasured => if r = z ∨ r = w then .may else .never
  | _, .pll1pUnguarded | _, .breakPinMissesShortPulse | _, .noiseFlagWithOneBit
  | _, .awdOutResetByUnguarded | _, .deviceWriteLate => .may

/-- How each revision's profile is known. Every one is from ES0565 and RM0481 alone until a
validation record measures our board's revision, X. -/
def evidence : Revision → Evidence
  | _ => .manual

end Revision

/-- A machine that may be any revision: what a proof for every board uses. -/
def anyRevision : Profile Choice := Profile.unionAll (Revision.all.map Revision.profile)

theorem le_anyRevision (r : Revision) : r.profile.Le anyRevision :=
  Profile.le_unionAll (List.mem_map_of_mem (by cases r <;> decide))

end Stm32h5

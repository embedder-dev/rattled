module

public import Stm32h5.Desc.Model
public import Stm32h5.Proofs.Model.Power

/-! What `desc/model.json` says holds of the platform. `Model.accepts` says which claims the model
meets, from `Model.Gpio`, `Model.Rcc`, `Model.Usart`, `Model.Adc` and `Model.Power`; `Model.holds` proves that each one it accepts holds,
and `claims_hold` checks every claim of `Desc.claims` against it, so a wrong entry in
`model.json` fails the build. -/

@[expose] public section
namespace Stm32h5
open Chip Chip.Desc

namespace Model

def accepts (c : Claim) : Bool :=
  gpioAccepts c || rccAccepts c || usartAccepts c || adcAccepts c || powerAccepts c

theorem holds {c : Claim} (hc : accepts c) (p : Profile Choice) : c.Holds platform p := by
  simp only [accepts, Bool.or_eq_true] at hc
  rcases hc with (((hc | hc) | hc) | hc) | hc
  · exact gpio_holds hc p
  · exact rcc_holds hc p
  · exact usart_holds hc p
  · exact adc_holds hc p
  · exact power_holds hc p

/-- Every claim of `desc/model.json` holds on every profile. -/
theorem claims_hold : ∀ c ∈ Desc.claims, ∀ p, c.Holds platform p := by
  have h : Desc.claims.all accepts = true := by decide +kernel
  rw [List.all_eq_true] at h
  exact fun c hc p => holds (h c hc) p

end Model
end Stm32h5

import Chip.Proofs.Proved
import Stm32h5

/-! The build fails here if a statement of the STM32H5 library has no proof, uses an axiom beyond
Lean's standard three, replaces compiled code, or sits in a file that nothing imports. -/

run_cmd Chip.checkProved `Stm32h5

import Main
import Conjectures.Goldbach.LinnikTenSlabRangeGrh

/-!
# LinnikTenSlabRange, without a GRH hypothesis

`Conjectures.Goldbach.LinnikTenSlabRangeGrh` proves its statement **assuming** the half-plane form of the
Generalized Riemann Hypothesis for Dirichlet L-functions. The repository proves that hypothesis
unconditionally in `Main` (`LFunction_ne_zero_of_half_lt_re`), so it is discharged here.

Copyright (c) 2026 Goldbach research agents. Released under Apache 2.0.
-/

/-- The statement of `Conjectures.Goldbach.LinnikTenSlabRangeGrh` with the GRH hypothesis discharged. -/
theorem Conjectures.Goldbach.LinnikTenSlabRange :
    ∀ N : ℕ, 95 * 10 ^ 29 < N → N < 2 ^ 143 → Even N → (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin 10 → ℕ, N = p + q + ∑ i : Fin 10, 2 ^ (a i + 1)) :=
  Conjectures.Goldbach.LinnikTenSlabRangeGrh LFunction_ne_zero_of_half_lt_re

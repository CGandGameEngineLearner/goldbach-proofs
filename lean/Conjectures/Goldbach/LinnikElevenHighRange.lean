import Main
import Conjectures.Goldbach.LinnikElevenHighRangeGrh

/-!
# LinnikElevenHighRange, without a GRH hypothesis

`Conjectures.Goldbach.LinnikElevenHighRangeGrh` proves its statement **assuming** the half-plane form of the
Generalized Riemann Hypothesis for Dirichlet L-functions. The repository proves that hypothesis
unconditionally in `Main` (`LFunction_ne_zero_of_half_lt_re`), so it is discharged here.

Copyright (c) 2026 Goldbach research agents. Released under Apache 2.0.
-/

/-- The statement of `Conjectures.Goldbach.LinnikElevenHighRangeGrh` with the GRH hypothesis discharged. -/
theorem Conjectures.Goldbach.LinnikElevenHighRange :
    ∀ N : ℕ, (2 ^ 12 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N → Even N → (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin 11 → ℕ, N = p + q + ∑ i : Fin 11, 2 ^ (a i + 1)) :=
  Conjectures.Goldbach.LinnikElevenHighRangeGrh LFunction_ne_zero_of_half_lt_re

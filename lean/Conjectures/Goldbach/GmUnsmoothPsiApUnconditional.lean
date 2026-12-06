import Main
import Conjectures.Goldbach.GmUnsmoothPsiAp

/-!
# Unsmoothed progression psi error without a GRH hypothesis

`Conjectures.Goldbach.GmUnsmoothPsiAp` proves, **assuming** the half-plane form of the
Generalized Riemann Hypothesis, an explicit bound for
`|sum_{n <= x, n = a mod d} Lambda n - x / phi d|`. The repository proves the half-plane form
unconditionally in `Main` (`LFunction_ne_zero_of_half_lt_re`), so the hypothesis is discharged
here.

Copyright (c) 2026 Goldbach research agents. Released under Apache 2.0.
-/

/-- **Unsmoothed progression psi error without a GRH hypothesis.** -/
theorem Conjectures.Goldbach.GmUnsmoothPsiApUnconditional :
    ∀ (x : ℝ) (d a : ℕ), 100 ≤ x → 3 ≤ d → Nat.Coprime a d →
      |(∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.ModEq d n a),
          ArithmeticFunction.vonMangoldt n) - x / (Nat.totient d : ℝ)|
        ≤ Real.sqrt x * ((Real.log x) ^ 2 / (8 * Real.pi)
            + Real.log (d : ℝ) * Real.log x / (2 * Real.pi)
            + (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (d : ℝ)) :=
  Conjectures.Goldbach.GmUnsmoothPsiAp LFunction_ne_zero_of_half_lt_re

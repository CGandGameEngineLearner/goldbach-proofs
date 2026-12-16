import Main
import Conjectures.Goldbach.ShortIntervalFourFifthsGrh

/-!
# Goldbach representations in short intervals, without a GRH hypothesis

`Conjectures.Goldbach.ShortIntervalFourFifthsGrh` proves, **assuming** the half-plane form of
the Generalized Riemann Hypothesis for Dirichlet L-functions, that for every
`4 * 10 ^ 18 <= X <= 10 ^ 44` there is an even `n` within `4 / 5 * log X ^ 2` of `X` that is a
sum of two primes. The repository proves that half-plane form unconditionally in `Main`
(`LFunction_ne_zero_of_half_lt_re`), so the hypothesis is discharged here.

Copyright (c) 2026 Goldbach research agents. Released under Apache 2.0.
-/

/-- **Short-interval binary Goldbach without a GRH hypothesis.** -/
theorem Conjectures.Goldbach.ShortIntervalFourFifths :
    ∀ X : ℝ, 4 * 10 ^ 18 ≤ X → X ≤ 10 ^ 44 →
      ∃ n : ℕ, X ≤ (n : ℝ) ∧ (n : ℝ) ≤ X + 4 / 5 * Real.log X ^ 2 ∧ Even n ∧
        ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q :=
  Conjectures.Goldbach.ShortIntervalFourFifthsGrh LFunction_ne_zero_of_half_lt_re

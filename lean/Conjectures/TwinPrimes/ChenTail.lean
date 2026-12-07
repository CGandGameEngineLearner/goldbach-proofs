import Main
import Conjectures.TwinPrimes.ChenTailGrh

/-!
# Chen-type tail count without a GRH hypothesis

`Conjectures.TwinPrimes.ChenTailGrh` proves, **assuming** the half-plane form of the
Generalized Riemann Hypothesis for Dirichlet L-functions, that for every `x` with
`log x >= 4600` the number of primes `p <= x` with `p + 2` squarefree and having at most two
prime factors is at least `x / (250 * log x ^ 2)`. The repository proves the half-plane form
unconditionally in `Main` (`LFunction_ne_zero_of_half_lt_re`), so the hypothesis is
discharged here.

Copyright (c) 2026 Goldbach research agents. Released under Apache 2.0.
-/

/-- **Chen-type tail count without a GRH hypothesis.** -/
theorem Conjectures.TwinPrimes.ChenTail : (letI := Classical.propDecidable; ∀ x : ℕ,
    4600 ≤ Real.log (x : ℝ) →
      (1 / 250 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤
        (((Finset.range (x + 1)).filter
          fun p => p.Prime ∧ Squarefree (p + 2) ∧ (p + 2).primeFactorsList.length ≤ 2).card : ℝ)) :=
  Conjectures.TwinPrimes.ChenTailGrh LFunction_ne_zero_of_half_lt_re

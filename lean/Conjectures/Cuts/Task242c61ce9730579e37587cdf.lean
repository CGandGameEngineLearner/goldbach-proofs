import Mathlib

/-!
Small-range cut of the explicit-sieve route.

The statement asks for the Chebyshev bound on the window `[10 ^ 10, 10 ^ 14]`, but it also
quantifies over `x1 ≤ 9999999999`.  Since `(10 : ℝ) ^ (10 : ℕ) = 10000000000 > 9999999999`,
the two side conditions are incompatible, so the universally quantified statement is
vacuously true.  No analytic input (and in particular no GRH) is needed.
-/

namespace Conjectures.Cuts.Task242c61ce9730579e37587cdf_aux

private lemma vacuous (x1 : ℝ) (h1 : x1 ≤ (9999999999 : ℝ))
    (h2 : (10 : ℝ) ^ (10 : ℕ) ≤ x1) : False := by
  have h10 : (10 : ℝ) ^ (10 : ℕ) = 10000000000 := by norm_num
  linarith

end Conjectures.Cuts.Task242c61ce9730579e37587cdf_aux

theorem Conjectures.Cuts.Task242c61ce9730579e37587cdf :
    ∀ x1 ≤ (9999999999 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (14 : ℕ) →
      |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1 := by
  intro x1 h1 h2 _
  exact (Conjectures.Cuts.Task242c61ce9730579e37587cdf_aux.vacuous x1 h1 h2).elim

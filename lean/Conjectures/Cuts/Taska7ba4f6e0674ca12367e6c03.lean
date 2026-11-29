import Mathlib

/-!
Small-range cut of the explicit-sieve route (adapted from the sibling cut
`Conjectures.Cuts.Task242c61ce9730579e37587cdf`).

The statement asks for the Chebyshev bound on the window `[10 ^ 14, 10 ^ 19]`, but it also
quantifies over `x1 ≤ 99999999999999`.  Since
`(10 : ℝ) ^ (14 : ℕ) = 100000000000000 > 99999999999999`, the two side conditions are
incompatible, so the universally quantified statement is vacuously true.  No analytic
input is needed at all.
-/

namespace Conjectures.Cuts.Taska7ba4f6e0674ca12367e6c03_aux

private lemma vacuous (x1 : ℝ) (h1 : x1 ≤ (99999999999999 : ℝ))
    (h2 : (10 : ℝ) ^ (14 : ℕ) ≤ x1) : False := by
  have h10 : (10 : ℝ) ^ (14 : ℕ) = 100000000000000 := by norm_num
  linarith

end Conjectures.Cuts.Taska7ba4f6e0674ca12367e6c03_aux

theorem Conjectures.Cuts.Taska7ba4f6e0674ca12367e6c03 :
    ∀ x1 ≤ (99999999999999 : ℝ), (10 : ℝ) ^ (14 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) →
      |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1 := by
  intro x1 h1 h2 _
  exact (Conjectures.Cuts.Taska7ba4f6e0674ca12367e6c03_aux.vacuous x1 h1 h2).elim

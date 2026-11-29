import Mathlib

/-!
Cut premise 1/2 of L-goldbach-cut-a7ff7d974acc6deb66840bb2.

The hypothesis `0 ≤ Chebyshev.psi x1 - x1` already gives the lower bound: since
`0 ≤ √x1`, we have `-0.94 * √x1 ≤ 0`, hence `-0.94 * √x1 ≤ Chebyshev.psi x1 - x1`.
The range `10^9 ≤ x1 ≤ 2 * 10^9` is not needed for this direction.
-/

theorem Conjectures.Cuts.Taskdaca04320e5637434a877c91 :
    ∀ (x1 : ℝ), (10 : ℝ) ^ (9 : ℕ) ≤ x1 → x1 ≤ (2 : ℝ) * (10 : ℝ) ^ (9 : ℕ) →
      (0 : ℝ) ≤ Chebyshev.psi x1 - x1 → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1 := by
  intro x1 _ _ hpsi
  have hsqrt : (0 : ℝ) ≤ √x1 := Real.sqrt_nonneg x1
  linarith

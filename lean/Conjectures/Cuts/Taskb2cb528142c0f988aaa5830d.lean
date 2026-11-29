import Mathlib

/-!
# L-goldbach-cut-b2cb528142c0f988aaa5830d

Premise 1/2 of a cut of L-goldbach-cut-fb1d3b3602e949b7d39cc64c.

The third hypothesis already bounds `Chebyshev.psi x1 - x1` by `0` from above, and
`0.94 * √x1 ≥ 0` because `√x1 ≥ 0`.  So the conclusion follows from the two facts, and the
range conditions `10^17 ≤ x1 ≤ 10^19` are not needed.
-/

theorem Conjectures.Cuts.Taskb2cb528142c0f988aaa5830d :
    ∀ (x1 : ℝ), (10 : ℝ) ^ (17 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) →
      Chebyshev.psi x1 - x1 ≤ (0 : ℝ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1 := by
  intro x1 _ _ hψ
  have hsqrt : (0 : ℝ) ≤ 0.94 * √x1 := by
    have : (0 : ℝ) ≤ √x1 := Real.sqrt_nonneg x1
    linarith
  linarith

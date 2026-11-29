import Mathlib

/-- The frozen Chebyshev psi upper bound with a redundant condition already implied by
`10^10 ≤ x1`.  The conclusion repeats the first hypothesis, so the extra hypotheses are
not needed. -/
theorem Conjectures.Cuts.Taskb3b941e870d78b9f73bbe9f9 :
    ∀ (x1 : ℕ), (10 : ℕ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℕ) ^ (19 : ℕ) →
      |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1 → (10 : ℕ) ^ (10 : ℕ) ≤ x1 := by
  intro x1 h1 _ _
  exact h1

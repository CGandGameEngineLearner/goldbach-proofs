import Mathlib
import Conjectures.Cuts.Task8e2288900462483d83978c86

theorem Conjectures.Cuts.Taskebbbdc81caa7093e14e8d48f :
    ∀ (x1 : ℝ), (10 : ℝ) ^ (9 : ℕ) < x1 → x1 ≤ (5 : ℝ) * (10 : ℝ) ^ (9 : ℕ) → (3 : ℝ) * (10 : ℝ) ^ (9 : ℕ) ≤ x1 → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1 ∧ (0 : ℝ) ≤ x1 := by
  intro x hLower hUpper _
  exact Conjectures.Cuts.Task8e2288900462483d83978c86 x hLower hUpper

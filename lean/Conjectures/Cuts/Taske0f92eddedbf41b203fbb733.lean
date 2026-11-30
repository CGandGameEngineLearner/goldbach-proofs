import Mathlib
import Conjectures.Cuts.Taskf3745562e4d34741ef45b5dd

theorem Conjectures.Cuts.Taske0f92eddedbf41b203fbb733 :
    ∀ (x1 : ℝ), (2 : ℝ) * (10 : ℝ) ^ (9 : ℕ) ≤ x1 → x1 ≤ (3 : ℝ) * (10 : ℝ) ^ (9 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1 := by
  intro x hLower hUpper
  have hWider : (10 : ℝ) ^ (9 : ℕ) ≤ (2 : ℝ) * (10 : ℝ) ^ (9 : ℕ) := by norm_num
  exact Conjectures.Cuts.Taskf3745562e4d34741ef45b5dd x (hWider.trans hLower) hUpper

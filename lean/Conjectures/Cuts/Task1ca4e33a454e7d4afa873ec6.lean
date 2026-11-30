import Mathlib
import Conjectures.Cuts.Taskf3745562e4d34741ef45b5dd

theorem Conjectures.Cuts.Task1ca4e33a454e7d4afa873ec6 :
    ∀ (x1 : ℝ), (3 / 2 : ℝ) * (10 : ℝ) ^ (9 : ℕ) ≤ x1 → x1 ≤ (2 : ℝ) * (10 : ℝ) ^ (9 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1 := by
  intro x hLower hUpper
  have hStart : (10 : ℝ) ^ (9 : ℕ) ≤ (3 / 2 : ℝ) * (10 : ℝ) ^ (9 : ℕ) := by norm_num
  have hEnd : (2 : ℝ) * (10 : ℝ) ^ (9 : ℕ) ≤ (3 : ℝ) * (10 : ℝ) ^ (9 : ℕ) := by norm_num
  exact (abs_le.mp (Conjectures.Cuts.Taskf3745562e4d34741ef45b5dd x (hStart.trans hLower) (hUpper.trans hEnd))).2

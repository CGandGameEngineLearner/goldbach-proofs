import Mathlib
import Conjectures.Cuts.Taskf3745562e4d34741ef45b5dd

theorem Conjectures.Cuts.Taskea6fc129cb94919df19ccb93 :
    ∀ (x1 : ℝ), (10 : ℝ) ^ (9 : ℕ) ≤ x1 → x1 ≤ (2 : ℝ) * (10 : ℝ) ^ (9 : ℕ) → (3 / 2 : ℝ) * (10 : ℝ) ^ (9 : ℕ) ≤ x1 → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1 := by
  intro x hlo hhi _
  have hwide : x ≤ (3 : ℝ) * (10 : ℝ) ^ (9 : ℕ) := hhi.trans (by norm_num)
  exact (abs_le.mp (Conjectures.Cuts.Taskf3745562e4d34741ef45b5dd x hlo hwide)).1

import Mathlib
import Conjectures.Cuts.Taskd0712c4ca43248f8e8510a7f

theorem Conjectures.Cuts.Task09370bd9402420b8417d63e4 :
    ∀ (x1 : ℝ), (10 : ℝ) ^ (8 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (9 : ℕ) → (5 : ℝ) * (10 : ℝ) ^ (8 : ℕ) < x1 → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1 := by
  intro x hlo hhi _
  exact (abs_le.mp (Conjectures.Cuts.Taskd0712c4ca43248f8e8510a7f x hlo hhi)).2

import Mathlib
import Conjectures.Cuts.Task8e2288900462483d83978c86

theorem Conjectures.Cuts.Taskf8910e63b4de16ec99366be4 :
    ∀ (x1 : ℝ), (10 : ℝ) ^ (9 : ℕ) < x1 → x1 ≤ (5 : ℝ) * (10 : ℝ) ^ (9 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1 := by
  intro x hLower hUpper
  exact (Conjectures.Cuts.Task8e2288900462483d83978c86 x hLower hUpper).1

import Mathlib
import Conjectures.Cuts.Task7297637066adea8289a754b2

theorem Conjectures.Cuts.Taskdc6eb751d12903f66db0d99d :
    ∀ (x1 : ℝ), (10 : ℝ) ^ (6 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (8 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1 ∧ (10 : ℝ) ^ (6 : ℕ) ≤ x1 := by
  intro x hLower hUpper
  exact ⟨Conjectures.Cuts.Task7297637066adea8289a754b2 x hLower hUpper, hLower⟩

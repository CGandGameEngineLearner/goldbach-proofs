import Mathlib
import Conjectures.Cuts.Task7297637066adea8289a754b2

theorem Conjectures.Cuts.Task732c7de4d430495dae9e7b88 :
    ∀ (x1 : ℝ), (10 : ℝ) ^ (6 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (8 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1 ∧ (0 : ℝ) ≤ x1 := by
  intro x hlo hhi
  exact ⟨Conjectures.Cuts.Task7297637066adea8289a754b2 x hlo hhi, le_trans (by positivity) hlo⟩

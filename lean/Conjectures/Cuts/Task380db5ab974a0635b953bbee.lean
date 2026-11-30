import Mathlib
import Conjectures.Cuts.Task7297637066adea8289a754b2

theorem Conjectures.Cuts.Task380db5ab974a0635b953bbee :
    ∀ (x1 : ℝ), (10 : ℝ) ^ (6 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (8 : ℕ) → (10 : ℝ) ^ (7 : ℕ) ≤ x1 → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1 := by
  intro x hLower hUpper _
  exact (abs_le.mp (Conjectures.Cuts.Task7297637066adea8289a754b2 x hLower hUpper)).1

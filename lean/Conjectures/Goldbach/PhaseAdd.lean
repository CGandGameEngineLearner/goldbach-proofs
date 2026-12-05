import Mathlib

theorem Conjectures.Goldbach.PhaseAdd :
    (let E := fun x : ℝ => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
      ∀ s t, E (s + t) = E s * E t) := by
  dsimp only
  intro s t
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

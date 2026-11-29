import Mathlib

theorem Conjectures.Goldbach.EulerLossUnitDisc :
    ∀ z : ℂ, ‖z‖ < 1 → 1 - z ≠ 0 := by
  intro z hz h
  have h1 : (1 : ℂ) = z := sub_eq_zero.mp h
  rw [← h1] at hz
  norm_num at hz

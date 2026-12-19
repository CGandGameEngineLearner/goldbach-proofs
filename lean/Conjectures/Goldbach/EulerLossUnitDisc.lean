import Mathlib

theorem Conjectures.Goldbach.EulerLossUnitDisc :
    ∀ z : ℂ, ‖z‖<1 → 1-z≠0 := by
  intro z hz h
  have hz1 : z = 1 := (sub_eq_zero.mp h).symm
  rw [hz1] at hz
  norm_num at hz

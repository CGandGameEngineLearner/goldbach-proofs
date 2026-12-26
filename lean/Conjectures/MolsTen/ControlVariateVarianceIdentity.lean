import Mathlib

theorem Conjectures.MolsTen.ControlVariateVarianceIdentity : ∀ (vx vy cov c : ℝ), 0 < vy → vx - 2 * c * cov + c ^ 2 * vy = (vx - cov ^ 2 / vy) + vy * (c - cov / vy) ^ 2 ∧ vx - cov ^ 2 / vy ≤ vx - 2 * c * cov + c ^ 2 * vy := by
  intro vx vy cov c hvy
  have hid : vx - 2 * c * cov + c ^ 2 * vy
      = (vx - cov ^ 2 / vy) + vy * (c - cov / vy) ^ 2 := by
    field_simp
    ring
  refine ⟨hid, ?_⟩
  rw [hid]
  have h := mul_nonneg (le_of_lt hvy) (sq_nonneg (c - cov / vy))
  linarith

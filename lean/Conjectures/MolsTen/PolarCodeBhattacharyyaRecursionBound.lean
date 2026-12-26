import Mathlib

theorem Conjectures.MolsTen.PolarCodeBhattacharyyaRecursionBound : (∀ z : ℝ, 0 ≤ z → z ≤ 1 → z ^ 2 ≤ z ∧ z ≤ 2 * z - z ^ 2 ∧ 2 * z - z ^ 2 ≤ 1 ∧ (2 * z - z ^ 2) + z ^ 2 = 2 * z) := by
  intro z h k
  have b := mul_nonneg h (sub_nonneg.mpr k)
  exact ⟨by nlinarith, by nlinarith, by nlinarith [sq_nonneg (1-z)], by ring⟩

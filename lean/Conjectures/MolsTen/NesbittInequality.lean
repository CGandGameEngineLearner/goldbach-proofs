import Mathlib

theorem Conjectures.MolsTen.NesbittInequality : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → 3 / 2 ≤ a / (b + c) + b / (c + a) + c / (a + b) := by
  intro a b c ha hb hc
  have hab : a + b ≠ 0 := ne_of_gt (by positivity)
  have hbc : b + c ≠ 0 := ne_of_gt (by positivity)
  have hca : c + a ≠ 0 := ne_of_gt (by positivity)
  have hnum : 0 ≤ (a - b) ^ 2 * (a + b) + (b - c) ^ 2 * (b + c) + (c - a) ^ 2 * (c + a) := by
    positivity
  have hden : (0 : ℝ) < 2 * (a + b) * (b + c) * (c + a) := by positivity
  have heq : a / (b + c) + b / (c + a) + c / (a + b) - 3 / 2 =
      ((a - b) ^ 2 * (a + b) + (b - c) ^ 2 * (b + c) + (c - a) ^ 2 * (c + a)) /
        (2 * (a + b) * (b + c) * (c + a)) := by
    field_simp
    ring
  have hfrac := div_nonneg hnum hden.le
  linarith [heq ▸ hfrac]

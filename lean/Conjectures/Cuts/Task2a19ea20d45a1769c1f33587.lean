import Mathlib

/-!
Monotonicity cut: for `x1 > 0` and `x3 ≥ 2`, the exponent `4/7 + x1` is positive and the
base `⌊x3 / 2⌋₊ + 1` is at most `x3`, so the real power is monotone in the base.

The only arithmetic input is `x3 / 2 + 1 ≤ x3` for `x3 ≥ 2` in `ℕ`.
-/

namespace Conjectures.Cuts.Task2a19ea20d45a1769c1f33587_aux

/-- For `x3 ≥ 2`, the half (rounded down) plus one is at most `x3`. -/
lemma half_add_one_le (x3 : ℕ) (h : (2 : ℕ) ≤ x3) : x3 / (2 : ℕ) + 1 ≤ x3 := by
  omega

end Conjectures.Cuts.Task2a19ea20d45a1769c1f33587_aux

theorem Conjectures.Cuts.Task2a19ea20d45a1769c1f33587 :
    ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 : ℕ), (2 : ℕ) ≤ x3 →
      (↑(x3 / (2 : ℕ)) + (1 : ℝ)) ^ ((4 / 7 : ℝ) + x1) ≤ ↑x3 ^ ((4 / 7 : ℝ) + x1) := by
  intro x1 hx1 x3 hx3
  have hnat : x3 / (2 : ℕ) + 1 ≤ x3 :=
    Conjectures.Cuts.Task2a19ea20d45a1769c1f33587_aux.half_add_one_le x3 hx3
  have hbase : (↑(x3 / (2 : ℕ)) + (1 : ℝ)) ≤ (x3 : ℝ) := by exact_mod_cast hnat
  have hnonneg : (0 : ℝ) ≤ ↑(x3 / (2 : ℕ)) + (1 : ℝ) := by positivity
  have hexp : (0 : ℝ) ≤ (4 / 7 : ℝ) + x1 := by linarith
  exact Real.rpow_le_rpow hnonneg hbase hexp

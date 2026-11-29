import Mathlib

theorem Conjectures.Cuts.Task53923dbd00b7ecaa3d598acf :
    ∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → ∀ (x3 : ℝ), (0 : ℝ) < x3 →
      (↑x1 : ℝ) ^ (x3 / (2 : ℝ)) ≤ (↑x1 : ℝ) ^ x3 := by
  intro x1 hx1 x3 hx3
  have hbase : (1 : ℝ) ≤ (x1 : ℝ) := by
    exact_mod_cast (le_trans (by decide : (1 : ℕ) ≤ 2) hx1)
  exact Real.rpow_le_rpow_of_exponent_le hbase (by linarith)

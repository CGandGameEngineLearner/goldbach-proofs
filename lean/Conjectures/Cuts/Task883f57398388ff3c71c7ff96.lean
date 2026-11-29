import Mathlib

/-!
小范围 L-goldbach-cut-883f57398388ff3c71c7ff96。

量词与前提：x1 是任意实数，同时要求 x1 ≤ 999999 与 10^6 ≤ x1。
由于 (10 : ℝ) ^ (6 : ℕ) = 1000000 > 999999，这两个前提互不相容，
所以量词范围为空，结论对每个满足前提的 x1 平凡成立（空真）。
没有用到任何 ψ 的估计，也没有额外假设。
-/

theorem Conjectures.Cuts.Task883f57398388ff3c71c7ff96 :
    ∀ x1 ≤ (999999 : ℝ), (10 : ℝ) ^ (6 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (10 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1 := by
  intro x1 h1 h2 h3
  have h : (10 : ℝ) ^ (6 : ℕ) = 1000000 := by norm_num
  linarith

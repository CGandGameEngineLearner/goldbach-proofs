import Mathlib
import Conjectures.Cuts.Taskd0712c4ca43248f8e8510a7f

/-- `[1e8, 1e9]` 且 `x ≥ 5e8` 上的双侧界并带 `0 ≤ x`：由
`Taskd0712c4ca43248f8e8510a7f` 一行推出。 -/
theorem Conjectures.Cuts.Task01acbe73bdb92d68cf480112 :
    ∀ (x1 : ℝ), (10 : ℝ) ^ (8 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (9 : ℕ) →
      (5 : ℝ) * (10 : ℝ) ^ (8 : ℕ) ≤ x1 →
        |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1 ∧ (0 : ℝ) ≤ x1 := by
  intro x1 h1 h2 h3
  exact ⟨Conjectures.Cuts.Taskd0712c4ca43248f8e8510a7f x1 h1 h2, by linarith⟩

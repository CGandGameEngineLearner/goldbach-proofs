import Mathlib
import Conjectures.Cuts.Taskd0712c4ca43248f8e8510a7f

/-- `(1e8, 5e8]` 且 `x ≥ 3e8` 上的上界一侧并带 `0 ≤ x`：由
`Taskd0712c4ca43248f8e8510a7f` 一行推出。 -/
theorem Conjectures.Cuts.Task085527c7770a14560f6aaade :
    ∀ (x1 : ℝ), (10 : ℝ) ^ (8 : ℕ) < x1 → x1 ≤ (5 : ℝ) * (10 : ℝ) ^ (8 : ℕ) →
      (0 : ℝ) ≤ x1 → (3 : ℝ) * (10 : ℝ) ^ (8 : ℕ) ≤ x1 →
        Chebyshev.psi x1 - x1 ≤ 0.94 * √x1 ∧ (0 : ℝ) ≤ x1 := by
  intro x1 h1 h2 h3 h4
  have h := Conjectures.Cuts.Taskd0712c4ca43248f8e8510a7f x1 (by linarith) (by linarith)
  exact ⟨(le_abs_self (Chebyshev.psi x1 - x1)).trans h, by linarith⟩

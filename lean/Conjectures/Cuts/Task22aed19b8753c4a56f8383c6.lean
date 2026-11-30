import Mathlib
import Conjectures.Cuts.Taskd0712c4ca43248f8e8510a7f

/-- `(1e8, 5e8]` 上的上界一侧并带 `0 ≤ x`：由 `Taskd0712c4ca43248f8e8510a7f`
（`[1e8, 1e9]` 上 `|ψx − x| ≤ 0.94√x`）一行推出。 -/
theorem Conjectures.Cuts.Task22aed19b8753c4a56f8383c6 :
    ∀ (x1 : ℝ), (10 : ℝ) ^ (8 : ℕ) < x1 → x1 ≤ (5 : ℝ) * (10 : ℝ) ^ (8 : ℕ) →
      Chebyshev.psi x1 - x1 ≤ 0.94 * √x1 ∧ (0 : ℝ) ≤ x1 := by
  intro x1 h1 h2
  have h := Conjectures.Cuts.Taskd0712c4ca43248f8e8510a7f x1 (by linarith) (by linarith)
  exact ⟨(le_abs_self (Chebyshev.psi x1 - x1)).trans h, by linarith⟩

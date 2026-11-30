import Mathlib
import Conjectures.Cuts.Taskd0712c4ca43248f8e8510a7f

/-- `(3e8, 1e9]` 上的上界一侧：由 `Taskd0712c4ca43248f8e8510a7f`
（`[1e8, 1e9]` 上 `|ψx − x| ≤ 0.94√x`）一行推出。 -/
theorem Conjectures.Cuts.Task314e108f7bbc0dafaf52ac79 :
    ∀ (x1 : ℝ), (3 : ℝ) * (10 : ℝ) ^ (8 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (9 : ℕ) →
      |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1 := by
  intro x1 h1 h2
  exact Conjectures.Cuts.Taskd0712c4ca43248f8e8510a7f x1 (by linarith) h2

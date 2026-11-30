import Mathlib
import Conjectures.Cuts.Taskd0712c4ca43248f8e8510a7f
import Conjectures.Cuts.Task670f9d4e3ff2b80ff35d23ed

open Conjectures.Cuts

theorem Conjectures.Cuts.Taskeaf99cda31efb641d9a1abb4 :
    ∀ (x1 : ℝ), (10 : ℝ) ^ (8 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (10 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1 ∧ (10 : ℝ) ^ (8 : ℕ) ≤ x1 := by
  intro x h8 h10
  refine ⟨?_, h8⟩
  rcases lt_or_ge x ((10 : ℝ) ^ (9 : ℕ)) with h9x | h9x
  · exact Taskd0712c4ca43248f8e8510a7f x h8 (by linarith)
  · exact Task670f9d4e3ff2b80ff35d23ed x h9x h10

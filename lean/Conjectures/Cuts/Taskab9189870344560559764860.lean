import Mathlib
import Conjectures.Cuts.Task7297637066adea8289a754b2
import Conjectures.Cuts.Taskd0712c4ca43248f8e8510a7f
import Conjectures.Cuts.Task670f9d4e3ff2b80ff35d23ed

open Conjectures.Cuts

theorem Conjectures.Cuts.Taskab9189870344560559764860 :
    ∀ (x1 : ℝ), (10 : ℝ) ^ (6 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (10 : ℕ) → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1 ∧ (10 : ℝ) ^ (6 : ℕ) ≤ x1 := by
  intro x h6 h10
  refine ⟨?_, h6⟩
  rcases lt_or_ge x ((10 : ℝ) ^ (8 : ℕ)) with h8x | h8x
  · exact (abs_le.mp (Task7297637066adea8289a754b2 x h6 (by linarith))).1
  · rcases lt_or_ge x ((10 : ℝ) ^ (9 : ℕ)) with h9x | h9x
    · exact (abs_le.mp (Taskd0712c4ca43248f8e8510a7f x h8x (by linarith))).1
    · exact (abs_le.mp (Task670f9d4e3ff2b80ff35d23ed x h9x h10)).1

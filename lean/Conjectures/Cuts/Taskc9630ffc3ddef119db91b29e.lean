import Mathlib

/-!
# L-goldbach-cut-c9630ffc3ddef119db91b29e

Existence of two positive real constants `B` and `C` (the formal statement is the bare
existential `∃ x1 x2 : ℝ, 0 < x1 ∧ 0 < x2`).  Witnessed by `B = C = 1`.
-/

theorem Conjectures.Cuts.Taskc9630ffc3ddef119db91b29e :
    ∃ (x1 : ℝ) (x2 : ℝ), (0 : ℝ) < x1 ∧ (0 : ℝ) < x2 :=
  ⟨1, 1, by norm_num, by norm_num⟩

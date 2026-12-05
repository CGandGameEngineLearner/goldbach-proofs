import Mathlib
import Conjectures.Cuts.Task69bf9ed2e4d2814782b983b3
import Conjectures.Cuts.Taskce118ba595c8acdefcfb4802
import Conjectures.Cuts.Cut7494ac699ba5e87cafc5cfcb

theorem Conjectures.Cuts.Task6a9f17c7684bbd0ea37dee19 : (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Odd x1 → ¬Nat.Prime x1 → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → (10 : ℕ) ^ (13 : ℕ) < x3 ∨ (100 : ℕ) < x1 → |∑ x12 ∈ Finset.range (x3 + (1 : ℕ)) with x12 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x12 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((3360 : ℝ) * Real.log ↑x3)) := by
  exact Conjectures.Cuts.Cut7494ac699ba5e87cafc5cfcb Conjectures.Cuts.Task69bf9ed2e4d2814782b983b3 Conjectures.Cuts.Taskce118ba595c8acdefcfb4802

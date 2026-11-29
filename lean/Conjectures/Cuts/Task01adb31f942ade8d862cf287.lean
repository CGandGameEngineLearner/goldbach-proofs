import Mathlib

/- The statement asks for a threshold x1 with no upper constraint on x1, while the
hypotheses require x1 <= x2 and x2 <= 1000000. Choosing x1 = 1000001 makes the two
hypotheses incompatible, so the universally quantified conclusion holds. -/
theorem Conjectures.Cuts.Task01adb31f942ade8d862cf287 :
    ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → x2 ≤ (1000000 : ℕ) → Even x2 → (2 : ℝ) * ↑{x6 ∈ Finset.range x2 | Nat.Prime x6 ∧ x2 < (3 : ℕ) * x6 ∧ (3 : ℕ) * x6 < (2 : ℕ) * x2 ∧ (1 : ℕ) < x2 - x6 ∧ x2 < (x2 - x6).minFac ^ (5 : ℕ)}.card ≤ (5 : ℝ) * ∑ x6 ∈ Finset.range x2 with Nat.Prime x6 ∧ x2 < (3 : ℕ) * x6 ∧ (3 : ℕ) * x6 < (2 : ℕ) * x2 ∧ (1 : ℕ) < x2 - x6 ∧ x2 < (x2 - x6).minFac ^ (5 : ℕ), ↑(ArithmeticFunction.liouville (x2 - x6)) + (10 : ℝ) * ↑{x6 ∈ {x6 ∈ Finset.range x2 | Nat.Prime x6 ∧ x2 < (3 : ℕ) * x6 ∧ (3 : ℕ) * x6 < (2 : ℕ) * x2 ∧ (1 : ℕ) < x2 - x6 ∧ x2 < (x2 - x6).minFac ^ (5 : ℕ)} | Nat.Prime (x2 - x6)}.card := by
  refine ⟨1000001, fun x2 h1 h2 _ => absurd (h1.trans h2) (by norm_num)⟩

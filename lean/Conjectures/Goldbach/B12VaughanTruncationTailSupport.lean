import Mathlib
open Finset
set_option maxHeartbeats 1600000 in

theorem Conjectures.Goldbach.B12VaughanTruncationTailSupport : (let trunc : ArithmeticFunction ℝ → ℕ → ArithmeticFunction ℝ := fun f D =>
  ⟨fun k => if k ≤ D then f k else 0, by simp⟩
∀ (f : ArithmeticFunction ℝ) (D k : ℕ),
  ((f - trunc f D) k) = if k ≤ D then 0 else f k) := by
  intro trunc f D k
  change f k - (if k ≤ D then f k else 0) = _
  split <;> simp

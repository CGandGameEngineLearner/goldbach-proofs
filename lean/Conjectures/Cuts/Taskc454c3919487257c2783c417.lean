import Mathlib

/-- Finite verification range: for every bound `B ≤ 1000000` there are primes `p < q` with
`q ≤ p + 4`.  A single twin pair above the range is a common witness for all bounds. -/
theorem Conjectures.Cuts.Taskc454c3919487257c2783c417 :
    ∀ x1 ≤ (1000000 : ℕ), ∃ (x3 : ℕ) (x4 : ℕ), x1 < x3 ∧ x3 < x4 ∧ x4 ≤ x3 + (4 : ℕ) ∧ Nat.Prime x3 ∧ Nat.Prime x4 := by
  intro x1 hx1
  refine ⟨1000037, 1000039, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega
  · norm_num
  · norm_num

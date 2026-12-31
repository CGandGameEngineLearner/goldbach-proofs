import Mathlib
open Finset
set_option maxHeartbeats 1600000 in

theorem Conjectures.Goldbach.BinaryShiftBandPrimePairIndicator : (∀ m : ℕ,
  (∑ p ∈ (Finset.range (m + 1)).filter (fun p => m ≤ 3 * p ∧ 3 * p ≤ 2 * m),
      (if Nat.Prime p then Real.log (p : ℝ) else 0) *
        (if Nat.Prime (m - p) then Real.log ((m - p : ℕ) : ℝ) else 0)) =
    ∑ p ∈ Finset.range (m + 1),
      if m ≤ 3 * p ∧ 3 * p ≤ 2 * m ∧ Nat.Prime p ∧ Nat.Prime (m - p) then
        Real.log (p : ℝ) * Real.log ((m - p : ℕ) : ℝ)
      else 0) := by
  intro m
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro p _
  split_ifs <;> simp_all <;> tauto

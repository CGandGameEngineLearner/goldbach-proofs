import Mathlib

theorem Conjectures.Goldbach.RoughMobiusPrefixMinfacSplit : (∀ N y q a z : ℕ,
  (∑ p ∈ ((Finset.range N).filter Nat.Prime).filter (fun p => p ≤ y ∧ p % q = a),
      (ArithmeticFunction.moebius (N - p) : ℝ)) =
    (∑ p ∈ ((Finset.range N).filter Nat.Prime).filter
        (fun p => p ≤ y ∧ p % q = a ∧ z < (N - p).minFac),
        (ArithmeticFunction.moebius (N - p) : ℝ)) +
      (∑ p ∈ ((Finset.range N).filter Nat.Prime).filter
          (fun p => p ≤ y ∧ p % q = a ∧ (N - p).minFac ≤ z),
          (ArithmeticFunction.moebius (N - p) : ℝ))) := by
  intro N y q a z
  have e1 : ((Finset.range N).filter Nat.Prime).filter
        (fun p => p ≤ y ∧ p % q = a ∧ z < (N - p).minFac) =
      (((Finset.range N).filter Nat.Prime).filter (fun p => p ≤ y ∧ p % q = a)).filter
        (fun p => z < (N - p).minFac) := by
    ext p
    simp only [Finset.mem_filter]
    tauto
  have e2 : ((Finset.range N).filter Nat.Prime).filter
        (fun p => p ≤ y ∧ p % q = a ∧ (N - p).minFac ≤ z) =
      (((Finset.range N).filter Nat.Prime).filter (fun p => p ≤ y ∧ p % q = a)).filter
        (fun p => ¬ z < (N - p).minFac) := by
    ext p
    simp only [Finset.mem_filter, not_lt]
    tauto
  rw [e1, e2]
  exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm

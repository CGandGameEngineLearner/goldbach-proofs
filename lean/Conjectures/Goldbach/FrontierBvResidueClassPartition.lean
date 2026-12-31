import Mathlib


theorem Conjectures.Goldbach.FrontierBvResidueClassPartition : (∀ (X q : ℕ), 0 < q →
  (∑ a ∈ Finset.range q,
      ∑ k ∈ (Finset.Icc 1 X).filter (fun k => k % q = a % q),
        ArithmeticFunction.vonMangoldt k) =
    ∑ k ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt k) := by
  intro X q hq
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single_of_mem (k % q) (Finset.mem_range.mpr (Nat.mod_lt _ hq))]
  · simp
  · intro a ha hne
    rw [Nat.mod_eq_of_lt (Finset.mem_range.mp ha), if_neg (Ne.symm hne)]

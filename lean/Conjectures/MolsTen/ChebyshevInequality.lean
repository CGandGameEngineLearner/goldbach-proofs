import Mathlib

theorem Conjectures.MolsTen.ChebyshevInequality : ∀ (n : ℕ) (x : Fin n → ℝ) (t : ℝ), 0 < t → ((Finset.univ.filter fun i => t ≤ |x i|).card : ℝ) * t ^ 2 ≤ ∑ i, x i ^ 2 := by
  intro n x t ht
  calc ((Finset.univ.filter fun i => t ≤ |x i|).card : ℝ) * t ^ 2
      = ∑ _i ∈ Finset.univ.filter (fun i => t ≤ |x i|), t ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i => t ≤ |x i|), x i ^ 2 := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hle := (Finset.mem_filter.mp hi).2
        nlinarith [mul_nonneg (sub_nonneg.mpr hle) (show (0 : ℝ) ≤ |x i| + t by positivity),
          sq_abs (x i)]
    _ ≤ ∑ i, x i ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun i _ _ => sq_nonneg _

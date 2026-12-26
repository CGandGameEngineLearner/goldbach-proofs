import Mathlib

theorem Conjectures.MolsTen.AdaboostTrainingErrorProductBound : ∀ (n T : ℕ) (F : ℕ → Fin n → ℝ) (Z : ℕ → ℝ), (∀ t, 0 ≤ Z t) → (∀ i, F 0 i = 0) → (∀ t, ∑ i, Real.exp (-F (t + 1) i) ≤ Z t * ∑ i, Real.exp (-F t i)) → ((Finset.univ.filter (fun i => F T i ≤ 0)).card : ℝ) ≤ (n : ℝ) * ∏ t ∈ Finset.range T, Z t := by
  intro n T F Z hZ hF0 hstep
  have hpot : ∀ T, ∑ i, Real.exp (-F T i)
      ≤ (n : ℝ) * ∏ t ∈ Finset.range T, Z t := by
    intro T
    induction T with
    | zero =>
      simp [hF0]
    | succ T ih =>
      calc ∑ i, Real.exp (-F (T + 1) i)
          ≤ Z T * ∑ i, Real.exp (-F T i) := hstep T
        _ ≤ Z T * ((n : ℝ) * ∏ t ∈ Finset.range T, Z t) :=
            mul_le_mul_of_nonneg_left ih (hZ T)
        _ = (n : ℝ) * ∏ t ∈ Finset.range (T + 1), Z t := by
            rw [Finset.prod_range_succ]
            ring
  have hcard : ((Finset.univ.filter (fun i => F T i ≤ 0)).card : ℝ)
      ≤ ∑ i, Real.exp (-F T i) := by
    calc ((Finset.univ.filter (fun i => F T i ≤ 0)).card : ℝ)
        = ∑ _i ∈ Finset.univ.filter (fun i => F T i ≤ 0), (1 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i => F T i ≤ 0),
            Real.exp (-F T i) := by
          apply Finset.sum_le_sum
          intro i hi
          have hi' : F T i ≤ 0 := (Finset.mem_filter.mp hi).2
          calc (1 : ℝ) = Real.exp 0 := by simp
            _ ≤ Real.exp (-F T i) :=
                Real.exp_le_exp.mpr (neg_nonneg.mpr hi')
      _ ≤ ∑ i, Real.exp (-F T i) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun i _ _ => (Real.exp_pos _).le
  exact le_trans hcard (hpot T)

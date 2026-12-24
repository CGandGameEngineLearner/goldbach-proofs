import Mathlib

theorem Conjectures.Goldbach.Cond2RadiusDefect : (∀ (I H : Type) [Fintype I] [DecidableEq I] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x : I → H) (w d : I → ℝ) (s : Finset I),
  (∑ i, w i) = 1 → (∀ i, i ∉ s → w i = 0) → (∀ i ∈ s, 0 < d i) →
    let t := ∑ i ∈ s, (d i)⁻¹
    let v := (∑ i, w i * (‖x i‖^2 - d i)) - ‖∑ i, w i • x i‖^2
    let g := ∑ i, ∑ j ∈ Finset.univ.erase i,
      w i * w j * (d i + d j - ‖x i - x j‖^2)
    v + t⁻¹ + (∑ i ∈ s, d i * (w i - t⁻¹ * (d i)⁻¹)^2) + g / 2 = 0) := by
  intro I H _ _ _ _ x w d s hw_sum hw_supp hd_pos t v g
  have hw_sum_s : ∑ i ∈ s, w i = 1 := by
    rw [← hw_sum]
    apply Finset.sum_subset (Finset.subset_univ s)
    intro i _ hi
    exact hw_supp i hi
  have hs_ne : s.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hw_sum_s
    norm_num at hw_sum_s
  have ht_pos : 0 < t := by
    dsimp only [t]
    exact Finset.sum_pos (fun i hi => inv_pos.mpr (hd_pos i hi)) hs_ne
  have ht_ne : t ≠ 0 := ne_of_gt ht_pos
  have hwd_sum : ∑ i, w i ^ 2 * d i = ∑ i ∈ s, d i * w i ^ 2 := by
    calc ∑ i, w i ^ 2 * d i
        = ∑ i ∈ s, w i ^ 2 * d i := by
            symm
            apply Finset.sum_subset (Finset.subset_univ s)
            intro i _ hi
            rw [hw_supp i hi]
            ring
      _ = ∑ i ∈ s, d i * w i ^ 2 := by
            apply Finset.sum_congr rfl
            intro i _
            ring
  have hnorm_sq_sum : ‖∑ i, w i • x i‖ ^ 2 = ∑ i, ∑ j, w i * w j * inner ℝ (x i) (x j) := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    apply Finset.sum_congr rfl
    intro i _
    rw [inner_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  have hfull_sum : ∑ i, ∑ j, w i * w j * (d i + d j - ‖x i - x j‖ ^ 2) = -2 * v := by
    have hexp : ∀ i j : I,
        w i * w j * (d i + d j - ‖x i - x j‖ ^ 2) =
          w j * (w i * (d i - ‖x i‖ ^ 2)) +
          w i * (w j * (d j - ‖x j‖ ^ 2)) +
          2 * (w i * w j * inner ℝ (x i) (x j)) := by
      intro i j
      rw [norm_sub_sq_real (x i) (x j)]
      ring
    calc ∑ i, ∑ j, w i * w j * (d i + d j - ‖x i - x j‖ ^ 2)
        = ∑ i, ∑ j, (w j * (w i * (d i - ‖x i‖ ^ 2)) +
            w i * (w j * (d j - ‖x j‖ ^ 2)) +
            2 * (w i * w j * inner ℝ (x i) (x j))) := by
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro j _
            exact hexp i j
      _ = (∑ i, ∑ j, w j * (w i * (d i - ‖x i‖ ^ 2))) +
          (∑ i, ∑ j, w i * (w j * (d j - ‖x j‖ ^ 2))) +
          2 * (∑ i, ∑ j, w i * w j * inner ℝ (x i) (x j)) := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (∑ i, (∑ j, w j) * (w i * (d i - ‖x i‖ ^ 2))) +
          (∑ i, w i * (∑ j, w j * (d j - ‖x j‖ ^ 2))) +
          2 * ‖∑ i, w i • x i‖ ^ 2 := by
            rw [hnorm_sq_sum]
            congr 1
            congr 1
            · apply Finset.sum_congr rfl
              intro i _
              rw [Finset.sum_mul]
            · apply Finset.sum_congr rfl
              intro i _
              rw [Finset.mul_sum]
      _ = (∑ i, w i * (d i - ‖x i‖ ^ 2)) +
          (∑ j, w j * (d j - ‖x j‖ ^ 2)) +
          2 * ‖∑ i, w i • x i‖ ^ 2 := by
            rw [hw_sum, ← Finset.sum_mul, hw_sum, one_mul]
            congr 1
            congr 1
            apply Finset.sum_congr rfl
            intro i _
            rw [one_mul]
      _ = -2 * v := by
            dsimp only [v]
            have hneg : ∑ i, w i * (d i - ‖x i‖ ^ 2) = -(∑ i, w i * (‖x i‖ ^ 2 - d i)) := by
              rw [← Finset.sum_neg_distrib]
              apply Finset.sum_congr rfl
              intro i _
              ring
            rw [hneg]
            ring
  have hg_eq : g = -2 * v - 2 * ∑ i ∈ s, d i * w i ^ 2 := by
    have hsplit : ∑ i, ∑ j, w i * w j * (d i + d j - ‖x i - x j‖ ^ 2) =
        2 * (∑ i, w i ^ 2 * d i) + g := by
      dsimp only [g]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have hadd := (Finset.add_sum_erase Finset.univ
        (fun j => w i * w j * (d i + d j - ‖x i - x j‖ ^ 2))
        (Finset.mem_univ i)).symm
      rw [hadd, sub_self, norm_zero, sq, mul_zero, sub_zero]
      congr 1
      ring
    linarith [hfull_sum, hsplit, hwd_sum]
  have hsq_eq : ∑ i ∈ s, d i * (w i - t⁻¹ * (d i)⁻¹) ^ 2 =
      (∑ i ∈ s, d i * w i ^ 2) - t⁻¹ := by
    have hexp : ∀ i ∈ s,
        d i * (w i - t⁻¹ * (d i)⁻¹) ^ 2 =
          d i * w i ^ 2 - 2 * t⁻¹ * w i + t⁻¹ ^ 2 * (d i)⁻¹ := by
      intro i hi
      have hd_ne : d i ≠ 0 := ne_of_gt (hd_pos i hi)
      field_simp [hd_ne]
      ring
    calc ∑ i ∈ s, d i * (w i - t⁻¹ * (d i)⁻¹) ^ 2
        = ∑ i ∈ s, (d i * w i ^ 2 - 2 * t⁻¹ * w i + t⁻¹ ^ 2 * (d i)⁻¹) := by
            apply Finset.sum_congr rfl
            exact hexp
      _ = (∑ i ∈ s, d i * w i ^ 2) - 2 * t⁻¹ * (∑ i ∈ s, w i) + t⁻¹ ^ 2 * (∑ i ∈ s, (d i)⁻¹) := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = (∑ i ∈ s, d i * w i ^ 2) - 2 * t⁻¹ * 1 + t⁻¹ ^ 2 * t := by
            rw [hw_sum_s]
      _ = (∑ i ∈ s, d i * w i ^ 2) - t⁻¹ := by
            have hinv : t⁻¹ ^ 2 * t = t⁻¹ := by
              rw [sq, mul_assoc, inv_mul_cancel₀ ht_ne, mul_one]
            linarith
  linarith [hg_eq, hsq_eq]

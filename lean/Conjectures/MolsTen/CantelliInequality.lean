import Mathlib

theorem Conjectures.MolsTen.CantelliInequality : ∀ (n : ℕ) (x : Fin n → ℝ) (μ t : ℝ), 0 < t → ∑ i, (x i - μ) = 0 → ((Finset.univ.filter (fun i => t ≤ x i - μ)).card : ℝ) * ((∑ i, (x i - μ) ^ 2) + n * t ^ 2) ≤ n * ∑ i, (x i - μ) ^ 2 := by
  intro n x μ t ht hmean
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  set S := ∑ i, (x i - μ) ^ 2 with hSdef
  set E := Finset.univ.filter (fun i => t ≤ x i - μ) with hEdef
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set lam := S / ((n : ℝ) * t) with hlamdef
  have hlam : 0 ≤ lam := div_nonneg hS (mul_nonneg hnR.le ht.le)
  have hcard : (E.card : ℝ) * (t + lam) ^ 2 ≤ S + n * lam ^ 2 := by
    calc (E.card : ℝ) * (t + lam) ^ 2
        = ∑ _i ∈ E, (t + lam) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ E, (x i - μ + lam) ^ 2 := by
          apply Finset.sum_le_sum
          intro i hi
          have hiE : t ≤ x i - μ := (Finset.mem_filter.mp hi).2
          apply pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ t + lam)
          linarith
      _ ≤ ∑ i, (x i - μ + lam) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun i _ _ => sq_nonneg _
      _ = S + n * lam ^ 2 := by
          have hexp : ∀ i, (x i - μ + lam) ^ 2
              = (x i - μ) ^ 2 + 2 * lam * (x i - μ) + lam ^ 2 := fun i => by ring
          rw [Finset.sum_congr rfl (fun i _ => hexp i), Finset.sum_add_distrib,
            Finset.sum_add_distrib, ← Finset.mul_sum, hmean, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hpos : (0 : ℝ) < S + n * t ^ 2 := by positivity
  have hkey : (E.card : ℝ) * (S + n * t ^ 2) ^ 2
      ≤ n * S * (S + n * t ^ 2) := by
    have e1 : t + lam = (S + n * t ^ 2) / ((n : ℝ) * t) := by
      rw [hlamdef]; field_simp; ring
    have e2 : S + n * lam ^ 2 = S * (S + n * t ^ 2) / ((n : ℝ) * t ^ 2) := by
      rw [hlamdef]; field_simp; ring
    rw [e1, e2] at hcard
    have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hnR
    have ht0 : t ≠ 0 := ne_of_gt ht
    have h2 := mul_le_mul_of_nonneg_left hcard
      (by positivity : (0 : ℝ) ≤ ((n : ℝ) * t) ^ 2)
    have eL : ((n : ℝ) * t) ^ 2 * ((E.card : ℝ) * ((S + n * t ^ 2) / ((n : ℝ) * t)) ^ 2)
        = (E.card : ℝ) * (S + n * t ^ 2) ^ 2 := by field_simp [hn0, ht0]
    have eR : ((n : ℝ) * t) ^ 2 * (S * (S + n * t ^ 2) / ((n : ℝ) * t ^ 2))
        = n * S * (S + n * t ^ 2) := by field_simp [hn0, ht0]
    rw [eL, eR] at h2
    exact h2
  have hfinal : (E.card : ℝ) * (S + n * t ^ 2) ≤ n * S := by
    apply le_of_mul_le_mul_right _ hpos
    calc (E.card : ℝ) * (S + n * t ^ 2) * (S + n * t ^ 2)
        = (E.card : ℝ) * (S + n * t ^ 2) ^ 2 := by ring
      _ ≤ n * S * (S + n * t ^ 2) := hkey
  exact hfinal

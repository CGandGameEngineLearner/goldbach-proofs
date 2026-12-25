import Conjectures.CenterManuscripts.QuarticUniversalRelations.QuarticSystemFibres.Forward

/-! The converse direction: an integer solution gives a point of the fibre. -/

open Polynomial

namespace QSF
noncomputable section

variable {m : ℕ}

lemma Q4_div (c : ℚ) (hc : c ≠ 0) {ρ : Q4 m} {p : ℚ[X]} (h : mk4 m (C c) * ρ = mk4 m p) :
    ρ = mk4 m (C c⁻¹ * p) := by
  rw [map_mul, ← h, ← mul_assoc, ← map_mul, ← C_mul, inv_mul_cancel₀ hc, C_1, map_one, one_mul]

theorem converse {H : Finset (MvPolynomial (Fin (m + 1)) ℤ)} (hH : ∀ g ∈ H, g.totalDegree ≤ 2)
    (n : Fin (m + 1) → ℤ) (hn : ∀ g ∈ H, MvPolynomial.eval n g = 0)
    {z : Bl m} (hz : good m H z) (hz0 : piQ m z = n 0) :
    ∃ x y : Bl m, good m H x ∧ good m H y ∧
      ((UU m 1 n : Bl m) - 2) ^ 4 = (60 + 73 * y) * (UU m 1 n : Bl m) ∧
      ((UU m 1 n : Bl m) - 2) ^ 2 * (1 + 73 * z * ((UU m 1 n : Bl m) - 2)) =
        (31 + 73 * x) * (UU m 1 n : Bl m) := by
  obtain ⟨r, hr⟩ := UU1_mod73 (m := m) n
  obtain ⟨M, hMd, hM0, N, hN⟩ := rho_UU1 (m := m) n
  obtain ⟨γz, az, ez, -, -, hrz, -, -⟩ := hz
  have hγ : γz = n 0 := by rw [← piQ_good hrz, hz0]
  generalize ((UU m 1 n : (Bl m)ˣ)) = U at hr hN ⊢
  have hv : (U : Bl m) * ((U⁻¹ : (Bl m)ˣ) : Bl m) = 1 := U.mul_inv
  have hY : ((U : Bl m) - 2) ^ 4 = (60 + 73 * ((-3 + 48 * r + 3942 * r ^ 2 + 63948 * r ^ 3 +
      389017 * r ^ 4) * ((U⁻¹ : (Bl m)ˣ) : Bl m))) * (U : Bl m) := by
    linear_combination (-(((U : Bl m) - 2) ^ 4 - 60 * (U : Bl m))) * hv +
      (((U⁻¹ : (Bl m)ˣ) : Bl m) * (U : Bl m) * (((U : Bl m) - 2) ^ 3 +
        ((U : Bl m) - 2) ^ 2 * (3 + 73 * r) + ((U : Bl m) - 2) * (3 + 73 * r) ^ 2 +
        (3 + 73 * r) ^ 3 - 60)) * hr
  have hX : ((U : Bl m) - 2) ^ 2 * (1 + 73 * z * ((U : Bl m) - 2)) = (31 + 73 *
      ((-2 - 25 * r + 73 * r ^ 2 + z * ((U : Bl m) - 2) ^ 3) * ((U⁻¹ : (Bl m)ˣ) : Bl m))) *
      (U : Bl m) := by
    linear_combination (-(((U : Bl m) - 2) ^ 2 + 73 * z * ((U : Bl m) - 2) ^ 3 -
      31 * (U : Bl m))) * hv + (((U⁻¹ : (Bl m)ˣ) : Bl m) * (U : Bl m) *
        ((U : Bl m) - 30 + 73 * r)) * hr
  generalize (-2 - 25 * r + 73 * r ^ 2 + z * ((U : Bl m) - 2) ^ 3) *
    ((U⁻¹ : (Bl m)ˣ) : Bl m) = x0 at hX
  generalize (-3 + 48 * r + 3942 * r ^ 2 + 63948 * r ^ 3 + 389017 * r ^ 4) *
    ((U⁻¹ : (Bl m)ˣ) : Bl m) = y0 at hY
  have hu73 : IsUnit (73 : Q4 m) := by
    have e : (73 : Q4 m) * mk4 m (C (1/73)) = 1 := by
      rw [show (73 : Q4 m) = mk4 m (C 73) by simp only [map_ofNat], ← map_mul, ← C_mul]
      norm_num
    exact IsUnit.of_mul_eq_one _ e
  refine ⟨x0, y0, ?_, ?_, hY, hX⟩
  · -- the element x
    have hρu : IsUnit (rho m (U : Bl m)) := U.isUnit.map (rho m)
    obtain ⟨h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := jj_pows (m := m)
    have E : (rho m (U : Bl m) - 2) ^ 2 * (1 + 73 * rho m z * (rho m (U : Bl m) - 2)) =
        (31 + 73 * rho m x0) * rho m (U : Bl m) := by
      have := congrArg (rho m) hX
      simp only [map_pow, map_sub, map_mul, map_add, map_ofNat, map_one] at this
      exact this
    have I : (9052 + 73 * mk4 m (C (-124) + JJ ℚ m ^ 2 * (C 2 * LQ m n ^ 2) +
        JJ ℚ m ^ 3 * (C 4 * LQ m n * M + C (146 * γz) * LQ m n ^ 3 - LQ m n ^ 3))) *
        rho m (U : Bl m) =
        292 * ((rho m (U : Bl m) - 2) ^ 2 * (1 + 73 * rho m z * (rho m (U : Bl m) - 2))) := by
      rw [hN, hrz, ← sub_eq_zero]
      simp only [map_add, map_mul, map_sub, map_pow, map_ofNat, map_one, map_neg, Polynomial.C_ofNat]
      ring_nf
      simp only [h4, h5, h6, h7, h8, h9, h10, h11, h12, mul_zero, zero_mul, add_zero, zero_add,
        sub_zero, zero_sub, neg_zero]
      try ring_nf
    have h73 : (73 : Q4 m) * ((292 * rho m x0 - mk4 m (C (-124) + JJ ℚ m ^ 2 * (C 2 * LQ m n ^ 2) +
        JJ ℚ m ^ 3 * (C 4 * LQ m n * M + C (146 * γz) * LQ m n ^ 3 - LQ m n ^ 3))) *
        rho m (U : Bl m)) = 0 := by
      linear_combination (-292 : Q4 m) * E - I
    rw [hu73.mul_right_eq_zero, hρu.mul_left_eq_zero, sub_eq_zero] at h73
    have h292 : mk4 m (C 292) * rho m x0 = mk4 m (C (-124) + JJ ℚ m ^ 2 * (C 2 * LQ m n ^ 2) +
        JJ ℚ m ^ 3 * (C 4 * LQ m n * M + C (146 * γz) * LQ m n ^ 3 - LQ m n ^ 3)) := by
      rw [← h73]; simp only [map_ofNat]
    have hx := Q4_div 292 (by norm_num) h292
    have hLd := LQ_deg (m := m) n
    have hL2 := LQ_sq_deg (m := m) n
    have hL3 := LQ_cube_deg (m := m) n
    have hdd := dd_eq m
    refine ⟨292⁻¹ * (-124), C 292⁻¹ * (C 2 * LQ m n ^ 2),
      C 292⁻¹ * (C 4 * LQ m n * M + C (146 * γz) * LQ m n ^ 3 - LQ m n ^ 3), ?_, ?_, ?_, ?_, ?_⟩
    · have := (natDegree_C_mul_le (292⁻¹ : ℚ) (C 2 * LQ m n ^ 2)).trans
        ((natDegree_C_mul_le _ _).trans hL2)
      omega
    · have b3 : (C 4 * LQ m n * M).natDegree ≤ 3 ^ m * 3 := by
        refine natDegree_mul_le.trans ?_
        have := (natDegree_C_mul_le (4:ℚ) (LQ m n)).trans hLd
        omega
      have b4 : (C (146 * γz) * LQ m n ^ 3).natDegree ≤ 3 ^ m * 3 := by
        have := (natDegree_C_mul_le (146 * γz) (LQ m n ^ 3)).trans hL3
        omega
      refine lt_of_le_of_lt ((natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans
        (max_le ((natDegree_add_le _ _).trans (max_le b3 b4)) (by omega)))) ?_
      omega
    · rw [hx]
      congr 1
      simp only [map_mul]
      ring
    · intro g hg
      rw [lam_C_mul, lam_C_mul, lam_L2 g (hH g hg), hn g hg]
      simp
    · simp only [coeff_C_mul, coeff_sub, coeff_add, mul_coeff_zero, coeff_C_zero, coeff0_pow,
        LQ_coeff0, hM0, LQ_sq_coeff0, LQ_sq_coeff1]
      rw [hγ]
      ring
  · -- the element y
    have hρu : IsUnit (rho m (U : Bl m)) := U.isUnit.map (rho m)
    obtain ⟨h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := jj_pows (m := m)
    have ht4 : (rho m (U : Bl m) - 2) ^ 4 = 0 := by
      rw [hN]
      simp only [map_add, map_mul, map_sub, map_pow, map_ofNat]
      ring_nf
      simp only [h4, h5, h6, h7, h8, h9, h10, h11, h12, mul_zero, zero_mul, add_zero, zero_add,
        sub_zero, zero_sub, neg_zero]
    have E := congrArg (rho m) hY
    rw [map_pow, map_sub, map_ofNat, ht4, map_mul, eq_comm, hρu.mul_left_eq_zero] at E
    have h60 : mk4 m (C 73) * rho m y0 = mk4 m (C (-60)) := by
      simp only [map_add, map_mul, map_ofNat, map_neg, Polynomial.C_ofNat] at E ⊢
      linear_combination E
    have hy := Q4_div 73 (by norm_num) h60
    exact good_const H (73⁻¹ * (-60)) (by rw [hy, C_mul])

end
end QSF

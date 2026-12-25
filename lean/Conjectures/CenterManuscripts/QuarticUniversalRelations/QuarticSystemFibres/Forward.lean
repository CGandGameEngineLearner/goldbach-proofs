import Conjectures.CenterManuscripts.QuarticUniversalRelations.QuarticSystemFibres.Fwd

/-! The forward direction: a point of the fibre gives an integer solution with n 0 = pi z. -/

open Polynomial

namespace QSF
noncomputable section

variable {m : ℕ}

lemma LQ_sq_coeff0 (n : Fin (m + 1) → ℤ) : (LQ m n ^ 2).coeff 0 = 1 := by
  rw [LQ_sq_coeff, (sq_coeffs m n).1]
  norm_num

lemma LQ_sq_coeff1 (n : Fin (m + 1) → ℤ) : (LQ m n ^ 2).coeff 1 = 8 * n 0 := by
  have h := ((sq_coeffs m n).2.1 0).1
  simp only [Fin.val_zero, pow_zero] at h
  rw [LQ_sq_coeff, h]
  push_cast
  ring

lemma coeff0_pow (p : ℚ[X]) (k : ℕ) : (p ^ k).coeff 0 = p.coeff 0 ^ k := by
  simp [coeff_zero_eq_eval_zero, eval_pow]

lemma dd_eq (m : ℕ) : dd m = 3 ^ m * 3 + 1 := by rw [dd, pow_succ]

lemma LQ_sq_deg (n : Fin (m + 1) → ℤ) : (LQ m n ^ 2).natDegree ≤ 2 * 3 ^ m :=
  natDegree_pow_le.trans (Nat.mul_le_mul_left 2 (LQ_deg n))

lemma LQ_cube_deg (n : Fin (m + 1) → ℤ) : (LQ m n ^ 3).natDegree ≤ 3 * 3 ^ m :=
  natDegree_pow_le.trans (Nat.mul_le_mul_left 3 (LQ_deg n))

theorem forward {H : Finset (MvPolynomial (Fin (m + 1)) ℤ)} (hH : ∀ g ∈ H, g.totalDegree ≤ 2)
    {u x y z : Bl m} (hx : good m H x) (hy : good m H y) (hz : good m H z)
    (hY : (u - 2) ^ 4 = (60 + 73 * y) * u)
    (hX : (u - 2) ^ 2 * (1 + 73 * z * (u - 2)) = (31 + 73 * x) * u)
    (h16 : u ∣ 16) (h73 : (73 : Bl m) ∣ u - 5) :
    ∃ n : Fin (m + 1) → ℤ, (n 0 : ℚ) = piQ m z ∧ ∀ g ∈ H, MvPolynomial.eval n g = 0 := by
  obtain ⟨n, rfl⟩ := fwd_u hy hY h16 h73
  obtain ⟨M, hMd, hM0, N, hN⟩ := rho_UU1 (m := m) n
  obtain ⟨γx, ax, ex, hax, hex, hrx, hlx, hcx⟩ := hx
  obtain ⟨γz, az, ez, -, -, hrz, -, -⟩ := hz
  have hD := jet3 hN hrx hrz hX
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hD
  have hLd := LQ_deg (m := m) n
  have hL2 := LQ_sq_deg (m := m) n
  have hL3 := LQ_cube_deg (m := m) n
  have hdd := dd_eq m
  obtain ⟨d0, d1⟩ := digit_step 3 _ _ (by rw [natDegree_C]; exact dd_pos m) hD
  rw [C_eq_zero] at d0
  have hκ : 31 + 73 * γx = 0 := by linarith
  simp only [hκ, C_0, zero_mul, zero_add] at d1
  rw [pow_succ'] at d1
  have d2 := (mul_dvd_mul_iff_left (JJ_monic ℚ m).ne_zero).mp d1
  obtain ⟨e2, d3⟩ := digit_step 1 _ _ (lt_of_le_of_lt (natDegree_sub_le _ _)
    (max_lt ((natDegree_C_mul_le _ _).trans_lt hax) (by omega))) d2
  have hax' : ax = C (1/146) * LQ m n ^ 2 := by
    have h146 : C 146 * ax = LQ m n ^ 2 := sub_eq_zero.mp e2
    rw [← h146, ← mul_assoc, ← C_mul, show (1/146 : ℚ) * 146 = 1 by norm_num, C_1, one_mul]
  have b1 : (C 73 * ax * LQ m n).natDegree ≤ 3 ^ m * 3 := by
    rw [hax']
    refine natDegree_mul_le.trans ?_
    have := (natDegree_C_mul_le (73:ℚ) (C (1/146) * LQ m n ^ 2)).trans
      ((natDegree_C_mul_le _ _).trans hL2)
    omega
  have b2 : (C 146 * ex).natDegree ≤ 3 ^ m * 3 := by
    have := natDegree_C_mul_le (146:ℚ) ex
    omega
  have b3 : (C 2 * LQ m n * M).natDegree ≤ 3 ^ m * 3 := by
    refine natDegree_mul_le.trans ?_
    have := (natDegree_C_mul_le (2:ℚ) (LQ m n)).trans hLd
    omega
  have b4 : (C (73 * γz) * LQ m n ^ 3).natDegree ≤ 3 ^ m * 3 := by
    have := (natDegree_C_mul_le (73 * γz) (LQ m n ^ 3)).trans hL3
    omega
  have hD3 : C 73 * ax * LQ m n + C 146 * ex - C 2 * LQ m n * M - C (73 * γz) * LQ m n ^ 3 = 0 := by
    apply digit_zero m _ _ (by simpa using d3)
    refine lt_of_le_of_lt ((natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans
      (max_le ((natDegree_add_le _ _).trans (max_le b1 b2)) b3)) b4)) ?_
    omega
  have c3 := congrArg (fun p : ℚ[X] => p.coeff 0) hD3
  simp only [coeff_sub, coeff_add, mul_coeff_zero, coeff_C_zero, coeff0_pow, LQ_coeff0,
    hM0, coeff_zero] at c3
  have ha0 : ax.coeff 0 = 1 / 146 := by
    rw [hax', coeff_C_mul, LQ_sq_coeff0]; norm_num
  have ha1 : ax.coeff 1 = 1 / 146 * (8 * n 0) := by
    rw [hax', coeff_C_mul, LQ_sq_coeff1]
  refine ⟨n, ?_, ?_⟩
  · rw [piQ_good hrz]
    rw [ha0] at c3 hcx
    rw [ha1] at hcx
    linarith
  · intro g hg
    have h1 := hlx g hg
    rw [hax', lam_C_mul, lam_L2 g (hH g hg)] at h1
    have h2 : ((MvPolynomial.eval n g : ℤ) : ℚ) = 0 := by linarith
    exact_mod_cast h2

end
end QSF

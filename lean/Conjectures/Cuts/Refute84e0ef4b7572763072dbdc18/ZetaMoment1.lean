import Mathlib
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.Perron

noncomputable section
namespace BH04
open Complex MeasureTheory Filter Topology Set Finset
open scoped Classical

private lemma sinh_pos_ge (x : ℝ) (hx : 0 < x) : x ≤ Real.sinh x := by
  have h1 : Real.sinh x = (Real.exp x - Real.exp (-x)) / 2 := Real.sinh_eq x
  have h2 : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
    have := Real.sum_le_exp_of_nonneg hx.le 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
      div_one] at this
    linarith
  have h3 : Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
    have he : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hpos : 0 < 1 - x + x ^ 2 / 2 := by nlinarith [sq_nonneg (x - 1)]
    have h1x : 1 ≤ (1 - x + x ^ 2 / 2) * (1 + x + x ^ 2 / 2) := by nlinarith [sq_nonneg x]
    have h2x : 1 ≤ (1 - x + x ^ 2 / 2) * Real.exp x :=
      h1x.trans (mul_le_mul_of_nonneg_left h2 hpos.le)
    nlinarith [Real.exp_pos (-x)]
  linarith

lemma norm_Gamma_one_add_mul_I_sq (y : ℝ) (hy : y ≠ 0) :
    ‖Complex.Gamma (1 + (y : ℂ) * Complex.I)‖ ^ 2 = Real.pi * |y| / Real.sinh (Real.pi * |y|) := by
  have h1 := Complex.Gamma_mul_Gamma_one_sub (1 + (y : ℂ) * Complex.I)
  have hsub : 1 - (1 + (y : ℂ) * Complex.I) = -((y : ℂ) * Complex.I) := by ring
  have hsin : Complex.sin (Real.pi * (1 + (y : ℂ) * Complex.I)) =
      -Complex.sinh ((Real.pi * y : ℝ) : ℂ) * Complex.I := by
    rw [show (Real.pi : ℂ) * (1 + (y : ℂ) * Complex.I) = ((Real.pi * y : ℝ) : ℂ) * Complex.I + Real.pi by
      push_cast; ring, Complex.sin_add_pi, Complex.sin_mul_I]
    ring
  have hadd : Complex.Gamma (1 - (y : ℂ) * Complex.I) =
      -((y : ℂ) * Complex.I) * Complex.Gamma (-((y : ℂ) * Complex.I)) := by
    have hne : -((y : ℂ) * Complex.I) ≠ 0 := by simp [hy]
    simpa [sub_eq_add_neg, add_comm] using Complex.Gamma_add_one (-((y : ℂ) * Complex.I)) hne
  have hprod : Complex.Gamma (1 + (y : ℂ) * Complex.I) * Complex.Gamma (1 - (y : ℂ) * Complex.I) =
      ((Real.pi * y / Real.sinh (Real.pi * y) : ℝ) : ℂ) := by
    rw [hadd, show Complex.Gamma (1 + (y : ℂ) * Complex.I) *
        (-((y : ℂ) * Complex.I) * Complex.Gamma (-((y : ℂ) * Complex.I))) =
        -((y : ℂ) * Complex.I) * (Complex.Gamma (1 + (y : ℂ) * Complex.I) *
          Complex.Gamma (1 - (1 + (y : ℂ) * Complex.I))) by rw [hsub]; ring,
      h1, hsin]
    have hsh_ne : Real.sinh (Real.pi * y) ≠ 0 := Real.sinh_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero hy)
    have hsh_c : Complex.sinh ((Real.pi * y : ℝ) : ℂ) = (Real.sinh (Real.pi * y) : ℂ) :=
      (Complex.ofReal_sinh _).symm
    rw [hsh_c]
    have hsh_cn : (Real.sinh (Real.pi * y) : ℂ) ≠ 0 := by exact_mod_cast hsh_ne
    push_cast; field_simp [hsh_cn]
  have hconj : Complex.Gamma (1 - (y : ℂ) * Complex.I) = starRingEnd ℂ (Complex.Gamma (1 + (y : ℂ) * Complex.I)) := by
    rw [← Complex.Gamma_conj]; congr 1; simp [sub_eq_add_neg]
  rw [hconj, Complex.mul_conj, Complex.normSq_eq_norm_sq] at hprod
  have hre : ‖Complex.Gamma (1 + (y : ℂ) * Complex.I)‖ ^ 2 = Real.pi * y / Real.sinh (Real.pi * y) := by
    exact_mod_cast hprod
  rw [hre]
  rcases lt_or_gt_of_ne hy with hlt | hgt
  · rw [abs_of_neg hlt, mul_neg, Real.sinh_neg, neg_div_neg_eq]
  · rw [abs_of_pos hgt]

lemma norm_Gamma_neg_half_add_mul_I_sq (y : ℝ) :
    ‖Complex.Gamma (-(1 / 2 : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 =
      Real.pi / ((1 / 4 + y ^ 2) * Real.cosh (Real.pi * y)) := by
  have h1 := Complex.Gamma_mul_Gamma_one_sub ((1 / 2 : ℂ) + (y : ℂ) * Complex.I)
  have hsub : 1 - ((1 / 2 : ℂ) + (y : ℂ) * Complex.I) = (1 / 2 : ℂ) - (y : ℂ) * Complex.I := by ring
  have hsin : Complex.sin (Real.pi * ((1 / 2 : ℂ) + (y : ℂ) * Complex.I)) =
      (Real.cosh (Real.pi * y) : ℂ) := by
    rw [show (Real.pi : ℂ) * ((1 / 2 : ℂ) + (y : ℂ) * Complex.I) =
        ((Real.pi * y : ℝ) : ℂ) * Complex.I + Real.pi / 2 by push_cast; ring,
      Complex.sin_add_pi_div_two, Complex.cos_mul_I, Complex.ofReal_cosh]
  have hconj : Complex.Gamma ((1 / 2 : ℂ) - (y : ℂ) * Complex.I) =
      starRingEnd ℂ (Complex.Gamma ((1 / 2 : ℂ) + (y : ℂ) * Complex.I)) := by
    rw [← Complex.Gamma_conj]; congr 1; simp [sub_eq_add_neg, map_ofNat]
  rw [hsub, hconj, Complex.mul_conj, Complex.normSq_eq_norm_sq, hsin, ← Complex.ofReal_div] at h1
  have hhalf : ‖Complex.Gamma ((1 / 2 : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 = Real.pi / Real.cosh (Real.pi * y) := by
    exact_mod_cast h1
  have hne : -(1 / 2 : ℂ) + (y : ℂ) * Complex.I ≠ 0 := fun h0 => by
    have := congrArg Complex.re h0; simp at this
  have hstep : Complex.Gamma ((1 / 2 : ℂ) + (y : ℂ) * Complex.I) =
      (-(1 / 2 : ℂ) + (y : ℂ) * Complex.I) * Complex.Gamma (-(1 / 2 : ℂ) + (y : ℂ) * Complex.I) := by
    have h := Complex.Gamma_add_one (-(1 / 2 : ℂ) + (y : ℂ) * Complex.I) hne
    rw [show (-(1 / 2 : ℂ) + (y : ℂ) * Complex.I) + 1 = (1 / 2 : ℂ) + (y : ℂ) * Complex.I by ring] at h
    exact h
  have hns : ‖-(1 / 2 : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 = 1 / 4 + y ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  have hn := congrArg (fun z : ℂ => ‖z‖ ^ 2) hstep
  rw [norm_mul, mul_pow, hhalf, hns] at hn
  have hpos : (0 : ℝ) < 1 / 4 + y ^ 2 := by positivity
  rw [div_mul_eq_div_div_swap]
  exact (eq_div_iff hpos.ne').mpr (by linarith)

lemma norm_zeta_neg_one_line_le (u : ℝ) :
    ‖riemannZeta ((-1 : ℂ) + (u : ℂ) * Complex.I)‖ ≤ 8 * (1 + |u|) ^ ((3 : ℝ) / 2) := by
  set s : ℂ := (-1 : ℂ) + (u : ℂ) * Complex.I
  have hs_ne : s ≠ 0 := fun h0 => by have := congrArg Complex.re h0; simp [s] at this
  have h1s_ne : 1 - s ≠ 0 := fun h0 => by have := congrArg Complex.re h0; simp [s] at this
  have hfe := completedRiemannZeta_one_sub s
  have hz1 := riemannZeta_def_of_ne_zero hs_ne
  have hz2 := riemannZeta_def_of_ne_zero h1s_ne
  have hsG_ne : s.Gammaℝ ≠ 0 := by
    rw [Complex.Gammaℝ_def]
    refine mul_ne_zero ?_ ?_
    · rw [Ne, Complex.cpow_eq_zero_iff]; rintro ⟨h, _⟩; exact Real.pi_ne_zero (by exact_mod_cast h)
    · intro h0
      have hsq := norm_Gamma_neg_half_add_mul_I_sq (u / 2)
      rw [show -(1 / 2 : ℂ) + ((u / 2 : ℝ) : ℂ) * Complex.I = s / 2 by
        apply Complex.ext <;> simp [s] <;> ring, h0, norm_zero, zero_pow two_ne_zero] at hsq
      have hpos : 0 < Real.pi / ((1 / 4 + (u / 2) ^ 2) * Real.cosh (Real.pi * (u / 2))) :=
        div_pos Real.pi_pos (mul_pos (by positivity) (Real.cosh_pos _))
      linarith
  have h1sG_ne : (1 - s).Gammaℝ ≠ 0 := by
    rw [Complex.Gammaℝ_def]
    refine mul_ne_zero ?_ ?_
    · rw [Ne, Complex.cpow_eq_zero_iff]; rintro ⟨h, _⟩; exact Real.pi_ne_zero (by exact_mod_cast h)
    · exact Complex.Gamma_ne_zero_of_re_pos (by simp [s])
  have hrel : riemannZeta s = riemannZeta (1 - s) * ((1 - s).Gammaℝ / s.Gammaℝ) := by
    rw [hz1, hz2, hfe]; field_simp [hsG_ne, h1sG_ne]
  have hzeta2 : ‖riemannZeta (1 - s)‖ ≤ 2 := by
    have hre : 1 < (1 - s).re := by simp [s]
    rw [zeta_eq_tsum_one_div_nat_cpow hre]
    have hs2 : Summable (fun n : ℕ => (n : ℝ) ^ (-(2 : ℝ))) := Real.summable_nat_rpow.mpr (by norm_num)
    have hpt : ∀ n : ℕ, ‖(1 : ℂ) / (n : ℂ) ^ (1 - s)‖ ≤ (n : ℝ) ^ (-(2 : ℝ)) := fun n => by
      by_cases hn0 : n = 0
      · subst hn0; simp [Complex.zero_cpow (show 1 - s ≠ 0 from h1s_ne)]
      · rw [norm_div, norm_one, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0),
          show (1 - s).re = 2 by simp [s]; norm_num, one_div, Real.rpow_neg (Nat.cast_nonneg _)]
    have hsn : Summable (fun n : ℕ => ‖(1 : ℂ) / (n : ℂ) ^ (1 - s)‖) :=
      hs2.of_nonneg_of_le (fun _ => norm_nonneg _) hpt
    refine (norm_tsum_le_tsum_norm hsn).trans ((hsn.tsum_le_tsum hpt hs2).trans ?_)
    have hval : ∑' n : ℕ, (n : ℝ) ^ (-(2 : ℝ)) = Real.pi ^ 2 / 6 := by
      have h := hasSum_zeta_two.tsum_eq
      refine (tsum_congr fun n => ?_).trans h
      rw [Real.rpow_neg (Nat.cast_nonneg _), show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast, one_div]
    rw [hval]; nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hpi_bd : ‖(Real.pi : ℂ) ^ (-(1 - s) / 2) / (Real.pi : ℂ) ^ (-s / 2)‖ ≤ 1 := by
    rw [← Complex.cpow_sub _ _ (by exact_mod_cast Real.pi_ne_zero),
      Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
      show (-(1 - s) / 2 - -s / 2).re = -(3 / 2 : ℝ) by simp [s]; norm_num]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) (by norm_num)
  set y : ℝ := u / 2
  have hnum_eq : (1 - s) / 2 = 1 + ((-y : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [s, y] <;> ring
  have hden_eq : s / 2 = -(1 / 2 : ℂ) + (y : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [s, y] <;> ring
  have hnum_sq : ‖Complex.Gamma (1 + ((-y : ℝ) : ℂ) * Complex.I)‖ ^ 2 ≤
      if |y| ≤ 1 then 1 else 2 * Real.pi * |y| / Real.sinh (Real.pi * |y|) := by
    by_cases hy0 : y = 0
    · rw [hy0]; simp [Complex.Gamma_one]
    · rw [norm_Gamma_one_add_mul_I_sq (-y) (neg_ne_zero.mpr hy0), abs_neg]
      split_ifs
      · exact (div_le_one (Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos (abs_pos.mpr hy0)))).mpr
          (sinh_pos_ge _ (mul_pos Real.pi_pos (abs_pos.mpr hy0)))
      · have hpos : 0 ≤ Real.pi * |y| / Real.sinh (Real.pi * |y|) :=
          div_nonneg (mul_nonneg Real.pi_pos.le (abs_nonneg y))
            (Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos (abs_pos.mpr hy0))).le
        linarith [show 2 * Real.pi * |y| / Real.sinh (Real.pi * |y|) = 2 * (Real.pi * |y| / Real.sinh (Real.pi * |y|)) by ring]
  have hden_sq := norm_Gamma_neg_half_add_mul_I_sq y
  have hrat : ‖Complex.Gamma ((1 - s) / 2)‖ / ‖Complex.Gamma (s / 2)‖ ≤ 4 * (1 + |u|) ^ ((3 : ℝ) / 2) := by
    rw [hnum_eq, hden_eq]
    have hsq_le : (‖Complex.Gamma (1 + ((-y : ℝ) : ℂ) * Complex.I)‖ /
        ‖Complex.Gamma (-(1 / 2 : ℂ) + (y : ℂ) * Complex.I)‖) ^ 2 ≤ (4 * (1 + |u|) ^ ((3 : ℝ) / 2)) ^ 2 := by
      rw [div_pow, hden_sq, div_div_eq_mul_div, mul_pow, ← Real.rpow_natCast ((1 + |u|) ^ _) 2,
        ← Real.rpow_mul (by positivity : 0 ≤ 1 + |u|), show (3 : ℝ) / 2 * ((2 : ℕ) : ℝ) = 3 by norm_num,
        show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      by_cases hy1 : |y| ≤ 1
      · have hnum1 : ‖Complex.Gamma (1 + ((-y : ℝ) : ℂ) * Complex.I)‖ ^ 2 ≤ 1 := by
          simpa [hy1] using hnum_sq
        have hch : Real.cosh (Real.pi * y) ≤ Real.exp (Real.pi) := by
          rw [Real.cosh_eq]
          have h1 : Real.pi * y ≤ Real.pi := by nlinarith [(abs_le.mp hy1).2, Real.pi_pos]
          have h2 : -(Real.pi * y) ≤ Real.pi := by nlinarith [(abs_le.mp hy1).1, Real.pi_pos]
          linarith [Real.exp_le_exp.mpr h1, Real.exp_le_exp.mpr h2]
        have he_pi : Real.exp Real.pi ≤ 26 := by
          have hpi : Real.pi ≤ 3.2 := by linarith [Real.pi_lt_d2]
          have h3 : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
          calc Real.exp Real.pi ≤ Real.exp 3.2 := Real.exp_le_exp.mpr hpi
            _ = Real.exp 3 * Real.exp 0.2 := by rw [show (3.2 : ℝ) = 3 + 0.2 by norm_num, Real.exp_add]
            _ ≤ (2.72 : ℝ) ^ 3 * 1.25 := by
                refine mul_le_mul (by
                  have h3e : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
                  rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num] at h3e ⊢
                  rw [h3e]; exact pow_le_pow_left₀ (Real.exp_pos _).le h3 3) ?_ (Real.exp_pos _).le (by positivity)
                have h := Real.exp_bound (x := (1 / 5 : ℝ)) (by norm_num) (n := 2) (by norm_num)
                norm_num [Finset.sum_range_succ, Nat.factorial] at h
                rw [show (0.2 : ℝ) = 1 / 5 by norm_num]
                linarith [(abs_le.mp h).2]
            _ ≤ 26 := by norm_num
        have h14 : 1 / 4 + y ^ 2 ≤ 5 / 4 := by nlinarith [sq_abs y, abs_nonneg y]
        calc ‖Complex.Gamma (1 + ((-y : ℝ) : ℂ) * Complex.I)‖ ^ 2 * ((1 / 4 + y ^ 2) * Real.cosh (Real.pi * y)) / Real.pi
            ≤ 1 * ((5 / 4) * 26) / 3 := by
              refine div_le_div₀ (by positivity)
                (mul_le_mul hnum1 (mul_le_mul h14 (hch.trans he_pi) (Real.cosh_pos _).le (by norm_num))
                  (by positivity) zero_le_one)
                (by norm_num) (by linarith [Real.pi_gt_three])
          _ ≤ 16 * 1 := by norm_num
          _ ≤ 4 ^ 2 * (1 + |u|) ^ 3 := by
              have : (1 : ℝ) ≤ (1 + |u|) ^ 3 := one_le_pow₀ (by linarith [abs_nonneg u])
              linarith
      · push Not at hy1
        have hnum2 : ‖Complex.Gamma (1 + ((-y : ℝ) : ℂ) * Complex.I)‖ ^ 2 ≤
            2 * Real.pi * |y| / Real.sinh (Real.pi * |y|) := by
          simpa [not_le.mpr hy1] using hnum_sq
        have hch_sh : Real.cosh (Real.pi * y) / Real.sinh (Real.pi * |y|) ≤ 2 := by
          have hce : Real.cosh (Real.pi * y) = Real.cosh (Real.pi * |y|) := by
            rcases lt_or_ge y 0 with h | h
            · rw [abs_of_neg h, mul_neg, Real.cosh_neg]
            · rw [abs_of_nonneg h]
          rw [hce, div_le_iff₀ (Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos (by linarith)))]
          rw [Real.cosh_eq, Real.sinh_eq]
          have hge : 3 ≤ Real.exp (Real.pi * |y|) := by
            have h15 : (1.5 : ℝ) ≤ Real.pi * |y| := by nlinarith [Real.pi_gt_three]
            have hsum := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 1.5 by norm_num) 4
            simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
              Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
              div_one] at hsum
            have h3 : (3 : ℝ) ≤ Real.exp 1.5 := by norm_num [Nat.factorial] at hsum; linarith
            exact h3.trans (Real.exp_le_exp.mpr h15)
          have hge2 : Real.exp (-(Real.pi * |y|)) ≤ 1 / 3 := by
            rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) hge
          linarith
        have h1y : |y| * (1 / 4 + y ^ 2) ≤ (1 + |u|) ^ 3 := by
          have hu : |y| = |u| / 2 := by dsimp only [y]; rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
          rw [← sq_abs y, hu]; nlinarith [abs_nonneg u, sq_nonneg |u|]
        have hsh_pos : 0 < Real.sinh (Real.pi * |y|) := Real.sinh_pos_iff.mpr (by nlinarith [Real.pi_gt_three])
        calc ‖Complex.Gamma (1 + ((-y : ℝ) : ℂ) * Complex.I)‖ ^ 2 * ((1 / 4 + y ^ 2) * Real.cosh (Real.pi * y)) / Real.pi
            ≤ (2 * Real.pi * |y| / Real.sinh (Real.pi * |y|)) * ((1 / 4 + y ^ 2) * Real.cosh (Real.pi * y)) / Real.pi := by
              refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hnum2 (by positivity)) Real.pi_pos.le
          _ = 2 * (|y| * (1 / 4 + y ^ 2)) * (Real.cosh (Real.pi * y) / Real.sinh (Real.pi * |y|)) := by
              field_simp [Real.pi_ne_zero, hsh_pos.ne']
          _ ≤ 2 * (1 + |u|) ^ 3 * 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_left h1y (by norm_num)) hch_sh
                (div_nonneg (Real.cosh_pos _).le hsh_pos.le) (by positivity)
          _ ≤ 4 ^ 2 * (1 + |u|) ^ 3 := by nlinarith [pow_nonneg (by linarith [abs_nonneg u] : 0 ≤ 1 + |u|) 3]
    exact le_of_sq_le_sq hsq_le (by positivity)
  rw [hrel, Complex.Gammaℝ_def, Complex.Gammaℝ_def, norm_mul,
    show (Real.pi : ℂ) ^ (-(1 - s) / 2) * Complex.Gamma ((1 - s) / 2) /
        ((Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2)) =
      ((Real.pi : ℂ) ^ (-(1 - s) / 2) / (Real.pi : ℂ) ^ (-s / 2)) *
        (Complex.Gamma ((1 - s) / 2) / Complex.Gamma (s / 2)) by ring,
    norm_mul, norm_div (Complex.Gamma ((1 - s) / 2))]
  calc ‖riemannZeta (1 - s)‖ * (‖(Real.pi : ℂ) ^ (-(1 - s) / 2) / (Real.pi : ℂ) ^ (-s / 2)‖ *
        (‖Complex.Gamma ((1 - s) / 2)‖ / ‖Complex.Gamma (s / 2)‖))
      ≤ 2 * (1 * (4 * (1 + |u|) ^ ((3 : ℝ) / 2))) :=
        mul_le_mul hzeta2 (mul_le_mul hpi_bd hrat (by positivity) zero_le_one) (by positivity) (by norm_num)
    _ = 8 * (1 + |u|) ^ ((3 : ℝ) / 2) := by ring

private def bernP3 (x : ℝ) : ℝ :=
  let u := Int.fract x
  (2 * u ^ 3 - 3 * u ^ 2 + u) / 12

private lemma abs_bernP3_le (x : ℝ) : |bernP3 x| ≤ 1 / 12 := by
  dsimp only [bernP3]
  set u : ℝ := Int.fract x
  have h0 : 0 ≤ u := Int.fract_nonneg x
  have h1 : u ≤ 1 := (Int.fract_lt_one x).le
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 12), div_le_div_iff₀ (by norm_num) (by norm_num), one_mul,
    show 2 * u ^ 3 - 3 * u ^ 2 + u = u * (1 - u) * (1 - 2 * u) by ring, abs_mul, abs_mul,
    abs_of_nonneg h0, abs_of_nonneg (by linarith)]
  have ha : u * (1 - u) ≤ 1 / 4 := by nlinarith [sq_nonneg (u - 1 / 2)]
  have hb : |1 - 2 * u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have := mul_le_mul ha hb (abs_nonneg _) (by norm_num)
  linarith

private lemma measurable_bernP3 : Measurable bernP3 := by
  have hf : Measurable (Int.fract : ℝ → ℝ) := by
    have : (Int.fract : ℝ → ℝ) = fun x : ℝ => x - ((⌊x⌋ : ℤ) : ℝ) := funext fun x => rfl
    rw [this]; exact measurable_id.sub ((measurable_from_top (f := fun z : ℤ => (z : ℝ))).comp Int.measurable_floor)
  unfold bernP3
  exact ((((hf.pow_const 3).const_mul 2).sub ((hf.pow_const 2).const_mul 3)).add hf).div_const 12

private lemma zeta_unit_em (n : ℕ) (hn : 1 ≤ n) (s : ℂ) (hs : s ≠ -1) :
    (n : ℂ) ^ (-s) - ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), (x : ℂ) ^ (-s) =
    (1 / 2 : ℂ) * ((n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)) +
    (s / 12 : ℂ) * ((n : ℂ) ^ (-s - 1) - ((n + 1 : ℕ) : ℂ) ^ (-s - 1)) -
    s * (s + 1) * (s + 2) * ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), (bernP3 x : ℂ) * (x : ℂ) ^ (-s - 3) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hshift : ∀ (f : ℝ → ℂ),
      ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), f x = ∫ u in (0 : ℝ)..1, f ((n : ℝ) + u) := fun f => by
    have h := intervalIntegral.integral_comp_add_left (f := f) (a := (0 : ℝ)) (b := 1) (n : ℝ)
    simp [Nat.cast_add, Nat.cast_one]
  have hcont_pow : ∀ a : ℂ, ContinuousOn (fun u : ℝ => (((n : ℝ) + u : ℝ) : ℂ) ^ a) (Set.Icc 0 1) := fun a =>
    ContinuousOn.cpow_const (Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).continuousOn
      fun u hu => Or.inl (by simp; linarith [hu.1])
  have hderiv_pow : ∀ (a : ℂ) (u : ℝ), 0 ≤ u →
      HasDerivAt (fun v : ℝ => (((n : ℝ) + v : ℝ) : ℂ) ^ a) (a * (((n : ℝ) + u : ℝ) : ℂ) ^ (a - 1)) u := fun a u hu => by
    have hpos : 0 < (n : ℝ) + u := by linarith
    have hne : (((n : ℝ) + u : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    have hlog : HasDerivAt (fun v : ℝ => Real.log ((n : ℝ) + v)) (((n : ℝ) + u)⁻¹) u :=
      ((Real.hasDerivAt_log hpos.ne').comp u ((hasDerivAt_id u).const_add (n : ℝ))).congr_deriv (by ring)
    have hev : (fun v : ℝ => (((n : ℝ) + v : ℝ) : ℂ) ^ a) =ᶠ[𝓝 u]
        fun v : ℝ => Complex.exp (((Real.log ((n : ℝ) + v) : ℝ) : ℂ) * a) := by
      filter_upwards [(isOpen_lt continuous_const (continuous_const.add continuous_id)).mem_nhds (show u ∈ {v : ℝ | 0 < (n : ℝ) + v} from hpos)] with v hv
      have hv_ne : (((n : ℝ) + v : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
      rw [Complex.cpow_def_of_ne_zero hv_ne, show Complex.log (((n : ℝ) + v : ℝ) : ℂ) = ((Real.log ((n : ℝ) + v) : ℝ) : ℂ) from (Complex.ofReal_log (by exact hv.le)).symm]
    have hd : HasDerivAt (fun v : ℝ => Complex.exp (((Real.log ((n : ℝ) + v) : ℝ) : ℂ) * a))
        (Complex.exp (((Real.log ((n : ℝ) + u) : ℝ) : ℂ) * a) * (((((n : ℝ) + u)⁻¹ : ℝ) : ℂ) * a)) u :=
      ((hlog.ofReal_comp).mul_const a).cexp
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [Complex.ofReal_log hpos.le, ← Complex.cpow_def_of_ne_zero hne,
      Complex.ofReal_inv, ← Complex.cpow_neg_one (((n : ℝ) + u : ℝ) : ℂ)]
    calc (((n : ℝ) + u : ℝ) : ℂ) ^ a * ((((n : ℝ) + u : ℝ) : ℂ) ^ (-1 : ℂ) * a)
        = a * ((((n : ℝ) + u : ℝ) : ℂ) ^ a * (((n : ℝ) + u : ℝ) : ℂ) ^ (-1 : ℂ)) := by ring
      _ = a * (((n : ℝ) + u : ℝ) : ℂ) ^ (a - 1) := by
          rw [← Complex.cpow_add _ _ hne, sub_eq_add_neg]
  have hP3_eq : ∀ u : ℝ, u ∈ Set.Ioo (0 : ℝ) 1 →
      bernP3 ((n : ℝ) + u) = (2 * u ^ 3 - 3 * u ^ 2 + u) / 12 := fun u hu => by
    dsimp only [bernP3]
    have hfr : Int.fract ((n : ℝ) + u) = u := by
      rw [show (n : ℝ) + u = u + ((n : ℤ) : ℝ) by push_cast; ring, Int.fract_add_intCast,
        Int.fract_eq_self.mpr ⟨hu.1.le, hu.2⟩]
    rw [hfr]
  have hint_P3 : ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), (bernP3 x : ℂ) * (x : ℂ) ^ (-s - 3) =
      ∫ u in (0 : ℝ)..1, (((2 * u ^ 3 - 3 * u ^ 2 + u) / 12 : ℝ) : ℂ) * (((n : ℝ) + u : ℝ) : ℂ) ^ (-s - 3) := by
    rw [hshift]
    refine intervalIntegral.integral_congr_ae ?_
    have hne1 : ∀ᵐ u : ℝ, u ≠ (1 : ℝ) := by
      rw [ae_iff]; simp
    filter_upwards [hne1] with u hu1 huI
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at huI
    rw [hP3_eq u ⟨huI.1, lt_of_le_of_ne huI.2 hu1⟩]
  have hIBP : ∀ (p q : ℝ → ℝ) (c : ℂ),
      Continuous q → (∀ u, HasDerivAt p (q u) u) →
      (∫ u in (0 : ℝ)..1, (p u : ℂ) * (c * (((n : ℝ) + u : ℝ) : ℂ) ^ (c - 1))) =
      ((p 1 : ℝ) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ c - ((p 0 : ℝ) : ℂ) * (n : ℂ) ^ c -
      ∫ u in (0 : ℝ)..1, (q u : ℂ) * (((n : ℝ) + u : ℝ) : ℂ) ^ c := fun p q c hcq hp => by
    have hprod : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun v : ℝ => (p v : ℂ) * (((n : ℝ) + v : ℝ) : ℂ) ^ c)
          ((q u : ℂ) * (((n : ℝ) + u : ℝ) : ℂ) ^ c + (p u : ℂ) * (c * (((n : ℝ) + u : ℝ) : ℂ) ^ (c - 1))) u :=
      fun u hu => by
        rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hu
        exact ((hp u).ofReal_comp).mul (hderiv_pow c u hu.1)
    have hci1 : IntervalIntegrable (fun u : ℝ => (q u : ℂ) * (((n : ℝ) + u : ℝ) : ℂ) ^ c) volume 0 1 :=
      ((Complex.continuous_ofReal.comp hcq).continuousOn.mul (hcont_pow c)).intervalIntegrable
    have hci2 : IntervalIntegrable (fun u : ℝ => (p u : ℂ) * (c * (((n : ℝ) + u : ℝ) : ℂ) ^ (c - 1))) volume 0 1 :=
      ((Complex.continuous_ofReal.comp (continuous_iff_continuousAt.mpr fun u => (hp u).continuousAt)).continuousOn.mul
        (continuousOn_const.mul (hcont_pow (c - 1)))).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod (hci1.add hci2)
    rw [intervalIntegral.integral_add hci1 hci2] at hftc
    have h1n : ((((n : ℝ) + 1 : ℝ) : ℂ)) = ((n + 1 : ℕ) : ℂ) := by push_cast; ring
    have h0n : ((((n : ℝ) + 0 : ℝ) : ℂ)) = (n : ℂ) := by push_cast; ring
    rw [h1n, h0n] at hftc
    linear_combination hftc
  have h1 := hIBP (fun u => u - 1 / 2) (fun _ => 1) (-s) continuous_const (fun u => (hasDerivAt_id u).sub_const _)
  have h2 := hIBP (fun u => (u ^ 2 - u) / 2) (fun u => u - 1 / 2) (-s - 1) (continuous_id.sub continuous_const) (fun u => by
    have hd : HasDerivAt (fun x : ℝ => (x ^ 2 - x) / 2) (((2 * u ^ 1 - 1) : ℝ) / 2) u :=
      ((hasDerivAt_pow 2 u).sub (hasDerivAt_id u)).div_const 2
    exact hd.congr_deriv (by ring))
  have h3 := hIBP (fun u => (2 * u ^ 3 - 3 * u ^ 2 + u) / 12) (fun u => (u ^ 2 - u) / 2 + 1 / 12) (-s - 2)
    ((((continuous_pow 2).sub continuous_id).div_const 2).add continuous_const) (fun u => by
    have hd : HasDerivAt (fun x : ℝ => (2 * x ^ 3 - 3 * x ^ 2 + x) / 12)
        (((2 * (3 * u ^ 2) - 3 * (2 * u ^ 1) + 1) : ℝ) / 12) u :=
      ((((hasDerivAt_pow 3 u).const_mul 2).sub ((hasDerivAt_pow 2 u).const_mul 3)).add (hasDerivAt_id u)).div_const 12
    exact hd.congr_deriv (by ring))
  have hpow_int : ∫ u in (0 : ℝ)..1, (((n : ℝ) + u : ℝ) : ℂ) ^ (-s - 2) =
      (((n + 1 : ℕ) : ℂ) ^ (-s - 1) - (n : ℂ) ^ (-s - 1)) / (-s - 1) := by
    have hne : -s - 1 ≠ 0 := fun h => hs (by linear_combination -h)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun v : ℝ => (((n : ℝ) + v : ℝ) : ℂ) ^ (-s - 1) / (-s - 1))
      (f' := fun v : ℝ => (((n : ℝ) + v : ℝ) : ℂ) ^ (-s - 2))
      (fun u hu => by
        rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hu
        have := (hderiv_pow (-s - 1) u hu.1).div_const (-s - 1)
        simpa [hne, show -s - 1 - 1 = -s - 2 by ring] using this)
      (hcont_pow (-s - 2)).intervalIntegrable
    rw [hftc]; push_cast; ring
  rw [hshift, hint_P3]
  simp only [show ((1 : ℝ) - 1 / 2) = 1 / 2 by norm_num, show ((0 : ℝ) - 1 / 2) = -(1 / 2) by norm_num,
    show ((1 : ℝ) ^ 2 - 1) / 2 = 0 by norm_num, show ((0 : ℝ) ^ 2 - 0) / 2 = 0 by norm_num,
    show (2 * (1 : ℝ) ^ 3 - 3 * 1 ^ 2 + 1) / 12 = 0 by norm_num,
    show (2 * (0 : ℝ) ^ 3 - 3 * 0 ^ 2 + 0) / 12 = 0 by norm_num] at h1 h2 h3
  have h3' : ∫ u in (0 : ℝ)..1, (((u ^ 2 - u) / 2 : ℝ) : ℂ) * (((n : ℝ) + u : ℝ) : ℂ) ^ (-s - 2) =
      (s + 2) * (∫ u in (0 : ℝ)..1, (((2 * u ^ 3 - 3 * u ^ 2 + u) / 12 : ℝ) : ℂ) * (((n : ℝ) + u : ℝ) : ℂ) ^ (-s - 3)) -
      (1 / 12 : ℂ) * ((((n + 1 : ℕ) : ℂ) ^ (-s - 1) - (n : ℂ) ^ (-s - 1)) / (-s - 1)) := by
    have hsplit : ∫ u in (0 : ℝ)..1, (((u ^ 2 - u) / 2 + 1 / 12 : ℝ) : ℂ) * (((n : ℝ) + u : ℝ) : ℂ) ^ (-s - 2) =
        (∫ u in (0 : ℝ)..1, (((u ^ 2 - u) / 2 : ℝ) : ℂ) * (((n : ℝ) + u : ℝ) : ℂ) ^ (-s - 2)) +
        (1 / 12 : ℂ) * ∫ u in (0 : ℝ)..1, (((n : ℝ) + u : ℝ) : ℂ) ^ (-s - 2) := by
      have hi1 : IntervalIntegrable (fun u : ℝ => (((u ^ 2 - u) / 2 : ℝ) : ℂ) * (((n : ℝ) + u : ℝ) : ℂ) ^ (-s - 2)) volume 0 1 :=
        ((Complex.continuous_ofReal.comp (((continuous_pow 2).sub continuous_id).div_const 2)).continuousOn.mul (hcont_pow (-s - 2))).intervalIntegrable
      have hi2 : IntervalIntegrable (fun u : ℝ => (1 / 12 : ℂ) * (((n : ℝ) + u : ℝ) : ℂ) ^ (-s - 2)) volume 0 1 :=
        (continuousOn_const.mul (hcont_pow (-s - 2))).intervalIntegrable
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hi1 hi2]
      refine intervalIntegral.integral_congr fun u _ => by push_cast; ring
    have hmul3 : ∫ u in (0 : ℝ)..1, (((2 * u ^ 3 - 3 * u ^ 2 + u) / 12 : ℝ) : ℂ) *
          ((-s - 2) * (((n : ℝ) + u : ℝ) : ℂ) ^ (-s - 3)) =
        (-s - 2) * ∫ u in (0 : ℝ)..1, (((2 * u ^ 3 - 3 * u ^ 2 + u) / 12 : ℝ) : ℂ) *
          (((n : ℝ) + u : ℝ) : ℂ) ^ (-s - 3) := by
      rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr fun u _ => by ring
    have h0_c : ((0 : ℝ) : ℂ) = 0 := by norm_num
    rw [hsplit, hpow_int, show -s - 2 - 1 = -s - 3 by ring, hmul3, h0_c] at h3
    linear_combination h3
  have h2' : ∫ u in (0 : ℝ)..1, ((u - 1 / 2 : ℝ) : ℂ) * (((n : ℝ) + u : ℝ) : ℂ) ^ (-s - 1) =
      (s + 1) * ∫ u in (0 : ℝ)..1, (((u ^ 2 - u) / 2 : ℝ) : ℂ) * (((n : ℝ) + u : ℝ) : ℂ) ^ (-s - 2) := by
    have hmul2 : ∫ u in (0 : ℝ)..1, (((u ^ 2 - u) / 2 : ℝ) : ℂ) *
          ((-s - 1) * (((n : ℝ) + u : ℝ) : ℂ) ^ (-s - 2)) =
        (-s - 1) * ∫ u in (0 : ℝ)..1, (((u ^ 2 - u) / 2 : ℝ) : ℂ) *
          (((n : ℝ) + u : ℝ) : ℂ) ^ (-s - 2) := by
      rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr fun u _ => by ring
    have h0_c : ((0 : ℝ) : ℂ) = 0 := by norm_num
    rw [show -s - 1 - 1 = -s - 2 by ring, hmul2, h0_c] at h2
    linear_combination h2
  have h1' : -s * ∫ u in (0 : ℝ)..1, ((u - 1 / 2 : ℝ) : ℂ) * (((n : ℝ) + u : ℝ) : ℂ) ^ (-s - 1) =
      (1 / 2 : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s) + (1 / 2 : ℂ) * (n : ℂ) ^ (-s) -
      ∫ u in (0 : ℝ)..1, (((n : ℝ) + u : ℝ) : ℂ) ^ (-s) := by
    have hmul1 : ∫ u in (0 : ℝ)..1, ((u - 1 / 2 : ℝ) : ℂ) * (-s * (((n : ℝ) + u : ℝ) : ℂ) ^ (-s - 1)) =
        -s * ∫ u in (0 : ℝ)..1, ((u - 1 / 2 : ℝ) : ℂ) * (((n : ℝ) + u : ℝ) : ℂ) ^ (-s - 1) := by
      rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr fun u _ => by ring
    have hone : ∫ u in (0 : ℝ)..1, ((1 : ℝ) : ℂ) * (((n : ℝ) + u : ℝ) : ℂ) ^ (-s) =
        ∫ u in (0 : ℝ)..1, (((n : ℝ) + u : ℝ) : ℂ) ^ (-s) := by simp
    have hhalf1 : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num
    have hhalf2 : ((-(1 / 2) : ℝ) : ℂ) = -(1 / 2 : ℂ) := by norm_num
    rw [hmul1, hone, hhalf1, hhalf2] at h1
    linear_combination h1
  have hne1 : -s - 1 ≠ 0 := fun h => hs (by linear_combination -h)
  have hcancel : (s + 1) * ((((n + 1 : ℕ) : ℂ) ^ (-s - 1) - (n : ℂ) ^ (-s - 1)) / (-s - 1)) =
      (n : ℂ) ^ (-s - 1) - ((n + 1 : ℕ) : ℂ) ^ (-s - 1) := by field_simp [hne1]; ring
  rw [h2', h3'] at h1'
  linear_combination -h1' + (s / 12 : ℂ) * hcancel

private lemma integrableOn_bernP3_pow {w : ℂ} (hw : -2 < w.re) :
    IntegrableOn (fun x : ℝ => (bernP3 x : ℂ) * (x : ℂ) ^ (-w - 3)) (Set.Ici (1 : ℝ)) := by
  have hr := ((integrableOn_Ioi_rpow_of_lt (by linarith : -w.re - 3 < -1) (by norm_num : (0:ℝ) < 1)).congr_set_ae
    Ioi_ae_eq_Ici.symm).const_mul (1 / 12 : ℝ)
  have hm : AEStronglyMeasurable (fun x : ℝ => (bernP3 x : ℂ) * (x : ℂ) ^ (-w - 3)) (volume.restrict (Set.Ici 1)) :=
    (Complex.continuous_ofReal.measurable.comp measurable_bernP3).aestronglyMeasurable.mul
      ((ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun x hx =>
        Or.inl (by simp; linarith [Set.mem_Ici.mp hx])).aestronglyMeasurable measurableSet_Ici)
  refine hr.mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
  have hx0 : 0 < x := by linarith [Set.mem_Ici.mp hx]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos hx0,
    show (-w - 3).re = -w.re - 3 by simp]
  exact mul_le_mul_of_nonneg_right (abs_bernP3_le x) (Real.rpow_nonneg hx0.le _)

private lemma diff_bernP3_int {w : ℂ} (hw : -2 < w.re) :
    DifferentiableAt ℂ (fun z => ∫ x in Set.Ici (1 : ℝ), (bernP3 x : ℂ) * (x : ℂ) ^ (-z - 3)) w := by
  set δ : ℝ := (w.re + 2) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hm_b : AEStronglyMeasurable (fun x : ℝ => (1 / 12 : ℝ) * (Real.log x * x ^ (-1 - δ))) (volume.restrict (Set.Ici 1)) := by
    have h1 : ContinuousOn (fun x : ℝ => Real.log x) (Set.Ici 1) :=
      Real.continuousOn_log.mono fun x hx => by change x ≠ 0; linarith [Set.mem_Ici.mp hx]
    have h2 : ContinuousOn (fun x : ℝ => x ^ (-1 - δ)) (Set.Ici 1) :=
      ContinuousOn.rpow_const continuousOn_id fun x hx => Or.inl (by change x ≠ 0; linarith [Set.mem_Ici.mp hx])
    exact ((continuousOn_const.mul (h1.mul h2)).aestronglyMeasurable measurableSet_Ici)
  have hbound_int : IntegrableOn (fun x : ℝ => (1 / 12 : ℝ) * (Real.log x * x ^ (-1 - δ))) (Set.Ici 1) := by
    refine (((integrableOn_Ioi_rpow_of_lt (by linarith : -1 - δ / 2 < -1) (by norm_num : (0:ℝ) < 1)).congr_set_ae
      Ioi_ae_eq_Ici.symm).const_mul (2 / (12 * δ))).mono' hm_b ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    have hx1 : 1 ≤ x := hx; have hx0 : 0 < x := by linarith
    rw [Real.norm_of_nonneg (mul_nonneg (by norm_num) (mul_nonneg (Real.log_nonneg hx1) (Real.rpow_nonneg hx0.le _)))]
    have hlog : Real.log x ≤ (2 / δ) * x ^ (δ / 2) := by
      have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 (δ / 2))
      rw [Real.log_rpow hx0] at h
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ]; linarith
    calc (1 / 12 : ℝ) * (Real.log x * x ^ (-1 - δ))
        ≤ (1 / 12) * (((2 / δ) * x ^ (δ / 2)) * x ^ (-1 - δ)) := by gcongr
      _ = (2 / (12 * δ)) * (x ^ (δ / 2) * x ^ (-1 - δ)) := by ring
      _ = (2 / (12 * δ)) * x ^ (-1 - δ / 2) := by rw [← Real.rpow_add hx0]; congr 2; ring
  have hbm : AEStronglyMeasurable (fun x : ℝ => (bernP3 x : ℂ)) (volume.restrict (Set.Ici 1)) :=
    (Complex.continuous_ofReal.measurable.comp measurable_bernP3).aestronglyMeasurable
  have hpow_m : ∀ z : ℂ, AEStronglyMeasurable (fun x : ℝ => (x : ℂ) ^ (-z - 3)) (volume.restrict (Set.Ici 1)) := fun z =>
    (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun x hx =>
      Or.inl (by simp; linarith [Set.mem_Ici.mp hx])).aestronglyMeasurable measurableSet_Ici
  have hlog_m : AEStronglyMeasurable (fun x : ℝ => -Complex.log (x : ℂ)) (volume.restrict (Set.Ici 1)) :=
    ((ContinuousOn.clog Complex.continuous_ofReal.continuousOn fun x hx =>
      Or.inl (by simp; linarith [Set.mem_Ici.mp hx])).neg).aestronglyMeasurable measurableSet_Ici
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Set.Ici (1 : ℝ)))
    (F := fun z x => (bernP3 x : ℂ) * (x : ℂ) ^ (-z - 3))
    (F' := fun z x => (bernP3 x : ℂ) * (-Complex.log (x : ℂ) * (x : ℂ) ^ (-z - 3)))
    (bound := fun x => (1 / 12 : ℝ) * (Real.log x * x ^ (-1 - δ)))
    (s := Metric.ball w δ) (Metric.ball_mem_nhds w hδ)
    (Filter.Eventually.of_forall fun z => hbm.mul (hpow_m z))
    (integrableOn_bernP3_pow hw)
    (hbm.mul (hlog_m.mul (hpow_m w)))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx z hz
      have hx1 : 1 ≤ x := hx; have hx0 : 0 < x := by linarith
      have hzre : -2 + δ ≤ z.re := by
        have := (Complex.abs_re_le_norm (z - w)).trans (mem_ball_iff_norm.mp hz).le
        simp only [Complex.sub_re] at this; linarith [(abs_le.mp this).1, show δ = (w.re + 2) / 2 from rfl]
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        ← Complex.ofReal_log hx0.le, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg hx1),
        Complex.norm_cpow_eq_rpow_re_of_pos hx0, show (-z - 3).re = -z.re - 3 by simp]
      refine mul_le_mul (abs_bernP3_le x) (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)) (Real.log_nonneg hx1))
        (mul_nonneg (Real.log_nonneg hx1) (Real.rpow_nonneg hx0.le _)) (by norm_num))
    hbound_int
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx z _
      have hx0 : 0 < x := by linarith [Set.mem_Ici.mp hx]
      have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
      have hcp : HasDerivAt (fun v : ℂ => (x : ℂ) ^ (-v - 3)) (-Complex.log (x : ℂ) * (x : ℂ) ^ (-z - 3)) z := by
        have heq : (fun v : ℂ => (x : ℂ) ^ (-v - 3)) = fun v => Complex.exp (Complex.log (x : ℂ) * (-v - 3)) := by
          ext v; rw [Complex.cpow_def_of_ne_zero hx_ne]
        rw [heq]
        refine (((hasDerivAt_id z).neg.sub_const 3).const_mul (Complex.log (x : ℂ)) |>.cexp).congr_deriv ?_
        rw [← Complex.cpow_def_of_ne_zero hx_ne, show (-id) z = -z from rfl]; ring
      exact hcp.const_mul _)
  exact hd.2.differentiableAt

private lemma analyticOnNhd_Z_em :
    AnalyticOnNhd ℂ (fun w : ℂ => if w = 1 then 1 else (w - 1) * riemannZeta w) {w : ℂ | -2 < w.re} := by
  let Z : ℂ → ℂ := fun w => if w = 1 then 1 else (w - 1) * riemannZeta w
  intro w _
  by_cases hw1 : w = 1
  · subst hw1
    have hcont : ContinuousAt Z 1 := by
      rw [ContinuousAt, show Z 1 = 1 by simp [Z]]
      have hres := riemannZeta_residue_one
      rw [Metric.tendsto_nhdsWithin_nhds] at hres
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨δ, hδ, h⟩ := hres ε hε
      rw [Metric.eventually_nhds_iff]
      refine ⟨δ, hδ, fun z hz => ?_⟩
      by_cases hz1 : z = 1
      · subst hz1; simp [Z, hε]
      · simp only [Z, hz1, ↓reduceIte]; exact h hz1 hz
    have hdiff_ev : ∀ᶠ z in 𝓝[≠] (1 : ℂ), DifferentiableAt ℂ Z z :=
      Filter.Eventually.mono self_mem_nhdsWithin fun z hz => by
        have hloc : Z =ᶠ[𝓝 z] fun u => (u - 1) * riemannZeta u :=
          Filter.Eventually.mono (isOpen_ne.mem_nhds hz) fun u hu => by simp [Z, hu]
        exact (((differentiableAt_id.sub (differentiableAt_const 1)).mul (differentiableAt_riemannZeta hz)).congr_of_eventuallyEq hloc)
    exact Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hdiff_ev hcont
  · have hdiff_ev : ∀ᶠ z in 𝓝 w, DifferentiableAt ℂ Z z :=
      Filter.Eventually.mono (isOpen_ne.mem_nhds hw1) fun z hz => by
        have hloc : Z =ᶠ[𝓝 z] fun u => (u - 1) * riemannZeta u :=
          Filter.Eventually.mono (isOpen_ne.mem_nhds hz) fun u hu => by simp [Z, hu]
        exact (((differentiableAt_id.sub (differentiableAt_const 1)).mul (differentiableAt_riemannZeta hz)).congr_of_eventuallyEq hloc)
    exact Complex.analyticAt_iff_eventually_differentiableAt.mpr hdiff_ev

private lemma zeta_eq_em_gt1 {w : ℂ} (hw : 1 < w.re) :
    riemannZeta w = 1 / (w - 1) + 1 / 2 + w / 12 -
      w * (w + 1) * (w + 2) * ∫ x in Set.Ici (1 : ℝ), (bernP3 x : ℂ) * (x : ℂ) ^ (-w - 3) := by
  have hInt : ∀ z : ℂ, -2 < z.re →
      IntegrableOn (fun x : ℝ => (bernP3 x : ℂ) * (x : ℂ) ^ (-z - 3)) (Set.Ici (1 : ℝ)) := fun _ hz =>
    integrableOn_bernP3_pow hz
  have hne1 : w ≠ 1 := fun h => by rw [h] at hw; simp at hw
  have hne_m1 : w ≠ -1 := fun h => by rw [h] at hw; simp at hw; linarith
  have hpart : ∀ M : ℕ, 1 ≤ M →
      ∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ (-w) - ∫ x in (1 : ℝ)..((M + 1 : ℕ) : ℝ), (x : ℂ) ^ (-w) =
      (1 / 2 : ℂ) * (1 - ((M + 1 : ℕ) : ℂ) ^ (-w)) +
      (w / 12 : ℂ) * (1 - ((M + 1 : ℕ) : ℂ) ^ (-w - 1)) -
      w * (w + 1) * (w + 2) * ∫ x in (1 : ℝ)..((M + 1 : ℕ) : ℝ), (bernP3 x : ℂ) * (x : ℂ) ^ (-w - 3) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => simpa using zeta_unit_em 1 le_rfl w hne_m1
    | succ k hk ih =>
      have hu := zeta_unit_em (k + 1) (by omega) w hne_m1
      have hint_p : ∫ x in (1 : ℝ)..((k + 1 + 1 : ℕ) : ℝ), (x : ℂ) ^ (-w) =
          (∫ x in (1 : ℝ)..((k + 1 : ℕ) : ℝ), (x : ℂ) ^ (-w)) +
          ∫ x in ((k + 1 : ℕ) : ℝ)..((k + 1 + 1 : ℕ) : ℝ), (x : ℂ) ^ (-w) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun x hx =>
            Or.inl (by rw [Set.uIcc_of_le (by exact_mod_cast (by omega : 1 ≤ k + 1))] at hx; simp; linarith [hx.1])).intervalIntegrable
          (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun x hx =>
            Or.inl (by
              rw [Set.uIcc_of_le (show ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 + 1 : ℕ) : ℝ) by exact_mod_cast (by omega : k + 1 ≤ k + 1 + 1))] at hx
              simp only [Complex.ofReal_re]; linarith [hx.1, (show (0 : ℝ) < (k + 1 : ℕ) by positivity)])).intervalIntegrable).symm
      have hint_b : ∫ x in (1 : ℝ)..((k + 1 + 1 : ℕ) : ℝ), (bernP3 x : ℂ) * (x : ℂ) ^ (-w - 3) =
          (∫ x in (1 : ℝ)..((k + 1 : ℕ) : ℝ), (bernP3 x : ℂ) * (x : ℂ) ^ (-w - 3)) +
          ∫ x in ((k + 1 : ℕ) : ℝ)..((k + 1 + 1 : ℕ) : ℝ), (bernP3 x : ℂ) * (x : ℂ) ^ (-w - 3) :=
        (intervalIntegral.integral_add_adjacent_intervals
          ((hInt w (by linarith)).mono_set (by intro x hx; rw [Set.uIcc_of_le (by exact_mod_cast (by omega : 1 ≤ k + 1))] at hx; exact hx.1)).intervalIntegrable
          ((hInt w (by linarith)).mono_set (by intro x hx; rw [Set.uIcc_of_le (by exact_mod_cast (by omega : k + 1 ≤ k + 2))] at hx; exact le_trans (by exact_mod_cast (by omega : 1 ≤ k + 1)) hx.1)).intervalIntegrable).symm
      have hsum_s : ∑ n ∈ Finset.Icc 1 (k + 1), (n : ℂ) ^ (-w) =
          (∑ n ∈ Finset.Icc 1 k, (n : ℂ) ^ (-w)) + ((k + 1 : ℕ) : ℂ) ^ (-w) := by
        rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by ext m; simp; omega,
          Finset.sum_insert (by simp)]; ring
      rw [hsum_s, hint_p, hint_b]; linear_combination ih + hu
  have hpow_int : ∀ M : ℕ, 1 ≤ M →
      ∫ x in (1 : ℝ)..((M + 1 : ℕ) : ℝ), (x : ℂ) ^ (-w) =
      (((M + 1 : ℕ) : ℂ) ^ (1 - w) - 1) / (1 - w) := fun M _ => by
    have h1M : (1 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ M + 1)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun v : ℝ => (v : ℂ) ^ (1 - w) / (1 - w))
      (f' := fun v : ℝ => (v : ℂ) ^ (-w))
      (fun x hx => by
        rw [Set.uIcc_of_le h1M] at hx
        have hpos : 0 < x := by linarith [hx.1]
        have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
        have hlog : HasDerivAt (fun v : ℝ => Real.log v) x⁻¹ x := Real.hasDerivAt_log hpos.ne'
        have hev : (fun v : ℝ => (v : ℂ) ^ (1 - w)) =ᶠ[𝓝 x]
            fun v : ℝ => Complex.exp (((Real.log v : ℝ) : ℂ) * (1 - w)) := by
          filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds (show x ∈ {v : ℝ | 0 < v} from hpos)] with v hv
          have hv0 : 0 < v := hv
          rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hv0.ne'),
            show Complex.log (v : ℂ) = ((Real.log v : ℝ) : ℂ) from (Complex.ofReal_log hv0.le).symm]
        have hd : HasDerivAt (fun v : ℝ => (v : ℂ) ^ (1 - w))
            ((1 - w) * (x : ℂ) ^ (-w)) x := by
          refine (((hlog.ofReal_comp).mul_const (1 - w)).cexp.congr_of_eventuallyEq hev).congr_deriv ?_
          rw [Complex.ofReal_log hpos.le, ← Complex.cpow_def_of_ne_zero hx_ne,
            Complex.ofReal_inv, ← Complex.cpow_neg_one (x : ℂ)]
          calc (x : ℂ) ^ (1 - w) * ((x : ℂ) ^ (-1 : ℂ) * (1 - w))
              = (1 - w) * ((x : ℂ) ^ (1 - w) * (x : ℂ) ^ (-1 : ℂ)) := by ring
            _ = (1 - w) * (x : ℂ) ^ (-w) := by rw [← Complex.cpow_add _ _ hx_ne]; congr 2; ring
        simpa [sub_ne_zero.mpr hne1.symm] using hd.div_const (1 - w))
      (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun x hx =>
        Or.inl (by rw [Set.uIcc_of_le h1M] at hx; simp only [Complex.ofReal_re]; linarith [hx.1])).intervalIntegrable
    rw [hftc, Complex.ofReal_natCast, Complex.ofReal_one, Complex.one_cpow]; ring
  have ht_zero : ∀ a : ℝ, a < 0 → Tendsto (fun M : ℕ => ((M + 1 : ℕ) : ℝ) ^ a) atTop (𝓝 0) := fun a ha =>
    (tendsto_rpow_neg_atTop (by linarith : 0 < -a)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)) |>.congr fun M => by simp
  have ht_pow : ∀ c : ℂ, c.re < 0 → Tendsto (fun M : ℕ => ((M + 1 : ℕ) : ℂ) ^ c) atTop (𝓝 0) := fun c hc =>
    tendsto_zero_iff_norm_tendsto_zero.mpr ((ht_zero c.re hc).congr fun M => by
      have hp : 0 < M + 1 := by omega
      exact (Complex.norm_natCast_cpow_of_pos hp c).symm)
  have ht_L : Tendsto (fun M : ℕ => ∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ (-w) -
      (((M + 1 : ℕ) : ℂ) ^ (1 - w) - 1) / (1 - w)) atTop (𝓝 (riemannZeta w - 1 / (w - 1))) := by
    have hw_ne0 : w ≠ 0 := fun h => by rw [h] at hw; simp at hw; linarith
    have hsm : Summable (fun n : ℕ => (1 : ℂ) / (n : ℂ) ^ w) :=
      Summable.of_norm_bounded (g := fun n : ℕ => (n : ℝ) ^ (-w.re))
        (Real.summable_nat_rpow.mpr (by linarith)) fun n => by
        by_cases hn0 : n = 0
        · subst hn0; simp [Complex.zero_cpow hw_ne0]; exact Real.rpow_nonneg le_rfl _
        · rw [norm_div, norm_one, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0),
            one_div, Real.rpow_neg (Nat.cast_nonneg _)]
    have hs : HasSum (fun n : ℕ => if n = 0 then (0 : ℂ) else (n : ℂ) ^ (-w)) (riemannZeta w) := by
      have h1 : HasSum (fun n : ℕ => (1 : ℂ) / (n : ℂ) ^ w) (riemannZeta w) := by
        rw [zeta_eq_tsum_one_div_nat_cpow hw]; exact hsm.hasSum
      refine h1.congr_fun fun n => ?_
      by_cases hn0 : n = 0
      · subst hn0; simp [Complex.zero_cpow hw_ne0]
      · simp [hn0, Complex.cpow_neg, one_div]
    have hts_sum : Tendsto (fun M : ℕ => ∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ (-w)) atTop (𝓝 (riemannZeta w)) := by
      have h := hs.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
      refine h.congr fun M => ?_
      dsimp only [Function.comp_apply]
      rw [show Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) by ext m; simp; omega,
        Finset.sum_insert (by simp)]; simp only [↓reduceIte, zero_add]
      exact Finset.sum_congr rfl fun n hn => by
        have hn1 := (Finset.mem_Icc.mp hn).1; exact if_neg (by omega)
    have ht_int : Tendsto (fun M : ℕ => (((M + 1 : ℕ) : ℂ) ^ (1 - w) - 1) / (1 - w)) atTop (𝓝 (1 / (w - 1))) := by
      have h1 := ((ht_pow (1 - w) (by simp; linarith)).sub_const 1).div_const (1 - w)
      simpa [show (-1 : ℂ) / (1 - w) = 1 / (w - 1) by field_simp [sub_ne_zero.mpr hne1, sub_ne_zero.mpr hne1.symm]; ring] using h1
    exact hts_sum.sub ht_int
  have ht_R : Tendsto (fun M : ℕ =>
      (1 / 2 : ℂ) * (1 - ((M + 1 : ℕ) : ℂ) ^ (-w)) +
      (w / 12 : ℂ) * (1 - ((M + 1 : ℕ) : ℂ) ^ (-w - 1)) -
      w * (w + 1) * (w + 2) * ∫ x in (1 : ℝ)..((M + 1 : ℕ) : ℝ), (bernP3 x : ℂ) * (x : ℂ) ^ (-w - 3)) atTop
      (𝓝 (1 / 2 + w / 12 - w * (w + 1) * (w + 2) *
        ∫ x in Set.Ici (1 : ℝ), (bernP3 x : ℂ) * (x : ℂ) ^ (-w - 3))) := by
    have ht1 : Tendsto (fun M : ℕ => (1 / 2 : ℂ) * (1 - ((M + 1 : ℕ) : ℂ) ^ (-w))) atTop (𝓝 (1 / 2)) := by
      have := ((tendsto_const_nhds (x := (1 : ℂ))).sub (ht_pow (-w) (by simp; linarith))).const_mul (1 / 2 : ℂ)
      rwa [sub_zero, mul_one] at this
    have ht2 : Tendsto (fun M : ℕ => (w / 12 : ℂ) * (1 - ((M + 1 : ℕ) : ℂ) ^ (-w - 1))) atTop (𝓝 (w / 12)) := by
      have := ((tendsto_const_nhds (x := (1 : ℂ))).sub (ht_pow (-w - 1) (by simp; linarith))).const_mul (w / 12 : ℂ)
      rwa [sub_zero, mul_one] at this
    have ht3 : Tendsto (fun M : ℕ => ∫ x in (1 : ℝ)..((M + 1 : ℕ) : ℝ), (bernP3 x : ℂ) * (x : ℂ) ^ (-w - 3))
        atTop (𝓝 (∫ x in Set.Ici (1 : ℝ), (bernP3 x : ℂ) * (x : ℂ) ^ (-w - 3))) := by
      rw [integral_Ici_eq_integral_Ioi]
      exact MeasureTheory.intervalIntegral_tendsto_integral_Ioi 1
        (f := fun x : ℝ => (bernP3 x : ℂ) * (x : ℂ) ^ (-w - 3))
        ((hInt w (by linarith)).mono_set Ioi_subset_Ici_self)
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    exact (ht1.add ht2).sub (ht3.const_mul (w * (w + 1) * (w + 2)))
  have heq_ev : (fun M : ℕ => ∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ (-w) -
      (((M + 1 : ℕ) : ℂ) ^ (1 - w) - 1) / (1 - w)) =ᶠ[atTop]
      (fun M : ℕ => (1 / 2 : ℂ) * (1 - ((M + 1 : ℕ) : ℂ) ^ (-w)) +
      (w / 12 : ℂ) * (1 - ((M + 1 : ℕ) : ℂ) ^ (-w - 1)) -
      w * (w + 1) * (w + 2) * ∫ x in (1 : ℝ)..((M + 1 : ℕ) : ℝ), (bernP3 x : ℂ) * (x : ℂ) ^ (-w - 3)) :=
    Filter.Eventually.mono (eventually_ge_atTop 1) fun M hM => by
      dsimp only; rw [← hpow_int M hM]; exact hpart M hM
  have hzeta_eq := tendsto_nhds_unique (ht_L.congr' heq_ev) ht_R
  linear_combination hzeta_eq

lemma zeta_euler_maclaurin_3 {s : ℂ} (hs : -2 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s = 1 / (s - 1) + 1 / 2 + s / 12 -
      s * (s + 1) * (s + 2) * ∫ x in Set.Ici (1 : ℝ), (bernP3 x : ℂ) * (x : ℂ) ^ (-s - 3) := by
  let ZEM : ℂ → ℂ := fun w => 1 + (w - 1) / 2 + w * (w - 1) / 12 -
    w * (w - 1) * (w + 1) * (w + 2) * ∫ x in Set.Ici (1 : ℝ), (bernP3 x : ℂ) * (x : ℂ) ^ (-w - 3)
  have hZEM_an : AnalyticOnNhd ℂ ZEM {w : ℂ | -2 < w.re} := by
    refine DifferentiableOn.analyticOnNhd ?_ (isOpen_lt continuous_const Complex.continuous_re)
    intro w hw
    have hp1 : DifferentiableAt ℂ (fun z : ℂ => 1 + (z - 1) / 2 + z * (z - 1) / 12) w :=
      ((differentiableAt_const (1 : ℂ)).fun_add ((differentiableAt_id.sub_const (1 : ℂ)).div_const (2 : ℂ))).fun_add
        ((differentiableAt_id.fun_mul (differentiableAt_id.sub_const (1 : ℂ))).div_const (12 : ℂ))
    have hp2 : DifferentiableAt ℂ (fun z : ℂ => z * (z - 1) * (z + 1) * (z + 2)) w :=
      ((differentiableAt_id.fun_mul (differentiableAt_id.sub_const (1 : ℂ))).fun_mul
        (differentiableAt_id.add_const (1 : ℂ))).fun_mul (differentiableAt_id.add_const (2 : ℂ))
    exact (hp1.fun_sub (hp2.fun_mul (diff_bernP3_int hw))).differentiableWithinAt
  let Z : ℂ → ℂ := fun w => if w = 1 then 1 else (w - 1) * riemannZeta w
  have heq_gt1 : ∀ w : ℂ, 1 < w.re → Z w = ZEM w := fun w hw => by
    have hne1 : w ≠ 1 := fun h => by rw [h] at hw; simp at hw
    simp only [Z, hne1, ↓reduceIte, ZEM, zeta_eq_em_gt1 hw]
    field_simp [sub_ne_zero.mpr hne1]
  have hall := analyticOnNhd_Z_em.eqOn_of_preconnected_of_eventuallyEq hZEM_an
    (convex_halfSpace_re_gt (-2 : ℝ)).isPreconnected
    (show (2 : ℂ) ∈ {w : ℂ | -2 < w.re} by simp)
    (Filter.Eventually.mono ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (2 : ℂ) ∈ {w : ℂ | 1 < w.re} by simp)) heq_gt1) hs
  simp only [Z, hs1, ↓reduceIte, ZEM] at hall
  have hne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  apply mul_left_cancel₀ hne
  rw [hall]; field_simp [hne]

lemma zeta_poly_bound {s : ℂ} (hs : -1 ≤ s.re) (hs1 : 1 / 2 ≤ ‖s - 1‖) :
    ‖riemannZeta s‖ ≤ 4 + ‖s‖ / 12 + ‖s * (s + 1) * (s + 2)‖ / 12 := by
  have hne1 : s ≠ 1 := fun h => by rw [h] at hs1; simp at hs1; linarith
  rw [zeta_euler_maclaurin_3 (by linarith) hne1]
  have hint : ‖∫ x in Set.Ici (1 : ℝ), (bernP3 x : ℂ) * (x : ℂ) ^ (-s - 3)‖ ≤ 1 / 12 := by
    have hdom := ((integrableOn_Ioi_rpow_of_lt (by norm_num : -(2 : ℝ) < -1) (by norm_num : (0:ℝ) < 1)).congr_set_ae
      Ioi_ae_eq_Ici.symm).const_mul (1 / 12 : ℝ)
    have hval : ∫ x in Set.Ici (1 : ℝ), (1 / 12 : ℝ) * x ^ (-(2 : ℝ)) = 1 / 12 := by
      rw [integral_const_mul, integral_Ici_eq_integral_Ioi, integral_Ioi_rpow_of_lt (by norm_num) (by norm_num)]
      norm_num
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) hdom ?_).trans_eq hval)
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    have hx1 : 1 ≤ x := hx; have hx0 : 0 < x := by linarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos hx0,
      show (-s - 3).re = -s.re - 3 by simp]
    exact mul_le_mul (abs_bernP3_le x) (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
      (Real.rpow_nonneg hx0.le _) (by norm_num)
  have h1s : ‖(1 : ℂ) / (s - 1)‖ ≤ 2 := by
    rw [norm_div, norm_one]; exact (div_le_iff₀ (by linarith)).mpr (by linarith)
  calc _ ≤ ‖(1 : ℂ) / (s - 1) + 1 / 2 + s / 12‖ + ‖s * (s + 1) * (s + 2) * ∫ x in Set.Ici (1 : ℝ), (bernP3 x : ℂ) * (x : ℂ) ^ (-s - 3)‖ := norm_sub_le _ _
    _ ≤ ‖(1 : ℂ) / (s - 1) + 1 / 2‖ + ‖s / 12‖ + ‖s * (s + 1) * (s + 2)‖ * ‖∫ x in Set.Ici (1 : ℝ), (bernP3 x : ℂ) * (x : ℂ) ^ (-s - 3)‖ := by
        rw [norm_mul (s * (s + 1) * (s + 2))]; linarith [norm_add_le ((1 : ℂ) / (s - 1) + 1 / 2) (s / 12)]
    _ ≤ ‖(1 : ℂ) / (s - 1)‖ + ‖(1 / 2 : ℂ)‖ + ‖s‖ / 12 + ‖s * (s + 1) * (s + 2)‖ * (1 / 12) := by
        rw [norm_div s 12, Complex.norm_ofNat]
        linarith [norm_add_le ((1 : ℂ) / (s - 1)) (1 / 2 : ℂ),
          mul_le_mul_of_nonneg_left hint (norm_nonneg (s * (s + 1) * (s + 2)))]
    _ ≤ 4 + ‖s‖ / 12 + ‖s * (s + 1) * (s + 2)‖ / 12 := by
        rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]; linarith

lemma zeta_poly_bound_quarter {s : ℂ} (hs : -1 ≤ s.re) (hs1 : 1 / 4 ≤ ‖s - 1‖) :
    ‖riemannZeta s‖ ≤ 6 + ‖s‖ / 12 + ‖s * (s + 1) * (s + 2)‖ / 12 := by
  have hne1 : s ≠ 1 := fun h => by rw [h] at hs1; simp at hs1; linarith
  rw [zeta_euler_maclaurin_3 (by linarith) hne1]
  have hint : ‖∫ x in Set.Ici (1 : ℝ), (bernP3 x : ℂ) * (x : ℂ) ^ (-s - 3)‖ ≤ 1 / 12 := by
    have hdom := ((integrableOn_Ioi_rpow_of_lt (by norm_num : -(2 : ℝ) < -1) (by norm_num : (0:ℝ) < 1)).congr_set_ae
      Ioi_ae_eq_Ici.symm).const_mul (1 / 12 : ℝ)
    have hval : ∫ x in Set.Ici (1 : ℝ), (1 / 12 : ℝ) * x ^ (-(2 : ℝ)) = 1 / 12 := by
      rw [integral_const_mul, integral_Ici_eq_integral_Ioi, integral_Ioi_rpow_of_lt (by norm_num) (by norm_num)]
      norm_num
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) hdom ?_).trans_eq hval)
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    have hx1 : 1 ≤ x := hx; have hx0 : 0 < x := by linarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos hx0,
      show (-s - 3).re = -s.re - 3 by simp]
    exact mul_le_mul (abs_bernP3_le x) (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
      (Real.rpow_nonneg hx0.le _) (by norm_num)
  have h1s : ‖(1 : ℂ) / (s - 1)‖ ≤ 4 := by
    rw [norm_div, norm_one]; exact (div_le_iff₀ (by linarith)).mpr (by linarith)
  calc _ ≤ ‖(1 : ℂ) / (s - 1) + 1 / 2 + s / 12‖ + ‖s * (s + 1) * (s + 2) * ∫ x in Set.Ici (1 : ℝ), (bernP3 x : ℂ) * (x : ℂ) ^ (-s - 3)‖ := norm_sub_le _ _
    _ ≤ ‖(1 : ℂ) / (s - 1) + 1 / 2‖ + ‖s / 12‖ + ‖s * (s + 1) * (s + 2)‖ * ‖∫ x in Set.Ici (1 : ℝ), (bernP3 x : ℂ) * (x : ℂ) ^ (-s - 3)‖ := by
        rw [norm_mul (s * (s + 1) * (s + 2))]; linarith [norm_add_le ((1 : ℂ) / (s - 1) + 1 / 2) (s / 12)]
    _ ≤ ‖(1 : ℂ) / (s - 1)‖ + ‖(1 / 2 : ℂ)‖ + ‖s‖ / 12 + ‖s * (s + 1) * (s + 2)‖ * (1 / 12) := by
        rw [norm_div s 12, Complex.norm_ofNat]
        linarith [norm_add_le ((1 : ℂ) / (s - 1)) (1 / 2 : ℂ),
          mul_le_mul_of_nonneg_left hint (norm_nonneg (s * (s + 1) * (s + 2)))]
    _ ≤ 6 + ‖s‖ / 12 + ‖s * (s + 1) * (s + 2)‖ / 12 := by
        rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]; linarith

end BH04
end

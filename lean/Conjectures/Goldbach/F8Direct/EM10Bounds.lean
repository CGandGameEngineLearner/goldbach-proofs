import Mathlib


namespace F8Direct.EM10
open Finset
noncomputable section

private theorem b5 : bernoulli' 5 = 0 := by
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ,Nat.choose]

private theorem b6 : bernoulli' 6 = 1/42 := by
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ,Nat.choose,b5]

private theorem b7 : bernoulli' 7 = 0 := by
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ,Nat.choose,b5,b6]

private theorem b8 : bernoulli' 8 = -1/30 := by
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ,Nat.choose,b5,b6,b7]

private theorem b9 : bernoulli' 9 = 0 := by
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ,Nat.choose,b5,b6,b7,b8]

private theorem b10 : bernoulli' 10 = 5/66 := by
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ,Nat.choose,b5,b6,b7,b8,b9]

theorem bernoulli_ten (x : ℝ) : bernoulliFun 10 x =
    x^10-5*x^9+(15/2)*x^8-7*x^6+5*x^4-(3/2)*x^2+5/66 := by
  norm_num [bernoulliFun,Polynomial.bernoulli_def,Finset.sum_range_succ,
    bernoulli,Nat.choose,b5,b6,b7,b8,b9,b10]
  ring

theorem bernoulli_ten_abs_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |bernoulliFun 10 x| ≤ 5/66 := by
  let v := x*(1-x)
  have hv0 : 0 ≤ v := mul_nonneg hx0 (by linarith)
  have hv1 : v ≤ 1/4 := by dsimp [v]; nlinarith [sq_nonneg (x-1/2)]
  have he : bernoulliFun 10 x = 5/66-(v^5+(5/2)*v^4+3*v^3+(3/2)*v^2) := by
    rw [bernoulli_ten]
    dsimp [v]
    ring
  have hp0 : 0 ≤ v^5+(5/2)*v^4+3*v^3+(3/2)*v^2 := by positivity
  have hp1 : v^5+(5/2)*v^4+3*v^3+(3/2)*v^2 ≤ 155/1024 := by
    calc v^5+(5/2)*v^4+3*v^3+(3/2)*v^2
        ≤ (1/4:ℝ)^5+(5/2)*(1/4:ℝ)^4+3*(1/4:ℝ)^3+(3/2)*(1/4:ℝ)^2 := by gcongr
      _ = 155/1024 := by norm_num
  rw [he,abs_le]
  constructor <;> linarith

theorem periodic_bernoulli_ten_abs_le (x : ℝ) :
    |bernoulliFun 10 (Int.fract x)| ≤ 5/66 :=
  bernoulli_ten_abs_le (Int.fract_nonneg x) (Int.fract_lt_one x).le

theorem pure_rational_remainder_budget :
    (1000121:ℝ)^5/(11975040*19*20^19) < 21/25000 := by norm_num

theorem remainder_budget_fits : (21/25000:ℝ) < 7/8000 := by norm_num

end
end F8Direct.EM10

namespace F8Direct.EM10
open Finset
noncomputable section

theorem norm_factor_sq_le {σ : ℝ} (hσ0 : 1/2 ≤ σ) (hσ1 : σ ≤ 5/4)
    {j : ℕ} (hj : j < 10) :
    ‖((σ : ℂ) + 1000 * Complex.I) + j‖ ^ 2 ≤ 1000121 := by
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hj9 : (j : ℝ) ≤ 9 := by exact_mod_cast (show j ≤ 9 by omega)
  have hlow : 0 ≤ σ + j := by linarith
  have hhigh : σ + j ≤ 11 := by linarith
  rw [Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.natCast_re, Complex.natCast_im]
  norm_num
  nlinarith [mul_nonneg hlow (sub_nonneg.mpr hhigh)]

theorem norm_rising_ten_le {σ : ℝ} (hσ0 : 1/2 ≤ σ) (hσ1 : σ ≤ 5/4) :
    ‖∏ j ∈ Finset.range 10, (((σ : ℂ) + 1000 * Complex.I) + j)‖ ≤
      (1000121 : ℝ)^5 := by
  let f : ℕ → ℂ := fun j => ((σ : ℂ) + 1000 * Complex.I) + j
  have hprod : (∏ j ∈ Finset.range 10, ‖f j‖ ^ 2) ≤ (1000121 : ℝ)^10 := by
    calc (∏ j ∈ Finset.range 10, ‖f j‖ ^ 2)
        ≤ ∏ _j ∈ Finset.range 10, (1000121 : ℝ) := by
          exact Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun j hj =>
            norm_factor_sq_le hσ0 hσ1 (Finset.mem_range.mp hj))
      _ = (1000121 : ℝ)^10 := by simp
  have hs : ‖∏ j ∈ Finset.range 10, f j‖ ^ 2 ≤ ((1000121 : ℝ)^5)^2 := by
    rw [norm_prod, ← Finset.prod_pow]
    convert hprod using 1 <;> norm_num [← pow_mul]
  have hp : (0 : ℝ) ≤ (1000121 : ℝ)^5 := by positivity
  nlinarith [norm_nonneg (∏ j ∈ Finset.range 10, f j)]

theorem ascPochhammer_eq_prod (n : ℕ) (s : ℂ) :
    (ascPochhammer ℂ n).eval s = ∏ j ∈ Finset.range n, (s + j) := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_eval, ih, Finset.prod_range_succ]

theorem norm_ascPochhammer_ten_le {σ : ℝ}
    (hσ0 : 1/2 ≤ σ) (hσ1 : σ ≤ 5/4) :
    ‖(ascPochhammer ℂ 10).eval ((σ : ℂ) + 1000 * Complex.I)‖ ≤
      (1000121 : ℝ)^5 := by
  rw [ascPochhammer_eq_prod]
  exact norm_rising_ten_le hσ0 hσ1

end
end F8Direct.EM10

namespace F8Direct.EM10
open Set MeasureTheory
noncomputable section

theorem tail_envelope_integrable :
    IntegrableOn (fun x : ℝ => x ^ (-21/2 : ℝ)) (Ioi 400) :=
  integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)

theorem tail_envelope_integral :
    (∫ x : ℝ in Ioi 400, x ^ (-21/2 : ℝ)) = 2 / (19 * (20 : ℝ)^19) := by
  have hp : (400 : ℝ)^(-19/2 : ℝ) = 1/(20 : ℝ)^19 := by
    calc
      (400 : ℝ)^(-19/2 : ℝ) = ((20 : ℝ)^(2 : ℝ))^(-19/2 : ℝ) := by norm_num
      _ = (20 : ℝ)^(-19 : ℝ) := by rw [← Real.rpow_mul (by norm_num)]; norm_num
      _ = 1/(20 : ℝ)^19 := by norm_num
  rw [integral_Ioi_rpow_of_lt (by norm_num : (-21/2 : ℝ) < -1) (by norm_num)]
  rw [show (-21/2 : ℝ)+1 = -19/2 by norm_num, hp]
  norm_num

theorem norm_tail_power_le {σ a x : ℝ} (hσ : 1/2 ≤ σ) (ha : 0 ≤ a)
    (hx : 400 ≤ x) :
    ‖((x+a : ℝ) : ℂ) ^ (-((σ : ℂ) + 1000*Complex.I)-10)‖ ≤ x^(-21/2 : ℝ) := by
  have hx0 : 0 < x := by linarith
  have hxa : 0 < x+a := by linarith
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hxa]
  have hexp : (-((σ : ℂ) + 1000*Complex.I)-10).re = -σ-10 := by simp
  rw [hexp]
  calc (x+a)^(-σ-10) ≤ (x+a)^(-21/2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ ≤ x^(-21/2 : ℝ) := Real.rpow_le_rpow_of_nonpos hx0 (by linarith) (by norm_num)

def tailIntegrand (σ a x : ℝ) : ℂ :=
  (bernoulliFun 10 (Int.fract x) : ℂ) *
    ((x+a : ℝ) : ℂ)^(-((σ : ℂ)+1000*Complex.I)-10)

theorem norm_tailIntegrand_le {σ a x : ℝ} (hσ : 1/2 ≤ σ) (ha : 0 ≤ a)
    (hx : 400 ≤ x) :
    ‖tailIntegrand σ a x‖ ≤ (5/66 : ℝ)*x^(-21/2 : ℝ) := by
  dsimp [tailIntegrand]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul (periodic_bernoulli_ten_abs_le x)
    (norm_tail_power_le hσ ha hx) (norm_nonneg _) (by norm_num)

theorem tailIntegrand_integrable {σ a : ℝ} (hσ : 1/2 ≤ σ) (ha : 0 ≤ a) :
    IntegrableOn (tailIntegrand σ a) (Ioi 400) := by
  have hm : AEStronglyMeasurable (tailIntegrand σ a) (volume.restrict (Ioi 400)) := by
    apply Measurable.aestronglyMeasurable
    unfold tailIntegrand
    fun_prop
  refine (tail_envelope_integrable.const_mul (5/66 : ℝ)).mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact norm_tailIntegrand_le hσ ha (le_of_lt hx)

theorem norm_tail_integral_le {σ a : ℝ} (hσ : 1/2 ≤ σ) (ha : 0 ≤ a) :
    ‖∫ x : ℝ in Ioi 400, tailIntegrand σ a x‖ ≤
      (5/66 : ℝ) * (2/(19*(20 : ℝ)^19)) := by
  calc ‖∫ x : ℝ in Ioi 400, tailIntegrand σ a x‖
      ≤ ∫ x : ℝ in Ioi 400, (5/66 : ℝ)*x^(-21/2 : ℝ) := by
        apply norm_integral_le_of_norm_le (tail_envelope_integrable.const_mul (5/66 : ℝ))
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        exact norm_tailIntegrand_le hσ ha (le_of_lt hx)
    _ = (5/66 : ℝ) * (2/(19*(20 : ℝ)^19)) := by
      rw [integral_const_mul, tail_envelope_integral]

end
end F8Direct.EM10

namespace F8Direct.EM10
open Set MeasureTheory
noncomputable section

def hurwitzRemainder (σ a : ℝ) : ℂ :=
  -((ascPochhammer ℂ 10).eval ((σ : ℂ)+1000*Complex.I) / (Nat.factorial 10 : ℂ)) *
    ∫ x : ℝ in Ioi 400, tailIntegrand σ a x

def characterRemainder (σ : ℝ) : ℂ :=
  (3 : ℂ)^(-((σ : ℂ)+1000*Complex.I)) *
    (hurwitzRemainder σ (1/3) - hurwitzRemainder σ (2/3))

theorem norm_hurwitzRemainder_le {σ a : ℝ}
    (hσ0 : 1/2 ≤ σ) (hσ1 : σ ≤ 5/4) (ha : 0 ≤ a) :
    ‖hurwitzRemainder σ a‖ ≤
      ((1000121 : ℝ)^5 / 3628800) * ((5/66) * (2/(19*20^19))) := by
  dsimp [hurwitzRemainder]
  rw [norm_mul, norm_neg, norm_div]
  have hfac : ‖(Nat.factorial 10 : ℂ)‖ = (3628800 : ℝ) := by norm_num
  rw [hfac]
  exact mul_le_mul
    (div_le_div_of_nonneg_right (norm_ascPochhammer_ten_le hσ0 hσ1) (by norm_num))
    (norm_tail_integral_le hσ0 ha) (norm_nonneg _) (by positivity)

theorem norm_conductor_power_le {σ : ℝ} (hσ : 1/2 ≤ σ) :
    ‖(3 : ℂ)^(-((σ : ℂ)+1000*Complex.I))‖ ≤ 1 := by
  rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num,
    Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
  have he : (-((σ : ℂ)+1000*Complex.I)).re = -σ := by simp
  rw [he]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)

theorem norm_characterRemainder_le {σ : ℝ}
    (hσ0 : 1/2 ≤ σ) (hσ1 : σ ≤ 5/4) :
    ‖characterRemainder σ‖ ≤ (1000121 : ℝ)^5/(11975040*19*20^19) := by
  let b : ℝ := ((1000121 : ℝ)^5 / 3628800) * ((5/66) * (2/(19*20^19)))
  have h1 : ‖hurwitzRemainder σ (1/3)‖ ≤ b :=
    norm_hurwitzRemainder_le hσ0 hσ1 (by norm_num)
  have h2 : ‖hurwitzRemainder σ (2/3)‖ ≤ b :=
    norm_hurwitzRemainder_le hσ0 hσ1 (by norm_num)
  calc ‖characterRemainder σ‖
      = ‖(3 : ℂ)^(-((σ : ℂ)+1000*Complex.I))‖ *
        ‖hurwitzRemainder σ (1/3) - hurwitzRemainder σ (2/3)‖ := norm_mul _ _
    _ ≤ 1 * (b+b) := mul_le_mul (norm_conductor_power_le hσ0)
        ((norm_sub_le _ _).trans (add_le_add h1 h2)) (norm_nonneg _) zero_le_one
    _ = (1000121 : ℝ)^5/(11975040*19*20^19) := by norm_num [b]

theorem norm_characterRemainder_lt {σ : ℝ}
    (hσ0 : 1/2 ≤ σ) (hσ1 : σ ≤ 5/4) :
    ‖characterRemainder σ‖ < 21/25000 :=
  (norm_characterRemainder_le hσ0 hσ1).trans_lt pure_rational_remainder_budget

end
end F8Direct.EM10

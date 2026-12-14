import Conjectures.Goldbach.F8Direct.GmZcGroup03

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.BacklundStrip
section
open Complex Real Set
open scoped Topology

namespace TernaryGoldbach.RSBounds.BacklundStrip
open BacklundStripNormalizer

private theorem base_ge_one {t : ℝ} (ht : 50 ≤ t) : 1 ≤ t / (2 * Real.pi) := by
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]
  linarith [Real.pi_lt_four]

private theorem norm_le_raw {σ t : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (ht : 50 ≤ t) :
    ‖normalizedZeta ((σ : ℂ) + t * I)‖ ≤
      (t / (2 * Real.pi)) ^ ((σ - 1) / 2) *
        ‖riemannZeta ((σ : ℂ) + t * I)‖ / Real.log t := by
  rw [norm_normalizedZeta_horizontal (by linarith : 1 < t)]
  have hL : 0 < Real.log t := Real.log_pos (by linarith)
  exact mul_le_of_le_one_right (by positivity)
    (correction_le_one hσ0 hσ1 (by linarith))

private theorem norm_le_zeta_div_log {σ t : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (ht : 50 ≤ t) :
    ‖normalizedZeta ((σ : ℂ) + t * I)‖ ≤
      ‖riemannZeta ((σ : ℂ) + t * I)‖ / Real.log t := by
  have hL : 0 < Real.log t := Real.log_pos (by linarith)
  have hP : (t / (2 * Real.pi)) ^ ((σ - 1) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (base_ge_one ht) (by linarith)
  exact (norm_le_raw hσ0 hσ1 ht).trans
    (div_le_div_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) hP) hL.le)

private theorem norm_le_reflected {σ t : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1 / 2)
    (ht : 50 ≤ t) :
    ‖normalizedZeta ((σ : ℂ) + t * I)‖ ≤ Real.exp (5 / (2 * t ^ 2)) *
      ‖riemannZeta (((1 - σ : ℝ) : ℂ) + t * I)‖ / Real.log t := by
  have hL : 0 < Real.log t := Real.log_pos (by linarith)
  have hp : 0 < t / (2 * Real.pi) := by positivity
  have hP : (t / (2 * Real.pi)) ^ (-σ / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (base_ge_one ht) (by linarith)
  have hab : (t / (2 * Real.pi)) ^ ((σ - 1) / 2) *
      (t / (2 * Real.pi)) ^ (1 / 2 - σ) = (t / (2 * Real.pi)) ^ (-σ / 2) := by
    rw [← Real.rpow_add hp]
    congr 1
    ring
  calc
    _ ≤ (t / (2 * Real.pi)) ^ ((σ - 1) / 2) *
      ‖riemannZeta ((σ : ℂ) + t * I)‖ / Real.log t :=
        norm_le_raw hσ0 (by linarith) ht
    _ ≤ (t / (2 * Real.pi)) ^ ((σ - 1) / 2) *
      ((t / (2 * Real.pi)) ^ (1 / 2 - σ) * Real.exp (5 / (2 * t ^ 2)) *
        ‖riemannZeta (((1 - σ : ℝ) : ℂ) + t * I)‖) / Real.log t := by
      gcongr
      exact BacklundFunctionalMultiplier.norm_zeta_reflected_strip_le (by linarith) hσ1 ht
    _ = (t / (2 * Real.pi)) ^ (-σ / 2) *
      (Real.exp (5 / (2 * t ^ 2)) * ‖riemannZeta (((1 - σ : ℝ) : ℂ) + t * I)‖) /
        Real.log t := by rw [← hab]; ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_of_le_one_left (by positivity) hP) hL.le

private theorem norm_right_edge {t : ℝ} (ht : 50 ≤ t) :
    ‖normalizedZeta (1 + (t : ℂ) * I)‖ ≤ 1 := by
  have hL : 0 < Real.log t := Real.log_pos (by linarith)
  have hz := BacklundZetaBoundary.zeta_norm_le_log_sub
    (s := 1 + (t : ℂ) * I) (by simp) (by simpa using ht)
  have hraw := norm_le_zeta_div_log (σ := 1) (by norm_num) le_rfl ht
  simp only [Complex.ofReal_one] at hraw
  refine hraw.trans ?_
  apply (div_le_one hL).mpr
  simp only [Complex.add_im, Complex.one_im, Complex.mul_I_im, Complex.ofReal_re,
    zero_add] at hz
  linarith

private theorem norm_left_edge {t : ℝ} (ht : 50 ≤ t) :
    ‖normalizedZeta ((t : ℂ) * I)‖ ≤ 1 := by
  have hL : 0 < Real.log t := Real.log_pos (by linarith)
  have hz := BacklundZetaBoundary.zeta_norm_le_log_sub
    (s := 1 + (t : ℂ) * I) (by simp) (by simpa using ht)
  simp only [Complex.add_im, Complex.one_im, Complex.mul_I_im, Complex.ofReal_re,
    zero_add] at hz
  have hraw := norm_le_reflected (σ := 0) le_rfl (by norm_num) ht
  norm_num at hraw
  refine hraw.trans ?_
  apply (div_le_one hL).mpr
  have hb : ‖riemannZeta (1 + (t : ℂ) * I)‖ ≤ Real.log t - 6 / 125 := by
    convert hz using 1 <;> norm_num
  exact (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans
    (BacklundGammaModulus.exp_mul_log_saving_lt ht).le

private theorem bottom_budget : (3.75 : ℝ) ≤ Real.log 50 - 6 / 125 := by
  have h48 : Real.log (48 : ℝ) = 4 * Real.log 2 + Real.log 3 := by
    rw [show (48 : ℝ) = 2 ^ 4 * 3 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have hle := Real.log_le_log (by norm_num : (0 : ℝ) < 48) (by norm_num : (48 : ℝ) ≤ 50)
  rw [h48] at hle
  linarith [Real.log_two_gt_d9, Real.log_three_gt_d9]

private theorem norm_bottom_edge {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) :
    ‖normalizedZeta ((σ : ℂ) + (50 : ℂ) * I)‖ ≤ 1 := by
  have hL : 0 < Real.log (50 : ℝ) := Real.log_pos (by norm_num)
  by_cases hh : 1 / 2 ≤ σ
  · refine (norm_le_zeta_div_log hσ0 hσ1 (by norm_num : (50 : ℝ) ≤ 50)).trans ?_
    apply (div_le_one hL).mpr
    have h := BacklundBottomCertificates.norm_zeta_height_fifty_le hh hσ1
    norm_num at h ⊢
    linarith [bottom_budget]
  · have href := BacklundBottomCertificates.norm_zeta_height_fifty_le
      (σ := 1 - σ) (by linarith) (by linarith)
    refine (norm_le_reflected hσ0 (by linarith) (by norm_num : (50 : ℝ) ≤ 50)).trans ?_
    apply (div_le_one hL).mpr
    have hbound : ‖riemannZeta (((1 - σ : ℝ) : ℂ) + (50 : ℂ) * I)‖ ≤
        Real.log 50 - 6 / 125 := href.trans bottom_budget
    exact (mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le).trans
      (BacklundGammaModulus.exp_mul_log_saving_lt (by norm_num : (50 : ℝ) ≤ 50)).le

private theorem zeta_growth_right {σ t : ℝ} (hσ0 : 1 / 2 ≤ σ) (hσ1 : σ ≤ 1)
    (ht : 50 ≤ t) : ‖riemannZeta ((σ : ℂ) + t * I)‖ ≤ 5 * t := by
  let s : ℂ := (σ : ℂ) + t * I
  have hs : 0 < s.re := by simp [s]; linarith
  have ht0 : 0 < t := by linarith
  have hp : s ≠ 1 := by
    intro he
    have hh := congrArg Complex.im he
    simp [s] at hh
    linarith
  have hsn : ‖s‖ ≤ 2 * t := by
    have hh := norm_add_le (σ : ℂ) ((t : ℂ) * I)
    simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at hh
    rw [abs_of_nonneg (by linarith : 0 ≤ σ), abs_of_pos ht0] at hh
    change ‖(σ : ℂ) + t * I‖ ≤ 2 * t
    linarith
  have hdn : t ≤ ‖s - 1‖ := by
    have hh := Complex.abs_im_le_norm (s - 1)
    simpa [s, abs_of_pos ht0] using hh
  have hdpos : 0 < ‖s - 1‖ := ht0.trans_le hdn
  have hh := TernaryGoldbach.Explicit.norm_zetaF_le hs
  rw [TernaryGoldbach.Explicit.zetaF_of_ne hp, norm_mul] at hh
  have hdiv : ‖s‖ * ‖s - 1‖ / s.re ≤ 2 * ‖s‖ * ‖s - 1‖ := by
    apply (div_le_iff₀ hs).mpr
    have hsr : 1 / 2 ≤ s.re := by simpa [s] using hσ0
    have hm := mul_nonneg (mul_nonneg (norm_nonneg s) (norm_nonneg (s - 1)))
      (show 0 ≤ 2 * s.re - 1 by linarith)
    nlinarith
  have hprod : ‖s - 1‖ * ‖riemannZeta s‖ ≤ 2 * t + 4 * t * ‖s - 1‖ := by
    have hm := mul_le_mul_of_nonneg_right hsn (norm_nonneg (s - 1))
    nlinarith
  apply (mul_le_mul_iff_right₀ hdpos).mp
  change ‖s - 1‖ * ‖riemannZeta s‖ ≤ ‖s - 1‖ * (5 * t)
  refine hprod.trans ?_
  have hm := mul_nonneg ht0.le (show 0 ≤ ‖s - 1‖ - 2 by linarith)
  nlinarith

private theorem norm_growth {σ t : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (ht : 50 ≤ t) : ‖normalizedZeta ((σ : ℂ) + t * I)‖ ≤ t ^ 2 := by
  have ht0 : 0 < t := by linarith
  have hL : 1 ≤ Real.log t := one_le_log_of_three_le (by linarith)
  have hL0 : 0 < Real.log t := by linarith
  by_cases hh : 1 / 2 ≤ σ
  · refine (norm_le_zeta_div_log hσ0 hσ1 ht).trans ?_
    have hz := zeta_growth_right hh hσ1 ht
    apply (div_le_iff₀ hL0).mpr
    have hm := mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hL)
    nlinarith
  · refine (norm_le_reflected hσ0 (by linarith) ht).trans ?_
    have hz := zeta_growth_right (σ := 1 - σ) (by linarith) (by linarith) ht
    have he : Real.exp (5 / (2 * t ^ 2)) ≤ 3 := by
      apply (Real.exp_le_exp.mpr ?_).trans Real.exp_one_lt_three.le
      apply (div_le_one (by positivity : (0 : ℝ) < 2 * t ^ 2)).mpr
      nlinarith
    have hm := mul_le_mul he hz (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 3)
    apply (div_le_iff₀ hL0).mpr
    have hmul := mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hL)
    nlinarith

theorem norm_normalizedZeta_le_one {σ t : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (ht : 50 ≤ t) : ‖normalizedZeta ((σ : ℂ) + t * I)‖ ≤ 1 := by
  have hd : DiffContOnCl ℂ normalizedZeta (Ioo (0 : ℝ) 1 ×ℂ Ioi (50 : ℝ)) := by
    apply DifferentiableOn.diffContOnCl
    intro z hz
    rw [closure_reProdIm, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1), closure_Ioi] at hz
    have hzim : (50 : ℝ) ≤ z.im := hz.2
    exact (analyticAt_normalizedZeta (by linarith)).differentiableAt.differentiableWithinAt
  apply BacklundHalfStrip.norm_le_one (a := 50) (by norm_num) hd
  · intro z hre hzt
    have he : z = (z.im : ℂ) * I := by apply Complex.ext <;> simp [hre]
    rw [he]
    exact norm_left_edge hzt
  · intro z hre hzt
    have he : z = 1 + (z.im : ℂ) * I := by apply Complex.ext <;> simp [hre]
    rw [he]
    exact norm_right_edge hzt
  · intro z hz0 hz1 hzt
    have he : z = (z.re : ℂ) + (50 : ℂ) * I := by apply Complex.ext <;> simp [hzt]
    rw [he]
    exact norm_bottom_edge hz0 hz1
  · refine ⟨1, by norm_num, ?_⟩
    intro z hz0 hz1 hzt
    simpa only [Complex.re_add_im, one_mul] using norm_growth hz0 hz1 hzt
  · simpa using hσ0
  · simpa using hσ1
  · simpa using ht

theorem norm_zeta_strip_le {σ t : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (ht : 50 ≤ t) :
    ‖riemannZeta ((σ : ℂ) + t * I)‖ ≤
      t ^ 2 / (t ^ 2 - 4) * (t / (2 * Real.pi)) ^ ((1 - σ) / 2) * Real.log t :=
  zeta_norm_le_of_normalized_le hσ0 hσ1 (by linarith)
    (norm_normalizedZeta_le_one hσ0 hσ1 ht)

end TernaryGoldbach.RSBounds.BacklundStrip
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.BacklundCircleMajorantBounds
section
open Complex Real Set

namespace TernaryGoldbach.RSBounds.BacklundCircleMajorant

theorem zeta_norm_le_exp_scalar {T σ t : ℝ} (hT : 100 ≤ T)
    (hσ : -(1 / 2 : ℝ) ≤ σ) (ht0 : T - radius ≤ t) (ht1 : t ≤ T + radius) :
    ‖riemannZeta ((σ : ℂ) + t * I)‖ ≤
      Real.exp (scalar (heightLog T) (powerLog T) (stripLog T) σ) := by
  have ht50 := height_bounds hT ht0
  have htpos : 0 < t := by linarith
  by_cases hright : 5 / 4 ≤ σ
  · rw [scalar_right hright, Real.exp_log]
    · simpa using BacklundZetaBoundary.zeta_norm_le_real_axis
        (s := (σ : ℂ) + t * I) (by simp; linarith)
    · apply norm_pos_iff.mpr
      exact riemannZeta_ne_zero_of_one_lt_re (by simp; linarith)
  have hright' : σ < 5 / 4 := lt_of_not_ge hright
  by_cases hone : 1 ≤ σ
  · rw [scalar_one hone hright', exp_heightLog hT]
    have hz := BacklundZetaBoundary.zeta_norm_le_log_sub
      (s := (σ : ℂ) + t * I) (by simpa using hone) (by simpa using ht50)
    have hl := Real.log_le_log htpos ht1
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, zero_mul,
      zero_add, add_zero] at hz
    linarith
  have hone' : σ < 1 := lt_of_not_ge hone
  by_cases hzero : 0 ≤ σ
  · rw [scalar_middle hzero hone', exp_height_power_strip hT]
    have hz := BacklundStrip.norm_zeta_strip_le hzero hone'.le ht50
    have hratio := strip_ratio_antitone hT ht0
    have hpower := power_log_mono hT ht0 ht1 (show 0 ≤ (1 - σ) / 2 by linarith)
    have hp0 : 0 ≤ (t / (2 * Real.pi)) ^ ((1 - σ) / 2) * Real.log t := by
      exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.log_nonneg (by linarith))
    have hc0 : 0 ≤ (T - radius) ^ 2 / ((T - radius) ^ 2 - 4) := by
      exact div_nonneg (sq_nonneg _) (strip_den_pos hT).le
    have hm := mul_le_mul hratio hpower hp0 hc0
    have he : t ^ 2 / (t ^ 2 - 4) * (t / (2 * Real.pi)) ^ ((1 - σ) / 2) * Real.log t =
        (t ^ 2 / (t ^ 2 - 4)) * ((t / (2 * Real.pi)) ^ ((1 - σ) / 2) * Real.log t) := by ring
    rw [he] at hz
    exact hz.trans (by convert hm using 1; ring)
  have hzero' : σ < 0 := lt_of_not_ge hzero
  rw [scalar_left hzero', exp_height_power hT]
  have hz := BacklundLeftZetaBoundary.norm_zeta_left_strip_lt hσ hzero'.le ht50
  have hm := power_log_mono hT ht0 ht1 (show 0 ≤ 1 / 2 - σ by linarith)
  exact hz.le.trans (by simpa only [mul_comm] using hm)

theorem zeta_plus_le_exp_majorant {T : ℝ} (hT : 100 ≤ T) {z : ℂ}
    (hz : z ∈ Metric.sphere (5 / 4 : ℂ) radius) :
    ‖riemannZeta (z + T * I)‖ ≤ Real.exp (majorant T z) := by
  have hheights := (sphere_heights (T := T) hz).1
  have hh := zeta_norm_le_exp_scalar hT (sphere_coordinates hz).1 hheights.1 hheights.2
  have he : z + T * I = (z.re : ℂ) + ((T + z.im : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp [add_comm]
  simpa only [majorant, he] using hh

theorem zeta_minus_le_exp_majorant {T : ℝ} (hT : 100 ≤ T) {z : ℂ}
    (hz : z ∈ Metric.sphere (5 / 4 : ℂ) radius) :
    ‖riemannZeta (z - T * I)‖ ≤ Real.exp (majorant T z) := by
  have hheights := (sphere_heights (T := T) hz).2
  have hh := zeta_norm_le_exp_scalar hT (sphere_coordinates hz).1 hheights.1 hheights.2
  have he : z - T * I = (starRingEnd ℂ)
      ((z.re : ℂ) + ((T - z.im : ℝ) : ℂ) * I) := by
    apply Complex.ext <;> simp
  rw [he, riemannZeta_conj, norm_conj]
  exact hh

end TernaryGoldbach.RSBounds.BacklundCircleMajorant
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.BacklundCircleSymmetry
section
open Complex Real MeasureTheory Set
open scoped Interval

namespace TernaryGoldbach.RSBounds.BacklundCircleMajorant

theorem real_circleMap (c r θ : ℝ) :
    (circleMap (c : ℂ) r θ).re = c + r * Real.cos θ := by
  simp [circleMap]

theorem circleIntegrable_re_of_upper {f : ℝ → ℝ} {c r : ℝ}
    (hi : IntervalIntegrable (fun θ => f (c + r * Real.cos θ)) volume 0 Real.pi) :
    CircleIntegrable (fun z : ℂ => f z.re) (c : ℂ) r := by
  let u : ℝ → ℝ := fun θ => f (c + r * Real.cos θ)
  change IntervalIntegrable u volume 0 Real.pi at hi
  have he : ∀ θ, u (-θ) = u θ := by intro θ; simp [u]
  have hp : Function.Periodic u (2 * Real.pi) := by intro θ; simp [u]
  have hn : IntervalIntegrable u volume (-Real.pi) 0 := by
    have h := (IntervalIntegrable.iff_comp_neg).mp hi
    simpa only [neg_zero, he] using h.symm
  have hfull : IntervalIntegrable u volume (-Real.pi) (-Real.pi + 2 * Real.pi) := by
    convert hn.trans hi using 1
    ring
  have hi' := hp.intervalIntegrable (by positivity : 2 * Real.pi ≠ 0) hfull 0 (2 * Real.pi)
  simpa only [CircleIntegrable, real_circleMap, u] using hi'

theorem circleAverage_re_eq_upper {f : ℝ → ℝ} {c r : ℝ}
    (hi : IntervalIntegrable (fun θ => f (c + r * Real.cos θ)) volume 0 Real.pi) :
    circleAverage (fun z : ℂ => f z.re) (c : ℂ) r =
      (∫ θ in (0 : ℝ)..Real.pi, f (c + r * Real.cos θ)) / Real.pi := by
  let u : ℝ → ℝ := fun θ => f (c + r * Real.cos θ)
  change IntervalIntegrable u volume 0 Real.pi at hi
  have he : ∀ θ, u (-θ) = u θ := by intro θ; simp [u]
  have hn : IntervalIntegrable u volume (-Real.pi) 0 := by
    have h := (IntervalIntegrable.iff_comp_neg).mp hi
    simpa only [neg_zero, he] using h.symm
  have hneg : (∫ θ in -Real.pi..(0 : ℝ), u θ) = ∫ θ in (0 : ℝ)..Real.pi, u θ := by
    have h := intervalIntegral.integral_comp_neg (f := u) (a := 0) (b := Real.pi)
    simpa only [neg_zero, he] using h.symm
  rw [circleAverage_eq_integral_add (η := -Real.pi)]
  simp only [real_circleMap]
  change (2 * Real.pi)⁻¹ • (∫ θ in (0 : ℝ)..2 * Real.pi, u (θ + -Real.pi)) = _
  rw [intervalIntegral.integral_comp_add_right]
  norm_num only [zero_add, show 2 * Real.pi + -Real.pi = Real.pi by ring]
  rw [← intervalIntegral.integral_add_adjacent_intervals hn hi, hneg]
  simp only [smul_eq_mul]
  dsimp [u]
  field_simp [Real.pi_ne_zero]
  ring

end TernaryGoldbach.RSBounds.BacklundCircleMajorant
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.BacklundRightArcNumericsBase
section
open Real Complex Finset MeasureTheory
open TernaryGoldbach.RSBounds.CenterNumerics

namespace TernaryGoldbach.RSBounds.BacklundRightArc

def cosDoubleCheck (D : ℕ) (a : ℤ) : List ℤ → Bool
  | [] => true
  | b :: bs => decide (0 ≤ a ∧ b * D ≤ 2 * a ^ 2 - (D : ℤ) ^ 2) && cosDoubleCheck D b bs

def cosEnd (a : ℤ) : List ℤ → ℤ
  | [] => a
  | b :: bs => cosEnd b bs

lemma cosDoubleCheck_sound {D : ℕ} (hD : 0 < D) {a : ℤ} {θ : ℝ} {bs : List ℤ}
    (ha : (a : ℝ) / D ≤ Real.cos θ) (hc : cosDoubleCheck D a bs = true) :
    ((cosEnd a bs : ℤ) : ℝ) / D ≤ Real.cos ((2 : ℝ) ^ bs.length * θ) := by
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  induction bs generalizing a θ with
  | nil => simpa [cosEnd] using ha
  | cons b bs ih =>
    simp only [cosDoubleCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
    have ha0 : (0 : ℝ) ≤ a := by exact_mod_cast hc.1.1
    have hb : (b : ℝ) * D ≤ 2 * (a : ℝ) ^ 2 - (D : ℝ) ^ 2 := by exact_mod_cast hc.1.2
    have hb' : (b : ℝ) / D ≤ 2 * ((a : ℝ) / D) ^ 2 - 1 := by
      apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hD0)).mp
      convert hb using 1 <;> field_simp [hD0.ne'] <;> ring
    have hnext : (b : ℝ) / D ≤ Real.cos (2 * θ) := by
      rw [Real.cos_two_mul]
      have hsq : ((a : ℝ) / D) ^ 2 ≤ Real.cos θ ^ 2 :=
        pow_le_pow_left₀ (div_nonneg ha0 hD0.le) ha 2
      linarith
    have hh := ih hnext hc.2
    simpa only [cosEnd, List.length_cons, pow_succ, mul_assoc] using hh

lemma cos_initial_lower {θ X c : ℝ} (hθ : 0 ≤ θ) (hθX : θ ≤ X)
    (hc : c ≤ 1 - X ^ 2 / 2) : c ≤ Real.cos θ := by
  have hs : θ ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ hθ hθX 2
  linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]

lemma sigma_sample_lower_of_cos_cert {i p : ℕ} {a : ℤ} {bs : List ℤ}
    (hlen : bs.length = 8) (hc : cosDoubleCheck 1000000000000 a bs = true)
    (hinit : (a : ℝ) / 1000000000000 ≤
      1 - ((3.141593 : ℝ) * i / 8192) ^ 2 / 2)
    (hfinal : (p : ℝ) / 64 ≤ 5 / 4 + (33 / 25) *
      ((cosEnd a bs : ℤ) : ℝ) / 1000000000000) :
    (p : ℝ) / 64 ≤ 5 / 4 + (33 / 25) * Real.cos (Real.pi / 32 * i) := by
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hθ : Real.pi * i / 8192 ≤ (3.141593 : ℝ) * i / 8192 := by
    gcongr
    exact Real.pi_lt_d6.le
  have hs := cos_initial_lower (show 0 ≤ Real.pi * i / 8192 by positivity) hθ hinit
  have he := cosDoubleCheck_sound (by norm_num : 0 < 1000000000000) hs hc
  rw [hlen, show (2 : ℝ) ^ 8 * (Real.pi * i / 8192) = Real.pi / 32 * i by ring] at he
  nlinarith

lemma logZeta_le_of_root_cert {p : ℕ} (hp : 64 < p) {bs : List ℕ}
    (hlen : bs.length = 16) (hc : rootCheck p 64 100000000 1 bs = true)
    {bTail : ℕ} (hTail : 100000000 ^ 64 ≤ bTail ^ 64 * 16 ^ (p - 64))
    {B : ℝ} (hB : 0 ≤ B)
    (hnum : ((bs.sum + 16 : ℕ) : ℝ) / 100000000 +
      ((bTail : ℝ) / 100000000) / ((p : ℝ) / 64 - 1) ≤
      ∑ i ∈ Finset.range 16, B ^ i / (i.factorial : ℝ)) :
    logZeta ((p : ℝ) / 64) ≤ B := by
  have hpR : (64 : ℝ) < p := by exact_mod_cast hp
  have hs : 1 < (p : ℝ) / 64 := by linarith
  have hpart := (rootCheck_sound (by norm_num : 0 < 1) (by norm_num : 0 < 64)
    (by norm_num : 0 < 100000000) hc).2
  rw [hlen] at hpart
  have ht := zeta_tail_upper hs (N := 16) (by norm_num)
  have hroot := root_upper (n := 16) (p := p - 64) (k := 64)
    (D := 100000000) (b := bTail) (by norm_num) (by norm_num) (by norm_num) hTail
  have he : 1 - (p : ℝ) / 64 = -((p - 64 : ℕ) : ℝ) / 64 := by
    rw [Nat.cast_sub hp.le]
    push_cast
    ring
  rw [he] at ht
  have hz : ‖riemannZeta (((p : ℝ) / 64 : ℝ) : ℂ)‖ ≤ Real.exp B := by
    refine ht.trans ((add_le_add hpart (div_le_div_of_nonneg_right hroot (by linarith))).trans ?_)
    exact hnum.trans (Real.sum_le_exp_of_nonneg hB 16)
  unfold logZeta
  have hn : 0 < ‖riemannZeta (((p : ℝ) / 64 : ℝ) : ℂ)‖ :=
    norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re (by simpa using hs))
  simpa only [Real.log_exp] using Real.log_le_log hn hz

end TernaryGoldbach.RSBounds.BacklundRightArc
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.BacklundRightArcNumerics
section
open Finset
namespace TernaryGoldbach.RSBounds.BacklundRightArc

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def roots_0 : List ℕ := [100000000, 16928194, 5989309, 2865637, 1617667, 1013882, 683024, 485100, 358718, 273841, 214501, 171631, 139804, 115623, 96887, 82118]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem log_sample_0 : logZeta (164 / 64) ≤ (276700 : ℝ) / 1000000 := by
  apply logZeta_le_of_root_cert (p := 164) (bs := roots_0) (bTail := 1313901)
  · norm_num
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · norm_num
  · norm_num [roots_0, Finset.sum_range_succ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem sigma_sample_0 : (164 : ℝ) / 64 ≤
    5 / 4 + (33 / 25) * Real.cos (Real.pi / 32 * 0) := by
  have h := sigma_sample_lower_of_cos_cert (i := 0) (p := 164)
    (a := 1000000000000) (bs := [1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000])
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num [cosEnd])
  simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def roots_1 : List ℕ := [100000000, 16928194, 5989309, 2865637, 1617667, 1013882, 683024, 485100, 358718, 273841, 214501, 171631, 139804, 115623, 96887, 82118]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem log_sample_1 : logZeta (164 / 64) ≤ (276700 : ℝ) / 1000000 := by
  apply logZeta_le_of_root_cert (p := 164) (bs := roots_1) (bTail := 1313901)
  · norm_num
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · norm_num
  · norm_num [roots_1, Finset.sum_range_succ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem sigma_sample_1 : (164 : ℝ) / 64 ≤
    5 / 4 + (33 / 25) * Real.cos (Real.pi / 32 * 1) := by
  have h := sigma_sample_lower_of_cos_cert (i := 1) (p := 164)
    (a := 999999926465) (bs := [999999705860, 999998823440, 999995293762, 999981175092, 999924701076, 999698815643, 998795443996, 995184677894])
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num [cosEnd])
  simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def roots_2 : List ℕ := [100000000, 17298873, 6198503, 2992510, 1701109, 1072271, 725847, 517670, 384214, 294272, 231193, 185490, 151471, 125563, 105443, 89551]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem log_sample_2 : logZeta (162 / 64) ≤ (285253 : ℝ) / 1000000 := by
  apply logZeta_le_of_root_cert (p := 162) (bs := roots_2) (bTail := 1432819)
  · norm_num
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · norm_num
  · norm_num [roots_2, Finset.sum_range_succ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem sigma_sample_2 : (162 : ℝ) / 64 ≤
    5 / 4 + (33 / 25) * Real.cos (Real.pi / 32 * 2) := by
  have h := sigma_sample_lower_of_cos_cert (i := 2) (p := 162)
    (a := 999999705862) (bs := [999998823448, 999995293794, 999981175220, 999924701588, 999698817691, 998795452185, 995184710610, 980785216463])
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num [cosEnd])
  simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def roots_3 : List ℕ := [100000000, 17677669, 6415002, 3125000, 1788854, 1134023, 771356, 552427, 411522, 316227, 249182, 200468, 164112, 136357, 114755, 97656]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem log_sample_3 : logZeta (160 / 64) ≤ (294135 : ℝ) / 1000000 := by
  apply logZeta_le_of_root_cert (p := 160) (bs := roots_3) (bTail := 1562500)
  · norm_num
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · norm_num
  · norm_num [roots_3, Finset.sum_range_succ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem sigma_sample_3 : (160 : ℝ) / 64 ≤
    5 / 4 + (33 / 25) * Real.cos (Real.pi / 32 * 3) := by
  have h := sigma_sample_lower_of_cos_cert (i := 3) (p := 160)
    (a := 999999338191) (bs := [999997352764, 999989411070, 999957644504, 999830581603, 999322383817, 997290453595, 989176497663, 956940287057])
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num [cosEnd])
  simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def roots_4 : List ℕ := [100000000, 18064760, 6639064, 3263355, 1881125, 1199331, 819717, 589517, 440771, 339820, 268572, 216656, 177808, 148080, 124889, 106494]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem log_sample_4 : logZeta (158 / 64) ≤ (303361 : ℝ) / 1000000 := by
  apply logZeta_le_of_root_cert (p := 158) (bs := roots_4) (bTail := 1703919)
  · norm_num
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · norm_num
  · norm_num [roots_4, Finset.sum_range_succ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem sigma_sample_4 : (158 : ℝ) / 64 ≤
    5 / 4 + (33 / 25) * Real.cos (Real.pi / 32 * 4) := by
  have h := sigma_sample_lower_of_cos_cert (i := 4) (p := 158)
    (a := 999998823451) (bs := [999995293806, 999981175268, 999924701780, 999698818459, 998795455256, 995184722880, 980785265307, 923879473286])
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num [cosEnd])
  simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def roots_5 : List ℕ := [100000000, 18864555, 7110939, 3558714, 2080192, 1341447, 925726, 671335, 505654, 392418, 311995, 253058, 208724, 174634, 147921, 126644]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem log_sample_5 : logZeta (154 / 64) ≤ (322917 : ℝ) / 1000000 := by
  apply logZeta_le_of_root_cert (p := 154) (bs := roots_5) (bTail := 2026312)
  · norm_num
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · norm_num
  · norm_num [roots_5, Finset.sum_range_succ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem sigma_sample_5 : (154 : ℝ) / 64 ≤
    5 / 4 + (33 / 25) * Real.cos (Real.pi / 32 * 5) := by
  have h := sigma_sample_lower_of_cos_cert (i := 5) (p := 154)
    (a := 999998161642) (bs := [999992646574, 999970586404, 999882347346, 999529417068, 998118111168, 992479527683, 970031225739, 881921157817])
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num [cosEnd])
  simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def roots_6 : List ℕ := [100000000, 19699760, 7616352, 3880805, 2300324, 1500403, 1045445, 764509, 580088, 453158, 362439, 295575, 245016, 205950, 175200, 150606]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem log_sample_6 : logZeta (150 / 64) ≤ (344080 : ℝ) / 1000000 := by
  apply logZeta_le_of_root_cert (p := 150) (bs := roots_6) (bTail := 2409705)
  · norm_num
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · norm_num
  · norm_num [roots_6, Finset.sum_range_succ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem sigma_sample_6 : (150 : ℝ) / 64 ≤
    5 / 4 + (33 / 25) * Real.cos (Real.pi / 32 * 6) := by
  have h := sigma_sample_lower_of_cos_cert (i := 6) (p := 150)
    (a := 999997352765) (bs := [999989411074, 999957644520, 999830581667, 999322384073, 997290454618, 989176501744, 956940303204, 831469487792])
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num [cosEnd])
  simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def roots_7 : List ℕ := [100000000, 20795957, 8298931, 4324718, 2608531, 1725842, 1217095, 899366, 688722, 542469, 437113, 358905, 299379, 253106, 216480, 187031]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem log_sample_7 : logZeta (145 / 64) ≤ (373068 : ℝ) / 1000000 := by
  apply logZeta_le_of_root_cert (p := 145) (bs := roots_7) (bTail := 2992511)
  · norm_num
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · norm_num
  · norm_num [roots_7, Finset.sum_range_succ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem sigma_sample_7 : (145 : ℝ) / 64 ≤
    5 / 4 + (33 / 25) * Real.cos (Real.pi / 32 * 7) := by
  have h := sigma_sample_lower_of_cos_cert (i := 7) (p := 145)
    (a := 999996396819) (bs := [999985587301, 999942349619, 999769405123, 999077726839, 996312608531, 985277627835, 941544007824, 773010237338])
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num [cosEnd])
  simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def roots_8 : List ℕ := [100000000, 22192206, 9199246, 4924940, 3033363, 2041515, 1460671, 1092952, 846261, 673170, 547299, 453057, 380762, 324155, 279046, 242550]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem log_sample_8 : logZeta (139 / 64) ≤ (412130 : ℝ) / 1000000 := by
  apply logZeta_le_of_root_cert (p := 139) (bs := roots_8) (bTail := 3880806)
  · norm_num
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · norm_num
  · norm_num [roots_8, Finset.sum_range_succ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem sigma_sample_8 : (139 : ℝ) / 64 ≤
    5 / 4 + (33 / 25) * Real.cos (Real.pi / 32 * 8) := by
  have h := sigma_sample_lower_of_cos_cert (i := 8) (p := 139)
    (a := 999995293804) (bs := [999981175260, 999924701748, 999698818331, 998795454744, 995184720834, 980785257162, 923879441332, 707106444231])
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num [cosEnd])
  simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def roots_9 : List ℕ := [100000000, 23682199, 10197234, 5608465, 3527385, 2414929, 1752994, 1328208, 1039835, 835362, 685260, 571908, 484268, 415147, 359695, 314548]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem log_sample_9 : logZeta (133 / 64) ≤ (456702 : ℝ) / 1000000 := by
  apply logZeta_le_of_root_cert (p := 133) (bs := roots_9) (bTail := 5032783)
  · norm_num
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · norm_num
  · norm_num [roots_9, Finset.sum_range_succ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem sigma_sample_9 : (133 : ℝ) / 64 ≤
    5 / 4 + (33 / 25) * Real.cos (Real.pi / 32 * 9) := by
  have h := sigma_sample_lower_of_cos_cert (i := 9) (p := 133)
    (a := 999994043721) (bs := [999976174954, 999904700951, 999618821967, 998475578461, 993906961566, 975702096498, 903989162221, 634392810826])
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num [cosEnd])
  simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def roots_10 : List ℕ := [100000000, 25547428, 11499197, 6526711, 4206324, 2937749, 2168768, 1667406, 1322315, 1074607, 890754, 750519, 641097, 554064, 483693, 425979]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem log_sample_10 : logZeta (126 / 64) ≤ (517200 : ℝ) / 1000000 := by
  apply logZeta_le_of_root_cert (p := 126) (bs := roots_10) (bTail := 6815674)
  · norm_num
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · norm_num
  · norm_num [roots_10, Finset.sum_range_succ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem sigma_sample_10 : (126 : ℝ) / 64 ≤
    5 / 4 + (33 / 25) * Real.cos (Real.pi / 32 * 10) := by
  have h := sigma_sample_lower_of_cos_cert (i := 10) (p := 126)
    (a := 999992646570) (bs := [999970586388, 999882347282, 999529416812, 998118110145, 992479523598, 970031209522, 881921094893, 555569635234])
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num [cosEnd])
  simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def roots_11 : List ℕ := [100000000, 27559564, 12967392, 7595295, 5015943, 3573756, 2683155, 2093230, 1681532, 1382372, 1157871, 984911, 848714, 739465, 650437, 576885]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem log_sample_11 : logZeta (119 / 64) ≤ (589182 : ℝ) / 1000000 := by
  apply logZeta_le_of_root_cert (p := 119) (bs := roots_11) (bTail := 9230164)
  · norm_num
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · norm_num
  · norm_num [roots_11, Finset.sum_range_succ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem sigma_sample_11 : (119 : ℝ) / 64 ≤
    5 / 4 + (33 / 25) * Real.cos (Real.pi / 32 * 11) := by
  have h := sigma_sample_lower_of_cos_cert (i := 11) (p := 119)
    (a := 999991102349) (bs := [999964409554, 999857640749, 999430603528, 997723062536, 990902619032, 963776000808, 857728359466, 471395877264])
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num [cosEnd])
  simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def roots_12 : List ℕ := [100000000, 29730177, 14623044, 8838834, 5981395, 4347457, 3319544, 2627801, 2138334, 1778279, 1505091, 1292506, 1123567, 986906, 874662, 781250]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem log_sample_12 : logZeta (112 / 64) ≤ (676082 : ℝ) / 1000000 := by
  apply logZeta_le_of_root_cert (p := 112) (bs := roots_12) (bTail := 12500000)
  · norm_num
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · norm_num
  · norm_num [roots_12, Finset.sum_range_succ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem sigma_sample_12 : (112 : ℝ) / 64 ≤
    5 / 4 + (33 / 25) * Real.cos (Real.pi / 32 * 12) := by
  have h := sigma_sample_lower_of_cos_cert (i := 12) (p := 112)
    (a := 999989411060) (bs := [999957644464, 999830581443, 999322383177, 997290451037, 989176487459, 956940246683, 831469271443, 382682298707])
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num [cosEnd])
  simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def roots_13 : List ℕ := [100000000, 32420988, 16775596, 10511205, 7314316, 5438814, 4233657, 3407836, 2814206, 2371373, 2031126, 1763317, 1548253, 1372593, 1227020, 1104854]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem log_sample_13 : logZeta (104 / 64) ≤ (800295 : ℝ) / 1000000 := by
  apply logZeta_le_of_root_cert (p := 104) (bs := roots_13) (bTail := 17677670)
  · norm_num
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · norm_num
  · norm_num [roots_13, Finset.sum_range_succ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem sigma_sample_13 : (104 : ℝ) / 64 ≤
    5 / 4 + (33 / 25) * Real.cos (Real.pi / 32 * 13) := by
  have h := sigma_sample_lower_of_cos_cert (i := 13) (p := 104)
    (a := 999987572703) (bs := [999950291120, 999801169421, 999204756751, 996820291827, 987301388396, 949528063057, 803207085065, 290283242997])
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num [cosEnd])
  simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def roots_14 : List ℕ := [100000000, 35355339, 19245008, 12500000, 8944271, 6804138, 5399492, 4419417, 3703703, 3162277, 2741012, 2405626, 2133462, 1909008, 1721325, 1562500]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem log_sample_14 : logZeta (96 / 64) ≤ (963201 : ℝ) / 1000000 := by
  apply logZeta_le_of_root_cert (p := 96) (bs := roots_14) (bTail := 25000000)
  · norm_num
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · norm_num
  · norm_num [roots_14, Finset.sum_range_succ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem sigma_sample_14 : (96 : ℝ) / 64 ≤
    5 / 4 + (33 / 25) * Real.cos (Real.pi / 32 * 14) := by
  have h := sigma_sample_lower_of_cos_cert (i := 14) (p := 96)
    (a := 999985587277) (bs := [999942349523, 999769404739, 999077725304, 996312602397, 985277603390, 941543911483, 773009874501, 195088532152])
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num [cosEnd])
  simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def roots_15 : List ℕ := [100000000, 38555270, 22077926, 14865088, 10937454, 8512204, 6886367, 5731275, 4874348, 4216965, 3699006, 3281903, 2939868, 2655057, 2414763, 2209708]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem log_sample_15 : logZeta (88 / 64) ≤ (1188266 : ℝ) / 1000000 := by
  apply logZeta_le_of_root_cert (p := 88) (bs := roots_15) (bTail := 35355340)
  · norm_num
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · norm_num
  · norm_num [roots_15, Finset.sum_range_succ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem sigma_sample_15 : (88 : ℝ) / 64 ≤
    5 / 4 + (33 / 25) * Real.cos (Real.pi / 32 * 15) := by
  have h := sigma_sample_lower_of_cos_cert (i := 15) (p := 88)
    (a := 999983454782) (bs := [999933819675, 999735287459, 998941289981, 995767401657, 983105436405, 932992598178, 740950376509, 98014920897])
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num [cosEnd])
  simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def roots_16 : List ℕ := [100000000, 42044820, 25327856, 17677669, 13374806, 10649051, 8782687, 7432544, 6415002, 5623413, 4991822, 4477374, 4051079, 3692665, 3387551, 3125000]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem log_sample_16 : logZeta (80 / 64) ≤ (1528345 : ℝ) / 1000000 := by
  apply logZeta_le_of_root_cert (p := 80) (bs := roots_16) (bTail := 50000000)
  · norm_num
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · norm_num
  · norm_num [roots_16, Finset.sum_range_succ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem sigma_sample_16 : (80 : ℝ) / 64 ≤
    5 / 4 + (33 / 25) * Real.cos (Real.pi / 32 * 16) := by
  rw [show Real.pi / 32 * 16 = Real.pi / 2 by ring, Real.cos_pi_div_two]
  norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
noncomputable def sampleP : ℕ → ℕ
  | 0 => 164
  | 1 => 164
  | 2 => 162
  | 3 => 160
  | 4 => 158
  | 5 => 154
  | 6 => 150
  | 7 => 145
  | 8 => 139
  | 9 => 133
  | 10 => 126
  | 11 => 119
  | 12 => 112
  | 13 => 104
  | 14 => 96
  | 15 => 88
  | 16 => 80
  | _ => 80

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
noncomputable def sampleB : ℕ → ℝ
  | 0 => 276700 / 1000000
  | 1 => 276700 / 1000000
  | 2 => 285253 / 1000000
  | 3 => 294135 / 1000000
  | 4 => 303361 / 1000000
  | 5 => 322917 / 1000000
  | 6 => 344080 / 1000000
  | 7 => 373068 / 1000000
  | 8 => 412130 / 1000000
  | 9 => 456702 / 1000000
  | 10 => 517200 / 1000000
  | 11 => 589182 / 1000000
  | 12 => 676082 / 1000000
  | 13 => 800295 / 1000000
  | 14 => 963201 / 1000000
  | 15 => 1188266 / 1000000
  | 16 => 1528345 / 1000000
  | _ => 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma sampleP_gt_one (i : ℕ) (hi : i ≤ 16) : 1 < (sampleP i : ℝ) / 64 := by
  interval_cases i <;> norm_num [sampleP]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma sample_log_bound (i : ℕ) (hi : i ≤ 16) : logZeta ((sampleP i : ℝ) / 64) ≤ sampleB i := by
  interval_cases i
  · exact log_sample_0
  · exact log_sample_1
  · exact log_sample_2
  · exact log_sample_3
  · exact log_sample_4
  · exact log_sample_5
  · exact log_sample_6
  · exact log_sample_7
  · exact log_sample_8
  · exact log_sample_9
  · exact log_sample_10
  · exact log_sample_11
  · exact log_sample_12
  · exact log_sample_13
  · exact log_sample_14
  · exact log_sample_15
  · exact log_sample_16

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma sample_sigma_lower (i : ℕ) (hi : i ≤ 16) : (sampleP i : ℝ) / 64 ≤
    5 / 4 + (33 / 25) * Real.cos (Real.pi / 32 * i) := by
  interval_cases i
  · simpa only [sampleP, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using sigma_sample_0
  · simpa only [sampleP, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using sigma_sample_1
  · simpa only [sampleP, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using sigma_sample_2
  · simpa only [sampleP, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using sigma_sample_3
  · simpa only [sampleP, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using sigma_sample_4
  · simpa only [sampleP, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using sigma_sample_5
  · simpa only [sampleP, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using sigma_sample_6
  · simpa only [sampleP, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using sigma_sample_7
  · simpa only [sampleP, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using sigma_sample_8
  · simpa only [sampleP, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using sigma_sample_9
  · simpa only [sampleP, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using sigma_sample_10
  · simpa only [sampleP, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using sigma_sample_11
  · simpa only [sampleP, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using sigma_sample_12
  · simpa only [sampleP, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using sigma_sample_13
  · simpa only [sampleP, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using sigma_sample_14
  · simpa only [sampleP, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using sigma_sample_15
  · simpa only [sampleP, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using sigma_sample_16

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma sample_arc_bound (i : ℕ) (hi : i ≤ 16) :
    arcFunction (Real.pi / 32 * i) ≤ sampleB i := by
  have hiR : (i : ℝ) ≤ 16 := by exact_mod_cast hi
  have hmem : Real.pi / 32 * i ∈ Set.Icc 0 (Real.pi / 2) := by
    constructor
    · positivity
    · nlinarith [mul_le_mul_of_nonneg_left hiR Real.pi_pos.le]
  exact (antitoneOn_logZeta (sampleP_gt_one i hi) (arc_sigma_gt_one hmem)
    (sample_sigma_lower i hi)).trans (sample_log_bound i hi)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem right_arc_integral_lt :
    (∫ θ in (0 : ℝ)..Real.pi / 2, arcFunction θ) / (2 * Real.pi) < 0.1361 := by
  have hs : (∑ i ∈ Finset.range 16,
      (arcFunction (Real.pi / 32 * i) + arcFunction (Real.pi / 32 * ((i : ℝ) + 1))) / 2) ≤
      ∑ i ∈ Finset.range 16, (sampleB i + sampleB (i + 1)) / 2 := by
    apply Finset.sum_le_sum
    intro i hi
    have hi' : i < 16 := Finset.mem_range.mp hi
    have h0 := sample_arc_bound i (by omega)
    have h1 := sample_arc_bound (i + 1) (by omega)
    push_cast at h1
    linarith
  have hn : (∑ i ∈ Finset.range 16, (sampleB i + sampleB (i + 1)) / 2) / 64 < (0.1361 : ℝ) := by
    norm_num [sampleB, Finset.sum_range_succ]
  exact (right_arc_le_samples.trans (div_le_div_of_nonneg_right hs (by norm_num))).trans_lt hn

end TernaryGoldbach.RSBounds.BacklundRightArc
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.BacklundAngularCoefficients
section
open Real MeasureTheory

namespace TernaryGoldbach.RSBounds.BacklundAngularCoefficients

noncomputable def radius : ℝ := 33 / 25
noncomputable def q : ℝ := Real.log (44 / 25)
noncomputable def alpha : ℝ := Real.arccos (-(25 / 132))
noncomputable def beta : ℝ := Real.arccos (-(125 / 132))
noncomputable def slopeA : ℝ :=
  (radius * Real.sin alpha - (Real.pi - alpha) / 4 +
    radius * Real.sin beta - 5 * (Real.pi - beta) / 4) / (4 * Real.pi * q)
noncomputable def slopeB : ℝ := 1 / (4 * q)
noncomputable def intercept (C : ℝ) : ℝ :=
  C / q - slopeA * Real.log (2 * Real.pi) + Real.log (3.426 : ℝ) / (2 * q) + 1 / 2

lemma q_pos : 0 < q := Real.log_pos (by norm_num)

lemma first_cos_integral :
    (∫ θ in alpha..Real.pi, (radius * Real.cos θ + 1 / 4)) =
      -radius * Real.sin alpha + (Real.pi - alpha) / 4 := by
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul, integral_cos, Real.sin_pi,
    intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

lemma second_cos_integral :
    (∫ θ in beta..Real.pi, (radius * Real.cos θ + 5 / 4)) =
      -radius * Real.sin beta + 5 * (Real.pi - beta) / 4 := by
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul, integral_cos, Real.sin_pi,
    intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

lemma angular_integrals_eq (J L H V : ℝ) :
    (2 * Real.pi * J + Real.pi / 2 * H -
      L / 2 * (∫ θ in alpha..Real.pi, (radius * Real.cos θ + 1 / 4)) -
      L / 2 * (∫ θ in beta..Real.pi, (radius * Real.cos θ + 5 / 4)) +
      (beta - alpha) * V) / (2 * Real.pi * q) =
      J / q + slopeA * L + slopeB * H + (beta - alpha) * V / (2 * Real.pi * q) := by
  rw [first_cos_integral, second_cos_integral]
  unfold slopeA slopeB
  field_simp [q_pos.ne', Real.pi_ne_zero]
  ring

end TernaryGoldbach.RSBounds.BacklundAngularCoefficients
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.BacklundAngularAssembly
section
open Real Set MeasureTheory
open TernaryGoldbach.RSBounds.BacklundRightArc
open TernaryGoldbach.RSBounds.BacklundAngularCoefficients
open TernaryGoldbach.RSBounds.BacklundCircleMajorant (scalar)

namespace TernaryGoldbach.RSBounds.BacklundAngularAssembly

noncomputable def sigma (θ : ℝ) : ℝ := 5 / 4 + radius * Real.cos θ
noncomputable def arc (H L V θ : ℝ) : ℝ := scalar H L V (sigma θ)

lemma half_pi_le_alpha : Real.pi / 2 ≤ alpha := by
  have h := Real.arccos_le_arccos (show -(25 / 132 : ℝ) ≤ 0 by norm_num)
  simpa only [Real.arccos_zero, alpha] using h

lemma alpha_le_beta : alpha ≤ beta :=
  Real.arccos_le_arccos (by norm_num : -(125 / 132 : ℝ) ≤ -(25 / 132))

lemma beta_le_pi : beta ≤ Real.pi := Real.arccos_le_pi _
lemma alpha_le_pi : alpha ≤ Real.pi := alpha_le_beta.trans beta_le_pi
lemma alpha_nonneg : 0 ≤ alpha := Real.arccos_nonneg _
lemma beta_nonneg : 0 ≤ beta := Real.arccos_nonneg _
lemma cos_alpha : Real.cos alpha = -(25 / 132 : ℝ) :=
  Real.cos_arccos (by norm_num) (by norm_num)
lemma cos_beta : Real.cos beta = -(125 / 132 : ℝ) :=
  Real.cos_arccos (by norm_num) (by norm_num)

lemma sigma_gt_one {θ : ℝ} (h0 : 0 ≤ θ) (hα : θ < alpha) : 1 < sigma θ := by
  have h := Real.cos_lt_cos_of_nonneg_of_le_pi h0 alpha_le_pi hα
  rw [cos_alpha] at h
  dsimp [sigma, radius]
  linarith

lemma sigma_lt_one {θ : ℝ} (hπ : θ ≤ Real.pi) (hα : alpha < θ) : sigma θ < 1 := by
  have h := Real.cos_lt_cos_of_nonneg_of_le_pi alpha_nonneg hπ hα
  rw [cos_alpha] at h
  dsimp [sigma, radius]
  linarith

lemma sigma_pos {θ : ℝ} (h0 : 0 ≤ θ) (hβ : θ < beta) : 0 < sigma θ := by
  have h := Real.cos_lt_cos_of_nonneg_of_le_pi h0 beta_le_pi hβ
  rw [cos_beta] at h
  dsimp [sigma, radius]
  linarith

lemma sigma_neg {θ : ℝ} (hπ : θ ≤ Real.pi) (hβ : beta < θ) : sigma θ < 0 := by
  have h := Real.cos_lt_cos_of_nonneg_of_le_pi beta_nonneg hπ hβ
  rw [cos_beta] at h
  dsimp [sigma, radius]
  linarith

lemma sigma_lt_five_fourths {θ : ℝ} (hπ : θ ≤ Real.pi) (hθ : Real.pi / 2 < θ) :
    sigma θ < 5 / 4 := by
  have h := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity : 0 ≤ Real.pi / 2) hπ hθ
  rw [Real.cos_pi_div_two] at h
  dsimp [sigma, radius]
  linarith

lemma sector_one (H L V : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo 0 (Real.pi / 2)) :
    arc H L V θ = arcFunction θ := by
  have hcos : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hθ.1], hθ.2.le⟩
  have hs : 5 / 4 ≤ sigma θ := by dsimp [sigma, radius]; linarith
  simp only [arc, scalar, if_pos hs]
  rfl

lemma sector_two (H L V : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo (Real.pi / 2) alpha) :
    arc H L V θ = H := by
  have h0 : 0 ≤ θ := by linarith [Real.pi_pos, hθ.1]
  have hπ : θ ≤ Real.pi := hθ.2.le.trans alpha_le_pi
  have hs1 := sigma_gt_one h0 hθ.2
  have hs54 := sigma_lt_five_fourths hπ hθ.1
  have hstrip : ¬(0 ≤ sigma θ ∧ sigma θ < 1) := by intro h; linarith [h.2]
  simp only [arc, scalar, if_neg (not_le.mpr hs54),
    max_eq_right (by linarith : 1 - sigma θ ≤ 0),
    max_eq_right (by linarith : -sigma θ ≤ 0), if_neg hstrip, add_zero, zero_add, mul_zero]

lemma sector_three (H L V : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo alpha beta) :
    arc H L V θ = H - L / 2 * (radius * Real.cos θ + 1 / 4) + V := by
  have h0 : 0 ≤ θ := alpha_nonneg.trans hθ.1.le
  have hπ : θ ≤ Real.pi := hθ.2.le.trans beta_le_pi
  have hs0 := sigma_pos h0 hθ.2
  have hs1 := sigma_lt_one hπ hθ.1
  have hs54 : sigma θ < 5 / 4 := by linarith
  have hstrip : 0 ≤ sigma θ ∧ sigma θ < 1 := ⟨hs0.le, hs1⟩
  simp only [arc, scalar, if_neg (not_le.mpr hs54),
    max_eq_left (by linarith : 0 ≤ 1 - sigma θ),
    max_eq_right (by linarith : -sigma θ ≤ 0), if_pos hstrip, add_zero]
  dsimp [sigma]
  ring

lemma sector_four (H L V : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo beta Real.pi) :
    arc H L V θ = H - L / 2 * (radius * Real.cos θ + 1 / 4) -
      L / 2 * (radius * Real.cos θ + 5 / 4) := by
  have hs0 := sigma_neg hθ.2.le hθ.1
  have hs54 : sigma θ < 5 / 4 := by linarith
  have hstrip : ¬(0 ≤ sigma θ ∧ sigma θ < 1) := by intro h; linarith [h.1]
  simp only [arc, scalar, if_neg (not_le.mpr hs54),
    max_eq_left (by linarith : 0 ≤ 1 - sigma θ),
    max_eq_left (by linarith : 0 ≤ -sigma θ), if_neg hstrip, add_zero]
  dsimp [sigma]
  ring

lemma sector_integrable (H L V : ℝ) :
    IntervalIntegrable (arc H L V) volume 0 (Real.pi / 2) ∧
    IntervalIntegrable (arc H L V) volume (Real.pi / 2) alpha ∧
    IntervalIntegrable (arc H L V) volume alpha beta ∧
    IntervalIntegrable (arc H L V) volume beta Real.pi := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply (continuousOn_arcFunction.intervalIntegrable_of_Icc (by positivity)).congr_uIoo
    rw [uIoo_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)]
    exact fun θ hθ => (sector_one H L V hθ).symm
  · apply (intervalIntegrable_const (c := H)).congr_uIoo
    rw [uIoo_of_le half_pi_le_alpha]
    exact fun θ hθ => (sector_two H L V hθ).symm
  · have h : Continuous (fun θ => H - L / 2 * (radius * Real.cos θ + 1 / 4) + V) := by fun_prop
    apply (h.intervalIntegrable alpha beta).congr_uIoo
    rw [uIoo_of_le alpha_le_beta]
    exact fun θ hθ => (sector_three H L V hθ).symm
  · have h : Continuous (fun θ => H - L / 2 * (radius * Real.cos θ + 1 / 4) -
        L / 2 * (radius * Real.cos θ + 5 / 4)) := by fun_prop
    apply (h.intervalIntegrable beta Real.pi).congr_uIoo
    rw [uIoo_of_le beta_le_pi]
    exact fun θ hθ => (sector_four H L V hθ).symm

lemma intervalIntegrable_scalar_arc (H L V : ℝ) :
    IntervalIntegrable (arc H L V) volume 0 Real.pi := by
  obtain ⟨h1, h2, h3, h4⟩ := sector_integrable H L V
  exact ((h1.trans h2).trans h3).trans h4

lemma scalar_arc_integral_raw (H L V : ℝ) :
    (∫ θ in (0 : ℝ)..Real.pi, arc H L V θ) =
      (∫ θ in (0 : ℝ)..Real.pi / 2, arcFunction θ) + Real.pi / 2 * H -
      L / 2 * (∫ θ in alpha..Real.pi, (radius * Real.cos θ + 1 / 4)) -
      L / 2 * (∫ θ in beta..Real.pi, (radius * Real.cos θ + 5 / 4)) + (beta - alpha) * V := by
  obtain ⟨h1, h2, h3, h4⟩ := sector_integrable H L V
  have he1 := intervalIntegral.integral_congr_Ioo_of_le (μ := volume) (by positivity : (0 : ℝ) ≤ Real.pi / 2)
    (fun θ hθ => sector_one H L V hθ)
  have he2 := intervalIntegral.integral_congr_Ioo_of_le (μ := volume) half_pi_le_alpha
    (fun θ hθ => sector_two H L V hθ)
  have he3 := intervalIntegral.integral_congr_Ioo_of_le (μ := volume) alpha_le_beta
    (fun θ hθ => sector_three H L V hθ)
  have he4 := intervalIntegral.integral_congr_Ioo_of_le (μ := volume) beta_le_pi
    (fun θ hθ => sector_four H L V hθ)
  have hc1 : Continuous (fun θ => radius * Real.cos θ + 1 / 4) := by fun_prop
  have hc2 : Continuous (fun θ => radius * Real.cos θ + 5 / 4) := by fun_prop
  have hj := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hc1.intervalIntegrable alpha beta)
    (hc1.intervalIntegrable beta Real.pi)
  rw [← intervalIntegral.integral_add_adjacent_intervals ((h1.trans h2).trans h3) h4,
    ← intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3,
    ← intervalIntegral.integral_add_adjacent_intervals h1 h2,
    he1, he2, he3, he4]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) intervalIntegrable_const,
    intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)]
  simp only [intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
  rw [← hj]
  ring

lemma scalar_arc_integral_eq (H L V : ℝ) :
    (∫ θ in (0 : ℝ)..Real.pi, arc H L V θ) / (2 * Real.pi * q) =
      ((∫ θ in (0 : ℝ)..Real.pi / 2, arcFunction θ) / (2 * Real.pi)) / q +
      slopeA * L + slopeB * H + (beta - alpha) * V / (2 * Real.pi * q) := by
  rw [scalar_arc_integral_raw]
  convert angular_integrals_eq
    ((∫ θ in (0 : ℝ)..Real.pi / 2, arcFunction θ) / (2 * Real.pi)) L H V using 1 <;>
    field_simp [Real.pi_ne_zero, q_pos.ne'] <;> ring

lemma scalar_arc_integral_le (H L V : ℝ) :
    (∫ θ in (0 : ℝ)..Real.pi, arc H L V θ) / (2 * Real.pi * q) ≤
      (0.1361 : ℝ) / q + slopeA * L + slopeB * H +
        (beta - alpha) * V / (2 * Real.pi * q) := by
  rw [scalar_arc_integral_eq]
  have h := div_le_div_of_nonneg_right right_arc_integral_lt.le q_pos.le
  linarith

end TernaryGoldbach.RSBounds.BacklundAngularAssembly
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.BacklundAngularNumerics
section
open Real Finset
open TernaryGoldbach.RSBounds.BacklundRightArc
namespace TernaryGoldbach.RSBounds.BacklundAngularCoefficients

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private lemma cos_gamma_lo : (25 / 132 : ℝ) ≤ Real.cos (6901 / 5000 : ℝ) := by
  have hs : (9999990916480827 : ℝ) / 10000000000000000 ≤ Real.cos ((6901 / 5000 : ℝ) / 1024) :=
    cos_initial_lower (by norm_num) le_rfl (by norm_num)
  have he := cosDoubleCheck_sound (by norm_num : 0 < 10000000000000000) hs
    (by decide +kernel : cosDoubleCheck 10000000000000000 9999990916480827 [9999963665939810, 9999854664023272, 9999418660317597, 9997674708861553, 9990699916841987, 9962816965677297, 9851544378317476, 9410585327591732, 7711823241576957, 1894443541865304] = true)
  norm_num [cosEnd] at he
  linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private lemma cos_gamma_hi : Real.cos (13803 / 10000 : ℝ) ≤ (25 / 132 : ℝ) := by
  have hs : (9999985207781639 : ℝ) / 10000000000000000 ≤ Real.cos ((Real.pi - (13803 / 10000 : ℝ)) / 1024) := by
    apply cos_initial_lower (show 0 ≤ (Real.pi - (13803 / 10000 : ℝ)) / 1024 by linarith [Real.pi_gt_three])
      (show (Real.pi - (13803 / 10000 : ℝ)) / 1024 ≤ (3.141593 - (13803 / 10000 : ℝ)) / 1024 by linarith [Real.pi_lt_d6])
    norm_num
  have he := cosDoubleCheck_sound (by norm_num : 0 < 10000000000000000) hs
    (by decide +kernel : cosDoubleCheck 10000000000000000 9999985207781639 [9999940831170317, 9999763325381458, 9999053312728807, 9996213430158585, 9984856588256572, 9939472217610134, 9758621592928742, 9046139078795019, 6366526446580478, -1893468200998271] = true)
  norm_num only [cosEnd, List.length_cons, List.length_nil, Nat.reduceAdd] at he
  rw [show (1024 : ℝ) * ((Real.pi - (13803 / 10000 : ℝ)) / 1024) = Real.pi - (13803 / 10000 : ℝ) by ring,
    Real.cos_pi_sub] at he
  norm_num at he
  linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private lemma cos_delta_lo : (125 / 132 : ℝ) ≤ Real.cos (3271 / 10000 : ℝ) := by
  have hs : (9999999489810895 : ℝ) / 10000000000000000 ≤ Real.cos ((3271 / 10000 : ℝ) / 1024) :=
    cos_initial_lower (by norm_num) le_rfl (by norm_num)
  have he := cosDoubleCheck_sound (by norm_num : 0 < 10000000000000000) hs
    (by decide +kernel : cosDoubleCheck 10000000000000000 9999999489810895 [9999997959243632, 9999991836975360, 9999967347914766, 9999869391872295, 9999477570900876, 9997910338189936, 9991642226097040, 9966582874865082, 9866554840310784, 9469780883372032] = true)
  norm_num [cosEnd] at he
  linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private lemma cos_delta_hi : Real.cos (409 / 1250 : ℝ) ≤ (125 / 132 : ℝ) := by
  have hs : (9999962230644424 : ℝ) / 10000000000000000 ≤ Real.cos ((Real.pi - (409 / 1250 : ℝ)) / 1024) := by
    apply cos_initial_lower (show 0 ≤ (Real.pi - (409 / 1250 : ℝ)) / 1024 by linarith [Real.pi_gt_three])
      (show (Real.pi - (409 / 1250 : ℝ)) / 1024 ≤ (3.141593 - (409 / 1250 : ℝ)) / 1024 by linarith [Real.pi_lt_d6])
    norm_num
  have he := cosDoubleCheck_sound (by norm_num : 0 < 10000000000000000) hs
    (by decide +kernel : cosDoubleCheck 10000000000000000 9999962230644424 [9999848922863000, 9999395696016860, 9997582857104100, 9990332596932355, 9961349079465834, 9845695096594963, 9387542387022819, 7625190413630017, 1628705768823021, -9469463503720523] = true)
  norm_num only [cosEnd, List.length_cons, List.length_nil, Nat.reduceAdd] at he
  rw [show (1024 : ℝ) * ((Real.pi - (409 / 1250 : ℝ)) / 1024) = Real.pi - (409 / 1250 : ℝ) by ring,
    Real.cos_pi_sub] at he
  norm_num at he
  linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma gamma_bounds : (1.3802 : ℝ) ≤ Real.arccos (25 / 132) ∧
    Real.arccos (25 / 132) ≤ 1.3803 := by
  constructor
  · have h := Real.arccos_le_arccos cos_gamma_lo
    rw [Real.arccos_cos (by norm_num) (by linarith [Real.pi_gt_three])] at h
    convert h using 1 <;> norm_num
  · have h := Real.arccos_le_arccos cos_gamma_hi
    rw [Real.arccos_cos (by norm_num) (by linarith [Real.pi_gt_three])] at h
    convert h using 1 <;> norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma delta_bounds : (0.3271 : ℝ) ≤ Real.arccos (125 / 132) ∧
    Real.arccos (125 / 132) ≤ 0.3272 := by
  constructor
  · have h := Real.arccos_le_arccos cos_delta_lo
    rw [Real.arccos_cos (by norm_num) (by linarith [Real.pi_gt_three])] at h
    convert h using 1 <;> norm_num
  · have h := Real.arccos_le_arccos cos_delta_hi
    rw [Real.arccos_cos (by norm_num) (by linarith [Real.pi_gt_three])] at h
    convert h using 1 <;> norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma q_bounds : (0.5653 : ℝ) ≤ q ∧ q ≤ 0.5654 := by
  unfold q
  constructor
  · apply (Real.le_log_iff_exp_le (by norm_num)).mpr
    have h := Real.exp_bound' (x := (0.5653 : ℝ)) (by norm_num) (by norm_num) (n := 12) (by norm_num)
    norm_num [Finset.sum_range_succ] at h
    linarith
  · apply (Real.log_le_iff_le_exp (by norm_num)).mpr
    have h := Real.sum_le_exp_of_nonneg (x := (0.5654 : ℝ)) (by norm_num) 12
    norm_num [Finset.sum_range_succ] at h
    linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma log_two_pi_lower : (1.8378 : ℝ) ≤ Real.log (2 * Real.pi) := by
  apply (Real.le_log_iff_exp_le (by positivity)).mpr
  have h := Real.exp_bound' (x := (0.9189 : ℝ)) (by norm_num) (by norm_num) (n := 14) (by norm_num)
  norm_num [Finset.sum_range_succ] at h
  have h1 : Real.exp (0.9189 : ℝ) ≤ 2.5066 := by linarith
  have h2 := pow_le_pow_left₀ (Real.exp_nonneg (0.9189 : ℝ)) h1 2
  rw [← Real.exp_nat_mul] at h2
  norm_num at h2
  nlinarith [Real.pi_gt_d6]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma log_center_upper : Real.log (3.426 : ℝ) ≤ 1.2315 := by
  apply (Real.log_le_iff_le_exp (by norm_num)).mpr
  have h := Real.sum_le_exp_of_nonneg (x := (1.2315 : ℝ)) (by norm_num) 16
  norm_num [Finset.sum_range_succ] at h
  linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma first_sine_bounds : (5.1844 : ℝ) / 4 ≤ radius * Real.sin alpha ∧
    radius * Real.sin alpha ≤ 5.1845 / 4 := by
  have hcos : Real.cos alpha = -(25 / 132 : ℝ) := Real.cos_arccos (by norm_num) (by norm_num)
  have hs0 : 0 ≤ radius * Real.sin alpha := mul_nonneg (by norm_num [radius])
    (Real.sin_nonneg_of_mem_Icc ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩)
  have hs := Real.sin_sq_add_cos_sq alpha
  rw [hcos] at hs
  constructor
  · apply (sq_le_sq₀ (by norm_num) hs0).mp
    unfold radius
    nlinarith
  · apply (sq_le_sq₀ hs0 (by norm_num)).mp
    unfold radius
    nlinarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma second_sine_bounds : (1.6965 : ℝ) / 4 ≤ radius * Real.sin beta ∧
    radius * Real.sin beta ≤ 1.6966 / 4 := by
  have hcos : Real.cos beta = -(125 / 132 : ℝ) := Real.cos_arccos (by norm_num) (by norm_num)
  have hs0 : 0 ≤ radius * Real.sin beta := mul_nonneg (by norm_num [radius])
    (Real.sin_nonneg_of_mem_Icc ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩)
  have hs := Real.sin_sq_add_cos_sq beta
  rw [hcos] at hs
  constructor
  · apply (sq_le_sq₀ (by norm_num) hs0).mp
    unfold radius
    nlinarith
  · apply (sq_le_sq₀ hs0 (by norm_num)).mp
    unfold radius
    nlinarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma slopeA_bounds : (0.1359 : ℝ) ≤ slopeA ∧ slopeA ≤ 0.1361 := by
  have hq0 : 0 < q := q_pos
  have hα : Real.pi - alpha = Real.arccos (25 / 132) := by unfold alpha; rw [Real.arccos_neg]; ring
  have hβ : Real.pi - beta = Real.arccos (125 / 132) := by unfold beta; rw [Real.arccos_neg]; ring
  have hdenpos : 0 < 4 * Real.pi * q := by positivity [q_pos]
  have hdenlo : 4 * (3.141592 : ℝ) * 0.5653 ≤ 4 * Real.pi * q := by
    gcongr
    · exact Real.pi_gt_d6.le
    · exact q_bounds.1
  have hdenhi : 4 * Real.pi * q ≤ 4 * (3.141593 : ℝ) * 0.5654 := by
    gcongr
    · exact Real.pi_lt_d6.le
    · exact q_bounds.2
  unfold slopeA
  rw [hα, hβ]
  constructor
  · apply (le_div_iff₀ hdenpos).mpr
    nlinarith [first_sine_bounds.1, second_sine_bounds.1, gamma_bounds.2, delta_bounds.2]
  · apply (div_le_iff₀ hdenpos).mpr
    nlinarith [first_sine_bounds.2, second_sine_bounds.2, gamma_bounds.1, delta_bounds.1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma slopeB_le : slopeB ≤ (0.4423 : ℝ) := by
  unfold slopeB
  apply (div_le_iff₀ (by positivity [q_pos])).mpr
  nlinarith [q_bounds.1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma intercept_le_strong : intercept 0.1361 ≤ (1.5803 : ℝ) := by
  have hq0 : 0 < q := q_pos
  have hA0 : 0 ≤ slopeA := by linarith [slopeA_bounds.1]
  have hlog0 : 0 ≤ Real.log (3.426 : ℝ) := Real.log_nonneg (by norm_num)
  have h1 : (0.1361 : ℝ) / q ≤ 0.1361 / 0.5653 := by
    gcongr
    exact q_bounds.1
  have h2 : Real.log (3.426 : ℝ) / (2 * q) ≤ 1.2315 / (2 * 0.5653) := by
    gcongr
    · exact log_center_upper
    · exact q_bounds.1
  have h3 : (0.1359 : ℝ) * 1.8378 ≤ slopeA * Real.log (2 * Real.pi) := by
    gcongr
    · exact slopeA_bounds.1
    · exact log_two_pi_lower
  unfold intercept
  linarith

end TernaryGoldbach.RSBounds.BacklundAngularCoefficients
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- TernaryGoldbach.Explicit.ZetaDatum
section
open Complex MeasureTheory Set Filter Metric
open scoped Real Topology

namespace TernaryGoldbach.Explicit

theorem logDeriv_zetaF_eq {s : ℂ} (hs : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    logDeriv zetaF s = 1 / (s - 1) + logDeriv riemannZeta s := by
  have hev : zetaF =ᶠ[𝓝 s] fun s => (s - 1) * riemannZeta s := by
    filter_upwards [isOpen_ne.mem_nhds hs] with t ht using zetaF_of_ne ht
  have hd : deriv zetaF s = 1 * riemannZeta s + (s - 1) * deriv riemannZeta s := by
    rw [hev.deriv_eq]
    exact ((hasDerivAt_id s).sub_const 1).mul (differentiableAt_riemannZeta hs).hasDerivAt |>.deriv
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.2 hs
  rw [logDeriv_apply, logDeriv_apply, hd, zetaF_of_ne hs]
  field_simp

end TernaryGoldbach.Explicit
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- TernaryGoldbach.Explicit.ZeroSums
section
open Complex MeasureTheory Set Filter
open scoped Real

namespace TernaryGoldbach.Explicit

theorem eq_zero_of_mem_zerosIn {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c u : ℂ} {R r : ℝ}
    (hu : u ∈ zerosIn f c R r) : f u = 0 := by
  by_contra hfu
  apply (mem_zerosIn hu).2
  by_cases hcR : u ∈ Metric.closedBall c R
  · rw [divB, MeromorphicOn.AnalyticOnNhd.divisor_apply
      (fun z _ => hf.analyticAt z : AnalyticOnNhd ℂ f (Metric.closedBall c R)) hcR,
      (hf.analyticAt u).analyticOrderAt_eq_zero.2 hfu]
    simp
  · exact Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hcR

end TernaryGoldbach.Explicit
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- TernaryGoldbach.Explicit.ZeroSumGen
section
open Complex MeasureTheory Set Filter Metric
open scoped Real

namespace TernaryGoldbach.Explicit

structure PolyDatum (f : ℂ → ℂ) (B : ℝ → ℝ) (κ : ℝ) : Prop where
  diff : Differentiable ℂ f
  center_ge : ∀ T : ℝ, 0.355 ≤ ‖f (2 + T * I)‖
  bound : ∀ T : ℝ, ∀ w ∈ closedBall (2 + T * I) 10, ‖f w‖ ≤ B T
  B_ge : ∀ T : ℝ, 1 ≤ B T
  B_mono : ∀ T T' : ℝ, |T| ≤ |T'| → B T ≤ B T'
  growth : ∀ T0 m : ℝ, 0 < T0 → 0 ≤ m → Real.log (B (T0 + m) / 0.355) ≤ Real.log (B T0 / 0.355) + κ * m / T0
  κ_nonneg : 0 ≤ κ

variable {f : ℂ → ℂ} {B : ℝ → ℝ} {κ : ℝ}

theorem PolyDatum.log_pos (hp : PolyDatum f B κ) (T : ℝ) : 0 < Real.log (B T / 0.355) := by
  apply Real.log_pos; rw [lt_div_iff₀ (by norm_num)]; linarith [hp.B_ge T]

end TernaryGoldbach.Explicit
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

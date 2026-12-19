module

public import EHP.EulerBoundaryLimit

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace EHP

theorem eulerIntegral_integrable (a u : ℝ) (ha : 0 < a) (ha1 : a < 1)
    (hu : 0 ≤ u) (hu1 : u < 1) :
    IntervalIntegrable
      (fun t : ℝ => t ^ (a - 1) * (1 - t) ^ (-a) / (1 - u * t) ^ a) volume 0 1 := by
  have hb := realBetaIntegral_convergent a (1 - a) ha (by linarith)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hb ⊢
  rw [show 1 - a - 1 = -a by ring] at hb
  have hm : Measurable (fun t : ℝ => t ^ (a - 1) * (1 - t) ^ (-a) / (1 - u * t) ^ a) := by
    fun_prop
  apply (hb.const_mul ((1 - u) ^ (-a))).mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have ht0 := mul_nonneg (Real.rpow_nonneg ht.1.le (a - 1))
    (Real.rpow_nonneg (sub_pos.mpr ht.2).le (-a))
  have hut : u * t ≤ u := mul_le_of_le_one_right hu ht.2.le
  have hd : 0 < 1 - u * t := by linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg ht0 (Real.rpow_nonneg hd.le _)),
    div_eq_mul_inv, ← Real.rpow_neg hd.le]
  calc
    _ ≤ (t ^ (a - 1) * (1 - t) ^ (-a)) * (1 - u) ^ (-a) := by
      apply mul_le_mul_of_nonneg_left _ ht0
      exact Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hu1) (by linarith) (by linarith)
    _ = _ := mul_comm _ _

theorem hypergeometricSquareSeries_finite (a u : ℝ) (ha : 0 < a) (ha1 : a < 1)
    (hu : 0 ≤ u) (hu1 : u < 1) : hypergeometricSquareSeries a u ≠ ⊤ := by
  have he := hypergeometricSquareSeries_euler a u ha ha1 hu hu1
  have hi := ofReal_integral_eq_lintegral_ofReal (eulerIntegral_integrable a u ha ha1 hu hu1).1
    (show 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
      (fun t : ℝ => t ^ (a - 1) * (1 - t) ^ (-a) / (1 - u * t) ^ a) from by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have hd : 0 < 1 - u * t := by
          linarith [mul_le_of_le_one_right hu ht.2]
        exact div_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _)
          (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _)) (Real.rpow_nonneg hd.le _))
  rw [← hi] at he
  intro h
  have hb : ENNReal.ofReal (realBetaIntegral a (1 - a)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (realBetaIntegral_pos a (1 - a) ha (by linarith))).ne'
  rw [h, ENNReal.mul_top hb] at he
  exact ENNReal.ofReal_ne_top he

theorem hypergeometricSquareSeries_toReal (a u : ℝ) (ha : 0 < a) (ha1 : a < 1)
    (hu : 0 ≤ u) (hu1 : u < 1) :
    (hypergeometricSquareSeries a u).toReal = eulerIntegral a u / realBetaIntegral a (1 - a) := by
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
      (fun t : ℝ => t ^ (a - 1) * (1 - t) ^ (-a) / (1 - u * t) ^ a) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hd : 0 < 1 - u * t := by linarith [mul_le_of_le_one_right hu ht.2]
    exact div_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _)
      (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _)) (Real.rpow_nonneg hd.le _)
  have hJ : 0 ≤ eulerIntegral a u := by
    rw [eulerIntegral, intervalIntegral.integral_of_le zero_le_one]
    exact integral_nonneg_of_ae hnonneg
  have hb := realBetaIntegral_pos a (1 - a) ha (by linarith)
  have he := hypergeometricSquareSeries_euler a u ha ha1 hu hu1
  rw [← ofReal_integral_eq_lintegral_ofReal
    (eulerIntegral_integrable a u ha ha1 hu hu1).1 hnonneg] at he
  have hi : (∫ t in Ioc (0 : ℝ) 1,
      t ^ (a - 1) * (1 - t) ^ (-a) / (1 - u * t) ^ a) = eulerIntegral a u := by
    rw [eulerIntegral, intervalIntegral.integral_of_le zero_le_one]
  rw [hi] at he
  have H := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hJ, ENNReal.toReal_ofReal hb.le] at H
  apply (eq_div_iff hb.ne').mpr
  simpa only [mul_comm] using H.symm

theorem beta_leading_ratio (a : ℝ) (ha : 1 / 2 < a) (ha1 : a < 1) :
    realBetaIntegral (1 - a) (2 * a - 1) / realBetaIntegral a (1 - a) =
      Real.Gamma (2 * a - 1) / Real.Gamma a ^ 2 := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < 1 - a := by linarith
  rw [realBetaIntegral_eq_gamma _ _ hb0 (by linarith), realBetaIntegral_eq_gamma _ _ ha0 hb0,
    show 1 - a + (2 * a - 1) = a by ring, show a + (1 - a) = 1 by ring, Real.Gamma_one]
  field_simp [(Real.Gamma_pos_of_pos ha0).ne', (Real.Gamma_pos_of_pos hb0).ne']

theorem beta_finite_part_ratio (a : ℝ) (ha : 1 / 2 < a) (ha1 : a < 1) :
    (-(1 - a) / (2 * a - 1) * realBetaIntegral (2 - 2 * a) a) /
        realBetaIntegral a (1 - a) =
      Real.Gamma (1 - 2 * a) / Real.Gamma (1 - a) ^ 2 := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < 1 - a := by linarith
  have hx0 : 2 * a - 1 ≠ 0 := by linarith
  have hnx0 : 1 - 2 * a ≠ 0 := by linarith
  rw [realBetaIntegral_eq_gamma _ _ (by linarith) ha0, realBetaIntegral_eq_gamma _ _ ha0 hb0,
    show 2 - 2 * a + a = (1 - a) + 1 by ring,
    show 2 - 2 * a = (1 - 2 * a) + 1 by ring,
    show a + (1 - a) = 1 by ring,
    Real.Gamma_add_one hb0.ne', Real.Gamma_add_one hnx0, Real.Gamma_one]
  field_simp [hb0.ne', hx0, (Real.Gamma_pos_of_pos ha0).ne', (Real.Gamma_pos_of_pos hb0).ne']
  ring_nf
  field_simp [show -1 + a * 2 ≠ 0 by linarith]
  ring

theorem hypergeometricSquareSeries_finite_part (a : ℝ) (ha : 1 / 2 < a) (ha1 : a < 1) :
    Tendsto (fun u : ℝ => (hypergeometricSquareSeries a u).toReal -
      (1 - u) ^ (1 - 2 * a) * (Real.Gamma (2 * a - 1) / Real.Gamma a ^ 2))
      (𝓝[<] 1) (𝓝 (Real.Gamma (1 - 2 * a) / Real.Gamma (1 - a) ^ 2)) := by
  have H := (eulerIntegral_finite_part a ha ha1).div_const (realBetaIntegral a (1 - a))
  rw [beta_finite_part_ratio a ha ha1] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds] with u hu hu0
  rw [sub_div, mul_div_assoc, beta_leading_ratio a ha ha1,
    hypergeometricSquareSeries_toReal a u (by linarith) ha1 hu0.le hu]

end EHP

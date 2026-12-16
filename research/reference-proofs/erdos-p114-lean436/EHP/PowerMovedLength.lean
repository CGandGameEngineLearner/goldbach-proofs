module

public import EHP.PowerMovedDensity

@[expose] public section

noncomputable section

open Complex Polynomial MeasureTheory Set Filter
open scoped Topology ENNReal

namespace EHP

theorem powerMovedDensity_le (x τ t : ℝ) (hx : 0 < x) :
    powerMovedDensity x τ t ≤ |t| ^ (x - 1) := by
  have hD : 1 ≤ 1 + τ ^ 2 * t ^ 2 := by nlinarith [mul_nonneg (sq_nonneg τ) (sq_nonneg t)]
  have H := Real.rpow_le_one_of_one_le_of_nonpos hD
    (show -(1 + x) / 2 ≤ 0 by linarith)
  simpa only [mul_one, powerMovedDensity] using mul_le_mul_of_nonneg_left H
    (Real.rpow_nonneg (abs_nonneg t) (x - 1))

theorem powerMovedDensity_integrable_nonneg (x τ T : ℝ) (hx : 0 < x) (hT : 0 ≤ T) :
    IntervalIntegrable (powerMovedDensity x τ) volume 0 T := by
  have hi : IntervalIntegrable (fun t : ℝ => t ^ (x - 1)) volume 0 T :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hm : Measurable (powerMovedDensity x τ) := by unfold powerMovedDensity; fun_prop
  apply hi.mono_fun' hm.aestronglyMeasurable
  rw [uIoc_of_le hT]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  simpa only [Real.norm_eq_abs, abs_of_nonneg (powerMovedDensity_nonneg x τ t),
    abs_of_nonneg ht.1.le] using powerMovedDensity_le x τ t hx

theorem powerMovedDensity_integrable_symmetric (x τ T : ℝ) (hx : 0 < x) (hT : 0 ≤ T) :
    IntervalIntegrable (powerMovedDensity x τ) volume (-T) T := by
  have hi := powerMovedDensity_integrable_nonneg x τ T hx hT
  have he : (fun t => powerMovedDensity x τ (-t)) = powerMovedDensity x τ :=
    funext (powerMovedDensity_even x τ)
  have hj : IntervalIntegrable (powerMovedDensity x τ) volume (-T) 0 := by
    simpa only [neg_zero, he] using
      ((IntervalIntegrable.iff_comp_neg (a := 0) (b := T)
        (f := powerMovedDensity x τ)).mp hi).symm
  exact hj.trans hi

theorem powerMovedDensity_integral_symmetric (x τ T : ℝ) (hx : 0 < x) (hT : 0 ≤ T) :
    (∫ t in -T..T, powerMovedDensity x τ t) =
      2 * ∫ t in (0 : ℝ)..T, powerMovedDensity x τ t := by
  have hi := powerMovedDensity_integrable_nonneg x τ T hx hT
  have he : (fun t => powerMovedDensity x τ (-t)) = powerMovedDensity x τ :=
    funext (powerMovedDensity_even x τ)
  have hj : IntervalIntegrable (powerMovedDensity x τ) volume (-T) 0 := by
    simpa only [neg_zero, he] using
      ((IntervalIntegrable.iff_comp_neg (a := 0) (b := T)
        (f := powerMovedDensity x τ)).mp hi).symm
  have heq : (∫ t in -T..0, powerMovedDensity x τ t) =
      ∫ t in (0 : ℝ)..T, powerMovedDensity x τ t := by
    simpa only [neg_zero, he] using
      (intervalIntegral.integral_comp_neg (a := 0) (b := T) (powerMovedDensity x τ)).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals hj hi, heq]
  ring

/-- The finite geometric length is identified with the ordinary integral
only after integrability has been proved, including the endpoint zero. -/
theorem power_moved_symmetric_length (n : ℕ) (hn : 2 ≤ n) (τ T : ℝ) (hT : 0 ≤ T) :
    (μH[1] ((fun z : ℂ => z ^ n) ⁻¹'
      (mobius ((τ : ℂ) * I) '' (Complex.ofReal '' Icc (-T) T)))).toReal =
      2 * ∫ t in (0 : ℝ)..T, powerMovedDensity ((n : ℝ)⁻¹) τ t := by
  have hx : 0 < (n : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast (show 0 < n by omega))
  have hi := powerMovedDensity_integrable_symmetric ((n : ℝ)⁻¹) τ T hx hT
  have hle : -T ≤ T := by linarith
  have hI : IntegrableOn (powerMovedDensity ((n : ℝ)⁻¹) τ) (Icc (-T) T) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mp hi
  rw [power_moved_interval_length n hn, ← ofReal_integral_eq_lintegral_ofReal hI
    (Filter.Eventually.of_forall (fun t => powerMovedDensity_nonneg _ τ t)),
    ENNReal.toReal_ofReal (integral_nonneg (fun t => powerMovedDensity_nonneg _ τ t)),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
  exact powerMovedDensity_integral_symmetric _ τ T hx hT

/-- The scalar correction is exactly the power-model geometric loss,
with the same real target cutoff before and after the Möbius map. -/
theorem power_moved_symmetric_length_loss (n : ℕ) (hn : 2 ≤ n) (τ T : ℝ) (hT : 0 ≤ T) :
    (μH[1] ((fun z : ℂ => z ^ n) ⁻¹' (Complex.ofReal '' Icc (-T) T))).toReal -
      (μH[1] ((fun z : ℂ => z ^ n) ⁻¹'
        (mobius ((τ : ℂ) * I) '' (Complex.ofReal '' Icc (-T) T)))).toReal =
          2 * ∫ t in (0 : ℝ)..T, powerCurveCorrection ((n : ℝ)⁻¹) τ t := by
  have hx : 0 < (n : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast (show 0 < n by omega))
  have hzero := power_moved_symmetric_length n hn 0 T hT
  have hm0 : mobius (0 : ℂ) = id := by funext w; simp [mobius]
  simp only [Complex.ofReal_zero, zero_mul, hm0, image_id] at hzero
  rw [hzero, power_moved_symmetric_length n hn τ T hT, ← mul_sub,
    ← intervalIntegral.integral_sub (powerMovedDensity_integrable_nonneg _ 0 T hx hT)
      (powerMovedDensity_integrable_nonneg _ τ T hx hT)]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hT] at ht
  simp only [powerMovedDensity, zero_pow (by norm_num : 2 ≠ 0), zero_mul, add_zero,
    Real.one_rpow, mul_one, powerCurveCorrection, abs_of_nonneg ht.1]
  ring

theorem power_moved_symmetric_length_loss_bound (n : ℕ) (hn : 2 ≤ n) (τ T : ℝ) (hT : 0 ≤ T) :
    (μH[1] ((fun z : ℂ => z ^ n) ⁻¹' (Complex.ofReal '' Icc (-T) T))).toReal -
      (μH[1] ((fun z : ℂ => z ^ n) ⁻¹'
        (mobius ((τ : ℂ) * I) '' (Complex.ofReal '' Icc (-T) T)))).toReal ≤
          (1 + (n : ℝ)⁻¹) * τ ^ 2 * T ^ (2 + (n : ℝ)⁻¹) / (2 + (n : ℝ)⁻¹) := by
  rw [power_moved_symmetric_length_loss n hn τ T hT]
  exact power_curve_correction_integral_bound _ τ T
    (inv_pos.mpr (by exact_mod_cast (show 0 < n by omega))) hT

end EHP

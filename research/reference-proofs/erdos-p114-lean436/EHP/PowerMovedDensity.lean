module

public import EHP.Deformation.MobiusTargetIntegral
public import EHP.PowerInverseSpeed
public import EHP.PowerCurveCorrection

@[expose] public section

noncomputable section

open Complex Polynomial MeasureTheory Set Filter
open scoped Topology ENNReal

namespace EHP

def powerMovedDensity (x τ t : ℝ) : ℝ :=
  |t| ^ (x - 1) * (1 + τ ^ 2 * t ^ 2) ^ (-(1 + x) / 2)

theorem powerMovedDensity_nonneg (x τ t : ℝ) : 0 ≤ powerMovedDensity x τ t := by
  unfold powerMovedDensity
  positivity

theorem powerMovedDensity_even (x τ : ℝ) : Function.Even (powerMovedDensity x τ) := by
  intro t
  simp only [powerMovedDensity, abs_neg, neg_sq]

theorem imaginary_mobius_power_density (x τ t : ℝ) :
    (1 / ‖1 - (τ : ℂ) * I * (t : ℂ)‖ ^ 2) *
        ‖mobius ((τ : ℂ) * I) (t : ℂ)‖ ^ (x - 1) = powerMovedDensity x τ t := by
  let d : ℝ := ‖1 - (τ : ℂ) * I * (t : ℂ)‖
  have hd : 0 < d := norm_pos_iff.mpr (imaginary_mobius_real_no_pole τ t)
  have hdpow : d ^ 2 = 1 + τ ^ 2 * t ^ 2 := norm_imaginary_mobius_denominator_sq τ t
  have hp : (1 + τ ^ 2 * t ^ 2) ^ (-(1 + x) / 2) = d ^ (-(1 + x)) := by
    rw [← hdpow, ← Real.rpow_natCast, ← Real.rpow_mul hd.le]
    congr 1
    norm_num
    ring
  change (1 / d ^ 2) * ‖mobius ((τ : ℂ) * I) (t : ℂ)‖ ^ (x - 1) = _
  rw [mobius, norm_div, Complex.norm_real, Real.norm_eq_abs]
  change (1 / d ^ 2) * (|t| / d) ^ (x - 1) = _
  rw [Real.div_rpow (abs_nonneg t) hd.le, powerMovedDensity, hp]
  rw [one_div, div_eq_mul_inv, ← Real.rpow_natCast, ← Real.rpow_neg hd.le,
    ← Real.rpow_neg hd.le]
  calc
    _ = |t| ^ (x - 1) * (d ^ (-(2 : ℝ)) * d ^ (-(x - 1))) := by ring
    _ = _ := by rw [← Real.rpow_add hd]; congr 2; ring

/-- The geometric inverse image of the moved target segment has this
explicit density for the power model. The value at the critical target
zero is discarded only as a null set in the real integral. -/
theorem power_moved_interval_length (n : ℕ) (hn : 2 ≤ n) (τ a b : ℝ) :
    μH[1] ((fun z : ℂ => z ^ n) ⁻¹'
      (mobius ((τ : ℂ) * I) '' (Complex.ofReal '' Icc a b))) =
      ∫⁻ t in Icc a b, ENNReal.ofReal (powerMovedDensity ((n : ℝ)⁻¹) τ t) := by
  have hnp : 0 < (X ^ n : ℂ[X]).natDegree := by simp; omega
  have H := inverse_mobius_real_interval_length (X ^ n : ℂ[X]) hnp ((τ : ℂ) * I) a b
    (fun t _ => imaginary_mobius_real_no_pole τ t)
  simp only [eval_pow, eval_X] at H
  rw [H]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae (volume.ae_ne (0 : ℝ))] with t ht0
  have hm0 : mobius ((τ : ℂ) * I) (t : ℂ) ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr ht0) (imaginary_mobius_real_no_pole τ t)
  rw [inverseSpeed_X_pow n hn _ hm0, ← ENNReal.ofReal_mul (by positivity),
    imaginary_mobius_power_density]

end EHP

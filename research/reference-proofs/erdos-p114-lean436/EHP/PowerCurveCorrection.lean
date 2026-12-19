module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Tactic

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace EHP

theorem one_sub_negative_rpow_le (a y : ℝ) (ha : 0 ≤ a) (hy : 0 ≤ y) :
    0 ≤ 1 - (1 + y) ^ (-a) ∧ 1 - (1 + y) ^ (-a) ≤ a * y := by
  have hpos : 0 < 1 + y := by linarith
  refine ⟨sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)), ?_⟩
  have hl := Real.log_le_sub_one_of_pos hpos
  have he := Real.add_one_le_exp (-a * Real.log (1 + y))
  rw [Real.rpow_def_of_pos hpos]
  rw [mul_comm (Real.log (1 + y)) (-a)]
  nlinarith

def powerCurveCorrection (x τ t : ℝ) : ℝ :=
  t ^ (x - 1) * (1 - (1 + τ ^ 2 * t ^ 2) ^ (-(1 + x) / 2))

theorem powerCurveCorrection_bounds (x τ t : ℝ) (hx : 0 < x) (ht : 0 ≤ t) :
    0 ≤ powerCurveCorrection x τ t ∧
      powerCurveCorrection x τ t ≤ (1 + x) / 2 * τ ^ 2 * t ^ (x + 1) := by
  have H := one_sub_negative_rpow_le ((1 + x) / 2) (τ ^ 2 * t ^ 2)
    (by positivity) (by positivity)
  rw [show -((1 + x) / 2) = -(1 + x) / 2 by ring] at H
  refine ⟨mul_nonneg (Real.rpow_nonneg ht _) H.1, ?_⟩
  rcases ht.eq_or_lt with rfl | ht
  · simp [powerCurveCorrection, Real.zero_rpow (by linarith : x + 1 ≠ 0)]
  calc
    powerCurveCorrection x τ t ≤ t ^ (x - 1) * (((1 + x) / 2) * (τ ^ 2 * t ^ 2)) :=
      mul_le_mul_of_nonneg_left H.2 (Real.rpow_nonneg ht.le _)
    _ = _ := by
      have hp : t ^ (x - 1) * t ^ (2 : ℕ) = t ^ (x + 1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add ht]
        congr 1
        norm_num
        ring
      calc
        _ = ((1 + x) / 2 * τ ^ 2) * (t ^ (x - 1) * t ^ (2 : ℕ)) := by ring
        _ = _ := by rw [hp]

theorem powerCurveCorrection_integrable (x τ T : ℝ) (hx : 0 < x) (hT : 0 ≤ T) :
    IntervalIntegrable (powerCurveCorrection x τ) volume 0 T := by
  have hi : IntervalIntegrable (fun t : ℝ => (1 + x) / 2 * τ ^ 2 * t ^ (x + 1)) volume 0 T :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < x + 1)).const_mul _
  have hm : Measurable (powerCurveCorrection x τ) := by unfold powerCurveCorrection; fun_prop
  apply hi.mono_fun' hm.aestronglyMeasurable
  rw [uIoc_of_le hT]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  obtain ⟨h0, h1⟩ := powerCurveCorrection_bounds x τ t hx ht.1.le
  simpa only [Real.norm_eq_abs, abs_of_nonneg h0] using h1

/-- The two real arms contribute the same scalar correction on the
bounded interval. This is the model-error term used in the curve comparison. -/
theorem power_curve_correction_integral_bound (x τ T : ℝ) (hx : 0 < x) (hT : 0 ≤ T) :
    2 * (∫ t in (0 : ℝ)..T, powerCurveCorrection x τ t) ≤
      (1 + x) * τ ^ 2 * T ^ (2 + x) / (2 + x) := by
  have hi : IntervalIntegrable (fun t : ℝ => (1 + x) / 2 * τ ^ 2 * t ^ (x + 1)) volume 0 T :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < x + 1)).const_mul _
  have H := intervalIntegral.integral_mono_on hT (powerCurveCorrection_integrable x τ T hx hT) hi
    (fun t ht => (powerCurveCorrection_bounds x τ t hx ht.1).2)
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
    Real.zero_rpow (by linarith : x + 1 + 1 ≠ 0), sub_zero,
    show x + 1 + 1 = 2 + x by ring] at H
  calc
    _ ≤ 2 * (((1 + x) / 2 * τ ^ 2) * (T ^ (2 + x) / (2 + x))) := by linarith
    _ = _ := by ring

end EHP

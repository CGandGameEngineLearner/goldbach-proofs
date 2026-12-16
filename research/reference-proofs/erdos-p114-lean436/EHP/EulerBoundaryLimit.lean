module

public import EHP.EulerRegularizedLimit
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace EHP

def eulerIntegral (a u : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, t ^ (a - 1) * (1 - t) ^ (-a) / (1 - u * t) ^ a

theorem eulerIntegral_shift (a u : ℝ) (hu : 0 < u) (hu1 : u < 1) :
    eulerIntegral a u = u ^ (-a) * shiftedEulerIntegral a ((1 - u) / u) := by
  have H := intervalIntegral.integral_comp_sub_left
    (fun t : ℝ => t ^ (a - 1) * (1 - t) ^ (-a) / (1 - u * t) ^ a)
    (a := (0 : ℝ)) (b := 1) 1
  simp only [sub_self, sub_zero] at H
  rw [eulerIntegral, ← H, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, shiftedEulerIntegral, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro y hy
  dsimp only
  have hs : 0 < (1 - u) / u := div_pos (sub_pos.mpr hu1) hu
  have he : 1 - u * (1 - y) = u * ((1 - u) / u + y) := by field_simp; ring
  rw [show 1 - (1 - y) = y by ring, he,
    Real.mul_rpow hu.le (add_pos hs hy.1).le,
    regularizedEulerKernel, Real.rpow_neg hu.le,
    Real.rpow_neg (add_pos hs hy.1).le]
  ring

theorem rpow_singular_difference_tendsto (x k : ℝ) (hx : x < 1) :
    Tendsto (fun u : ℝ => (1 - u) ^ (-x) * (u ^ k - 1)) (𝓝[<] 1) (𝓝 0) := by
  have hd : HasDerivAt (fun u : ℝ => u ^ k) k 1 := by
    simpa only [Real.one_rpow, mul_one] using
      Real.hasDerivAt_rpow_const (p := k) (x := (1 : ℝ)) (Or.inl one_ne_zero)
  have hs := hd.tendsto_slope.mono_left (nhdsLT_le_nhdsNE (1 : ℝ))
  have hp : Tendsto (fun u : ℝ => (1 - u) ^ (1 - x)) (𝓝[<] 1) (𝓝 0) := by
    have hc : ContinuousAt (fun u : ℝ => (1 - u) ^ (1 - x)) 1 :=
      (continuousAt_const.sub continuousAt_id).rpow_const (Or.inr (by linarith))
    simpa only [sub_self, Real.zero_rpow (by linarith : 1 - x ≠ 0)] using
      hc.tendsto.mono_left (show 𝓝[<] (1 : ℝ) ≤ 𝓝 1 from nhdsWithin_le_nhds)
  have H := hp.neg.mul hs
  simp only [neg_zero, zero_mul] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  have ht : 0 < 1 - u := sub_pos.mpr hu
  rw [slope_def_field, Real.one_rpow]
  have he : (1 - u) ^ (1 - x) = (1 - u) ^ (-x) * (1 - u) := by
    rw [← Real.rpow_add_one ht.ne']
    congr 1
    ring
  rw [he]
  have hne : u - 1 ≠ 0 := by linarith [show u < 1 from hu]
  field_simp [hne]
  ring

theorem euler_shift_parameter_tendsto :
    Tendsto (fun u : ℝ => (1 - u) / u) (𝓝[<] 1) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hc : ContinuousAt (fun u : ℝ => (1 - u) / u) 1 :=
      (continuousAt_const.sub continuousAt_id).div continuousAt_id one_ne_zero
    simpa using hc.tendsto.mono_left (show 𝓝[<] (1 : ℝ) ≤ 𝓝 1 from nhdsWithin_le_nhds)
  · filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds] with u hu hu0
    exact div_pos (sub_pos.mpr hu) hu0

theorem eulerIntegral_finite_part (a : ℝ) (ha : 1 / 2 < a) (ha1 : a < 1) :
    Tendsto (fun u : ℝ => eulerIntegral a u -
      (1 - u) ^ (1 - 2 * a) * realBetaIntegral (1 - a) (2 * a - 1)) (𝓝[<] 1)
      (𝓝 (-(1 - a) / (2 * a - 1) * realBetaIntegral (2 - 2 * a) a)) := by
  have H₁ := (shiftedEulerIntegral_finite_part a ha ha1).comp euler_shift_parameter_tendsto
  have hp : Tendsto (fun u : ℝ => u ^ (-a)) (𝓝[<] 1) (𝓝 1) := by
    have hc : ContinuousAt (fun u : ℝ => u ^ (-a)) 1 :=
      continuousAt_id.rpow_const (Or.inl one_ne_zero)
    simpa only [Real.one_rpow] using hc.tendsto.mono_left
      (show 𝓝[<] (1 : ℝ) ≤ 𝓝 1 from nhdsWithin_le_nhds)
  have H₂ := (rpow_singular_difference_tendsto (2 * a - 1) (a - 1) (by linarith)).mul_const
    (realBetaIntegral (1 - a) (2 * a - 1))
  have H := (hp.mul H₁).add H₂
  simp only [one_mul, zero_mul, add_zero] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds] with u hu hu0
  have ht : 0 < 1 - u := sub_pos.mpr hu
  have he : u ^ (-a) * ((1 - u) / u) ^ (1 - 2 * a) =
      (1 - u) ^ (1 - 2 * a) * u ^ (a - 1) := by
    rw [Real.div_rpow ht.le hu0.le, div_eq_mul_inv, ← Real.rpow_neg hu0.le]
    calc
      u ^ (-a) * ((1 - u) ^ (1 - 2 * a) * u ^ (-(1 - 2 * a))) =
          (1 - u) ^ (1 - 2 * a) * (u ^ (-a) * u ^ (-(1 - 2 * a))) := by ring
      _ = _ := by rw [← Real.rpow_add hu0]; congr 2; ring
  dsimp only [Function.comp_apply]
  rw [eulerIntegral_shift a u hu0 hu]
  rw [show -(2 * a - 1) = 1 - 2 * a by ring]
  rw [mul_sub, ← mul_assoc, he]
  ring

end EHP

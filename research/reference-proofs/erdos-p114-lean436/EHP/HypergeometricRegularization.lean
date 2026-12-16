module

public import EHP.HypergeometricFinitePart
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace EHP

def regularizedEulerKernel (a s y : ℝ) : ℝ :=
  y ^ (-a) * (s + y) ^ (-a)

theorem regularizedEulerKernel_bounds (a s y : ℝ) (ha : 0 < a)
    (hs : 0 ≤ s) (hy : 0 < y) :
    0 ≤ regularizedEulerKernel a s y ∧
      regularizedEulerKernel a s y ≤ y ^ (-2 * a) := by
  have hsy : 0 < s + y := add_pos_of_nonneg_of_pos hs hy
  refine ⟨mul_nonneg (Real.rpow_nonneg hy.le _) (Real.rpow_nonneg hsy.le _), ?_⟩
  calc
    regularizedEulerKernel a s y ≤ y ^ (-a) * y ^ (-a) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hy.le _)
      exact Real.rpow_le_rpow_of_nonpos hy (le_add_of_nonneg_left hs) (neg_nonpos.mpr ha.le)
    _ = _ := by rw [← Real.rpow_add hy]; congr 1; ring

theorem regularizedEulerKernel_tendsto (a y : ℝ) (hy : 0 < y) :
    Tendsto (fun s => regularizedEulerKernel a s y) (𝓝[>] (0 : ℝ))
      (𝓝 (y ^ (-2 * a))) := by
  have hc : ContinuousAt (fun s : ℝ => (s + y) ^ (-a)) 0 :=
    (continuousAt_id.add continuousAt_const).rpow_const (Or.inl (by simpa using hy.ne'))
  have H := (hc.const_mul (y ^ (-a))).tendsto.mono_left
    (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  simpa only [regularizedEulerKernel, zero_add, ← Real.rpow_add hy,
    show -a + -a = -2 * a by ring] using H

theorem regularizedEulerKernel_correction_tendsto (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
    Tendsto (fun s : ℝ => ∫ y in Ioo (0 : ℝ) 1,
      regularizedEulerKernel a s y * ((1 - y) ^ (a - 1) - 1))
      (𝓝[>] 0) (𝓝 (∫ y in Ioo (0 : ℝ) 1, eulerCorrectionKernel a y)) := by
  apply tendsto_integral_filter_of_dominated_convergence (eulerCorrectionKernel a)
  · apply Eventually.of_forall
    intro s
    have hm : Measurable (fun y : ℝ =>
        regularizedEulerKernel a s y * ((1 - y) ^ (a - 1) - 1)) := by
      unfold regularizedEulerKernel
      fun_prop
    exact hm.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with s hs
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have hb := regularizedEulerKernel_bounds a s y ha hs.le hy.1
    have hp : 0 ≤ (1 - y) ^ (a - 1) - 1 := sub_nonneg.mpr
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (sub_pos.mpr hy.2)
        (by linarith [hy.1]) (by linarith))
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hb.1 hp)]
    exact mul_le_mul_of_nonneg_right hb.2 hp
  · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (eulerCorrectionKernel_integrable a ha ha1)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    exact (regularizedEulerKernel_tendsto a y hy.1).mul_const _

theorem regularizedEulerKernel_tail_tendsto (a : ℝ) (ha : 1 / 2 < a) :
    Tendsto (fun s : ℝ => ∫ y in Ioi (1 : ℝ), regularizedEulerKernel a s y)
      (𝓝[>] 0) (𝓝 (1 / (2 * a - 1))) := by
  have H : Tendsto (fun s : ℝ => ∫ y in Ioi (1 : ℝ), regularizedEulerKernel a s y)
      (𝓝[>] 0) (𝓝 (∫ y in Ioi (1 : ℝ), y ^ (-2 * a))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun y => y ^ (-2 * a))
    · apply Eventually.of_forall
      intro s
      have hm : Measurable (regularizedEulerKernel a s) := by
        unfold regularizedEulerKernel
        fun_prop
      exact hm.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with s hs
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hb := regularizedEulerKernel_bounds a s y (by linarith) hs.le
        (zero_lt_one.trans hy)
      simpa only [Real.norm_eq_abs, abs_of_nonneg hb.1] using hb.2
    · exact integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      exact regularizedEulerKernel_tendsto a y (zero_lt_one.trans hy)
  have he : (∫ y in Ioi (1 : ℝ), y ^ (-2 * a)) = 1 / (2 * a - 1) := by
    rw [integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, Real.one_rpow]
    rw [show -2 * a + 1 = -(2 * a - 1) by ring, div_neg, neg_div, neg_neg]
  rwa [he] at H

theorem regularizedEulerKernel_finite_part_tendsto (a : ℝ)
    (ha : 1 / 2 < a) (ha1 : a < 1) :
    Tendsto (fun s : ℝ =>
      (∫ y in Ioo (0 : ℝ) 1,
        regularizedEulerKernel a s y * ((1 - y) ^ (a - 1) - 1)) -
      ∫ y in Ioi (1 : ℝ), regularizedEulerKernel a s y)
      (𝓝[>] 0)
      (𝓝 (-(1 - a) / (2 * a - 1) * realBetaIntegral (2 - 2 * a) a)) := by
  have H := (regularizedEulerKernel_correction_tendsto a (by linarith) ha1).sub
    (regularizedEulerKernel_tail_tendsto a ha)
  have hi : (∫ y in Ioo (0 : ℝ) 1, eulerCorrectionKernel a y) =
      ∫ y in (0 : ℝ)..1, eulerCorrectionKernel a y := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  rw [hi, eulerCorrectionKernel_integral a ha ha1] at H
  exact H

end EHP

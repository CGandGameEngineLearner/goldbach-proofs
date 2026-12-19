module

public import EHP.EulerSingularIntegral

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace EHP

def shiftedEulerIntegral (a s : ℝ) : ℝ :=
  ∫ y in Ioo (0 : ℝ) 1, regularizedEulerKernel a s y * (1 - y) ^ (a - 1)

theorem regularizedEulerCorrection_integrable (a s : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hs : 0 ≤ s) :
    IntegrableOn (fun y : ℝ =>
      regularizedEulerKernel a s y * ((1 - y) ^ (a - 1) - 1)) (Ioo 0 1) := by
  have hg := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    (eulerCorrectionKernel_integrable a ha ha1)
  have hm : Measurable (fun y : ℝ =>
      regularizedEulerKernel a s y * ((1 - y) ^ (a - 1) - 1)) := by
    unfold regularizedEulerKernel
    fun_prop
  apply hg.mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
  have hb := regularizedEulerKernel_bounds a s y ha hs hy.1
  have hp : 0 ≤ (1 - y) ^ (a - 1) - 1 := sub_nonneg.mpr
    (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (sub_pos.mpr hy.2)
      (by linarith [hy.1]) (by linarith))
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hb.1 hp)]
  exact mul_le_mul_of_nonneg_right hb.2 hp

theorem shiftedEulerIntegral_integrable (a s : ℝ)
    (ha : 1 / 2 < a) (ha1 : a < 1) (hs : 0 < s) :
    IntegrableOn (fun y : ℝ => regularizedEulerKernel a s y * (1 - y) ^ (a - 1))
      (Ioo 0 1) := by
  have hk := (regularizedEulerKernel_integrable_Ioi a s ha ha1 hs).mono_set
    (show Ioo (0 : ℝ) 1 ⊆ Ioi 0 from fun _ hy => hy.1)
  have hg := regularizedEulerCorrection_integrable a s (by linarith) ha1 hs.le
  convert! hk.add hg using 1
  funext y
  change regularizedEulerKernel a s y * (1 - y) ^ (a - 1) =
    regularizedEulerKernel a s y + regularizedEulerKernel a s y * ((1 - y) ^ (a - 1) - 1)
  ring

theorem shiftedEulerIntegral_regularization (a s : ℝ)
    (ha : 1 / 2 < a) (ha1 : a < 1) (hs : 0 < s) :
    shiftedEulerIntegral a s - s ^ (1 - 2 * a) * realBetaIntegral (1 - a) (2 * a - 1) =
      (∫ y in Ioo (0 : ℝ) 1,
        regularizedEulerKernel a s y * ((1 - y) ^ (a - 1) - 1)) -
      ∫ y in Ioi (1 : ℝ), regularizedEulerKernel a s y := by
  have hk := regularizedEulerKernel_integrable_Ioi a s ha ha1 hs
  have hk₀ := hk.mono_set (show Ioo (0 : ℝ) 1 ⊆ Ioi 0 from fun _ hy => hy.1)
  have hJ := shiftedEulerIntegral_integrable a s ha ha1 hs
  have hsplit := intervalIntegral.integral_Ioi_sub_Ioi hk zero_le_one
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hsplit
  have hdiff : (∫ y in Ioo (0 : ℝ) 1,
      regularizedEulerKernel a s y * ((1 - y) ^ (a - 1) - 1)) =
      shiftedEulerIntegral a s - ∫ y in Ioo (0 : ℝ) 1, regularizedEulerKernel a s y := by
    simp_rw [mul_sub, mul_one]
    rw [integral_sub hJ hk₀]
    rfl
  rw [hdiff, ← regularizedEulerKernel_integral_Ioi a s ha ha1 hs]
  linarith

theorem shiftedEulerIntegral_finite_part (a : ℝ) (ha : 1 / 2 < a) (ha1 : a < 1) :
    Tendsto (fun s : ℝ => shiftedEulerIntegral a s -
      s ^ (1 - 2 * a) * realBetaIntegral (1 - a) (2 * a - 1)) (𝓝[>] 0)
      (𝓝 (-(1 - a) / (2 * a - 1) * realBetaIntegral (2 - 2 * a) a)) := by
  apply (regularizedEulerKernel_finite_part_tendsto a ha ha1).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (shiftedEulerIntegral_regularization a s ha ha1 hs).symm

end EHP

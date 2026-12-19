module

public import EHP.HypergeometricEuler

@[expose] public section

noncomputable section

open Polynomial MeasureTheory Set Filter
open scoped Topology ENNReal

namespace EHP

def eulerCorrectionKernel (a y : ℝ) : ℝ :=
  y ^ (-2 * a) * ((1 - y) ^ (a - 1) - 1)

theorem eulerCorrectionKernel_bounds (a y : ℝ) (ha : 0 < a) (ha1 : a < 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) :
    0 ≤ eulerCorrectionKernel a y ∧
      eulerCorrectionKernel a y ≤ y ^ (1 - 2 * a) * (1 - y) ^ (a - 1) := by
  have ht : 0 < 1 - y := sub_pos.mpr hy.2
  have ht1 : 1 - y ≤ 1 := by linarith [hy.1]
  have hp := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht ht1 (by linarith : a - 1 ≤ 0)
  have hp' : (1 - y) ^ (a - 1) * (1 - y) ≤ 1 := by
    rw [← Real.rpow_add_one ht.ne', sub_add_cancel]
    exact Real.rpow_le_one ht.le ht1 ha.le
  have he : y ^ (-2 * a) * y = y ^ (1 - 2 * a) := by
    rw [← Real.rpow_add_one hy.1.ne']
    congr 1
    ring
  refine ⟨mul_nonneg (Real.rpow_nonneg hy.1.le _) (sub_nonneg.mpr hp), ?_⟩
  calc
    eulerCorrectionKernel a y ≤ y ^ (-2 * a) * (y * (1 - y) ^ (a - 1)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hy.1.le _)
      nlinarith [hp']
    _ = _ := by rw [← mul_assoc, he]

theorem eulerCorrectionKernel_integrable (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
    IntervalIntegrable (eulerCorrectionKernel a) volume 0 1 := by
  have hb := realBetaIntegral_convergent (2 - 2 * a) a (by linarith) ha
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hb ⊢
  rw [show 2 - 2 * a - 1 = 1 - 2 * a by ring] at hb
  have hm : Measurable (eulerCorrectionKernel a) := by unfold eulerCorrectionKernel; fun_prop
  apply hb.mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
  have H := eulerCorrectionKernel_bounds a y ha ha1 hy
  simpa only [Real.norm_eq_abs, abs_of_nonneg H.1] using H.2

def eulerCorrectionPrimitive (a y : ℝ) : ℝ :=
  y ^ (1 - 2 * a) * ((1 - y) ^ a - 1)

theorem eulerCorrectionPrimitive_bound (a y : ℝ) (ha : 0 < a) (ha1 : a < 1)
    (hy : y ∈ Icc (0 : ℝ) 1) :
    ‖eulerCorrectionPrimitive a y‖ ≤ y ^ (2 - 2 * a) := by
  by_cases hy0 : y = 0
  · simp [hy0, eulerCorrectionPrimitive, Real.zero_rpow (by linarith : 2 - 2 * a ≠ 0)]
  have hy' : 0 < y := lt_of_le_of_ne hy.1 (Ne.symm hy0)
  have ht : 0 ≤ 1 - y := sub_nonneg.mpr hy.2
  have ht1 : 1 - y ≤ 1 := by linarith [hy.1]
  have hp := Real.rpow_le_one ht ht1 ha.le
  have hpl : 1 - y ≤ (1 - y) ^ a := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' ht ht1 ha.le ha1.le
  rw [eulerCorrectionPrimitive, norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hy.1 _),
    Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hp)]
  calc
    y ^ (1 - 2 * a) * -((1 - y) ^ a - 1) ≤ y ^ (1 - 2 * a) * y :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hy.1 _)
    _ = _ := by
      rw [← Real.rpow_add_one hy'.ne']
      congr 1
      ring

theorem eulerCorrectionPrimitive_continuousOn (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
    ContinuousOn (eulerCorrectionPrimitive a) (Icc (0 : ℝ) 1) := by
  intro y hy
  by_cases hy0 : y = 0
  · subst y
    have hF0 : eulerCorrectionPrimitive a 0 = 0 := by simp [eulerCorrectionPrimitive]
    rw [ContinuousWithinAt, hF0, tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact eulerCorrectionPrimitive_bound a y ha ha1 hy
    · have hc : ContinuousAt (fun y : ℝ => y ^ (2 - 2 * a)) 0 :=
        continuousAt_id.rpow_const (Or.inr (by linarith : 0 ≤ 2 - 2 * a))
      have H := hc.tendsto
      simpa only [Real.zero_rpow (by linarith : 2 - 2 * a ≠ 0)] using
        H.mono_left (show 𝓝[Icc (0 : ℝ) 1] 0 ≤ 𝓝 0 from nhdsWithin_le_nhds)
  · have h₁ : ContinuousAt (fun y : ℝ => y ^ (1 - 2 * a)) y :=
      continuousAt_id.rpow_const (Or.inl hy0)
    have h₂ : ContinuousAt (fun y : ℝ => (1 - y) ^ a) y :=
      (continuousAt_const.sub continuousAt_id).rpow_const (Or.inr ha.le)
    exact (h₁.mul (h₂.sub continuousAt_const)).continuousWithinAt

theorem eulerCorrectionPrimitive_hasDerivAt (a y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (eulerCorrectionPrimitive a)
      ((1 - 2 * a) * eulerCorrectionKernel a y -
        (1 - a) * (y ^ (1 - 2 * a) * (1 - y) ^ (a - 1))) y := by
  have h₁ := (hasDerivAt_id y).rpow_const (p := 1 - 2 * a) (Or.inl hy.1.ne')
  have h₂ := ((hasDerivAt_id y).const_sub 1).rpow_const (p := a) (Or.inl (sub_pos.mpr hy.2).ne')
  change HasDerivAt (fun y : ℝ => y ^ (1 - 2 * a) * ((1 - y) ^ a - 1)) _ y
  convert! h₁.mul (h₂.sub_const 1) using 1
  simp only [id_eq, eulerCorrectionKernel, one_mul]
  have he₁ : y ^ (1 - 2 * a) = y ^ (-2 * a) * y := by
    rw [← Real.rpow_add_one hy.1.ne']
    congr 1
    ring
  have he₂ : (1 - y) ^ a = (1 - y) ^ (a - 1) * (1 - y) := by
    rw [← Real.rpow_add_one (sub_pos.mpr hy.2).ne', sub_add_cancel]
  rw [show 1 - 2 * a - 1 = -2 * a by ring, he₁, he₂]
  ring

/-- The finite part of the beta integral at its singular endpoint. -/
theorem eulerCorrectionKernel_integral (a : ℝ) (ha : 1 / 2 < a) (ha1 : a < 1) :
    (∫ y in (0 : ℝ)..1, eulerCorrectionKernel a y) - 1 / (2 * a - 1) =
      -(1 - a) / (2 * a - 1) * realBetaIntegral (2 - 2 * a) a := by
  have ha0 : 0 < a := by linarith
  have hg := eulerCorrectionKernel_integrable a ha0 ha1
  have hb := realBetaIntegral_convergent (2 - 2 * a) a (by linarith) ha0
  rw [show 2 - 2 * a - 1 = 1 - 2 * a by ring] at hb
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (eulerCorrectionPrimitive_continuousOn a ha0 ha1)
    (fun y hy => eulerCorrectionPrimitive_hasDerivAt a y hy)
    ((hg.const_mul (1 - 2 * a)).sub (hb.const_mul (1 - a)))
  rw [intervalIntegral.integral_sub (hg.const_mul _) (hb.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at H
  have hF0 : eulerCorrectionPrimitive a 0 = 0 := by simp [eulerCorrectionPrimitive]
  have hF1 : eulerCorrectionPrimitive a 1 = -1 := by
    simp [eulerCorrectionPrimitive, Real.zero_rpow ha0.ne']
  rw [hF0, hF1, sub_zero] at H
  have hbdef : (∫ y in (0 : ℝ)..1, y ^ (1 - 2 * a) * (1 - y) ^ (a - 1)) =
      realBetaIntegral (2 - 2 * a) a := by
    simp only [realBetaIntegral, show 2 - 2 * a - 1 = 1 - 2 * a by ring]
  rw [hbdef] at H
  have hne : 2 * a - 1 ≠ 0 := by linarith
  apply (mul_right_cancel₀ hne)
  field_simp
  rw [show 2 * (1 - a) = 2 - 2 * a by ring]
  nlinarith [H]

end EHP

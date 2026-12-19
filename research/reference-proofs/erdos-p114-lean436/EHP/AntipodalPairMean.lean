module

public import EHP.MobiusPairFirstCoefficient
public import Mathlib.Analysis.Complex.Isometry

@[expose] public section
noncomputable section
open Complex Metric Set MeasureTheory
open scoped ENNReal

namespace EHP

private theorem lintegral_rotate_unit_circle (u : ℂ) (hu : ‖u‖=1)
    (f : ℂ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f (u*z) ∂unitCircleProbability) = ∫⁻ z, f z ∂unitCircleProbability := by
  let a : Circle := ⟨u,mem_sphere_zero_iff_norm.mpr hu⟩
  let e := rotation a
  have hpre : e ⁻¹' sphere (0:ℂ) 1 = sphere 0 1 := by
    ext z
    simp only [mem_preimage,mem_sphere,dist_zero_right,e.norm_map]
  have hm : Measure.map e (μH[1] : Measure ℂ) = μH[1] :=
    e.toIsometryEquiv.map_hausdorffMeasure 1
  have h := Measure.restrict_map (μ:=(μH[1]:Measure ℂ)) e.continuous.measurable
    (isClosed_sphere (x:=(0:ℂ)) (ε:=1)).measurableSet
  rw [hm,hpre] at h
  have he : MeasurePreserving e unitCircleProbability unitCircleProbability :=
    ⟨e.continuous.measurable, by
      rw [unitCircleProbability,Measure.map_smul,h.symm]
      exact e.continuous.measurable.aemeasurable⟩
  exact he.lintegral_comp hf

private theorem measurable_pair_density (a b : ℂ) (x : ℝ) :
    Measurable (fun z => ENNReal.ofReal (mobiusPairKernel a b x z)) := by
  unfold mobiusPairKernel
  fun_prop

/-- The four chord lengths are ordered in pairs. This directly compares
the two antipodal kernels with the two kernels for the given pair. -/
private theorem pair_kernel_four_term (a b z : ℂ) (ha : ‖a‖=1) (hb : ‖b‖=1)
    (x : ℝ) (hx : 0≤x) (h₁ : 0<‖1-z*a‖) (h₂ : 0<‖1-z*b‖)
    (h₃ : 0<‖1+z*a‖) (h₄ : 0<‖1+z*b‖) :
    mobiusPairKernel a (-a) x z + mobiusPairKernel b (-b) x z ≤
      mobiusPairKernel a b x z + mobiusPairKernel (-a) (-b) x z := by
  have he : ‖1-z*a‖^2-‖1+z*b‖^2 = ‖1-z*b‖^2-‖1+z*a‖^2 := by
    simp only [norm_sub_sq_real,norm_add_sq_real,norm_mul,ha,hb]
    ring
  simp only [mobiusPairKernel,mul_neg,sub_neg_eq_add,Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  by_cases hl : ‖1-z*a‖≤‖1+z*b‖
  · have hr : ‖1-z*b‖≤‖1+z*a‖ :=
      (sq_le_sq₀ h₂.le h₃.le).mp (by linarith only [he,pow_le_pow_left₀ h₁.le hl 2])
    have hA := Real.rpow_le_rpow_of_nonpos h₁ hl (neg_nonpos.mpr hx)
    have hB := Real.rpow_le_rpow_of_nonpos h₂ hr (neg_nonpos.mpr hx)
    nlinarith only [mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hB)]
  · have hl' := le_of_not_ge hl
    have hr : ‖1+z*a‖≤‖1-z*b‖ :=
      (sq_le_sq₀ h₃.le h₂.le).mp (by linarith only [he,pow_le_pow_left₀ h₄.le hl' 2])
    have hA := Real.rpow_le_rpow_of_nonpos h₄ hl' (neg_nonpos.mpr hx)
    have hB := Real.rpow_le_rpow_of_nonpos h₃ hr (neg_nonpos.mpr hx)
    nlinarith only [mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hB)]

/-- Among all pairs of points on the unit circle the antipodal pair
minimizes the averaged magnification. The assertion uses nonnegative
integrals and allows the integral on the right to be infinite. -/
theorem mobius_pair_mean_antipodal_minimum (a b : ℂ) (ha : ‖a‖=1) (hb : ‖b‖=1)
    (x : ℝ) (hx : 0≤x) :
    (∫⁻ z, ENNReal.ofReal (mobiusPairKernel 1 (-1) x z) ∂unitCircleProbability) ≤
      ∫⁻ z, ENNReal.ofReal (mobiusPairKernel a b x z) ∂unitCircleProbability := by
  let K (u v z : ℂ) := ENNReal.ofReal (mobiusPairKernel u v x z)
  have hmeas (u v : ℂ) : Measurable (K u v) := measurable_pair_density _ _ _
  have hpos (u : ℂ) (hu : ‖u‖=1) : ∀ᵐ z ∂unitCircleProbability, 0<‖1-z*u‖ := by
    filter_upwards [unitCircleProbability.ae_ne u⁻¹] with z hz
    rw [unit_mobius_denominator_norm u z hu]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  have hnon (u v z : ℂ) : 0≤mobiusPairKernel u v x z := Real.rpow_nonneg (by positivity) _
  have hineq : ∀ᵐ z ∂unitCircleProbability,
      K a (-a) z + K b (-b) z ≤ K a b z + K (-a) (-b) z := by
    filter_upwards [hpos a ha,hpos b hb,hpos (-a) (by rwa [norm_neg]),
      hpos (-b) (by rwa [norm_neg])] with z h₁ h₂ h₃ h₄
    simp only [mul_neg,sub_neg_eq_add] at h₃ h₄
    unfold K
    rw [←ENNReal.ofReal_add (hnon _ _ _) (hnon _ _ _),
      ←ENNReal.ofReal_add (hnon _ _ _) (hnon _ _ _)]
    exact ENNReal.ofReal_le_ofReal (pair_kernel_four_term a b z ha hb x hx h₁ h₂ h₃ h₄)
  have hpair := lintegral_mono_ae hineq
  rw [lintegral_add_left (hmeas a (-a)),lintegral_add_left (hmeas a b)] at hpair
  have hanti (v : ℂ) (hv : ‖v‖=1) : (∫⁻ z, K v (-v) z ∂unitCircleProbability) =
      ∫⁻ z, K 1 (-1) z ∂unitCircleProbability := by
    simpa only [K,mobiusPairKernel,mul_neg,mul_one,mul_comm v] using
      lintegral_rotate_unit_circle v hv (K 1 (-1)) (hmeas 1 (-1))
  have hneg : (∫⁻ z, K (-a) (-b) z ∂unitCircleProbability) =
      ∫⁻ z, K a b z ∂unitCircleProbability := by
    simpa only [K,mobiusPairKernel,neg_mul,mul_neg,one_mul] using
      lintegral_rotate_unit_circle (-1) (by norm_num) (K a b) (hmeas a b)
  rw [hanti a ha,hanti b hb,hneg,←two_mul,←two_mul] at hpair
  have hh := mul_le_mul_of_nonneg_left hpair (show (0:ℝ≥0∞) ≤ (2:ℝ≥0∞)⁻¹ from bot_le)
  rwa [←mul_assoc,←mul_assoc,ENNReal.inv_mul_cancel (by norm_num : (2:ℝ≥0∞)≠0)
    (by norm_num : (2:ℝ≥0∞)≠⊤),one_mul,one_mul] at hh

end EHP

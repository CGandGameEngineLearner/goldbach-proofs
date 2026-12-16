module

public import EHP.ArctanIntegralSubstitution
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

noncomputable section

open Real MeasureTheory Filter Set
open scoped Topology ENNReal

namespace EHP

theorem reciprocal_affine_integral_lower (σ : ℝ) (hσ : 0 ≤ σ) :
    1/(1+σ/2) ≤ ∫ s in (0 : ℝ)..1, 1/(1+σ*s) := by
  let A : ℝ := 1+σ/2
  have hA : 0 < A := by dsimp [A]; positivity
  have hpoint (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      1/A-σ*(s-1/2)/A^2 ≤ 1/(1+σ*s) := by
    have hs0 := hs.1
    have hD : 0 < 1+σ*s := by positivity
    have he : 1/(1+σ*s)-(1/A-σ*(s-1/2)/A^2) =
        (σ*(s-1/2))^2/(A^2*(1+σ*s)) := by
      field_simp [hA.ne', hD.ne']
      dsimp [A]
      ring
    have hh : 0 ≤ 1/(1+σ*s)-(1/A-σ*(s-1/2)/A^2) := by
      rw [he]
      positivity
    linarith
  have hf : IntervalIntegrable (fun s : ℝ => 1/A-σ*(s-1/2)/A^2) volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hg : IntervalIntegrable (fun s : ℝ => 1/(1+σ*s)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_const.div (by fun_prop)
    intro s hs
    have hs0 : 0 ≤ s := (show s ∈ Icc (0 : ℝ) 1 by simpa using hs).1
    positivity
  have hm := intervalIntegral.integral_mono_on zero_le_one hf hg hpoint
  have he : (∫ s in (0 : ℝ)..1, 1/A-σ*(s-1/2)/A^2) = 1/A := by
    rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const, intervalIntegral.integral_div,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
      integral_id, intervalIntegral.integral_const]
    norm_num
  rw [he] at hm
  exact hm

theorem exp_neg_image_positive :
    (fun y : ℝ => Real.exp (-y)) '' Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := by
  ext s
  constructor
  · rintro ⟨y,hy,rfl⟩
    change 0 < y at hy
    exact ⟨Real.exp_pos _, by rw [Real.exp_lt_one_iff]; linarith⟩
  · rintro ⟨hs0,hs1⟩
    refine ⟨-Real.log s, neg_pos.mpr (Real.log_neg hs0 hs1), ?_⟩
    simp [Real.exp_log hs0]

theorem lintegral_exponential_denominator_lower (σ : ℝ) (hσ : 0 ≤ σ) :
    ENNReal.ofReal (1/(1+σ/2)) ≤
      ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (1/(Real.exp y+σ)) := by
  have hd (y : ℝ) : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-y)) y := by
    simpa using! (Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y)
  have hi : InjOn (fun y : ℝ => Real.exp (-y)) (Ioi (0 : ℝ)) :=
    (Real.exp_injective.comp neg_injective).injOn
  have hsub := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (fun y _ => (hd y).hasDerivWithinAt) hi (fun s : ℝ => ENNReal.ofReal (1/(1+σ*s)))
  rw [exp_neg_image_positive] at hsub
  have hpoint (y : ℝ) : ENNReal.ofReal |-Real.exp (-y)| *
      ENNReal.ofReal (1/(1+σ*Real.exp (-y))) =
        ENNReal.ofReal (1/(Real.exp y+σ)) := by
    rw [abs_neg, abs_of_pos (Real.exp_pos _), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    rw [Real.exp_neg]
    field_simp
  simp_rw [hpoint] at hsub
  rw [← hsub]
  have hg : IntegrableOn (fun s : ℝ => 1/(1+σ*s)) (Icc (0 : ℝ) 1) := by
    apply ContinuousOn.integrableOn_Icc
    apply continuousOn_const.div (by fun_prop)
    intro s hs
    have hs0 := hs.1
    positivity
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc,
    ← ofReal_integral_eq_lintegral_ofReal hg (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact div_nonneg (by norm_num) (by have hs0 := hs.1; positivity)),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  exact ENNReal.ofReal_le_ofReal (reciprocal_affine_integral_lower σ hσ)

end EHP

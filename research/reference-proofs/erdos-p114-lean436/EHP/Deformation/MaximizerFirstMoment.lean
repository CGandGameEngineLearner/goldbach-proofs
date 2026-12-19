module

public import EHP.Deformation.IntegratedJacobianDerivative
public import EHP.Deformation.NormalizedFlow
public import EHP.Deformation.MaximizerCriticalValues
public import EHP.NormalizedStationarity

@[expose] public section

noncomputable section

open Polynomial Complex Metric Set Filter MeasureTheory
open scoped Topology ENNReal

namespace EHP

/-- The first variation at a centered maximizer vanishes as a genuine
complex integral over its Hausdorff arclength measure. -/
theorem maximizer_first_moment_zero (n:ℕ) (hn:2≤n) (p:ℂ[X]) (hp:p.Monic)
    (hd:p.natDegree=n) (hc:IsCentered p)
    (hm:∀ q:ℂ[X], q.Monic → q.natDegree=n → length q≤length p) :
    (∫ z in lemniscate p, (deformationQuotient p).derivative.eval z
      ∂(μH[1]:Measure ℂ))=0 := by
  have hn0 : 0<p.natDegree := by omega
  have hunit := critical_values_on_unit_circle_of_maximal n hn p hp hd hm
  have hcv (ζ:ℂ) (hζ:IsCriticalPoint p ζ) : ‖p.eval ζ‖=1 := hunit _ ⟨ζ,hζ,rfl⟩
  obtain ⟨F,Φ,hF0,hF,hder,hΦ0,hΦ,hcomp,han,hinj,hne,himage,hlen⟩ :=
    exists_mobius_deformation n hn p hp hd hc (fun ζ hζ=>(hcv ζ hζ).le)
      (1/2) (by norm_num) (by norm_num)
  have hsub : ball (0:ℂ) (1/2:ℝ)⊆ball 0 1 := ball_subset_ball (by norm_num)
  have hF' (β:ℂ) (hβ:β∈ball (0:ℂ) (1/2:ℝ)) :
      (F β).Monic ∧ (F β).natDegree=n := ⟨(hF β (hsub hβ)).1,(hF β (hsub hβ)).2.1⟩
  let f : ℂ→ℂ := fun β=>∫ z in lemniscate p, deriv (Φ β) z ∂(μH[1]:Measure ℂ)
  have hdf : HasDerivAt f
      (∫ z in lemniscate p, (deformationQuotient p).derivative.eval z
        ∂(μH[1]:Measure ℂ)) 0 := by
    have hh := source_jacobian_integral_hasDerivAt_zero n hn F (1/2)
      (by norm_num) (by norm_num) Φ hF' (fun j β hβ=>hder j β (hsub hβ))
      (by simpa only [hF0] using hΦ0) (by simpa only [hF0] using hΦ)
      (by simpa only [hF0] using hcomp) (by simpa only [hF0] using han)
    simpa only [hF0] using hh
  have hV : IsOpen {z:ℂ | (1/2:ℝ)*‖p.eval z‖<1} :=
    isOpen_lt (continuous_const.mul p.continuous.norm) continuous_const
  have hdom (z:ℂ) (hz:z∈lemniscate p) : (1/2:ℝ)*‖p.eval z‖<1 := by
    rw [show ‖p.eval z‖=1 from hz]
    norm_num
  have hJ0 (z:ℂ) (hz:z∈lemniscate p) : deriv (Φ 0) z=1 := by
    have he : Φ 0 =ᶠ[𝓝 z] id := by
      filter_upwards [hV.mem_nhds (hdom z hz)] with w hw
      exact hΦ0 w hw
    exact he.deriv_eq.trans (hasDerivAt_id z).deriv
  have hf0 : f 0=((length p).toReal:ℂ) := by
    dsimp only [f]
    rw [setIntegral_congr_fun (isClosed_lemniscate p).measurableSet hJ0]
    simp [length,Measure.real]
  apply derivative_zero_of_normalized_re_max f _ ((n:ℝ)⁻¹) (1/2)
    (by norm_num) hdf
  intro β hβ
  have hβR : β∈ball (0:ℂ) (1/2:ℝ) := by simpa using hβ
  have hβ1 : ‖β‖<1 := hβ.trans (by norm_num)
  let a := circleNormalizationScale n β
  have ha : 0<a := (circleNormalizationScale_spec n (by omega) β hβ1).1
  let q := circleNormalizedPolynomial (F β) β a
  have hq : q.Monic ∧ q.natDegree=n := by
    refine ⟨circleNormalizedPolynomial_monic (F β) (hF' β hβR).1
      (by rw [(hF' β hβR).2]; omega) β a ha.ne',?_⟩
    exact (circleNormalizedPolynomial_natDegree (F β) β a ha.ne').trans (hF' β hβR).2
  have hlenq : length q=ENNReal.ofReal a*
      ∫⁻ z in lemniscate p, (‖deriv (Φ β) z‖₊:ℝ≥0∞) ∂(μH[1]:Measure ℂ) := by
    rw [circleNormalizedPolynomial_length (F β) β hβ1 a ha
      (by rw [(hF' β hβR).2]; exact (circleNormalizationScale_spec n (by omega) β hβ1).2),
      hlen β hβR]
  have hmax := ENNReal.toReal_mono (length_lt_top p hn0).ne (hm q hq.1 hq.2)
  rw [hlenq,ENNReal.toReal_mul,ENNReal.toReal_ofReal ha.le] at hmax
  have hint : (∫ z in lemniscate p, ‖deriv (Φ β) z‖ ∂(μH[1]:Measure ℂ))=
      (∫⁻ z in lemniscate p, (‖deriv (Φ β) z‖₊:ℝ≥0∞) ∂(μH[1]:Measure ℂ)).toReal := by
    simpa only [eNorm_eq_nnNorm] using integral_norm_eq_lintegral_eNorm
      ((measurable_deriv (Φ β)).aestronglyMeasurable :
        AEStronglyMeasurable (deriv (Φ β)) ((μH[1]:Measure ℂ).restrict (lemniscate p)))
  rw [←hint] at hmax
  have hre : (f β).re≤∫ z in lemniscate p, ‖deriv (Φ β) z‖ ∂(μH[1]:Measure ℂ) :=
    (Complex.re_le_norm _).trans (norm_integral_le_integral_norm _)
  have hh := (mul_le_mul_of_nonneg_left hre ha.le).trans hmax
  rw [hf0,ofReal_re]
  exact hh

end EHP

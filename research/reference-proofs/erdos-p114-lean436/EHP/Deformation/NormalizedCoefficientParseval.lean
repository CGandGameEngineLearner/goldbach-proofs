module

public import EHP.Deformation.CoefficientParseval
public import EHP.Deformation.BoundaryDeficit

@[expose] public section

noncomputable section

open Polynomial Metric Set MeasureTheory Complex
open scoped Topology ENNReal

namespace EHP

theorem circleMap_radius_mul (r θ : ℝ) :
    circleMap (0 : ℂ) r θ = (r : ℂ) * circleMap 0 1 θ := by
  simp only [circleMap, zero_add, Complex.ofReal_one, one_mul]

/-- The exact normalized parameter Parseval identity for any global
polynomial flow. No source map or coefficient identity is assumed. -/
theorem normalized_coefficient_parseval (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ = 1)
    (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    ENNReal.ofReal ((1 - r ^ 2) ^ (-(n : ℝ)⁻¹)) *
      (∫⁻ ξ, length (circleNormalizedPolynomial (F ((r : ℂ) * ξ)) ((r : ℂ) * ξ)
        (circleNormalizationScale n ((r : ℂ) * ξ))) ∂unitCircleProbability) =
    ∑' k : ℕ, ENNReal.ofReal (r ^ (2 * k)) *
      ∫⁻ z in lemniscate (F 0), ENNReal.ofReal
        (‖(sourceSqrtCoefficient n (fun β => deformationQuotient (F β)) k).eval z‖ ^ 2)
        ∂(μH[1] : Measure ℂ) := by
  obtain ⟨R, hrR, hR1⟩ := exists_between hr1
  have hR : 0 < R := hr.trans hrR
  obtain ⟨Φ, hΦ0, hΦ, hcomp, han, hinj⟩ :=
    exists_univalent_source_flow_on_ball n hn F hF hder (fun ζ hζ => (hcv ζ hζ).le) R hR hR1
  have hsub : ball (0 : ℂ) R ⊆ ball 0 1 := ball_subset_ball hR1.le
  have hF' : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic ∧ (F β).natDegree = n :=
    fun β hβ => ⟨(hF β (hsub hβ)).1, (hF β (hsub hβ)).2.1⟩
  have hnorm (θ : ℝ) : ‖circleMap (0 : ℂ) r θ‖ = r := by
    simpa only [mem_sphere, dist_zero_right, abs_of_pos hr] using circleMap_mem_sphere' (0 : ℂ) r θ
  have hP := source_polynomial_coefficient_parseval n hn F R hR hR1 Φ hF'
    (fun j β hβ => hder j β (hsub hβ)) hΦ0 hΦ hcomp han hinj r hr hrR
  rw [lintegral_unitCircleProbability_angle_ae _
    (aemeasurable_normalized_mobius_length n hn F hF hder hcv r hr.le hr1)]
  simp_rw [← circleMap_radius_mul]
  rw [normalized_angular_average n (by omega) F r hr.le hr1
    (fun θ => (hF _ (by simpa only [mem_ball, dist_zero_right, hnorm] using hr1)).2.1), hP]
  have ht : 0 < 1 - r ^ 2 := by nlinarith
  have ha : 0 < (1 - r ^ 2) ^ ((n : ℝ)⁻¹) := Real.rpow_pos_of_pos ht _
  rw [Real.rpow_neg ht.le, ENNReal.ofReal_inv_of_pos ha, ← mul_assoc,
    ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr ha)) ENNReal.ofReal_ne_top, one_mul]

theorem normalized_average_lt_top (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ = 1)
    (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) :
    (∫⁻ ξ, length (circleNormalizedPolynomial (F ((r : ℂ) * ξ)) ((r : ℂ) * ξ)
      (circleNormalizationScale n ((r : ℂ) * ξ))) ∂unitCircleProbability) < ⊤ := by
  obtain ⟨C, hC, hbound⟩ := exists_uniform_real_length_bound n (by omega)
  apply lt_of_le_of_lt (show _ ≤ ∫⁻ _ : ℂ, ENNReal.ofReal C ∂unitCircleProbability from ?_) ?_
  · apply lintegral_mono_ae
    have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
    filter_upwards [ae_unitCircle_pole_free (F 0) (by rw [(hF 0 h0).2.1]; omega) hcv] with ξ hξ
    have hβ : (r : ℂ) * ξ ∈ ball (0 : ℂ) 1 := by
      simpa only [mem_ball, dist_zero_right, norm_mul, norm_real, Real.norm_eq_abs,
        abs_of_nonneg hr, hξ.1, mul_one] using hr1
    obtain ⟨hq, hd, _, _⟩ := normalized_mobius_flow_spec n hn F hF hder hcv _ hβ
    have hf := length_lt_top _ (by rw [hd]; omega)
    exact (ENNReal.toReal_le_toReal hf.ne ENNReal.ofReal_ne_top).mp
      (by rw [ENNReal.toReal_ofReal hC]; exact hbound _ hq hd)
  · simpa only [lintegral_const, measure_univ, mul_one] using ENNReal.ofReal_lt_top

end EHP

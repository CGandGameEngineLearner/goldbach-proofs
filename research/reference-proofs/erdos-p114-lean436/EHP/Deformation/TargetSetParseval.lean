module

public import EHP.IntegratedParameterParseval
public import EHP.Deformation.TargetSetLength
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

@[expose] public section

noncomputable section

open Complex Polynomial Metric Set MeasureTheory Filter
open scoped Topology Real BigOperators ENNReal NNReal

namespace EHP

/-- Integrated parameter Parseval for any compact target set with finite
inverse-image length. Singular fibers are included in the source measure. -/
theorem source_target_averaged_length_parseval (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (R : ℝ) (hR : 0 < R) (Φ : ℂ → ℂ → ℂ)
    (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ ball (0 : ℂ) R → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hΦ0 : ∀ z, R * ‖(F 0).eval z‖ < 1 → Φ 0 z = z)
    (hΦ : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β)
    (hcomp : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      (F β).eval (Φ β z) = mobius β ((F 0).eval z))
    (han : ∀ β ∈ ball (0 : ℂ) R,
      AnalyticOnNhd ℂ (Φ β) {z | R * ‖(F 0).eval z‖ < 1})
    (hinj : ∀ β ∈ ball (0 : ℂ) R, InjOn (Φ β) {z | R * ‖(F 0).eval z‖ < 1})
    (K : Set ℂ) (hK : ∀ v ∈ K, R * ‖v‖ < 1) (hcompact : IsCompact K)
    (hfinite : μH[1] ((F 0).eval ⁻¹' K) < ⊤) :
    ∃ H : ((F 0).eval ⁻¹' K) → ℂ → ℂ,
      (∀ z, H z 0 = 1) ∧
      (∀ z, AnalyticOnNhd ℂ (H z) (ball (0 : ℂ) R)) ∧
      (∀ z β, β ∈ ball (0 : ℂ) R → H z β ^ 2 = deriv (Φ β) z) ∧
      (∀ z, deriv (H z) 0 = (deformationQuotient (F 0)).derivative.eval (z : ℂ) / 2) ∧
      (∀ k : ℕ, Measurable (fun z => iteratedDeriv k (H z) 0 / (k.factorial : ℂ))) ∧
      (∀ r : ℝ, 0 < r → r < R →
        (ENNReal.ofReal (2 * Real.pi))⁻¹ *
          ∫⁻ θ in Ioc 0 (2 * Real.pi),
            μH[1] ((F (circleMap 0 r θ)).eval ⁻¹'
              (mobius (circleMap 0 r θ) '' K)) =
        ∑' k : ℕ, ENNReal.ofReal (r ^ (2 * k)) *
          ∫⁻ z : ((F 0).eval ⁻¹' K),
            ENNReal.ofReal (‖iteratedDeriv k (H z) 0 / (k.factorial : ℂ)‖ ^ 2)
            ∂((μH[1] : Measure ℂ).comap Subtype.val)) := by
  have hdom (z : ((F 0).eval ⁻¹' K)) : R * ‖(F 0).eval (z : ℂ)‖ < 1 := by
    exact hK _ z.property
  choose H hH0 hHa hpow hParseval hfirst using
    (fun z : ((F 0).eval ⁻¹' K) =>
      source_parameter_parseval n hn F R hR Φ hF hder hΦ0 hΦ hcomp han z (hdom z))
  let J : ((F 0).eval ⁻¹' K) → ℂ → ℂ := fun z β => deriv (Φ β) z
  have hJa (z : ((F 0).eval ⁻¹' K)) : AnalyticOnNhd ℂ (J z) (ball (0 : ℂ) R) :=
    source_jacobian_analyticOnNhd n hn F R Φ hF hder hΦ hcomp han z (hdom z)
  have hJm (β : ℂ) (_hβ : β ∈ ball (0 : ℂ) R) : Measurable (fun z => J z β) :=
    (measurable_deriv (Φ β)).comp measurable_subtype_coe
  have hmcoeff (k : ℕ) : Measurable (fun z => iteratedDeriv k (H z) 0 / (k.factorial : ℂ)) :=
    (measurable_normalized_sqrt_deriv J H R hR hJa hJm hHa hH0 hpow k).div_const _
  refine ⟨H, hH0, hHa, hpow, hfirst, hmcoeff, ?_⟩
  have hn0 : 0 < (F 0).natDegree := by rw [(hF 0 (mem_ball_self hR)).2]; omega
  have hs : MeasurableSet ((F 0).eval ⁻¹' K) :=
    (((F 0).isProperMap_eval (natDegree_pos_iff_degree_pos.mp hn0)).isCompact_preimage hcompact).measurableSet
  let μ : Measure (((F 0).eval ⁻¹' K)) := (μH[1] : Measure ℂ).comap Subtype.val
  have hμfinite : μ univ < ∞ := by
    rw [show μ univ = (μH[1] : Measure ℂ) (Subtype.val '' (univ : Set (((F 0).eval ⁻¹' K)))) from
      comap_subtype_coe_apply hs _ univ]
    simpa only [image_univ, Subtype.range_coe] using hfinite
  let : IsFiniteMeasure μ := ⟨hμfinite⟩
  intro r hr hrR
  have hcircle (θ : ℝ) : circleMap 0 r θ ∈ ball (0 : ℂ) R := by
    apply (closedBall_subset_ball hrR)
    exact sphere_subset_closedBall (by simpa only [abs_of_pos hr] using
      (circleMap_mem_sphere' (0 : ℂ) r θ))
  have hl (θ : ℝ) :
      μH[1] ((F (circleMap 0 r θ)).eval ⁻¹'
        (mobius (circleMap 0 r θ) '' K)) =
      ∫⁻ z : ((F 0).eval ⁻¹' K), ENNReal.ofReal ‖J z (circleMap 0 r θ)‖ ∂μ := by
    rw [source_flow_target_length n hn F R hR Φ hF hder hΦ0 hΦ hcomp hinj han
      K hK hcompact hfinite _ (hcircle θ)]
    dsimp only [J, μ]
    simpa only [← coe_nnNorm, ENNReal.ofReal_coe_nnreal] using!
      (lintegral_subtype_comap (μ := (μH[1] : Measure ℂ)) hs
        (fun z : ℂ => ENNReal.ofReal ‖deriv (Φ (circleMap 0 r θ)) z‖)).symm
  have HP := integrated_normalized_sqrt_parseval μ J H R r hr hrR hJa hJm hHa hH0 hpow
  rw [← HP]
  congr 1
  apply lintegral_congr
  exact hl

end EHP

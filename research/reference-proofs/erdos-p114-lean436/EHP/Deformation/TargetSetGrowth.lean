module

public import EHP.IntegratedAnalyticGrowth
public import EHP.Deformation.TargetSetParseval

@[expose] public section

noncomputable section

open Complex Polynomial Metric Set MeasureTheory Filter
open scoped Topology Real BigOperators ENNReal NNReal

namespace EHP

/-- Length growth for a compact part of the target. Both sides use the
Hausdorff lengths of actual inverse images, including critical fibers. -/
theorem source_target_length_growth (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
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
    (hfinite : μH[1] ((F 0).eval ⁻¹' K) < ⊤)
    (r : ℝ) (hr : 0 < r) (hrR : r < R) (β : ℂ) (hβ : ‖β‖ < r) :
    μH[1] ((F β).eval ⁻¹' (mobius β '' K)) ≤ μH[1] ((F 0).eval ⁻¹' K) +
      ENNReal.ofReal (seriesPerturbationFactor (‖β‖ / r)) *
        ((ENNReal.ofReal (2 * Real.pi))⁻¹ *
          ∫⁻ θ in Ioc 0 (2 * Real.pi),
            μH[1] ((F (circleMap 0 r θ)).eval ⁻¹' (mobius (circleMap 0 r θ) '' K))) := by
  obtain ⟨H, hH0, hHa, hpow, _, _, _⟩ := source_target_averaged_length_parseval
    n hn F R hR Φ hF hder hΦ0 hΦ hcomp han hinj K hK hcompact hfinite
  let J : ((F 0).eval ⁻¹' K) → ℂ → ℂ := fun z β => deriv (Φ β) z
  have hJa (z : ((F 0).eval ⁻¹' K)) : AnalyticOnNhd ℂ (J z) (ball (0 : ℂ) R) :=
    source_jacobian_analyticOnNhd n hn F R Φ hF hder hΦ hcomp han z (hK _ z.property)
  have hJm (β : ℂ) (_hβ : β ∈ ball (0 : ℂ) R) : Measurable (fun z => J z β) :=
    (measurable_deriv (Φ β)).comp measurable_subtype_coe
  have hn0 : 0 < (F 0).natDegree := by rw [(hF 0 (mem_ball_self hR)).2]; omega
  have hs : MeasurableSet ((F 0).eval ⁻¹' K) :=
    (((F 0).isProperMap_eval (natDegree_pos_iff_degree_pos.mp hn0)).isCompact_preimage hcompact).measurableSet
  let μ : Measure (((F 0).eval ⁻¹' K)) := (μH[1] : Measure ℂ).comap Subtype.val
  have hμ : μ univ = μH[1] ((F 0).eval ⁻¹' K) := by
    rw [show μ univ = (μH[1] : Measure ℂ) (Subtype.val '' (univ : Set (((F 0).eval ⁻¹' K)))) from
      comap_subtype_coe_apply hs _ univ]
    simp only [image_univ, Subtype.range_coe]
  let : IsFiniteMeasure μ := ⟨by rw [hμ]; exact hfinite⟩
  have hl (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) :
      μH[1] ((F t).eval ⁻¹' (mobius t '' K)) =
        ∫⁻ z : ((F 0).eval ⁻¹' K), ENNReal.ofReal ‖J z t‖ ∂μ := by
    rw [source_flow_target_length n hn F R hR Φ hF hder hΦ0 hΦ hcomp hinj han
      K hK hcompact hfinite t ht]
    dsimp only [J, μ]
    simpa only [← coe_nnNorm, ENNReal.ofReal_coe_nnreal] using!
      (lintegral_subtype_comap (μ := (μH[1] : Measure ℂ)) hs
        (fun z : ℂ => ENNReal.ofReal ‖deriv (Φ t) z‖)).symm
  have hcircle (θ : ℝ) : circleMap 0 r θ ∈ ball (0 : ℂ) R := by
    apply closedBall_subset_ball hrR
    exact sphere_subset_closedBall (by simpa only [abs_of_pos hr] using
      (circleMap_mem_sphere' (0 : ℂ) r θ))
  have hβR : β ∈ ball (0 : ℂ) R := by simpa using hβ.trans hrR
  have HG := integrated_normalized_sqrt_growth μ J H R r hr hrR hJa hJm hHa hH0 hpow β hβ
  rw [hμ, ← hl β hβR] at HG
  simpa only [hl _ (hcircle _)] using HG

end EHP

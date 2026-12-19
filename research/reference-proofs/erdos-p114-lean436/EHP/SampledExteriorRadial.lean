module

public import EHP.SampledExteriorAverage
public import EHP.ExteriorModeTail

@[expose] public section

noncomputable section

open Polynomial Complex Real MeasureTheory Set Metric Filter

namespace EHP

theorem sampledSine_lower_error_nonneg (k : ℕ) (hk : 0 < k) :
    0 ≤ 2/Real.pi-Real.cos (Real.pi/(2*(k:ℝ)))/
      ((k:ℝ)*Real.sin (Real.pi/(2*(k:ℝ)))) := by
  rw [← (sampledSine_cosine_coefficient_sum k hk).tsum_eq]
  exact tsum_nonneg (fun q => sampled_cosine_coefficient_nonneg k q hk)

theorem sampled_exterior_radial_error (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (ξ : Fin p.natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖ ≤ 1)
    (k : ℕ) (hk : 0 < k) (ψ : ℝ) :
    IntegrableOn (fun r : ℝ => Real.pi*r*|circleAverage (fun z =>
      ‖p.derivative.eval z/p.eval z‖ *
      (2/Real.pi-sampledSine k (ψ-(p.eval z).arg+
        (k:ℝ)*(p.derivative.eval z/p.eval z).arg))) 0 r|) (Ioi 2) ∧
    (∫ r : ℝ in Ioi 2, Real.pi*r*|circleAverage (fun z =>
      ‖p.derivative.eval z/p.eval z‖ *
      (2/Real.pi-sampledSine k (ψ-(p.eval z).arg+
        (k:ℝ)*(p.derivative.eval z/p.eval z).arg))) 0 r|) ≤
      8*Real.pi*(p.natDegree:ℝ)*
        (2/Real.pi-Real.cos (Real.pi/(2*(k:ℝ)))/
          ((k:ℝ)*Real.sin (Real.pi/(2*(k:ℝ)))))*
        (95/117:ℝ)^(p.natDegree+k)/(2*((p.natDegree+k:ℕ):ℝ)-1) := by
  let E := fun r : ℝ => circleAverage (fun z => ‖p.derivative.eval z/p.eval z‖ *
    (2/Real.pi-sampledSine k (ψ-(p.eval z).arg+
      (k:ℝ)*(p.derivative.eval z/p.eval z).arg))) 0 r
  let β := 2/Real.pi-Real.cos (Real.pi/(2*(k:ℝ)))/
    ((k:ℝ)*Real.sin (Real.pi/(2*(k:ℝ))))
  have hβ : 0 ≤ β := sampledSine_lower_error_nonneg k hk
  have hmaj := exteriorModeMajorant_integral (p.natDegree:ℝ) (p.natDegree+k) (by omega)
  have hmeas : AEStronglyMeasurable (fun r : ℝ => Real.pi*r*|E r|)
      (volume.restrict (Ioi 2)) :=
    by simpa only [Real.norm_eq_abs,Pi.mul_apply,E] using!
      ((measurable_const.mul measurable_id).mul
        (measurable_sampled_circle_average p k ψ).norm).aestronglyMeasurable
  have hbound : ∀ᵐ r : ℝ ∂volume.restrict (Ioi 2), Real.pi*r*|E r| ≤
      β*exteriorModeMajorant (p.natDegree:ℝ) (p.natDegree+k) r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    change 2 < r at hr
    have hr0 : 0 < r := by linarith
    have hb := mul_le_mul_of_nonneg_left
      (sampled_exterior_average_bound p hp hn ξ hξ hunit k hk ψ r hr.le)
      (by positivity : 0 ≤ Real.pi*r)
    apply hb.trans_eq
    dsimp only [β,exteriorModeMajorant]
    field_simp
  have hi : IntegrableOn (fun r : ℝ => Real.pi*r*|E r|) (Ioi 2) := by
    apply (hmaj.1.const_mul β).mono' hmeas
    filter_upwards [hbound,ae_restrict_mem measurableSet_Ioi] with r hb hr
    change 2 < r at hr
    have hr0 : 0 ≤ r := by linarith
    simpa only [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ Real.pi*r*|E r|)] using hb
  refine ⟨hi,?_⟩
  have hb := integral_mono_ae hi (hmaj.1.const_mul β) hbound
  rw [integral_const_mul,hmaj.2] at hb
  convert hb using 1; dsimp only [β]; ring

end EHP

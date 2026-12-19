module

public import EHP.Deformation.MixedDerivatives
public import EHP.Deformation.CompactFlowDomain
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

@[expose] public section

noncomputable section

open Complex Metric Set Filter MeasureTheory
open scoped Topology ENNReal

namespace EHP

/-- A spatial Cauchy bound on a common neighborhood justifies
differentiation of a spatial-derivative integral in the parameter.
The measure on the compact set need not be planar area. -/
theorem spatial_derivative_integral_hasDerivAt
    (f g : ℂ → ℂ → ℂ) (U V K : Set ℂ) (μ : Measure ℂ)
    (hU : IsOpen U) (hV : IsOpen V) (hK : IsCompact K) (hKV : K⊆V)
    (hμ : μ K≠⊤)
    (hf : ∀ β∈U, AnalyticOnNhd ℂ (f β) V)
    (hg : ∀ β∈U, AnalyticOnNhd ℂ (g β) V)
    (hder : ∀ β∈U, ∀ z∈V, HasDerivAt (fun t=>f t z) (g β z) β)
    (hbound : ∀ β∈U, ∃ s∈𝓝 β, ∃ B:ℝ, ∀ t∈s, ∀ z∈V, ‖g t z‖≤B)
    (β : ℂ) (hβ : β∈U) :
    HasDerivAt (fun t=>∫ z in K, deriv (f t) z ∂μ)
      (∫ z in K, deriv (g β) z ∂μ) β := by
  obtain ⟨W,L,ρ,hρ,hW,hKW,hL,hLV,hbuffer⟩ :=
    exists_buffered_neighborhood K V hK hV hKV
  obtain ⟨s,hs,B,hB⟩ := hbound β hβ
  have hfc (t:ℂ) (ht:t∈U) : ContinuousOn (deriv (f t)) K :=
    ((hf t ht).deriv.continuousOn).mono hKV
  have hgc (t:ℂ) (ht:t∈U) : ContinuousOn (deriv (g t)) K :=
    ((hg t ht).deriv.continuousOn).mono hKV
  have hfi (t:ℂ) (ht:t∈U) : IntegrableOn (deriv (f t)) K μ :=
    (hfc t ht).integrableOn_of_subset_isCompact hK hK.measurableSet (Subset.refl _) hμ
  have hgi (t:ℂ) (ht:t∈U) : IntegrableOn (deriv (g t)) K μ :=
    (hgc t ht).integrableOn_of_subset_isCompact hK hK.measurableSet (Subset.refl _) hμ
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=μ.restrict K) (F:=fun t z=>deriv (f t) z)
    (F':=fun t z=>deriv (g t) z) (bound:=fun _=>B/ρ)
    (s:=s∩U) (inter_mem hs (hU.mem_nhds hβ)) ?_ (hfi β hβ)
    (hgi β hβ).aestronglyMeasurable ?_ (integrableOn_const hμ) ?_).2
  · filter_upwards [hU.mem_nhds hβ] with t ht
    exact (hfi t ht).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    intro t ht
    exact analytic_derivative_bound_on_buffer (g t) V (hg t ht.2) B ρ hρ
      (hB t ht.1) z
      ((closedBall_subset_closedBall (by linarith)).trans ((hbuffer z (hKW hz)).trans hLV))
  · filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    intro t ht
    exact parameter_derivative_of_spatial_derivative f g U V hU hV hf hg hder hbound
      t z ht.2 (hKV hz)

end EHP

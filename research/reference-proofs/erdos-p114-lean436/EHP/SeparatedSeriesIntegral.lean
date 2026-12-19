module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped Topology BigOperators

namespace EHP

/-- A summable coefficient majorant times an integrable endpoint
weight justifies both integrability and termwise integration. -/
theorem separated_series_integral {ι α : Type*} [Countable ι]
    [MeasurableSpace α] (μ : Measure α) (F : ι → α → ℂ) (f : α → ℂ)
    (a : ι → ℝ) (b : α → ℝ) (ha : Summable a) (hb : Integrable b μ)
    (hm : ∀ i, AEStronglyMeasurable (F i) μ) (hmf : AEStronglyMeasurable f μ)
    (hbound : ∀ᵐ z ∂μ, ∀ i, ‖F i z‖ ≤ a i*b z)
    (hsum : ∀ᵐ z ∂μ, HasSum (fun i => F i z) (f z)) :
    Integrable f μ ∧ HasSum (fun i => ∫ z, F i z ∂μ) (∫ z, f z ∂μ) := by
  have hnorm : ∀ᵐ z ∂μ, ‖f z‖ ≤ (∑' i, a i)*b z := by
    filter_upwards [hbound, hsum] with z hz hs
    have hN : Summable (fun i => ‖F i z‖) :=
      Summable.of_nonneg_of_le (fun i => norm_nonneg _) hz (ha.mul_right (b z))
    calc
      ‖f z‖ = ‖∑' i, F i z‖ := by rw [hs.tsum_eq]
      _ ≤ ∑' i, ‖F i z‖ := norm_tsum_le_tsum_norm hN
      _ ≤ ∑' i, a i*b z := Summable.tsum_le_tsum hz hN (ha.mul_right (b z))
      _ = _ := tsum_mul_right
  refine ⟨(hb.const_mul (∑' i, a i)).mono' hmf hnorm, ?_⟩
  apply MeasureTheory.hasSum_integral_of_dominated_convergence
    (fun i z => a i*b z) hm
  · intro i
    filter_upwards [hbound] with z hz
    exact hz i
  · exact Eventually.of_forall (fun z => ha.mul_right (b z))
  · simpa only [tsum_mul_right] using hb.const_mul (∑' i, a i)
  · exact hsum

end EHP

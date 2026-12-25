module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.MetricUltralimits.CAT0Ultralimits.MetricSpaceDist

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace RadialMetricAction
theorem addEqMatrix_2 {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MetricSpace X] [RadialMetricAction X]
    [IsCompleteCAT0 X] {C : Set E} (hC : ∀ (a : ℝ≥0), ∀ v ∈ C, (a : ℝ) • v ∈ C) (hC' : ∀ v ∈ C, ∀ w ∈ C, v + w ∈ C)
    {f : E → X} (hf : ∀ v ∈ C, ∀ w ∈ C, dist (f v) (f w) = dist v w) (h0 : f 0 = 0) {v w : E} (hvImpl : v ∈ C)
    (hw : w ∈ C) : f (v + w) = f v ⊞₂ f w ∧ conePairing (f v) (f w) = inner ℝ v w ∧
      ∀ a : ℝ≥0, f ((a : ℝ) • v) = a • f v := by
  have hz : (0 : E) ∈ C := by simpa using hC 0 v hvImpl
  have hn : ∀ u ∈ C, radius (f u) = ‖u‖ := fun u hu => by rw [radius, ← h0, hf u hu 0 hz, dist_zero_right]
  have hi : ∀ u ∈ C, ∀ u' ∈ C, conePairing (f u) (f u') = inner ℝ u u' := fun u hu u' hu' => by
    rw [conePairing, hn u hu, hn u' hu', hf u hu u' hu', dist_eq_norm, norm_sub_sq_real]; ring
  have hvw := hC' v hvImpl w hw
  have hb : radius (f v ⊞₂ f w) ^ 2 = ‖v + w‖ ^ 2 := by
    rw [powEqMatrix, hn v hvImpl, hn w hw, hi v hvImpl w hw, norm_add_sq_real]; ring
  refine ⟨wIdentity (le_of_sq_le_sq (by rw [hb, hn _ hvw]) (valueNonneg _)) (le_of_eq ?_), hi v hvImpl w hw, fun a => ?_⟩
  · rw [hb, hi _ hvw v hvImpl, hi _ hvw w hw, ← inner_add_right, real_inner_self_eq_norm_sq]
  · refine eq_of_dist_eq_zero ((pow_eq_zero_iff two_ne_zero).1 ?_)
    rw [integrableOnEqIoi, valuationIdentity_3, matrixIdentity_2, hn _ (hC a v hvImpl), hn v hvImpl, hi _ (hC a v hvImpl) v hvImpl, real_inner_smul_left,
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg a.coe_nonneg]
    ring
end RadialMetricAction

end ArithmeticProofFramework

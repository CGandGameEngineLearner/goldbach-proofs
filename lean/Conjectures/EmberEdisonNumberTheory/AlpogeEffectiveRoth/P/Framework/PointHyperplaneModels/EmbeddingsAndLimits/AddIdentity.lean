module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelAxioms.DistLeMeasure

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace L2Filtration
open RadialMetricAction
variable {L : Type*} [CompleteRankLattice L]

theorem nullIciLe {x y : L2Filtration L} (h : ∀ a, x.step a ≤ y.step a) : ∀ᵐ p ∂jointRankMeasure x y, p.1 ≤ p.2 := by
  have null : ∀ a : ℚ, ∀ᵐ p ∂jointRankMeasure x y, p ∉ Ici (a : ℝ) ×ˢ univ \ Ici (a : ℝ) ×ˢ Ici (a : ℝ) := fun a => by
    refine measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 ?_)
    rw [measureReal_sdiff (prod_mono le_rfl (subset_univ _)) (measurableSet_Ici.prod measurableSet_Ici),
      measureEqStep_2, jointRankMeasure_Ici_prod_Ici, inf_eq_left.2 (h _), sub_self]
  filter_upwards [ae_all_iff.2 null] with p hp
  by_contra hlt
  obtain ⟨a, h₂, h₁⟩ := exists_rat_btwn (not_le.1 hlt)
  exact hp a ⟨⟨h₁.le, mem_univ _⟩, fun hmem => h₂.not_ge hmem.2⟩

theorem integralEqIffOfAeLeIntegrableGtEq {x y : L2Filtration L} (h : ∀ a, x.step a ≤ y.step a) (hm : y.firstMoment ≤ x.firstMoment) : x.rankMeasure = y.rankMeasure := by
  have eq : (fun p : ℝ × ℝ => p.1) =ᵐ[jointRankMeasure x y] fun p => p.2 := by
    rw [← integral_eq_iff_of_ae_le (integrableGt_2 x y) (integrableGtMeasure_2 x y) (nullIciLe h)]
    refine le_antisymm (integral_mono_ae (integrableGt_2 x y) (integrableGtMeasure_2 x y) (nullIciLe h)) ?_
    rwa [← measureIdentity_7, ← measureIdentity_6]
  rw [← map_fst_jointRankMeasure x y, ← map_snd_jointRankMeasure x y]
  exact Measure.map_congr eq

theorem stepBoundInProof_5 {x y z : L2Filtration L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b)) (c : ℝ) :
    (x ⊞₂ y).step c ≤ z.step c := by
  rw [stepEqIcc, z.left c]
  refine iInf₂_mono fun c' _ => iSup_le fun a => ?_
  simpa using h a (c' - a)

theorem addIdentity_180 {x y z : L2Filtration L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b))
    (hm : z.firstMoment ≤ x.firstMoment + y.firstMoment) : z.rankMeasure = (jointRankMeasure x y).map fun p => p.1 + p.2 := by
  rw [← measureIdentity_9, integralEqIffOfAeLeIntegrableGtEq (stepBoundInProof_5 h) (by rwa [addIdentity])]

end L2Filtration
end ArithmeticProofFramework

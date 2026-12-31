
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.LocalGlobalWild.FunctionFieldSplitting
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.LocalGlobalWild.WeilGraphQuotients
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.LocalGlobalWild.ValuationExtensionCenters




open scoped LFInfra.LocalGlobalWild.WeilIntegralTopology

noncomputable section
namespace LFInfra.LocalGlobalWild

open FunctionFieldWeilProjection AbsoluteInertia ValuationOrbit
open WeilGroupDegree FunctionFieldOpenWeil FunctionFieldSplitting CommonSplittingTransport
open WeilIntegralTopology WeilContinuousExtension
open scoped Pointwise

variable {k F : Type} [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F] [Finite k]
  (p : ℕ) [Fact p.Prime] [CharP k p] (hf : IsGlobalFunctionField k F)
  {G H : Type} [Group G] [Group H] (α : Absolute F →* MulAut G) (β : Absolute F →* MulAut H)
  (ha : IsOpen (α.ker : Set (Absolute F))) (hb : IsOpen (β.ker : Set (Absolute F)))

include hf ha hb in
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
theorem shrink (U : Set (GlobalFunctionFieldPlace k F)) (hu : Uᶜ.Finite) :
    ∃ V : Set (GlobalFunctionFieldPlace k F), V ⊆ U ∧ Vᶜ.Finite ∧
      (Set.range fun v : V => frobeniusClass v.val p V v.property hf).Infinite ∧
      (∀ v ∈ V, ∀ A : Above v, ∀ g : (weilSubgroup (projection k F p)), g.val ∈ inertia A.val → weilMap α β k p g = 1) ∧
      ∃! r : onOpen k F p V →* common α β,
        WeilContinuous _ r ∧ Function.Surjective r ∧ r.comp (restrictW p V) = weilMap α β k p := by
  let V : Set (GlobalFunctionFieldPlace k F) := U ∩ locus α β
  have fin : Vᶜ.Finite := by
    unfold V
    rw [Set.compl_inter]
    exact hu.union (cofinite_locus α β ha hb hf)
  exact ⟨V,Set.inter_subset_left,fin,infinite_classes p hf V fin,
    fun v hv A => (weil_inertia α β p v A).mp hv.2,
    (open_map α β ha hb p hf V).mp Set.inter_subset_right⟩

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
/-- A marked residue, a compact quotient and both splitting coordinates
use the very same lift at each prolongation. -/
theorem marks (v : (GlobalFunctionFieldPlace k F)) (U : Set (GlobalFunctionFieldPlace k F)) (hv : v ∈ U)
    (r : onOpen k F p U →* common α β) (hr : r.comp (restrictW p U) = weilMap α β k p)
    {I : Type} [Finite I] (D : I → Above v) (distinct : Function.Injective D)
    (s : ∀ i, IsLocalRing.ResidueField (D i).val) :
    ∃ y : ValuationExtensionCenters.common v, ∀ i,
      ValuationExtensionCenters.reduce v (D i) y = s i ∧ ∃ a : (weilSubgroup (projection k F p)), Lifts v (D i) p a ∧
        CompactSpace (graph (projection k F p) ⧸ Subgroup.zpowers ((integralEquiv (projection k F p)).symm a)) ∧
        ConjClasses.mk (restrictW p U a) = frobeniusClass v p U hv hf ∧
        let z := r (restrictW p U a)
        (∀ x : field (pair α β), (commonEquiv α β ha hb z x).val = a.val x.val) ∧
        (∀ x : field β, (targetEquiv α β hb (QuotientGroup.mk z) x).val = a.val x.val) := by
  obtain ⟨y,hy⟩ := ValuationExtensionCenters.interpolate v D distinct s
  refine ⟨y,fun i => ?_⟩
  obtain ⟨a,hl,hd⟩ := weil_lift v (D i) hf p
  refine ⟨hy i,a,hl,WeilGraphQuotients.powers_cocompact _ _
    (continuous_residues k F p) ?_,class_of_lift v p hf U hv _ _ hl,?_⟩
  · change 0 < degInt (projection k F p) a
    rw [hd]
    exact_mod_cast (degree_pos v hf)
  · rw [restrict_lift v p hf U hv _ _ hl]
    exact frobenius_restrict α β ha hb p hf v U hv r hr _ a hl

end LFInfra.LocalGlobalWild
end

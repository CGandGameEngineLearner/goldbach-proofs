import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroArchiveRows.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreCollapseFixedSourceCofinalOrdinal
import Conjectures.YesMetaSetTheory.JensenSteelCoveringOwnerAndPrefixArchives.Support.ComparisonSupport_ThickHullGapCollapseCriticalExtender


/-!
# Actual generators for the covered-cut collapse input

The missing `lowHull` input is obtained from an actual generator of the form
`cut ∪ A`.  The original hull closure then gives `cut ⊆ Q`; no pointwise
coverage assumption on `Q` is added.  The gap consumer keeps the same shell,
forward collapse, inverse map, source model, and target model.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u

variable {M : Structure.{u}}

section ActualGenerators

variable (V : M.Models ZFC)

/-- An actual `cut ∪ A` generator supplies the covered-cut input and fixes the
internal cofinal length below `cut` in the same target model. -/
theoremₛ js_local_core_collapse_fixed_internal_length_of_actual_generator_l
    {ω cut A T K c e X R B R' j Q F seed η δ : M.Domain}
    (hω : M.IsOmega ω) (trB : M.TransitiveSet B)
    (target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) e B R') (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R)
    (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω e c B X j)
    (cutOrdinal : M.IsOrdinal cut)
    (generator : ∀ x, M.mem x seed ↔ M.mem x cut ∨ M.mem x A)
    (hull : Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K seed Q)
    (collapse : Mc_iso_d Q B F)
    (reverse : ∀ x y, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) y x j ↔ Rd_entry_d x y F)
    (inside : Js_internal_cofinality_d B η δ)
    (lengthCut : M.mem η cut) :
    M.MemberSubset cut Q ∧
      Rd_entry_d η η j ∧ ∀ i, M.mem i η → Rd_entry_d i i j := by
  have lowHull : M.MemberSubset cut Q := by
    intro x hx
    exact hull.1 x ((generator x).mpr (Or.inl hx))
  obtain_dep ⟨graph, graphB, graphCofinal⟩ := inside.cofinal
  exact ⟨lowHull, js_local_core_collapse_fixed_internal_length_l V hω trB
    target model map cutOrdinal lowHull collapse reverse inside lengthCut
    graphB graphCofinal⟩

/-- The real `ν ∪ A` gap generator gives the covered cut for the same shell
`Q`.  The original critical collapse is retained, and every internal cofinal
length below `ν` is fixed by the same inverse map. -/
theoremₛ js_thick_gap_successor_hull_fixed_internal_length_l
    {ω Ω δ τ X allowed T K Q₀ g ν ν₁ ν₂ seedFamily hullFamily gapFamily
      G H B U c R p C S T₀ D₀ K₀ A seed Q : M.Domain}
    (history : Js_thick_gap_history_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q₀ g ν₂
      seedFamily hullFamily gapFamily G H B)
    (hω : M.IsOmega ω) (hΩ : M.IsOrdinal Ω)
    (hν : M.IsLimitOrdinal ν)
    (hν₁Ordinal : M.IsOrdinal ν₁) (hν₁ : M.SuccessorOf ν₁ ν)
    (hν₂ : M.SuccessorOf ν₂ ν₁)
    (trans : M.TransitiveSet X)
    (source : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c X p C S T₀ D₀ K₀)
    (labels : M.MemberSubset T₀ T)
    (rows : ∀ a x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K₀ → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K)
    (hA : Rd_entry_d ν₁ A G)
    (hseed : ∀ x, M.mem x seed ↔ M.mem x ν ∨ M.mem x A)
    (hhull : Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K seed Q)
    (miss : ¬ M.mem ν Q) :
    ∃ B F j e R' image,
      M.TransitiveSet B ∧ Mc_iso_d Q B F ∧
      M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) j B Q ∧
      (∀ x y, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) y x j ↔ Rd_entry_d x y F) ∧
      M.MemberSubset ν Q ∧
      Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) e B R' ∧ Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω e c B X j ∧
      Rd_entry_d ν image j ∧ M.mem ν image ∧
      (∀ α, M.mem α ν → Rd_entry_d α α j) ∧
      Wd_crit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X j ν image ∧
      (∀ η δB, Js_internal_cofinality_d B η δB → M.mem η ν →
        Rd_entry_d η η j ∧ ∀ i, M.mem i η → Rd_entry_d i i j) := by
  obtain_dep ⟨B, F, j, e, R', b, image, trB, collapse, inv, entries, target, map,
    hνimage, hνimageLt, fixedJ, _bound, _hνb, _hbH, critical, _unique⟩ :=
    js_thick_gap_successor_hull_collapse_critical_l (ZFC.models_zf_l V) (U := U) history hω hΩ hν hν₁Ordinal
      hν₁ hν₂ trans source skolem labels rows hA hseed hhull miss
  have lower : M.MemberSubset ν Q := by
    intro α hαν
    exact hhull.1 α ((hseed α).mpr (Or.inl hαν))
  refine ⟨B, F, j, e, R', image, trB, collapse, inv, entries, lower, target, map,
    hνimage, hνimageLt, fixedJ, critical, ?_⟩
  intro η δB inside lengthCut
  exact (js_local_core_collapse_fixed_internal_length_of_actual_generator_l V hω trB
    target source map hν.1 hseed hhull collapse entries inside lengthCut).2

end ActualGenerators

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

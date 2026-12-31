import YesMetaZFC.Model.SetTheory.Embedding.RankFixed
import Conjectures.YesMetaSetTheory.JensenSteelStackArchiveCriticalSet.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverComparedHullHitBoundCollapseTransport

/-! # Transport the actual comparison-hull hit block to the root hit set

The internal numbering is separated by a bounded source formula.  Actual value
preservation below the critical point identifies its sections with the root
numbering, so the two hit sets are equal without assuming either hit
specification.  The transported set is then consumed by the existing critical
hit-bound capture theorem.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {host : Structure.{u}} (ambient : host.Models ZFC)

private theoremₛ compared_hull_power_hits_of_actual_numbering_l
    {ω μ cover sourceSet sourceRel beta power enumeration : host.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) ω μ cover sourceSet sourceRel)
    (betaMem : host.mem beta sourceSet)
    (powerMem : host.mem power sourceSet)
    (enumerationMem : host.mem enumeration sourceSet) :
    ∃ hits, host.mem hits sourceSet ∧
      ∀ index, host.mem index hits ↔ host.mem index beta ∧
        ∃ value, host.mem value power ∧ Rd_entry_d index value enumeration := by
  obtain_dep ⟨_, model⟩ := source.code
  let φ : UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 2)
      (rd_entry0_m (.bound 1) .newest (.bound 2)) }
  let ρ : Env host 2 :=
    ⟨Fin.cases enumeration (fun _ => power), fun _ => power⟩
  have readHits index : φ.denote ρ index ↔
      ∃ value, host.mem value power ∧ Rd_entry_d index value enumeration := by
    simp only [φ, schema_eval, Formula.satisfies_existsMem_iff, rd_entry0_sat_l (ZFC.models_zf_l ambient).1] <;> rfl
  obtain_dep ⟨hits, hitsMem, separated⟩ := sc_separate_source_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) (ZFC.models_zf_l ambient)
    source.omega source.transitive model source.theory φ
    (by
      simp only [schema_read, φ]
      exact .existsMem _ (rd_entry0_delta_l ..))
    ρ (Fin.cases enumerationMem (fun _ => powerMem)) betaMem
  refine ⟨hits, hitsMem, fun index => ?_⟩
  exact (separated index).trans (and_congr_right fun _ => readHits index)

private theoremₛ compared_hull_numbering_section_eq_of_value_preservation_l
    {beta layer rootEnumeration internalEnumeration : host.Domain}
    (rootNumber : host.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) rootEnumeration beta layer)
    (internalNumber : host.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) internalEnumeration beta layer)
    {index : host.Domain} (_indexBeta : host.mem index beta)
    (preserve : ∀ index, host.mem index beta → ∀ value, host.mem value layer →
      Rd_entry_d index value rootEnumeration →
      Rd_entry_d index value internalEnumeration) :
    ∀ value, Rd_entry_d index value rootEnumeration ↔
      Rd_entry_d index value internalEnumeration := by
  intro value
  constructor
  · intro rootEdge
    exact preserve index _indexBeta value
      (rootNumber.1.1.output_mem_of_pairMember rootEdge) rootEdge
  · intro internalEdge
    obtain_dep ⟨rootIndex, rootIndexBeta, rootIndexEdge⟩ :=
      rootNumber.2 value (internalNumber.1.1.output_mem_of_pairMember internalEdge)
    have preserved := preserve rootIndex rootIndexBeta value
      (internalNumber.1.1.output_mem_of_pairMember internalEdge) rootIndexEdge
    have same : rootIndex = index := internalNumber.1.2 rootIndex index value
      preserved internalEdge
    exact same ▸ rootIndexEdge

/-- Separate the hit set of an actual numbering in the comparison hull, prove
    it equal to the root hit set supplied by the cofinality bound theorem, and
    feed that transported set to the existing critical hit-bound capture. -/
theoremₛ js_cover_compared_hull_internal_hit_block_transport_l
    {ω μ cover sourceSet sourceRel sourceCode hullCode hullSet rel
      height rankIndex layer length power beta rootEnumeration cf
      internalEnumeration criticalPoint criticalImage compareGraph : host.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) ω μ cover sourceSet sourceRel)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) sourceCode sourceSet sourceRel)
    (sub : Ssub_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) sourceCode hullCode sourceSet sourceRel hullSet rel)
    (elementary : Selem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) ω sourceCode hullCode)
    (hullTransitive : host.TransitiveSet hullSet)
    (compare : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) ω sourceCode hullCode sourceSet hullSet compareGraph)
    (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) sourceSet compareGraph criticalPoint criticalImage)
    (sourceRank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) height sourceSet)
    (rankIndexMem : host.mem rankIndex height)
    (layerRank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) rankIndex layer)
    (powerInLayer : host.mem power layer)
    (betaMem : host.mem beta sourceSet)
    (rootEnumerationMem : host.mem rootEnumeration sourceSet)
    (rootNumber : host.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) rootEnumeration beta layer)
    (powerLength : host.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) power length)
    (cofinality : host.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) cf beta)
    (lengthCf : host.mem length cf)
    (internalEnumerationHull : host.mem internalEnumeration hullSet)
    (internalNumber : host.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) internalEnumeration beta layer)
    (betaCritical : host.mem beta criticalPoint)
    (valuePreserve : ∀ index value, host.mem index criticalPoint →
      Rd_entry_d index value rootEnumeration →
      Rd_entry_d index value internalEnumeration) :
    ∃ rootHits bound internalHits,
      host.mem rootHits sourceSet ∧
      host.mem internalHits hullSet ∧
      rootHits = internalHits ∧
      (∀ index, host.mem index rootHits ↔ host.mem index beta ∧
        ∃ value, host.mem value power ∧ Rd_entry_d index value rootEnumeration) ∧
      (∀ index, host.mem index internalHits ↔ host.mem index beta ∧
        ∃ value, host.mem value power ∧ Rd_entry_d index value internalEnumeration) ∧
      host.IsOrdinal bound ∧ host.mem bound beta ∧
      host.MemberSubset internalHits bound ∧
      (∀ index, host.mem index internalHits →
        host.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) index index compareGraph) ∧
      host.MemberSubset power hullSet := by
  have layerMem := ZF.v_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) (ZFC.models_zf_l ambient) layerRank sourceRank rankIndexMem
  have powerMem := source.transitive layer layerMem power powerInLayer
  obtain_dep ⟨rootHits, bound, rootHitsMem, rootHitSpec, boundOrdinal,
    boundBeta, rootHitsBelow, _⟩ :=
    js_cover_compared_hull_power_hits_bounded_of_cofinality_l ambient source
      sourceRank rankIndexMem layerRank powerInLayer betaMem rootEnumerationMem
      rootNumber powerLength cofinality lengthCf
  obtain_dep ⟨internalHits, internalHitsMem, internalHitSpec⟩ :=
    compared_hull_power_hits_of_actual_numbering_l ambient source betaMem powerMem
      (sub.subset internalEnumeration internalEnumerationHull)
  have sectionEq (index : host.Domain) (indexBeta : host.mem index beta)
      (value : host.Domain) :
      Rd_entry_d index value rootEnumeration ↔
        Rd_entry_d index value internalEnumeration := by
    exact compared_hull_numbering_section_eq_of_value_preservation_l
      ambient rootNumber internalNumber indexBeta
      (fun index indexBeta value _ rootEdge => valuePreserve index value
        (critical.ordinal.transitive beta betaCritical index indexBeta) rootEdge) value
  have hitsEqual : rootHits = internalHits := by
    apply (ZFC.models_zf_l ambient).1.eq_of_same_members rootHits internalHits
    intro index
    refine (rootHitSpec index).trans (Iff.trans ?_ (internalHitSpec index).symm)
    exact and_congr_right fun indexBeta =>
      exists_congr fun value => and_congr_right fun _ => sectionEq index indexBeta value
  have internalHitsBelowBeta : host.MemberSubset internalHits beta :=
    fun index indexHit => ((internalHitSpec index).mp indexHit).1
  have internalHitsBelow : host.MemberSubset internalHits bound := by
    intro index indexHit
    exact rootHitsBelow index (hitsEqual.symm ▸ indexHit)
  have internalFixed : Rd_entry_d internalHits internalHits compareGraph :=
    compare.fixed_subset_l (ZFC.models_zf_l ambient) source.omega source.transitive hullTransitive
      sourceModel (smem_sub_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) sourceModel sub)
      (critical.fixed beta betaCritical)
      (fun index indexBeta => critical.fixed index
        (critical.ordinal.transitive beta betaCritical index indexBeta))
      internalHitsMem internalHitsBelowBeta
  have internalHitsHull : host.mem internalHits hullSet :=
    compare.1.1.output_mem_of_pairMember internalFixed
  have boundCritical : host.mem bound criticalPoint :=
    critical.ordinal.transitive beta betaCritical bound boundBeta
  have captured := js_cover_compared_hull_power_capture_of_critical_hit_bound_l
    ambient source.omega source.transitive sourceModel sub elementary compare critical
    (source.transitive power powerMem)
    (v_transitive_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) layerRank power powerInLayer)
    internalEnumerationHull internalNumber internalHitSpec internalHitsBelow
    boundCritical
  exact ⟨rootHits, bound, internalHits, rootHitsMem, internalHitsHull, hitsEqual,
    rootHitSpec, internalHitSpec, boundOrdinal, boundBeta, internalHitsBelow,
    captured.2.2.1, captured.2.2.2⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

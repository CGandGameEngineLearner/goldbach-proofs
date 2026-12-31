import Conjectures.YesMetaSetTheory.JensenSteelStagewiseTauRestrictedStackSelection.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverComparedHullShortNumberingHitBound
import Conjectures.YesMetaSetTheory.JensenSteelStackArchiveCriticalSet.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverComparedHullHitBoundCollapseTransport

/-! # Critical alignment of the actual comparison-hull short numbering

The round-101 producer gives a source bijection from the bounded hit set to the
source relative power.  This file reads its sections below the critical point
of the actual comparison map.  The section sets are separated in the source
model, so their equality is an equality of actual sets, not merely an equality
of external cardinality witnesses.

A second theorem records the precise mapping input needed by the equal-critical
shift branch: when the comparison sends the root numbering graph to the internal
numbering graph, elementary transport identifies every row whose index and
value are both fixed below the critical point.  The final theorem feeds the
constructed short numbering to the existing critical hit-bound capture
consumer.  No iteration-tree or phalanx iterability statement is inferred from
these numbering facts.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {host : Structure.{u}} (ambient : host.Models ZFC)

private theoremₛ compared_hull_numbering_sections_eq_l
    {ω μ cover sourceSet sourceRel power rootEnumeration internalEnumeration
      shortNumbering index : host.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) ω μ cover sourceSet sourceRel)
    (powerMem : host.mem power sourceSet)
    (rootEnumerationMem : host.mem rootEnumeration sourceSet)
    (internalEnumerationMem : host.mem internalEnumeration sourceSet)
    (shortNumberingMem : host.mem shortNumbering sourceSet)
    (indexMem : host.mem index sourceSet)
    (align : ∀ value, host.mem value power →
      (Rd_entry_d index value shortNumbering ↔ Rd_entry_d index value rootEnumeration) ∧
      (Rd_entry_d index value shortNumbering ↔ Rd_entry_d index value internalEnumeration)) :
    ∃ rootSection internalSection shortSection,
      host.mem rootSection sourceSet ∧
      host.mem internalSection sourceSet ∧
      host.mem shortSection sourceSet ∧
      rootSection = internalSection ∧
      shortSection = rootSection ∧
      (∀ value, host.mem value rootSection ↔
        host.mem value power ∧ Rd_entry_d index value rootEnumeration) ∧
      (∀ value, host.mem value internalSection ↔
        host.mem value power ∧ Rd_entry_d index value internalEnumeration) ∧
      (∀ value, host.mem value shortSection ↔
        host.mem value power ∧ Rd_entry_d index value shortNumbering) := by
  obtain_dep ⟨_, model⟩ := source.code
  let φ : UnarySchema 2 := {
    code := closedₛ rd_entry0_m (.bound 2) .newest (.bound 1) }
  let ρ (enumeration : host.Domain) : Env host 2 :=
    ⟨Fin.cases enumeration (fun _ => index), fun _ => power⟩
  have read (enumeration value : host.Domain) :
      φ.denote (ρ enumeration) value ↔ Rd_entry_d index value enumeration := by
    simp only [φ, schema_eval, rd_entry0_sat_l (ZFC.models_zf_l ambient).1] <;> rfl
  obtain_dep ⟨rootSection, rootSectionMem, rootSeparated⟩ :=
    sc_separate_source_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) (ZFC.models_zf_l ambient) source.omega source.transitive model source.theory φ
      (by
        simp only [schema_read, φ]
        exact rd_entry0_delta_l ..)
      (ρ rootEnumeration) (Fin.cases rootEnumerationMem (fun _ => indexMem)) powerMem
  obtain_dep ⟨internalSection, internalSectionMem, internalSeparated⟩ :=
    sc_separate_source_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) (ZFC.models_zf_l ambient) source.omega source.transitive model source.theory φ
      (by
        simp only [schema_read, φ]
        exact rd_entry0_delta_l ..)
      (ρ internalEnumeration) (Fin.cases internalEnumerationMem (fun _ => indexMem)) powerMem
  obtain_dep ⟨shortSection, shortSectionMem, shortSeparated⟩ :=
    sc_separate_source_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) (ZFC.models_zf_l ambient) source.omega source.transitive model source.theory φ
      (by
        simp only [schema_read, φ]
        exact rd_entry0_delta_l ..)
      (ρ shortNumbering) (Fin.cases shortNumberingMem (fun _ => indexMem)) powerMem
  have rootSpec (value : host.Domain) : host.mem value rootSection ↔
      host.mem value power ∧ Rd_entry_d index value rootEnumeration :=
    (rootSeparated value).trans (and_congr_right fun _ => read rootEnumeration value)
  have internalSpec (value : host.Domain) : host.mem value internalSection ↔
      host.mem value power ∧ Rd_entry_d index value internalEnumeration :=
    (internalSeparated value).trans (and_congr_right fun _ => read internalEnumeration value)
  have shortSpec (value : host.Domain) : host.mem value shortSection ↔
      host.mem value power ∧ Rd_entry_d index value shortNumbering :=
    (shortSeparated value).trans (and_congr_right fun _ => read shortNumbering value)
  have rootInternal : rootSection = internalSection := by
    apply (ZFC.models_zf_l ambient).1.eq_of_same_members rootSection internalSection
    intro value
    exact (rootSpec value).trans
      ((and_congr_right fun valueMem =>
        (align value valueMem).1.symm.trans (align value valueMem).2).trans
          (internalSpec value).symm)
  have shortRoot : shortSection = rootSection := by
    apply (ZFC.models_zf_l ambient).1.eq_of_same_members shortSection rootSection
    intro value
    exact (shortSpec value).trans
      ((and_congr_right fun valueMem => (align value valueMem).1).trans
        (rootSpec value).symm)
  exact ⟨rootSection, internalSection, shortSection, rootSectionMem,
    internalSectionMem, shortSectionMem, rootInternal, shortRoot,
    rootSpec, internalSpec, shortSpec⟩

/-- The round-101 short numbering has the same actual source sections as both
    the root and internal numberings at every index below the comparison
    critical point.  The three section sets are constructed in the source
    model and are proved equal there. -/
theoremₛ js_cover_compared_hull_short_numbering_critical_sections_l
    {ω μ cover sourceSet sourceRel sourceCode hullCode hullSet rel
      height rankIndex layer sourceLength power beta rootEnumeration cf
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
    (powerSourceLength : host.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) power sourceLength)
    (cofinality : host.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) cf beta)
    (sourceLengthCf : host.mem sourceLength cf)
    (internalEnumerationHull : host.mem internalEnumeration hullSet)
    (internalNumber : host.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) internalEnumeration beta layer)
    (betaCritical : host.mem beta criticalPoint)
    (valuePreserve : ∀ index value, host.mem index criticalPoint →
      Rd_entry_d index value rootEnumeration →
      Rd_entry_d index value internalEnumeration) :
    ∃ indices shortNumbering bound,
      host.mem indices sourceSet ∧ host.mem indices hullSet ∧
      host.mem shortNumbering sourceSet ∧
      host.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) shortNumbering indices power ∧
      (∀ index value, host.mem value power →
        (Rd_entry_d index value shortNumbering ↔
          host.mem index indices ∧ Rd_entry_d index value rootEnumeration)) ∧
      (∀ index, host.mem index indices ↔ host.mem index beta ∧
        ∃ value, host.mem value power ∧ Rd_entry_d index value rootEnumeration) ∧
      (∀ index, host.mem index indices ↔ host.mem index beta ∧
        ∃ value, host.mem value power ∧
          Rd_entry_d index value internalEnumeration) ∧
      host.IsOrdinal bound ∧ host.mem bound beta ∧
      host.MemberSubset indices bound ∧ host.MemberSubset indices beta ∧
      host.mem bound criticalPoint ∧ host.MemberSubset indices criticalPoint ∧
      indices ≠ beta ∧
      (∀ index, host.mem index indices →
        host.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) index index compareGraph) ∧
      host.MemberSubset power hullSet ∧
      (∀ index, host.mem index criticalPoint →
        ∃ rootSection internalSection shortSection,
          host.mem rootSection sourceSet ∧
          host.mem internalSection sourceSet ∧
          host.mem shortSection sourceSet ∧
          rootSection = internalSection ∧
          shortSection = rootSection ∧
          (∀ value, host.mem value rootSection ↔
            host.mem value power ∧ Rd_entry_d index value rootEnumeration) ∧
          (∀ value, host.mem value internalSection ↔
            host.mem value power ∧ Rd_entry_d index value internalEnumeration) ∧
          (∀ value, host.mem value shortSection ↔
            host.mem value power ∧ Rd_entry_d index value shortNumbering)) := by
  obtain_dep ⟨indices, shortNumbering, bound, indicesMem, indicesHull,
    shortNumberingMem, shortNumberingBij, shortNumberingRootSpec, rootHitSpec,
    indexSpec, boundOrdinal, boundBeta, indicesBelow, indicesBeta, boundCritical,
    indicesCritical, indicesNeBeta, indexFixed, powerHull⟩ :=
    js_cover_compared_hull_short_numbering_hit_bound_l ambient source
      sourceModel sub elementary hullTransitive compare critical sourceRank
      rankIndexMem layerRank powerInLayer betaMem rootEnumerationMem rootNumber
      powerSourceLength cofinality sourceLengthCf internalEnumerationHull
      internalNumber betaCritical valuePreserve
  have layerMem := ZF.v_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) (ZFC.models_zf_l ambient) layerRank sourceRank rankIndexMem
  have powerMem := source.transitive layer layerMem power powerInLayer
  have internalEnumerationMem : host.mem internalEnumeration sourceSet :=
    sub.subset internalEnumeration internalEnumerationHull
  have align (index : host.Domain) (indexCritical : host.mem index criticalPoint)
      (value : host.Domain) (valueMem : host.mem value power) :
      (Rd_entry_d index value shortNumbering ↔ Rd_entry_d index value rootEnumeration) ∧
      (Rd_entry_d index value shortNumbering ↔ Rd_entry_d index value internalEnumeration) := by
    have rootShort : Rd_entry_d index value shortNumbering ↔
        Rd_entry_d index value rootEnumeration := by
      constructor
      · intro shortEdge
        exact ((shortNumberingRootSpec index value valueMem).mp shortEdge).2
      · intro rootEdge
        have indexBeta := rootNumber.1.1.input_mem_of_pairMember rootEdge
        exact (shortNumberingRootSpec index value valueMem).mpr
          ⟨(rootHitSpec index).mpr ⟨indexBeta, value, valueMem, rootEdge⟩, rootEdge⟩
    have rootInternal : Rd_entry_d index value rootEnumeration ↔
        Rd_entry_d index value internalEnumeration := by
      constructor
      · intro rootEdge
        exact valuePreserve index value indexCritical rootEdge
      · intro internalEdge
        obtain_dep ⟨rootIndex, rootIndexBeta, rootIndexEdge⟩ :=
          rootNumber.2 value (internalNumber.1.1.output_mem_of_pairMember internalEdge)
        have preserved := valuePreserve rootIndex value
          (critical.ordinal.transitive beta betaCritical rootIndex rootIndexBeta) rootIndexEdge
        have same : rootIndex = index :=
          internalNumber.1.2 rootIndex index value preserved internalEdge
        exact same ▸ rootIndexEdge
    exact ⟨rootShort, rootShort.trans rootInternal⟩
  have sections (index : host.Domain) (indexCritical : host.mem index criticalPoint) :=
    compared_hull_numbering_sections_eq_l ambient source powerMem
      rootEnumerationMem internalEnumerationMem shortNumberingMem
      (source.transitive criticalPoint critical.source index indexCritical)
      (align index indexCritical)
  exact ⟨indices, shortNumbering, bound, indicesMem, indicesHull,
    shortNumberingMem, shortNumberingBij, shortNumberingRootSpec, rootHitSpec,
    indexSpec, boundOrdinal, boundBeta, indicesBelow, indicesBeta, boundCritical,
    indicesCritical, indicesNeBeta, indexFixed, powerHull, sections⟩

/-- The exact row-transport fact needed in the branch where the tree extender
    and the copying map have the same critical point.  If the actual comparison
    sends the root numbering graph to the internal numbering graph, then rows
    with both coordinates below the critical point are read back unchanged. -/
theoremₛ js_cover_compared_hull_numbering_critical_map_compatibility_l
    {ω μ cover sourceSet sourceRel sourceCode hullCode hullSet rel
      rootEnumeration internalEnumeration criticalPoint criticalImage compareGraph
      index value : host.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) ω μ cover sourceSet sourceRel)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) sourceCode sourceSet sourceRel)
    (sub : Ssub_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) sourceCode hullCode sourceSet sourceRel hullSet rel)
    (hullTransitive : host.TransitiveSet hullSet)
    (compare : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) ω sourceCode hullCode sourceSet hullSet compareGraph)
    (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) sourceSet compareGraph criticalPoint criticalImage)
    (enumerationImage : Rd_entry_d rootEnumeration internalEnumeration compareGraph)
    (indexCritical : host.mem index criticalPoint)
    (valueCritical : host.mem value criticalPoint) :
    (Rd_entry_d index value rootEnumeration ↔ Rd_entry_d index value internalEnumeration) ∧
      host.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) index index compareGraph ∧
      host.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) value value compareGraph := by
  have indexFixed : host.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) index index compareGraph :=
    critical.fixed index indexCritical
  have valueFixed : host.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) value value compareGraph :=
    critical.fixed value valueCritical
  refine ⟨?_, indexFixed, valueFixed⟩
  exact compare.entry_l (ZFC.models_zf_l ambient) source.omega source.transitive hullTransitive
    sourceModel (smem_sub_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) sourceModel sub) indexFixed valueFixed enumerationImage

/-- Produce the actual short numbering and send its hit set to the existing
    critical hit-bound capture theorem.  The returned bound is both the
    round-101 combinatorial hit bound and a comparison-hull closed ordinal. -/
theoremₛ js_cover_compared_hull_short_numbering_critical_capture_l
    {ω μ cover sourceSet sourceRel sourceCode hullCode hullSet rel
      height rankIndex layer sourceLength power beta rootEnumeration cf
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
    (powerSourceLength : host.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) power sourceLength)
    (cofinality : host.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) cf beta)
    (sourceLengthCf : host.mem sourceLength cf)
    (internalEnumerationHull : host.mem internalEnumeration hullSet)
    (internalNumber : host.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) internalEnumeration beta layer)
    (betaCritical : host.mem beta criticalPoint)
    (valuePreserve : ∀ index value, host.mem index criticalPoint →
      Rd_entry_d index value rootEnumeration →
      Rd_entry_d index value internalEnumeration) :
    ∃ indices shortNumbering bound,
      host.mem indices sourceSet ∧
      host.mem shortNumbering sourceSet ∧
      host.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) shortNumbering indices power ∧
      (∀ index value, host.mem value power →
        (Rd_entry_d index value shortNumbering ↔
          host.mem index indices ∧ Rd_entry_d index value rootEnumeration)) ∧
      host.IsOrdinal bound ∧ host.mem bound beta ∧
      host.MemberSubset indices bound ∧
      host.mem bound hullSet ∧ host.MemberSubset bound hullSet ∧
      (∀ index, host.mem index indices →
        host.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) index index compareGraph) ∧
      host.MemberSubset power hullSet := by
  obtain_dep ⟨indices, shortNumbering, bound, indicesMem, _indicesHull,
    shortNumberingMem, shortNumberingBij, shortNumberingRootSpec, _rootHitSpec,
    indexSpec, boundOrdinal, boundBeta, indicesBelow, _indicesBeta, boundCritical,
    _indicesCritical, _indicesNeBeta, _indexFixed, _powerHull, _sections⟩ :=
    js_cover_compared_hull_short_numbering_critical_sections_l ambient source
      sourceModel sub elementary hullTransitive compare critical sourceRank
      rankIndexMem layerRank powerInLayer betaMem rootEnumerationMem rootNumber
      powerSourceLength cofinality sourceLengthCf internalEnumerationHull
      internalNumber betaCritical valuePreserve
  have layerMem := ZF.v_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) (ZFC.models_zf_l ambient) layerRank sourceRank rankIndexMem
  have powerMem := source.transitive layer layerMem power powerInLayer
  have powerSource : host.MemberSubset power sourceSet :=
    source.transitive power powerMem
  have powerLayer : host.MemberSubset power layer :=
    v_transitive_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) layerRank power powerInLayer
  have captured := js_cover_compared_hull_power_capture_of_critical_hit_bound_l
    ambient source.omega source.transitive sourceModel sub elementary compare critical
    powerSource powerLayer internalEnumerationHull internalNumber indexSpec indicesBelow
    boundCritical
  exact ⟨indices, shortNumbering, bound, indicesMem, shortNumberingMem,
    shortNumberingBij, shortNumberingRootSpec, boundOrdinal, boundBeta,
    indicesBelow, captured.1, captured.2.1, captured.2.2.1, captured.2.2.2⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

import Conjectures.YesMetaSetTheory.JensenSteelTauRestrictedStackSelection.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverComparedHullTransportedNumberingBound
import YesMetaZFC.Model.SetTheory.Source.Relation

/-! # A source short numbering on the transported comparison-hull hit set

The bounded readback supplied by the transported-numbering theorem is inverted
into an actual source bijection whose domain is the hit set itself.  The hit set
is a proper bounded subdomain of the original enumeration domain, and every
index in it lies below the comparison critical point and is fixed by the
original comparison map.  The pointwise specification is stated for the root
numbering graph, not merely for an abstract equinumerosity witness.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {host : Structure.{u}} (ambient : host.Models ZFC)

private theoremₛ compared_hull_numbering_sections_eq_below_critical_l
    {beta layer rootEnumeration internalEnumeration criticalPoint index : host.Domain}
    (rootNumber : host.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) rootEnumeration beta layer)
    (internalNumber : host.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) internalEnumeration beta layer)
    (criticalOrdinal : host.IsOrdinal criticalPoint)
    (betaCritical : host.mem beta criticalPoint)
    (valuePreserve : ∀ index value, host.mem index criticalPoint →
      Rd_entry_d index value rootEnumeration →
      Rd_entry_d index value internalEnumeration)
    (indexBeta : host.mem index beta) (value : host.Domain) :
    Rd_entry_d index value rootEnumeration ↔
      Rd_entry_d index value internalEnumeration := by
  have indexCritical : host.mem index criticalPoint :=
    criticalOrdinal.transitive beta betaCritical index indexBeta
  constructor
  · intro rootEdge
    have valueLayer := rootNumber.1.1.output_mem_of_pairMember rootEdge
    obtain_dep ⟨internalIndex, _, internalEdge⟩ := internalNumber.2 value valueLayer
    have preserved := valuePreserve index value indexCritical rootEdge
    have same : internalIndex = index :=
      internalNumber.1.2 internalIndex index value internalEdge preserved
    exact same ▸ internalEdge
  · intro internalEdge
    have valueLayer := internalNumber.1.1.output_mem_of_pairMember internalEdge
    obtain_dep ⟨rootIndex, rootIndexBeta, rootEdge⟩ := rootNumber.2 value valueLayer
    have preserved := valuePreserve rootIndex value
      (criticalOrdinal.transitive beta betaCritical rootIndex rootIndexBeta) rootEdge
    have same : rootIndex = index :=
      internalNumber.1.2 rootIndex index value preserved internalEdge
    exact same ▸ rootEdge

private theoremₛ compared_hull_readback_injective_l
    {beta layer power indices readback internalEnumeration : host.Domain}
    (internalNumber : host.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) internalEnumeration beta layer)
    (readbackFunction : host.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) readback power indices)
    (readbackSpec : ∀ value index, host.mem value power →
      (Rd_entry_d value index readback ↔
        host.mem index indices ∧ Rd_entry_d index value internalEnumeration)) :
    host.IsSetInjective (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) readback := by
  intro value other index valueEdge otherEdge
  have valueMem := readbackFunction.input_mem_of_pairMember valueEdge
  have otherMem := readbackFunction.input_mem_of_pairMember otherEdge
  have valueHit := (readbackSpec value index valueMem).mp valueEdge
  have otherHit := (readbackSpec other index otherMem).mp otherEdge
  exact internalNumber.1.1.1.2 index value other valueHit.2 otherHit.2

/-- The transported hit set is the actual domain of a source bijection onto the
    source relative power.  It is properly bounded below the original domain
    `beta`, hence below the comparison critical point, and the bijection reads
    back the original root numbering graph pointwise. -/
theoremₛ js_cover_compared_hull_short_numbering_hit_bound_l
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
        ∃ value, host.mem value power ∧
          Rd_entry_d index value rootEnumeration) ∧
      (∀ index, host.mem index indices ↔ host.mem index beta ∧
        ∃ value, host.mem value power ∧
          Rd_entry_d index value internalEnumeration) ∧
      host.IsOrdinal bound ∧ host.mem bound beta ∧
      host.MemberSubset indices bound ∧ host.MemberSubset indices beta ∧
      host.mem bound criticalPoint ∧ host.MemberSubset indices criticalPoint ∧
      indices ≠ beta ∧
      (∀ index, host.mem index indices →
        host.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) index index compareGraph) ∧
      host.MemberSubset power hullSet := by
  classical
  obtain_dep ⟨indices, readback, bound, indicesMem, indicesHull, readbackMem,
    readbackFunction, readbackRange, readbackSpec, indexSpec, boundOrdinal,
    boundBeta, indicesBelow, boundCritical, indexFixed, powerHull⟩ :=
    js_cover_compared_hull_transported_numbering_bounded_readback_l ambient source
      sourceModel sub elementary hullTransitive compare critical sourceRank
      rankIndexMem layerRank powerInLayer betaMem rootEnumerationMem rootNumber
      powerSourceLength cofinality sourceLengthCf internalEnumerationHull
      internalNumber betaCritical valuePreserve
  have layerMem := ZF.v_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) (ZFC.models_zf_l ambient) layerRank sourceRank rankIndexMem
  have powerMem := source.transitive layer layerMem power powerInLayer
  have readbackInjective : host.IsSetInjective (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) readback :=
    compared_hull_readback_injective_l ambient internalNumber readbackFunction readbackSpec
  have readbackOnto : host.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) readback power indices :=
    fun index indexMem => by
      obtain_dep ⟨value, edge⟩ := (readbackRange index).mp indexMem
      exact ⟨value, readbackFunction.input_mem_of_pairMember edge, edge⟩
  have readbackBij : host.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) readback power indices :=
    ⟨⟨readbackFunction, readbackInjective⟩, readbackOnto⟩
  obtainₛ shortNumbering, shortNumberingBij, shortNumberingPairs :=
    ⟪invₛ(readback)⟫ via readbackBij
  have toPairMember {left right relation : host.Domain}
      (edge : Rd_entry_d left right relation) : host.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) left right relation := by
    obtain_dep ⟨pairObject, code, pairMem⟩ := edge
    exact ⟨pairObject, code, pairMem⟩
  have toRdEntry {left right relation : host.Domain}
      (edge : host.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) left right relation) : Rd_entry_d left right relation := by
    obtain_dep ⟨pairObject, code, pairMem⟩ := edge
    exact ⟨pairObject, code, pairMem⟩
  have shortNumberingRows (index value : host.Domain) :
      Rd_entry_d index value shortNumbering ↔ Rd_entry_d value index readback := by
    constructor
    · intro edge
      exact toRdEntry ((shortNumberingPairs index value).mp (toPairMember edge))
    · intro edge
      exact toRdEntry ((shortNumberingPairs index value).mpr (toPairMember edge))
  obtain_dep ⟨_, model⟩ := source.code
  have shortNumberingFn := fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l ambient)) shortNumberingBij.1.1
  have shortNumberingMem : host.mem shortNumbering sourceSet :=
    sc_inverse_mem_l (ZFC.models_zf_l ambient) source.omega source.transitive model source.theory
      powerMem indicesMem readbackMem shortNumberingFn shortNumberingRows
  have shortNumberingSpec (index value : host.Domain) (valueMem : host.mem value power) :
      Rd_entry_d index value shortNumbering ↔
        host.mem index indices ∧ Rd_entry_d index value internalEnumeration :=
    (shortNumberingRows index value).trans (readbackSpec value index valueMem)
  have sectionEq (index : host.Domain) (indexBeta : host.mem index beta)
      (value : host.Domain) :
      Rd_entry_d index value rootEnumeration ↔
        Rd_entry_d index value internalEnumeration :=
    compared_hull_numbering_sections_eq_below_critical_l ambient rootNumber
      internalNumber critical.ordinal betaCritical valuePreserve indexBeta value
  have rootHitSpec (index : host.Domain) :
      host.mem index indices ↔ host.mem index beta ∧
        ∃ value, host.mem value power ∧ Rd_entry_d index value rootEnumeration := by
    refine (indexSpec index).trans ?_
    apply and_congr_right
    intro indexBeta
    apply exists_congr
    intro value
    apply and_congr_right
    intro _
    exact (sectionEq index indexBeta value).symm
  have shortNumberingRootSpec (index value : host.Domain) (valueMem : host.mem value power) :
      Rd_entry_d index value shortNumbering ↔
        host.mem index indices ∧ Rd_entry_d index value rootEnumeration := by
    refine (shortNumberingSpec index value valueMem).trans ?_
    apply and_congr_right
    intro indexMem
    exact (sectionEq index ((indexSpec index).mp indexMem).1 value).symm
  have indicesBeta : host.MemberSubset indices beta :=
    fun index indexMem => ((indexSpec index).mp indexMem).1
  have indicesCritical : host.MemberSubset indices criticalPoint :=
    fun index indexMem =>
      critical.ordinal.transitive bound boundCritical index (indicesBelow index indexMem)
  have indicesNeBeta : indices ≠ beta := by
    intro same
    have boundIndices : host.mem bound indices := by simpa [same] using boundBeta
    exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l ambient)) bound (indicesBelow bound boundIndices)
  exact ⟨indices, shortNumbering, bound, indicesMem, indicesHull,
    shortNumberingMem, shortNumberingBij, shortNumberingRootSpec,
    rootHitSpec, indexSpec, boundOrdinal, boundBeta, indicesBelow,
    indicesBeta, boundCritical, indicesCritical, indicesNeBeta,
    indexFixed, powerHull⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

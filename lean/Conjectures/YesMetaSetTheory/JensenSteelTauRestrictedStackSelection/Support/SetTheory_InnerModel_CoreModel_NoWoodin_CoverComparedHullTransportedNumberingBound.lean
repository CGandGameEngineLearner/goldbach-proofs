import Conjectures.YesMetaSetTheory.JensenSteelSourceLocalLowEnumeration.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverComparedHullInternalHitBlockTransport

/-! # Canonical bounded readback for a transported comparison-hull numbering

The actual hit transport supplies the below-critical bound.  Inverse readback
through the transported numbering then turns that hit set into the range of a
source Skolem function on the source relative power.  The cardinal/cofinality
gap is explicit; no boundedness of the hit set is assumed.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {host : Structure.{u}} (ambient : host.Models ZFC)

/-- The transported numbering has a bounded hit family below the comparison
    critical point.  Its inverse readback is an actual source function whose
    range is exactly that family.  The only cardinal/cofinality gap used is
    `|power| <= sourceLength < cf beta`; regularity of `beta` is not required. -/
theoremₛ js_cover_compared_hull_transported_numbering_bounded_readback_l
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
    ∃ indices readback bound,
      host.mem indices sourceSet ∧ host.mem indices hullSet ∧
      host.mem readback sourceSet ∧
      host.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) readback power indices ∧
      host.IsRangeOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) indices readback ∧
      (∀ value index, host.mem value power →
        (Rd_entry_d value index readback ↔
          host.mem index indices ∧ Rd_entry_d index value internalEnumeration)) ∧
      (∀ index, host.mem index indices ↔ host.mem index beta ∧
        ∃ value, host.mem value power ∧
          Rd_entry_d index value internalEnumeration) ∧
      host.IsOrdinal bound ∧ host.mem bound beta ∧
      host.MemberSubset indices bound ∧ host.mem bound criticalPoint ∧
      (∀ index, host.mem index indices →
        host.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) index index compareGraph) ∧
      host.MemberSubset power hullSet := by
  classical
  obtain_dep ⟨_, bound, indices, _rootHitsMem, indicesHull, _hitsEqual,
    _rootHitSpec, indexSpec, boundOrdinal, boundBeta, indicesBelow,
    indexFixed, powerHull⟩ :=
    js_cover_compared_hull_internal_hit_block_transport_l ambient source
      sourceModel sub elementary hullTransitive compare critical sourceRank
      rankIndexMem layerRank powerInLayer betaMem rootEnumerationMem rootNumber
      powerSourceLength cofinality sourceLengthCf internalEnumerationHull
      internalNumber betaCritical valuePreserve
  have indicesMem : host.mem indices sourceSet := sub.subset indices indicesHull
  have layerMem := ZF.v_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) (ZFC.models_zf_l ambient) layerRank sourceRank rankIndexMem
  have powerMem := source.transitive layer layerMem power powerInLayer
  have enumerationMem : host.mem internalEnumeration sourceSet :=
    sub.subset internalEnumeration internalEnumerationHull
  obtain_dep ⟨_, model⟩ := source.code
  let ψ : BinarySchema 1 := {
    code := closedₛ rd_entry0_m .newest (.bound 1) (.bound 2) }
  let η : Env host 1 := ⟨fun _ => internalEnumeration, fun _ => internalEnumeration⟩
  have readSection value index : ψ.denote η value index ↔
      Rd_entry_d index value internalEnumeration := readₛ rd_entry0_sat_l (ZFC.models_zf_l ambient).1 ..
  have total : ∀ value, host.mem value power →
      ∃ index, host.mem index indices ∧ ψ.denote η value index := by
    intro value valueMem
    have valueLayer := v_transitive_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) layerRank power powerInLayer value valueMem
    obtain_dep ⟨index, indexBeta, edge⟩ := internalNumber.2 value valueLayer
    exact ⟨index, (indexSpec index).mpr ⟨indexBeta, value, valueMem, edge⟩,
      (readSection value index).mpr edge⟩
  obtain_dep ⟨readback, readbackMem, readbackFn, selected⟩ :=
    sc_uniform_source_l (ZFC.models_zf_l ambient) source.omega source.transitive model source.theory ψ
      (by
        simp only [schema_read, ψ]
        exact rd_entry0_delta_l ..)
      η (fun _ => enumerationMem) powerMem indicesMem total
  have readbackFunction : host.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) readback power indices :=
    fn0_function_l (ZF.modelsKP (ZFC.models_zf_l ambient)) readbackFn
  have readbackSpec (value index : host.Domain) (valueMem : host.mem value power) :
      Rd_entry_d value index readback ↔
        host.mem index indices ∧ Rd_entry_d index value internalEnumeration := by
    constructor
    · intro edge
      exact ⟨readbackFunction.output_mem_of_pairMember edge,
        (readSection value index).mp (selected value index edge)⟩
    · rintro ⟨indexMem, numberingEdge⟩
      obtain_dep ⟨other, _, otherEdge⟩ := readbackFunction.2.2 value valueMem
      have same : other = index := internalNumber.1.2 other index value
        ((readSection value other).mp (selected value other otherEdge)) numberingEdge
      exact same ▸ otherEdge
  have toPairMember {left right relation : host.Domain}
      (edge : Rd_entry_d left right relation) : host.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) left right relation := by
    obtain_dep ⟨pairObject, code, pairMem⟩ := edge
    exact ⟨pairObject, code, pairMem⟩
  have toRdEntry {left right relation : host.Domain}
      (edge : host.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) left right relation) : Rd_entry_d left right relation := by
    obtain_dep ⟨pairObject, code, pairMem⟩ := edge
    exact ⟨pairObject, code, pairMem⟩
  have readbackRange : host.IsRangeOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) indices readback := by
    intro index
    constructor
    · intro indexMem
      obtain_dep ⟨value, valueMem, numberingEdge⟩ := ((indexSpec index).mp indexMem).2
      obtain_dep ⟨other, _, otherEdge⟩ := readbackFunction.2.2 value valueMem
      have same : other = index := internalNumber.1.2 other index value
        ((readSection value other).mp (selected value other otherEdge)) numberingEdge
      exact ⟨value, same ▸ toPairMember otherEdge⟩
    · rintro ⟨value, edge⟩
      exact ((readbackSpec value index
        (readbackFunction.input_mem_of_pairMember edge)).mp (toRdEntry edge)).1
  have boundCritical : host.mem bound criticalPoint :=
    critical.ordinal.transitive beta betaCritical bound boundBeta
  exact ⟨indices, readback, bound, indicesMem, indicesHull, readbackMem,
    readbackFunction, readbackRange, readbackSpec, indexSpec, boundOrdinal,
    boundBeta, indicesBelow, boundCritical, indexFixed, powerHull⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

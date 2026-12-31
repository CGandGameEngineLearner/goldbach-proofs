import Conjectures.YesMetaSetTheory.JensenSteelTerminalSharedPairNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverComparedHullPowerHitBound

/-! # Bounded relative-power hits in the comparison hull

The source numbering is reflected as an actual bijection in the elementary
comparison hull.  The hit indices of the source relative power are then
bounded by the existing cardinal/cofinality theorem.  Closure of the hull
under proper ordinal bounds puts each hit index in the hull, and reflection
of its numbering edge puts the corresponding relative-power member in the
hull.  The proof does not assume a hit block, a preserved numbering graph,
or closure of the whole enumeration domain.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {host : Structure.{u}} (ambient : host.Models ZFC)

private theoremₛ compared_hull_unary_witness_l
    {ω sourceSet sourceRel sourceCode hullSet rel hullCode}
    (omega : host.IsOmega ω) (transitive : host.TransitiveSet sourceSet)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) sourceCode sourceSet sourceRel)
    (sub : Ssub_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) sourceCode hullCode sourceSet sourceRel hullSet rel)
    (elementary : Selem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) ω sourceCode hullCode)
    {n : Nat} (φ : Delta0UnarySchema n)
    (hullEnv : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) (R := rel) sub.target.2.1) n)
    {x : host.Domain} (xSource : host.mem x sourceSet)
    (truth : φ.toUnarySchema.denote (image_env_l (N := host) Subtype.val hullEnv) x) :
    ∃ y, host.mem y hullSet ∧ φ.toUnarySchema.denote
      (image_env_l (N := host) Subtype.val hullEnv) y := by
  let L := smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) (R := sourceRel) sub.source.2.1
  let N := smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) (R := rel) sub.target.2.1
  let lift (v : N.Domain) : L.Domain := ⟨v.val, sub.subset v.val v.property⟩
  let sourceEnv := image_env_l lift hullEnv
  have read (v : L.Domain) : φ.toUnarySchema.denote sourceEnv v ↔
      φ.toUnarySchema.denote (image_env_l (N := host) Subtype.val hullEnv) v.val := by
    apply (UnarySchema.denote_iff _ sourceEnv v).trans
    apply Iff.trans _ (UnarySchema.denote_iff _ _ v.val).symm
    exact (smem_delta_image_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) sourceModel transitive φ.delta0 (sourceEnv.push v)).trans
      (Formula.closed_env_l _ φ.toUnarySchema.code.closed
        (funext (Fin.cases rfl (fun _ => rfl))))
  obtain_dep ⟨v, hv⟩ := selem_witness_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) (ZFC.models_zf_l ambient) omega sub elementary φ.toUnarySchema
    sourceEnv hullEnv (fun _ => rfl) ⟨⟨x, xSource⟩, (read _).mpr truth⟩
  exact ⟨v.val, v.property, (read _).mp hv⟩

/-- Reflect an actual source bijection graph without requiring closure of its
    whole domain.  This isolates the graph-reflection step from the stronger
    ordinal-closure theorem in `CoverComparedHullRankCardinalBound`. -/
theoremₛ js_cover_compared_hull_bijection_graph_of_source_numbering_l
    {ω sourceSet sourceRel sourceCode hullCode hullSet rel length range : host.Domain}
    (omega : host.IsOmega ω) (transitive : host.TransitiveSet sourceSet)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) sourceCode sourceSet sourceRel)
    (sub : Ssub_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) sourceCode hullCode sourceSet sourceRel hullSet rel)
    (elementary : Selem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) ω sourceCode hullCode)
    (lengthHull : host.mem length hullSet) (rangeHull : host.mem range hullSet)
    (sourceNumbering : ∃ numbering, host.mem numbering sourceSet ∧
      host.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) numbering length range) :
    ∃ numbering, host.mem numbering hullSet ∧
      host.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) numbering length range := by
  let N := smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) (R := rel) sub.target.2.1
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ sh_bijection_m .newest (.bound 1) (.bound 2)
    delta0 := deltaₛ sh_bijection_delta_l .. }
  let ρ : Env N 2 :=
    ⟨Fin.cases ⟨length, lengthHull⟩ (fun _ => ⟨range, rangeHull⟩),
      fun _ => ⟨length, lengthHull⟩⟩
  have readNumbering f : φ.toUnarySchema.denote
      (image_env_l (N := host) Subtype.val ρ) f ↔
      host.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) f length range := by
    apply (UnarySchema.read_open _ _ _ f).trans
    exact sh_bijection_sat_l (ZF.modelsKP (ZFC.models_zf_l ambient)) ..
  obtain_dep ⟨sourceGraph, graphSource, sourceBij⟩ := sourceNumbering
  obtain_dep ⟨numbering, numberingHull, reflected⟩ :=
    compared_hull_unary_witness_l ambient omega transitive sourceModel sub elementary
      φ ρ graphSource ((readNumbering sourceGraph).mpr sourceBij)
  exact ⟨numbering, numberingHull, (readNumbering numbering).mp reflected⟩

/-- For a particular hit set, closure of its bounding segment suffices to
    reflect all the hit values. -/
theoremₛ js_cover_compared_hull_values_of_hit_bound_l
    {ω sourceSet sourceRel sourceCode hullCode hullSet rel
      beta layer power reflected hits bound : host.Domain}
    (omega : host.IsOmega ω) (transitive : host.TransitiveSet sourceSet)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) sourceCode sourceSet sourceRel)
    (sub : Ssub_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) sourceCode hullCode sourceSet sourceRel hullSet rel)
    (elementary : Selem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) ω sourceCode hullCode)
    (powerSource : host.MemberSubset power sourceSet)
    (powerLayer : host.MemberSubset power layer)
    (reflectedHull : host.mem reflected hullSet)
    (reflectedBij : host.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) reflected beta layer)
    (hitSpec : ∀ index, host.mem index hits ↔ host.mem index beta ∧
      ∃ value, host.mem value power ∧ Rd_entry_d index value reflected)
    (hitsBelow : host.MemberSubset hits bound)
    (boundHull : host.MemberSubset bound hullSet) :
    host.MemberSubset power hullSet := by
  intro value valueMem
  have valueLayer := powerLayer value valueMem
  obtain_dep ⟨index, indexBeta, indexValue⟩ := reflectedBij.2 value valueLayer
  have indexHits : host.mem index hits :=
    (hitSpec index).mpr ⟨indexBeta, value, valueMem, indexValue⟩
  have indexBound := hitsBelow index indexHits
  have indexHull := boundHull index indexBound
  have valueSource := powerSource value valueMem
  let N := smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) (R := rel) sub.target.2.1
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ rd_entry0_m (.bound 1) .newest (.bound 2)
    delta0 := deltaₛ (rd_entry0_delta_l ..) }
  let η : Env N 2 :=
    ⟨Fin.cases ⟨index, indexHull⟩ (fun _ => ⟨reflected, reflectedHull⟩),
      fun _ => ⟨index, indexHull⟩⟩
  have readValue y : φ.toUnarySchema.denote
      (image_env_l (N := host) Subtype.val η) y ↔ Rd_entry_d index y reflected := by
    apply (UnarySchema.read_open _ _ _ y).trans
    exact rd_entry0_sat_l (ZFC.models_zf_l ambient).1 ..
  obtain_dep ⟨other, otherHull, otherTruth⟩ :=
    compared_hull_unary_witness_l ambient omega transitive sourceModel
      sub elementary φ η valueSource ((readValue value).mpr indexValue)
  have same : other = value := reflectedBij.1.1.1.2 index other value
    ((readValue other).mp otherTruth) indexValue
  exact same ▸ otherHull


/-- A cardinal-bound hit set for an actual rank numbering puts every member of
    the source relative power in the comparison hull.  Only proper ordinal
    bounds are required to be hull-closed; the full numbering domain need not
    be a subset of the hull. -/
theoremₛ js_cover_compared_hull_relative_power_subset_of_bounded_numbering_l
    {ω μ cover sourceSet sourceRel sourceCode hullCode hullSet rel
      height rankIndex layer length power beta enumeration cf : host.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) ω μ cover sourceSet sourceRel)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) sourceCode sourceSet sourceRel)
    (sub : Ssub_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) sourceCode hullCode sourceSet sourceRel hullSet rel)
    (elementary : Selem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) ω sourceCode hullCode)
    (sourceRank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) height sourceSet)
    (rankIndexMem : host.mem rankIndex height)
    (layerRank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) rankIndex layer)
    (powerInLayer : host.mem power layer)
    (betaMem : host.mem beta sourceSet)
    (enumerationMem : host.mem enumeration sourceSet)
    (numbered : host.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) enumeration beta layer)
    (powerLength : host.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) power length)
    (cofinality : host.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) cf beta)
    (lengthCf : host.mem length cf)
    (betaHull : host.mem beta hullSet) (layerHull : host.mem layer hullSet)
    (boundClosure : ∀ bound, host.mem bound beta → host.MemberSubset bound hullSet) :
    ∃ reflected hits bound upperGraph,
      host.mem reflected hullSet ∧
      host.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) reflected beta layer ∧
      host.mem hits sourceSet ∧
      (∀ index, host.mem index hits ↔ host.mem index beta ∧
        ∃ value, host.mem value power ∧ Rd_entry_d index value reflected) ∧
      host.IsOrdinal bound ∧ host.mem bound beta ∧ host.MemberSubset hits bound ∧
      host.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) upperGraph hits length ∧
      host.MemberSubset power hullSet := by
  have layerMem := ZF.v_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) (ZFC.models_zf_l ambient) layerRank sourceRank rankIndexMem
  have powerMem := source.transitive layer layerMem power powerInLayer
  obtain_dep ⟨reflected, reflectedHull, reflectedBij⟩ :=
    js_cover_compared_hull_bijection_graph_of_source_numbering_l ambient source.omega
      source.transitive sourceModel sub elementary betaHull layerHull
      ⟨enumeration, enumerationMem, numbered⟩
  have reflectedMem : host.mem reflected sourceSet := sub.subset reflected reflectedHull
  obtain_dep ⟨hits, bound, hitsMem, hitSpec, boundOrdinal, boundMem, hitsBelow, upper⟩ :=
    js_cover_compared_hull_power_hits_bounded_of_cofinality_l ambient source
      sourceRank rankIndexMem layerRank powerInLayer betaMem reflectedMem reflectedBij
      powerLength cofinality lengthCf
  obtain_dep ⟨upperGraph, upperInj⟩ := upper hits hitSpec
  refine ⟨reflected, hits, bound, upperGraph, reflectedHull, reflectedBij, hitsMem,
    hitSpec, boundOrdinal, boundMem, hitsBelow, upperInj, ?_⟩
  exact js_cover_compared_hull_values_of_hit_bound_l ambient source.omega source.transitive
    sourceModel sub elementary (source.transitive power powerMem)
    (v_transitive_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) layerRank power powerInLayer) reflectedHull reflectedBij hitSpec
    hitsBelow (boundClosure bound boundMem)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

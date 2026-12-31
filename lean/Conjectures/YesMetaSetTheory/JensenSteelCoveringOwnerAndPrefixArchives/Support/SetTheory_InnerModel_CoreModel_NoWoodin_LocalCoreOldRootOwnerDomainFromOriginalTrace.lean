import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroArchiveRows.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreComparisonOldRootDefFromActualSeed


/-!
# Owner-domain coverage below a moved terminal bound

The terminal map reflects membership in an original owner bound from its
actual image. A preimage of a point below that image therefore belongs to the
same transitive owner used by the original archive. This argument also covers
moved points.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- Reflect the original terminal bound along the same map. -/
theoremₛ js_old_root_terminal_preimage_mem_owner_of_bound_l
    {ω c d X Y R S rootMap owner cut imageCut κ : M.Domain}
    (hω : M.IsOmega ω)
    (root : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (tip : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y rootMap)
    (ownerTransitive : M.TransitiveSet owner)
    (cutOwner : M.mem cut owner)
    (cutEdge : Rd_entry_d cut imageCut rootMap)
    (κImage : M.mem κ imageCut) :
    ∀ x, Rd_entry_d x κ rootMap → M.mem x owner := by
  intro x edge
  have xCut := (Smap_d.member_l (kp_pair_l (ZF.modelsKP Z)) Z hω root tip map edge cutEdge).mpr κImage
  exact ownerTransitive cut cutOwner x xCut

/-- An omission in the image of the actual owner excludes every possible
    terminal preimage below the image of its original owner bound. -/
theoremₛ js_old_root_owner_image_global_row_miss_of_bound_l
    {ω c d X Y R S rootMap owner ownerImageSet cut imageCut κ : M.Domain}
    (hω : M.IsOmega ω)
    (root : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (tip : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y rootMap)
    (ownerTransitive : M.TransitiveSet owner)
    (cutOwner : M.mem cut owner)
    (cutEdge : Rd_entry_d cut imageCut rootMap)
    (κImage : M.mem κ imageCut)
    (ownerImage : Ev_image_d (kp_pair_l (ZF.modelsKP Z)) rootMap owner ownerImageSet)
    (pointNotImage : ¬ M.mem κ ownerImageSet) :
    ¬ ∃ preimage, Rd_entry_d preimage κ rootMap := by
  rintro ⟨x, edge⟩
  have owned := js_old_root_terminal_preimage_mem_owner_of_bound_l Z
    hω root tip map ownerTransitive cutOwner cutEdge κImage x edge
  exact pointNotImage ((ownerImage κ).mpr ⟨x, owned, edge⟩)

/-- Round 112 actual-seed hull consumer with the owner-domain coverage made
    internal.  The only range input is the original global terminal range; the
    owner restriction and the global miss are proved from the moved terminal
    bound and the actual owner-image omission. -/
theoremₛ js_local_core_weasel_tail_hull_root_miss_of_terminal_bound_l
    {ω tailCode tipCode stageCarrier tipCarrier tailMap rootMap rootCarrier
      seed targetSeed hull hullTable hullDomain tipHullDomain hullTupleSpace
      hullGraph tipHullGraph sourceAllowed targetAllowed rootRangeSet point
      ownerCarrier ownerImageSet rootCode rootRel tipRel cut imageCut : M.Domain}
    (hω : M.IsOmega ω)
    (tailArrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω tailCode tipCode stageCarrier tipCarrier tailMap)
    (tailFixed : Rd_entry_d point point tailMap)
    (sourceGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) hullGraph hullDomain stageCarrier)
    (targetGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) tipHullGraph tipHullDomain tipCarrier)
    (tuples : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω stageCarrier hullTupleSpace)
    (tableDomain : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) hullDomain hullTable hullTupleSpace)
    (rows : Js_hull_rows_d (kp_pair_l (ZF.modelsKP Z)) ω stageCarrier tipCarrier hullTable hullGraph tipHullGraph tailMap)
    (seedImage : Ev_image_d (kp_pair_l (ZF.modelsKP Z)) tailMap seed targetSeed)
    (sourceHull : Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω stageCarrier hullTable hullGraph seed hull)
    (sourceDef : Js_thick_def_member_d (kp_pair_l (ZF.modelsKP Z)) ω stageCarrier hullTable hullGraph sourceAllowed point)
    (sourceSeedMem : M.mem seed sourceAllowed)
    (targetSeedMem : M.mem targetSeed targetAllowed)
    (ownerTransitive : M.TransitiveSet ownerCarrier)
    (rootModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) rootCode rootCarrier rootRel)
    (tipModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) tipCode tipCarrier tipRel)
    (rootArrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω rootCode tipCode rootCarrier tipCarrier rootMap)
    (cutOwner : M.mem cut ownerCarrier)
    (cutEdge : Rd_entry_d cut imageCut rootMap)
    (pointBelowImageCut : M.mem point imageCut)
    (ownerImage : Ev_image_d (kp_pair_l (ZF.modelsKP Z)) rootMap ownerCarrier ownerImageSet)
    (pointNotImage : ¬ M.mem point ownerImageSet)
    (rootRange : ∀ value, M.mem value rootRangeSet →
      ∃ preimage, M.mem preimage rootCarrier ∧ Rd_entry_d preimage value rootMap)
    (reflectionHullRange : M.mem targetSeed targetAllowed →
      ∀ imageSet, Ev_image_d (kp_pair_l (ZF.modelsKP Z)) tailMap hull imageSet →
      Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω tipCarrier hullTable tipHullGraph targetSeed imageSet →
      M.mem point imageSet → M.mem point rootRangeSet) :
    False := by
  have rootMisses : ¬ ∃ preimage, Rd_entry_d preimage point rootMap :=
    js_old_root_owner_image_global_row_miss_of_bound_l Z hω rootModel tipModel rootArrow
      ownerTransitive cutOwner cutEdge pointBelowImageCut ownerImage pointNotImage
  exact js_local_core_weasel_tail_hull_root_miss_l Z hω
    tailArrow tailFixed sourceGraph targetGraph tuples tableDomain rows seedImage
    sourceHull sourceDef sourceSeedMem targetSeedMem rootRange
    (fun ⟨x, _, hx⟩ => rootMisses ⟨x, hx⟩)
    reflectionHullRange

/-- End-to-end actual-seed old-root consumer.  This has the same original
    trace, thick-filter, tree-map, seed, and reflection-range inputs as the
    Round 112 actual-seed theorem.  The additional terminal-bound data replace the
    former owner-restricted `rootRange` premise: the terminal owner coverage and
    the global range miss are proved internally. -/
theoremₛ js_local_core_weasel_old_root_first_divergence_actual_seed_owner_covered_l
    {ω zero one β treeTable modelTable mapTable extenderTable collapseTable terminalNode f
      rootCode W Rroot tipCode Y Rtip s i p e h stageCode X Pstage
      rootDefault rootCodes rootParams rootDomain rootRuleGraph
      tailDefault tailCodeSet tailTupleSpace hullTable hullDomain hullGraph
      rootAllowed stageAllowed targetAllowed C U V traceMap δ θ τ
      A B seed targetSeed rootRangeSet κ cut imageCut : M.Domain}
    (maps : Js_phalanx_actual_maps_d Z ω one treeTable modelTable mapTable collapseTable)
    (start : Js_cover_branch_start_d one β treeTable mapTable extenderTable zero
      terminalNode s i p e h)
    (terminalMap : It_map_d mapTable zero terminalNode f)
    (rootRow : Rd_entry_d zero rootCode modelTable)
    (rootModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) rootCode W Rroot) (rootTransitive : M.TransitiveSet W)
    (tipRow : Rd_entry_d terminalNode tipCode modelTable)
    (tipModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) tipCode Y Rtip) (tipTransitive : M.TransitiveSet Y)
    (stageRow : Rd_entry_d s stageCode modelTable)
    (stageModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) stageCode X Pstage) (stageTransitive : M.TransitiveSet X)
    (rootRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω rootCode W rootDefault rootCodes rootParams
      hullTable rootDomain rootRuleGraph)
    (tailRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω stageCode X tailDefault tailCodeSet tailTupleSpace
      hullTable hullDomain hullGraph)
    (rootTailDefault : Rd_entry_d rootDefault tailDefault e)
    (tailFunctional : ∀ {t a i s y z}, M.mem t hullTable → KPair_d M t a i →
      Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω stageCode X tailDefault a i s y →
      Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω stageCode X tailDefault a i s z → y = z)
    (trace : Js_old_root_def_trace_d (kp_pair_l (ZF.modelsKP Z)) ω W X e traceMap δ θ τ
      rootAllowed stageAllowed C U V)
    (κδ : M.mem κ δ)
    (traceFixedκ : M.PairMember (kp_pair_l (ZF.modelsKP Z)) κ κ traceMap)
    (rootDef : Js_thick_def_member_d (kp_pair_l (ZF.modelsKP Z)) ω W hullTable rootRuleGraph U κ)
    (tailFixed : Rd_entry_d κ κ h)
    (ownerTransitive : M.TransitiveSet A)
    (cutOwner : M.mem cut A)
    (cutEdge : Rd_entry_d cut imageCut f)
    (κBelowImageCut : M.mem κ imageCut)
    (ownerImage : Ev_image_d (kp_pair_l (ZF.modelsKP Z)) f A B)
    (κNotB : ¬ M.mem κ B)
    (hωX : M.mem ω X)
    (pair : ∀ a b, M.mem a X → M.mem b X →
      ∃ code, M.mem code X ∧ Pair_d M code a b)
    (union : ∀ value, M.mem value X →
      ∃ code, M.mem code X ∧ M.IsUnionOf code value)
    (seedImage : Ev_image_d (kp_pair_l (ZF.modelsKP Z)) h seed targetSeed)
    (seedStage : M.MemberSubset seed X)
    (sourceSeedMem : M.mem seed V)
    (targetSeedMem : M.mem targetSeed targetAllowed)
    (rootRange : ∀ value, M.mem value rootRangeSet →
      ∃ preimage, M.mem preimage W ∧ Rd_entry_d preimage value f)
    (reflectionHullRange : ∀ tipDomain' tipGraph' sourceHull',
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) tipGraph' tipDomain' Y →
      Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω X hullTable hullGraph seed sourceHull' →
      M.mem targetSeed targetAllowed →
      ∀ imageSet, Ev_image_d (kp_pair_l (ZF.modelsKP Z)) h sourceHull' imageSet →
      Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω Y hullTable tipGraph' targetSeed imageSet →
      M.mem κ imageSet → M.mem κ rootRangeSet) :
    False := by
  have firstArrow := maps.typed zero s e rootCode W Rroot stageCode X Pstage
    start.first_map rootRow stageRow rootModel.1 stageModel.1
  have tailArrow := maps.typed s terminalNode h stageCode X Pstage tipCode Y Rtip
    start.tail_map stageRow tipRow stageModel.1 tipModel.1
  have rootArrow := maps.typed zero terminalNode f rootCode W Rroot tipCode Y Rtip
    terminalMap rootRow tipRow rootModel.1 tipModel.1
  have sourceDef := js_old_root_stage_def_of_root_def_fixed_l Z
    (ω := ω) (rootCode := rootCode) (stageCode := stageCode)
    (W := W) (Rroot := Rroot) (X := X) (Pstage := Pstage)
    (e := e) (traceMap := traceMap) (δ := δ) (θ := θ) (τ := τ)
    (rootAllowed := rootAllowed) (stageAllowed := stageAllowed)
    (C := C) (U := U) (V := V)
    (rootDefault := rootDefault) (tailDefault := tailDefault)
    (rootCodes := rootCodes) (tailCodes := tailCodeSet)
    (rootParams := rootParams) (tailParams := tailTupleSpace)
    (rootDomain := rootDomain) (tailDomain := hullDomain)
    (rootRuleGraph := rootRuleGraph) (hullGraph := hullGraph)
    (hullTable := hullTable) (κ := κ)
    maps.omega rootTransitive stageTransitive rootModel stageModel firstArrow
    rootRule tailRule rootTailDefault tailFunctional trace κδ traceFixedκ rootDef
  have reflectedFinite : ∀ tuple', M.mem tuple' tailTupleSpace →
      ∃ n, M.mem n ω ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) tuple' n X := by
    intro tuple' tuple'Mem
    obtain_dep ⟨n, nMem, tupleFn⟩ := (tailRule.params tuple').mp tuple'Mem
    exact ⟨n, nMem, tupleFn⟩
  obtain_dep ⟨tipDomain, tipGraph, _, tipGraphFn, _, tailRows⟩ :=
    js_old_root_selected_reflected_tail_rows_l Z maps.omega
      stageTransitive tipTransitive stageModel tipModel tailArrow tailRule
      hωX pair union tailRule.domain tailRule.graph reflectedFinite
  obtain_dep ⟨_, _, hull, _, _, _, _, _, sourceHull⟩ :=
    ZF.fc_hull_chain_l (kp_pair_l (ZF.modelsKP Z)) Z maps.omega (T := hullTable) tailRule.graph seedStage
  exact js_local_core_weasel_tail_hull_root_miss_of_terminal_bound_l Z maps.omega
    (rootMap := f) (rootCarrier := W) (ownerCarrier := A) (ownerImageSet := B)
    (point := κ)
    tailArrow tailFixed tailRule.graph tipGraphFn tailRule.params tailRule.domain
    tailRows seedImage sourceHull sourceDef sourceSeedMem targetSeedMem
    ownerTransitive rootModel tipModel rootArrow cutOwner cutEdge κBelowImageCut
    ownerImage κNotB rootRange
    (fun targetSeedMem => reflectionHullRange tipDomain tipGraph hull tipGraphFn
      sourceHull targetSeedMem)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

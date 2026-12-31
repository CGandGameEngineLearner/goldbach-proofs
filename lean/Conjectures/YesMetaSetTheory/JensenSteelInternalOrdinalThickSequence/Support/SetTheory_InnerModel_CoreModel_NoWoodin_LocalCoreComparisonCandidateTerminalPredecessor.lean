import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement.LocalCoreOldRootSelectedTailReflection
import Conjectures.YesMetaSetTheory.JensenSteelPassiveLimitTerminalEdges.LocalCoreOldRootThickGraphCommutation
import Conjectures.YesMetaSetTheory.JensenSteelComparedHullBoundedHitValues.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreOldRootNativeComparisonContradiction


/-!
# Candidate terminal predecessor: actual old-root obstruction drafts

The old-root branch is not assumed to end above the candidate.  A low
ordinal fixed by the actual tail supplies the common seed evidence.
An indexed first-divergence witness supplies the length alternative and its
support row.  The obstruction routes feed the existing old-root reflection
contradiction, and the same seed evidence feeds the existing first-length
consumer.  The remaining definability readbacks are explicit theorem inputs;
no old-root exclusion or candidate-side terminal conclusion is assumed.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- A tail-fixed low ordinal is a common seed for the root and tail maps.
    The source hull is constructed internally by the existing consumers, so
    this producer returns only evidence that those consumers do not rebuild
    from an independent premise. -/
theoremₛ js_local_core_old_root_low_ordinal_seed_evidence_l
    {ω zero one β T Q G E D t f
      rootCode W R tipCode Y S s i p e h κ image stageCode X P
      : M.Domain}
    (maps : Js_phalanx_actual_maps_d Z ω one T Q G D)
    (start : Js_cover_branch_start_d one β T G E zero t s i p e h)
    (terminalMap : It_map_d G zero t f)
    (rootRow : Rd_entry_d zero rootCode Q)
    (rootModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) rootCode W R) (rootTransitive : M.TransitiveSet W)
    (tipRow : Rd_entry_d t tipCode Q)
    (tipModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) tipCode Y S)
    (stageRow : Rd_entry_d s stageCode Q)
    (stageModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) stageCode X P) (stageTransitive : M.TransitiveSet X)
    (terminalCritical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W f κ image)
    (tailFixed : Rd_entry_d κ κ h)
    (tailStays : ∀ x, M.mem x κ → Rd_entry_d x x h) :
    Ev_image_d (kp_pair_l (ZF.modelsKP Z)) f κ κ ∧ M.MemberSubset κ W ∧
      Ev_image_d (kp_pair_l (ZF.modelsKP Z)) h κ κ ∧ M.MemberSubset κ X := by
  have rootArrow := maps.typed zero t f rootCode W R tipCode Y S
    terminalMap rootRow tipRow rootModel.1 tipModel.1
  have tailArrow := maps.typed s t h stageCode X P tipCode Y S
    start.tail_map stageRow tipRow stageModel.1 tipModel.1
  have rootImage : Ev_image_d (kp_pair_l (ZF.modelsKP Z)) f κ κ := by
    intro y
    constructor
    · intro hy
      exact ⟨y, hy, terminalCritical.fixed y hy⟩
    · rintro ⟨x, hx, hxy⟩
      have same := rootArrow.1.1.1.2 x y x hxy (terminalCritical.fixed x hx)
      exact same.symm ▸ hx
  have tailImage : Ev_image_d (kp_pair_l (ZF.modelsKP Z)) h κ κ := by
    intro y
    constructor
    · intro hy
      exact ⟨y, hy, tailStays y hy⟩
    · rintro ⟨x, hx, hxy⟩
      have same := tailArrow.1.1.1.2 x y x hxy (tailStays x hx)
      exact same.symm ▸ hx
  have κX : M.mem κ X := tailArrow.1.1.input_mem_of_pairMember tailFixed
  have seedRoot : M.MemberSubset κ W := rootTransitive κ terminalCritical.source
  have seedStage : M.MemberSubset κ X := stageTransitive κ κX
  exact ⟨rootImage, seedRoot, tailImage, seedStage⟩

/-- The actual old-root exchange point gives a low-ordinal obstruction once
    its original `Def` membership is read back in the stage carrier.  The
    readback is the only definability input; seed images and root-row transport
    are produced here, while the source hull is constructed internally by the
    existing graph-commutation consumer. -/
theoremₛ js_local_core_old_root_low_ordinal_obstruction_l
    {ω zero one β treeTable modelTable mapTable extenderTable auxiliary
      degreesTable exchangeTable lambdaTable collapseTable terminalNode f
      rootCode W R tipCode Y S s i p e h κ ℓ F κImage image stageCode X P
      rootDefault rootCodes rootParams rootDomain rootRuleGraph
      tailDefault tailCodeSet tailTupleSpace hullTable hullDomain hullGraph
      allowed sourceAllowed targetAllowed : M.Domain}
    (maps : Js_phalanx_actual_maps_d Z ω one treeTable modelTable mapTable collapseTable)
    (start : Js_cover_branch_start_d one β treeTable mapTable extenderTable zero
      terminalNode s i p e h)
    (terminalMap : It_map_d mapTable zero terminalNode f)
    (rootRow : Rd_entry_d zero rootCode modelTable)
    (rootModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) rootCode W R) (rootTransitive : M.TransitiveSet W)
    (tipRow : Rd_entry_d terminalNode tipCode modelTable)
    (tipModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) tipCode Y S) (tipTransitive : M.TransitiveSet Y)
    (stageRow : Rd_entry_d s stageCode modelTable)
    (stageModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) stageCode X P) (stageTransitive : M.TransitiveSet X)
    (_payload : It_payload_d p κ ℓ F)
    (_firstCritical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W e κ κImage)
    (terminalCritical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W f κ image)
    (tailFixed : Rd_entry_d κ κ h)
    (tailStays : ∀ x, M.mem x κ → Rd_entry_d x x h)
    (defκ : Js_thick_def_member_d (kp_pair_l (ZF.modelsKP Z)) ω W hullTable hullGraph allowed κ)
    (stageDefOfRootDef : Js_thick_def_member_d (kp_pair_l (ZF.modelsKP Z)) ω W hullTable hullGraph allowed κ →
      Js_thick_def_member_d (kp_pair_l (ZF.modelsKP Z)) ω X hullTable hullGraph sourceAllowed κ)
    (sourceSeedMem : M.mem κ sourceAllowed)
    (targetSeedMem : M.mem κ targetAllowed)
    (rootRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω rootCode W rootDefault rootCodes rootParams
      hullTable rootDomain rootRuleGraph)
    (hωW : M.mem ω W)
    (rootPair : ∀ a b, M.mem a W → M.mem b W →
      ∃ code, M.mem code W ∧ Pair_d M code a b)
    (rootUnion : ∀ value, M.mem value W →
      ∃ code, M.mem code W ∧ M.IsUnionOf code value)
    (rootTailDefault : Rd_entry_d rootDefault tailDefault e)
    (tailRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω stageCode X tailDefault tailCodeSet tailTupleSpace
      hullTable hullDomain hullGraph)
    (tailFunctional : ∀ {t a i s y z}, M.mem t hullTable → KPair_d M t a i →
      Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω stageCode X tailDefault a i s y →
      Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω stageCode X tailDefault a i s z → y = z)
    (hωX : M.mem ω X)
    (pair : ∀ a b, M.mem a X → M.mem b X →
      ∃ code, M.mem code X ∧ Pair_d M code a b)
    (union : ∀ value, M.mem value X →
      ∃ code, M.mem code X ∧ M.IsUnionOf code value) :
    False := by
  have sourceDef := stageDefOfRootDef defκ
  obtain_dep ⟨rootSeedImage, seedRoot, seedImage, seedStage⟩ :=
    js_local_core_old_root_low_ordinal_seed_evidence_l Z maps start terminalMap
      rootRow rootModel rootTransitive tipRow tipModel
      stageRow stageModel stageTransitive terminalCritical tailFixed tailStays
  exact js_local_core_weasel_old_root_thick_graph_commutation_contradiction_l Z
    (auxiliary := auxiliary) (degreesTable := degreesTable)
    (exchangeTable := exchangeTable) (lambdaTable := lambdaTable)
    (ℓ := ℓ) (F := F) (κImage := κImage)
    maps start terminalMap rootRow rootModel rootTransitive tipRow tipModel
    tipTransitive stageRow stageModel stageTransitive terminalCritical tailFixed
    rootSeedImage seedRoot rootRule hωW rootPair rootUnion rootTailDefault tailRule
    tailFunctional hωX pair union seedImage seedStage sourceDef sourceSeedMem
    targetSeedMem

/-- The same produced seed evidence feeds the existing first-length consumer.
    This is the non-contradictory use of the producer needed by the Claim's
    extender-length obligation; the source hull remains internal to that
    consumer. -/
theoremₛ js_local_core_old_root_first_length_ge_seed_l
    {ω zero one β treeTable modelTable mapTable extenderTable auxiliary
      degreesTable exchangeTable lambdaTable collapseTable terminalNode f
      rootCode W R tipCode Y S s i p e h κ ℓ F κImage image stageCode X P
      rootDefault rootCodes rootParams rootDomain rootRuleGraph
      tailDefault tailCodeSet tailTupleSpace hullTable hullDomain hullGraph
      sourceAllowed targetAllowed allowed α : M.Domain}
    (tree : Js_phalanx_tables_d Z one β treeTable modelTable mapTable extenderTable
      auxiliary degreesTable exchangeTable lambdaTable collapseTable)
    (maps : Js_phalanx_actual_maps_d Z ω one treeTable modelTable mapTable collapseTable)
    (start : Js_cover_branch_start_d one β treeTable mapTable extenderTable zero
      terminalNode s i p e h)
    (terminalMap : It_map_d mapTable zero terminalNode f)
    (rootRow : Rd_entry_d zero rootCode modelTable)
    (rootModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) rootCode W R) (rootTransitive : M.TransitiveSet W)
    (tipRow : Rd_entry_d terminalNode tipCode modelTable)
    (tipModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) tipCode Y S) (tipTransitive : M.TransitiveSet Y)
    (stageRow : Rd_entry_d s stageCode modelTable)
    (stageModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) stageCode X P) (stageTransitive : M.TransitiveSet X)
    (payload : It_payload_d p κ ℓ F)
    (firstCritical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W e κ κImage)
    (terminalCritical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W f κ image)
    (tailFixed : Rd_entry_d κ κ h)
    (tailStays : ∀ x, M.mem x κ → Rd_entry_d x x h)
    (sourceSeedMem : M.mem κ sourceAllowed)
    (targetSeedMem : M.mem κ targetAllowed)
    (rootRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω rootCode W rootDefault rootCodes rootParams
      hullTable rootDomain rootRuleGraph)
    (hωW : M.mem ω W)
    (rootPair : ∀ a b, M.mem a W → M.mem b W →
      ∃ code, M.mem code W ∧ Pair_d M code a b)
    (rootUnion : ∀ value, M.mem value W →
      ∃ code, M.mem code W ∧ M.IsUnionOf code value)
    (rootTailDefault : Rd_entry_d rootDefault tailDefault e)
    (tailRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω stageCode X tailDefault tailCodeSet tailTupleSpace
      hullTable hullDomain hullGraph)
    (tailFunctional : ∀ {t a i s y z}, M.mem t hullTable → KPair_d M t a i →
      Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω stageCode X tailDefault a i s y →
      Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω stageCode X tailDefault a i s z → y = z)
    (hωX : M.mem ω X)
    (pair : ∀ a b, M.mem a X → M.mem b X →
      ∃ code, M.mem code X ∧ Pair_d M code a b)
    (union : ∀ value, M.mem value X →
      ∃ code, M.mem code X ∧ M.IsUnionOf code value)
    (oα : M.IsOrdinal α) (oℓ : M.IsOrdinal ℓ)
    (defκ : Js_thick_def_member_d (kp_pair_l (ZF.modelsKP Z)) ω W hullTable hullGraph allowed κ)
    (stageDefOfRootDef : Js_thick_def_member_d (kp_pair_l (ZF.modelsKP Z)) ω W hullTable hullGraph allowed κ →
      M.mem ℓ α →
      Js_thick_def_member_d (kp_pair_l (ZF.modelsKP Z)) ω X hullTable hullGraph sourceAllowed κ) :
    α = ℓ ∨ M.mem α ℓ := by
  obtain_dep ⟨rootSeedImage, seedRoot, seedImage, seedStage⟩ :=
    js_local_core_old_root_low_ordinal_seed_evidence_l Z maps start terminalMap
      rootRow rootModel rootTransitive tipRow tipModel
      stageRow stageModel stageTransitive terminalCritical tailFixed tailStays
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oα oℓ with same | below | short
  · exact Or.inl same
  · exact Or.inr below
  · exact (js_local_core_weasel_old_root_thick_graph_commutation_contradiction_l Z
      (auxiliary := auxiliary) (degreesTable := degreesTable)
      (exchangeTable := exchangeTable) (lambdaTable := lambdaTable)
      (ℓ := ℓ) (F := F) (κImage := κImage)
      maps start terminalMap rootRow rootModel rootTransitive tipRow tipModel
      tipTransitive stageRow stageModel stageTransitive terminalCritical tailFixed
      rootSeedImage seedRoot rootRule hωW rootPair rootUnion rootTailDefault tailRule
      tailFunctional hωX pair union seedImage seedStage (stageDefOfRootDef defκ short)
      sourceSeedMem targetSeedMem).elim

/-- The indexed first-divergence route.  The selected native application
    produces the exact-or-short length case and a concrete support row.  The
    row-to-`Def` readback remains explicit; all seed evidence is produced from
    the same low ordinal `κ`, and the consumer constructs the source hull. -/
theoremₛ js_local_core_old_root_indexed_predecessor_obstruction_l
    {ω zero one β treeTable modelTable mapTable extenderTable auxiliary
      degreesTable exchangeTable lambdaTable collapseTable terminalNode f
      rootCode W R tipCode Y S stageCode X P κ κImage image α
      rootDefault rootCodes rootParams rootDomain rootRuleGraph
      tailDefault tailCodeSet tailTupleSpace hullTable hullDomain hullGraph
      allowed sourceAllowed targetAllowed : M.Domain}
    (selected : Js_local_core_right_indexed_length_witness_d ω κ α)
    (maps : Js_phalanx_actual_maps_d Z ω one treeTable modelTable mapTable collapseTable)
    (start : Js_cover_branch_start_d one β treeTable mapTable extenderTable zero
      terminalNode selected.base.stage selected.base.moveIndex selected.base.operation
      selected.base.firstMap selected.base.tailMap)
    (terminalMap : It_map_d mapTable zero terminalNode f)
    (rootRow : Rd_entry_d zero rootCode modelTable)
    (rootModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) rootCode W R) (rootTransitive : M.TransitiveSet W)
    (tipRow : Rd_entry_d terminalNode tipCode modelTable)
    (tipModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) tipCode Y S) (tipTransitive : M.TransitiveSet Y)
    (stageRow : Rd_entry_d selected.base.stage stageCode modelTable)
    (stageModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) stageCode X P) (stageTransitive : M.TransitiveSet X)
    (_firstCritical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W selected.base.firstMap κ κImage)
    (terminalCritical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W f κ image)
    (tailFixed : Rd_entry_d κ κ selected.base.tailMap)
    (tailStays : ∀ x, M.mem x κ → Rd_entry_d x x selected.base.tailMap)
    (defκ : Js_thick_def_member_d (kp_pair_l (ZF.modelsKP Z)) ω W hullTable hullGraph allowed κ)
    (sourceRowDefOfRootDef :
      Js_thick_def_member_d (kp_pair_l (ZF.modelsKP Z)) ω W hullTable hullGraph allowed κ →
      It_payload_d selected.base.operation κ selected.base.length selected.base.extender →
      Rd_triple_d selected.base.row selected.base.index κ selected.base.full →
      ∀ v U, Rd_entry_d v U selected.base.extender →
        (selected.base.length = α ∨ M.mem selected.base.length α) →
        Js_thick_def_member_d (kp_pair_l (ZF.modelsKP Z)) ω X hullTable hullGraph sourceAllowed κ)
    (sourceSeedMem : M.mem κ sourceAllowed)
    (targetSeedMem : M.mem κ targetAllowed)
    (rootRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω rootCode W rootDefault rootCodes rootParams
      hullTable rootDomain rootRuleGraph)
    (hωW : M.mem ω W)
    (rootPair : ∀ a b, M.mem a W → M.mem b W →
      ∃ code, M.mem code W ∧ Pair_d M code a b)
    (rootUnion : ∀ value, M.mem value W →
      ∃ code, M.mem code W ∧ M.IsUnionOf code value)
    (rootTailDefault : Rd_entry_d rootDefault tailDefault selected.base.firstMap)
    (tailRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω stageCode X tailDefault tailCodeSet tailTupleSpace
      hullTable hullDomain hullGraph)
    (tailFunctional : ∀ {t a i s y z}, M.mem t hullTable → KPair_d M t a i →
      Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω stageCode X tailDefault a i s y →
      Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω stageCode X tailDefault a i s z → y = z)
    (hωX : M.mem ω X)
    (pair : ∀ a b, M.mem a X → M.mem b X →
      ∃ code, M.mem code X ∧ Pair_d M code a b)
    (union : ∀ value, M.mem value X →
      ∃ code, M.mem code X ∧ M.IsUnionOf code value) :
    False := by
  have lengthCase := selected.length_case_l
  have fullRow := selected.full_row_l
  have sourceDef : Js_thick_def_member_d (kp_pair_l (ZF.modelsKP Z)) ω X hullTable hullGraph sourceAllowed κ := by
    obtain_dep ⟨n, v, U, hn, hv, hfull⟩ := fullRow
    rcases lengthCase with ⟨lengthEq, graphEq⟩ | short
    · have atCut : selected.base.length = α := lengthEq.trans selected.base.index_eq
      exact sourceRowDefOfRootDef defκ selected.base.payload selected.base.tag v U
        (graphEq.symm ▸ hfull) (Or.inl atCut)
    · have proper := (selected.base.short short).2
      have applied := (proper v U).mpr ⟨⟨n, hn, hv⟩, hfull⟩
      exact sourceRowDefOfRootDef defκ selected.base.payload selected.base.tag v U
        applied (Or.inr short)
  obtain_dep ⟨rootSeedImage, seedRoot, seedImage, seedStage⟩ :=
    js_local_core_old_root_low_ordinal_seed_evidence_l Z maps start terminalMap
      rootRow rootModel rootTransitive tipRow tipModel
      stageRow stageModel stageTransitive terminalCritical tailFixed tailStays
  exact js_local_core_weasel_old_root_thick_graph_commutation_contradiction_l Z
    (auxiliary := auxiliary) (degreesTable := degreesTable)
    (exchangeTable := exchangeTable) (lambdaTable := lambdaTable)
    (ℓ := selected.base.length) (F := selected.base.extender) (κImage := κImage)
    maps start terminalMap rootRow rootModel rootTransitive tipRow tipModel
    tipTransitive stageRow stageModel stageTransitive terminalCritical tailFixed
    rootSeedImage seedRoot rootRule hωW rootPair rootUnion rootTailDefault tailRule
    tailFunctional hωX pair union seedImage seedStage sourceDef sourceSeedMem
    targetSeedMem

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

import Conjectures.YesMetaSetTheory.JensenSteelPassiveLimitTerminalEdges.LocalCoreOldRootInternalReflectedGraph
import Conjectures.YesMetaSetTheory.JensenSteelCoveringOwnerAndPrefixArchives.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreOldRootOwnerDomainFromOriginalTrace
import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement.LocalCoreOldRootSelectedTailReflection


/-!
# Old-root reflection rows from the original terminal graph

The first-leg rows and the reflected tail rows are composed on the original
branch square.  The resulting terminal rows are the precise input needed by
the existing finitary-hull range theorem, so the reflection-hull range is
produced rather than assumed.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- Compose the original first-leg rows with the actual reflected terminal
    rows on the original branch square.  The finite closure inputs are used
    only to transport finite Skolem tuples through the two elementary legs. -/
theoremₛ js_old_root_terminal_graph_reflection_rows_l
    {ω rootCode stageCode tipCode W R X P Y S e f h
      rootDefault tailDefault rootCodes tailCodes rootParams tailParams
      rootDomain tailDomain rootRuleGraph hullGraph reflectedGraph hullTable : M.Domain}
    (hω : M.IsOmega ω)
    (rootTransitive : M.TransitiveSet W)
    (stageTransitive : M.TransitiveSet X)
    (tipTransitive : M.TransitiveSet Y)
    (rootModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) rootCode W R)
    (stageModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) stageCode X P)
    (tipModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) tipCode Y S)
    (firstArrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω rootCode stageCode W X e)
    (tailArrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω stageCode tipCode X Y h)
    (rootRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω rootCode W rootDefault rootCodes rootParams
      hullTable rootDomain rootRuleGraph)
    (tailRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω stageCode X tailDefault tailCodes tailParams
      hullTable tailDomain hullGraph)
    (rootTailDefault : Rd_entry_d rootDefault tailDefault e)
    (tailFunctional : ∀ {t a i s y z}, M.mem t hullTable → KPair_d M t a i →
      Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω stageCode X tailDefault a i s y →
      Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω stageCode X tailDefault a i s z → y = z)
    (hωW : M.mem ω W) (hωX : M.mem ω X)
    (rootPair : ∀ a b, M.mem a W → M.mem b W →
      ∃ code, M.mem code W ∧ Pair_d M code a b)
    (rootUnion : ∀ value, M.mem value W →
      ∃ code, M.mem code W ∧ M.IsUnionOf code value)
    (stagePair : ∀ a b, M.mem a X → M.mem b X →
      ∃ code, M.mem code X ∧ Pair_d M code a b)
    (stageUnion : ∀ value, M.mem value X →
      ∃ code, M.mem code X ∧ M.IsUnionOf code value)
    (branch : It_comp_d e h f)
    (tailRows : Js_hull_rows_d (kp_pair_l (ZF.modelsKP Z)) ω X Y hullTable hullGraph reflectedGraph h) :
    Js_hull_rows_d (kp_pair_l (ZF.modelsKP Z)) ω W Y hullTable rootRuleGraph reflectedGraph f := by
  have firstRows : Js_hull_rows_d (kp_pair_l (ZF.modelsKP Z)) ω W X hullTable rootRuleGraph hullGraph e :=
    js_old_root_first_leg_rows_l Z hω rootModel stageModel firstArrow
      rootRule tailRule rootTailDefault tailFunctional
  have rootTailRows : Js_hull_rows_on_d (kp_pair_l (ZF.modelsKP Z)) ω W X hullTable rootRuleGraph hullGraph
      e W X := by
    intro n t s s' p x y hn ht hs hs' align hp px xy
    exact firstRows hn ht hs hs' align hp px xy
  have tailRowsOn : Js_hull_rows_on_d (kp_pair_l (ZF.modelsKP Z)) ω X Y hullTable hullGraph reflectedGraph
      h X Y := by
    intro n t s s' p x y hn ht hs hs' align hp px xy
    exact tailRows hn ht hs hs' align hp px xy
  obtain_dep ⟨rootFiniteMem, _, rootValueBound⟩ :=
    js_skolem_finite_source_inputs_of_pair_union_l Z hω rootTransitive
      rootPair rootUnion hωW rootRule
  obtain_dep ⟨stageFiniteMem, _, stageValueBound⟩ :=
    js_skolem_finite_source_inputs_of_pair_union_l Z hω stageTransitive
      stagePair stageUnion hωX tailRule
  have rootRowsOn : Js_hull_rows_on_d (kp_pair_l (ZF.modelsKP Z)) ω W Y hullTable rootRuleGraph reflectedGraph
      f W Y :=
    js_old_root_hull_rows_on_of_branch_rows_l Z hω
      rootTransitive stageTransitive tipTransitive rootModel stageModel tipModel
      firstArrow tailArrow hωW hωX
      rootFiniteMem rootValueBound stageFiniteMem stageValueBound
      (fun _ h => h) branch rootTailRows tailRowsOn
  intro n t s s' p x y hn ht hs hs' align hp px xy
  exact rootRowsOn hn ht hs hs' align hp px xy

/-- The original terminal graph closes the old-root contradiction once its
    reflected rows are composed with the first leg.  The existing reflected
    table consumer turns these terminal rows into the finitary-hull range
    proof; no reflection-hull range or terminal-row omission is an input. -/
theoremₛ js_local_core_weasel_old_root_terminal_graph_contradiction_l
    {ω zero one β treeTable modelTable mapTable extenderTable auxiliary
      degreesTable exchangeTable lambdaTable collapseTable terminalNode f
      rootCode W R tipCode Y S s i p e h κ ℓ F κImage image stageCode X P
      seed targetSeed rootDefault rootCodes rootParams rootDomain rootRuleGraph
      tailDefault tailCodeSet tailTupleSpace hullTable hullDomain hullSeq hullGraph
      sourceAllowed targetAllowed : M.Domain}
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
    (terminalCritical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W f κ image)
    (tailFixed : Rd_entry_d κ κ h)
    (rootSeedImage : Ev_image_d (kp_pair_l (ZF.modelsKP Z)) f seed targetSeed)
    (seedRoot : M.MemberSubset seed W)
    (rootRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω rootCode W rootDefault rootCodes rootParams
      hullTable rootDomain rootRuleGraph)
    (rootTailDefault : Rd_entry_d rootDefault tailDefault e)
    (tailFunctional : ∀ {t a i s y z}, M.mem t hullTable → KPair_d M t a i →
      Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω stageCode X tailDefault a i s y →
      Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω stageCode X tailDefault a i s z → y = z)
    (tailRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω stageCode X tailDefault tailCodeSet tailTupleSpace
      hullTable hullDomain hullGraph)
    (hωW : M.mem ω W) (hωX : M.mem ω X)
    (rootPair : ∀ a b, M.mem a W → M.mem b W →
      ∃ code, M.mem code W ∧ Pair_d M code a b)
    (rootUnion : ∀ value, M.mem value W →
      ∃ code, M.mem code W ∧ M.IsUnionOf code value)
    (pair : ∀ a b, M.mem a X → M.mem b X →
      ∃ code, M.mem code X ∧ Pair_d M code a b)
    (union : ∀ value, M.mem value X →
      ∃ code, M.mem code X ∧ M.IsUnionOf code value)
    (seedImage : Ev_image_d (kp_pair_l (ZF.modelsKP Z)) h seed targetSeed)
    (seedStage : M.MemberSubset seed X)
    (sourceDef : Js_thick_def_member_d (kp_pair_l (ZF.modelsKP Z)) ω X hullTable hullGraph sourceAllowed κ)
    (sourceSeedMem : M.mem seed sourceAllowed)
    (targetSeedMem : M.mem targetSeed targetAllowed) :
    False := by
  obtain_dep ⟨_, reflectedGraph, _, tailRows, _, rootContra⟩ :=
    js_local_core_weasel_old_root_internal_reflected_graph_contradiction_l Z
      (auxiliary := auxiliary) (degreesTable := degreesTable)
      (exchangeTable := exchangeTable) (lambdaTable := lambdaTable)
      (ℓ := ℓ) (F := F) (κImage := κImage) (hullSeq := hullSeq)
      (rootHullGraph := rootRuleGraph) (rootHullSeq := rootParams)
      maps start terminalMap
      rootRow rootModel rootTransitive tipRow tipModel tipTransitive
      stageRow stageModel stageTransitive terminalCritical tailFixed
      rootSeedImage seedRoot rootRule.graph rootRule.params rootRule.domain
      tailRule hωX pair union seedImage seedStage sourceDef sourceSeedMem
      targetSeedMem
  have firstArrow := maps.typed zero s e rootCode W R stageCode X P
    start.first_map rootRow stageRow rootModel.1 stageModel.1
  have tailArrow := maps.typed s terminalNode h stageCode X P tipCode Y S
    start.tail_map stageRow tipRow stageModel.1 tipModel.1
  have rootArrow := maps.typed zero terminalNode f rootCode W R tipCode Y S
    terminalMap rootRow tipRow rootModel.1 tipModel.1
  have commute := maps.commute zero s terminalNode e h f
    start.first_map start.tail_map terminalMap
  have branch : It_comp_d e h f := by
    refine ⟨rootArrow.1.1.1.1, fun x z => ⟨?_, ?_⟩⟩
    · intro xz
      obtain_dep ⟨y, hy, xy⟩ := firstArrow.1.1.2.2 x
        (rootArrow.1.1.input_mem_of_pairMember xz)
      obtain_dep ⟨z', _, yz⟩ := tailArrow.1.1.2.2 y hy
      have same := rootArrow.1.1.1.2 x z' z (commute x y z' xy yz) xz
      exact ⟨y, xy, same ▸ yz⟩
    · rintro ⟨y, xy, yz⟩
      exact commute x y z xy yz
  have rootRows : Js_hull_rows_d (kp_pair_l (ZF.modelsKP Z)) ω W Y hullTable rootRuleGraph reflectedGraph f :=
    js_old_root_terminal_graph_reflection_rows_l Z maps.omega
    rootTransitive stageTransitive tipTransitive rootModel stageModel tipModel
    firstArrow tailArrow rootRule tailRule rootTailDefault tailFunctional
    hωW hωX rootPair rootUnion pair union branch tailRows
  exact rootContra rootRows

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

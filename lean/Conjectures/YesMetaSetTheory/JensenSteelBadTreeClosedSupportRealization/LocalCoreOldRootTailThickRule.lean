import Conjectures.YesMetaSetTheory.JensenSteelBadTreeClosedSupportRealization.LocalCoreOldRootSelectedTailReflection

/-! # Lemma 6.1：受限尾图与 actual reflected thick rule 的逐行识别

首腿仍使用 Round 66 的实际受限 `stageGraph`，不把其参数空间扩大。有限码
读回把该定义域嵌入尾规则的定义域，规范目标见证函数性把同一行图的值送入
尾 Skolem 图。随后尾腿的受限反射图逐行进入完整反射厚规则，原有 common-root
分支矛盾在同一支持上闭合。 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- The restricted first-leg graph has the same rows as the actual tail rule
    on its own finite-code domain.  Those rows reflect into the full reflected
    thick rule, so the Round 66 restricted branch rows feed the original
    common-root contradiction without enlarging the parameter domain. -/
theoremₛ js_local_core_weasel_old_root_tail_thick_rule_contradiction_l
    {ω zero one β treeTable modelTable mapTable extenderTable auxiliary
      degreesTable exchangeTable lambdaTable collapseTable terminalNode f
      rootCode W R tipCode Y S s i p e h κ ℓ F κImage image stageCode X P
      seed targetSeed rootDefault rootCodes rootParams rootDomain rootRuleGraph
      tailDefault tailCodeSet tailTupleSpace hullTable hullDomain hullGraph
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
    (seedImage : Ev_image_d (kp_pair_l (ZF.modelsKP Z)) h seed targetSeed)
    (seedStage : M.MemberSubset seed X)
    (sourceDef : Js_thick_def_member_d (kp_pair_l (ZF.modelsKP Z)) ω X hullTable hullGraph sourceAllowed κ)
    (sourceSeedMem : M.mem seed sourceAllowed)
    (targetSeedMem : M.mem targetSeed targetAllowed) :
    False := by
  obtain_dep ⟨_, reflectedGraph, _, _, fullRowMem, rootContra⟩ :=
    js_local_core_weasel_old_root_internal_reflected_graph_contradiction_l Z
      (auxiliary := auxiliary) (degreesTable := degreesTable) (exchangeTable := exchangeTable)
      (lambdaTable := lambdaTable) (ℓ := ℓ) (F := F) (κImage := κImage)
      (rootHullGraph := rootRuleGraph) (rootHullSeq := rootParams)
      (hullSeq := tailTupleSpace)
      maps start terminalMap
      rootRow rootModel rootTransitive tipRow tipModel tipTransitive stageRow stageModel
      stageTransitive terminalCritical tailFixed rootSeedImage seedRoot
      rootRule.graph rootRule.params rootRule.domain tailRule hωX pair union
      seedImage seedStage sourceDef sourceSeedMem targetSeedMem
  have tailArrow := maps.typed s terminalNode h stageCode X P tipCode Y S
    start.tail_map stageRow tipRow stageModel.1 tipModel.1
  have firstArrow := maps.typed zero s e rootCode W R stageCode X P
    start.first_map rootRow stageRow rootModel.1 stageModel.1
  have rootArrow := maps.typed zero terminalNode f rootCode W R tipCode Y S
    terminalMap rootRow tipRow rootModel.1 tipModel.1
  have commute := maps.commute zero s terminalNode e h f
    start.first_map start.tail_map terminalMap
  have branch : It_comp_d e h f := by
    refine ⟨rootArrow.1.1.1.1, fun x z => ⟨?_, ?_⟩⟩
    · intro xz
      obtain_dep ⟨y, hy, xy⟩ := firstArrow.1.1.2.2 x (rootArrow.1.1.input_mem_of_pairMember xz)
      obtain_dep ⟨z', _, yz⟩ := tailArrow.1.1.2.2 y hy
      have same := rootArrow.1.1.1.2 x z' z (commute x y z' xy yz) xz
      exact ⟨y, xy, same ▸ yz⟩
    · rintro ⟨y, xy, yz⟩
      exact commute x y z xy yz
  obtain_dep ⟨rootFiniteMem, _, rootValueBound⟩ :=
    js_skolem_finite_source_inputs_of_pair_union_l Z maps.omega rootTransitive
      rootPair rootUnion hωW rootRule
  obtain_dep ⟨stageFiniteMem, _, stageValueBound⟩ :=
    js_skolem_finite_source_inputs_of_pair_union_l Z maps.omega stageTransitive
      pair union hωX tailRule
  have rootRuleFixed := js_skolem_rule_fixed_of_syntax_pair_union_l Z maps.omega
    rootTransitive stageTransitive rootModel stageModel firstArrow rootRule
    hωW rootPair rootUnion
  obtain_dep ⟨_, stageParams, stageDomain, stageGraph,
      _, paramsImage, stageDomainSpec, stageGraphFn,
      stageRowMem, rootTailRows⟩ :=
    js_old_root_first_selected_reflected_rows_l Z maps.omega
      rootTransitive stageTransitive rootModel stageModel firstArrow rootRule
      hωW rootPair rootUnion
  have finiteImage {n tuple tuple' : M.Domain} (hn : M.mem n ω)
      (htuple : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) tuple n W)
      (htuple' : Rd_entry_d tuple tuple' e) :
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) tuple' n X := by
    obtain_dep ⟨bound, hbound, hfn⟩ := rootValueBound hn htuple
    obtain_dep ⟨bound', hbound', hboundImage⟩ := firstArrow.1.1.2.2 bound hbound
    have moved := (firstArrow.function_l Z maps.omega rootTransitive stageTransitive
      rootModel stageModel
      (firstArrow.natural_l Z maps.omega rootTransitive stageTransitive rootModel stageModel
        hωW n hn) hboundImage htuple').mp hfn
    exact (fn0_function_l (ZF.modelsKP Z) moved).mono_target_l (kp_pair_l (ZF.modelsKP Z)) (stageTransitive bound' hbound')
  have reflectedFinite : ∀ tuple', M.mem tuple' stageParams →
      ∃ n, M.mem n ω ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) tuple' n X := by
    intro tuple' htuple'
    obtain_dep ⟨tuple, htuple, htupleImage⟩ := (paramsImage tuple').mp htuple'
    obtain_dep ⟨n, hn, hfn⟩ := (rootRule.params tuple).mp htuple
    exact ⟨n, hn, finiteImage hn hfn htupleImage⟩
  have stageDomainSubset : M.MemberSubset stageDomain hullDomain := by
    intro code hcode
    obtain_dep ⟨label, hlabel, tuple', htuple', hcodePair⟩ :=
      (stageDomainSpec code).mp hcode
    obtain_dep ⟨n, hn, hfn⟩ := reflectedFinite tuple' htuple'
    exact (tailRule.domain code).mpr
      ⟨label, hlabel, tuple', (tailRule.params tuple').mpr ⟨n, hn, hfn⟩, hcodePair⟩
  have rootTailRowsCanonical :
      Js_hull_rows_on_d (kp_pair_l (ZF.modelsKP Z)) ω W X hullTable rootRuleGraph hullGraph e W X :=
    js_skolem_hull_rows_on_canonical_labels_unique_existence_l Z maps.omega
      rootModel stageModel firstArrow rootRule tailRule
      (Selected := hullTable) (A := W) (fun _ hlabel => hlabel)
      (fun _ hvalue => hvalue) rootTailDefault tailFunctional
  have stageRowsToTail : ∀ code value,
      M.PairMember (kp_pair_l (ZF.modelsKP Z)) code value stageGraph → M.PairMember (kp_pair_l (ZF.modelsKP Z)) code value hullGraph := by
    intro code value hrow
    obtain_dep ⟨rootCode, rootValue, hrootCode, hrootValue, hrootRow,
        hrootCodeImage, hrootValueImage⟩ := (stageRowMem code value).mp hrow
    obtain_dep ⟨label, hlabel, tuple, htuple, hrootCodePair⟩ :=
      (rootRule.domain rootCode).mp hrootCode
    obtain_dep ⟨n, hn, hfn⟩ := (rootRule.params tuple).mp htuple
    have htupleW := rootFiniteMem hn hfn
    obtain_dep ⟨tuple', _, htupleImage⟩ := firstArrow.1.1.2.2 tuple htupleW
    have htuple'Fn := finiteImage hn hfn htupleImage
    have align : ∀ index letter target, M.PairMember (kp_pair_l (ZF.modelsKP Z)) index letter tuple →
        Rd_entry_d letter target e → M.PairMember (kp_pair_l (ZF.modelsKP Z)) index target tuple' := by
      intro index letter target hindexLetter hletterTarget
      have hindexω := maps.omega.transitive (ZF.modelsKP Z) n hn index
        (hfn.input_mem_of_pairMember hindexLetter)
      obtain_dep ⟨letter', _, hletterImage⟩ := firstArrow.1.1.2.2 letter
        (hfn.output_mem_of_pairMember hindexLetter)
      have moved := (firstArrow.entry_l Z maps.omega rootTransitive stageTransitive
        rootModel stageModel
        (firstArrow.natural_l Z maps.omega rootTransitive stageTransitive rootModel stageModel
          hωW index hindexω) hletterImage htupleImage).mp hindexLetter
      have same : letter' = target :=
        firstArrow.1.1.1.2 letter letter' target hletterImage hletterTarget
      exact same ▸ moved
    obtain_dep ⟨targetCode, htargetCode, htargetRow⟩ :=
      rootTailRowsCanonical hn hlabel hfn htuple'Fn align hrootCodePair hrootRow hrootValueImage
    have codePair : (kp_pair_l (ZF.modelsKP Z)).Codes code label tuple' :=
      (firstArrow.kpair_l Z maps.omega rootTransitive stageTransitive rootModel stageModel
        hrootCodeImage (rootRuleFixed label hlabel) htupleImage).mp hrootCodePair
    have sameCode : targetCode = code := (kp_pair_l (ZF.modelsKP Z)).unique htargetCode codePair
    exact sameCode ▸ htargetRow
  obtain_dep ⟨_, tipGraph, _, _, tipRowMem, tailRows⟩ :=
    js_old_root_selected_reflected_tail_rows_l Z maps.omega
      stageTransitive tipTransitive stageModel tipModel tailArrow tailRule
      hωX pair union stageDomainSpec stageGraphFn reflectedFinite
  have rootRowsRestricted :
      Js_hull_rows_on_d (kp_pair_l (ZF.modelsKP Z)) ω W Y hullTable rootRuleGraph tipGraph f W Y :=
    js_old_root_hull_rows_on_of_branch_rows_l Z maps.omega
      rootTransitive stageTransitive tipTransitive rootModel stageModel tipModel
      firstArrow tailArrow hωW hωX
      rootFiniteMem rootValueBound stageFiniteMem stageValueBound
      (fun _ hvalue => hvalue) branch rootTailRows tailRows
  have tipRowsToReflected : ∀ code value,
      M.PairMember (kp_pair_l (ZF.modelsKP Z)) code value tipGraph → M.PairMember (kp_pair_l (ZF.modelsKP Z)) code value reflectedGraph := by
    intro code value hrow
    obtain_dep ⟨sourceCode, sourceValue, hsourceCode, hsourceValue,
        hsourceRow, hsourceCodeImage, hsourceValueImage⟩ :=
      (tipRowMem code value).mp hrow
    exact (fullRowMem code value).mpr
      ⟨sourceCode, sourceValue, stageDomainSubset sourceCode hsourceCode, hsourceValue,
        stageRowsToTail sourceCode sourceValue hsourceRow,
        hsourceCodeImage, hsourceValueImage⟩
  have rootRows : Js_hull_rows_d (kp_pair_l (ZF.modelsKP Z)) ω W Y hullTable rootRuleGraph reflectedGraph f := by
    intro n label tuple tuple' code value target hn hlabel htuple htuple' align
      hcode hrow himage
    obtain_dep ⟨targetCode, htargetCode, htargetRow⟩ :=
      rootRowsRestricted hn hlabel htuple htuple' align hcode hrow himage
    exact ⟨targetCode, htargetCode, tipRowsToReflected targetCode target htargetRow⟩
  exact rootContra rootRows

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

import Conjectures.YesMetaSetTheory.JensenSteelPassiveLimitTerminalEdges.LocalCoreOldRootThickGraphCommutation
import Conjectures.YesMetaSetTheory.JensenSteelShortSourceUltrapowerHeight.LocalCoreSkolemSelectedCanonicalInput

/-! # Old-root rows from actual canonical-label inputs

The first branch leg is read through the same Jensen Skolem graph on the
shared canonical labels.  Actual bounded-minimum and reflected-row readbacks
produce the two canonical certificates used by the existing canonical-minimum
row theorem.  The resulting root-to-stage rows are composed with the actual
tail rows on the original branch square; no uniqueness of arbitrary Skolem
witnesses and no critical-point range premise are used. -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- Row-level branch composition.  The first-leg rows are supplied by the
canonical-label producer below rather than by arbitrary witness uniqueness. -/
theoremₛ js_old_root_hull_rows_on_of_branch_rows_l
    {ω rootCode stageCode tipCode W R X P Y S e f h
      rootHullGraph hullGraph reflectedGraph rootHull hullTable : M.Domain}
    (hω : M.IsOmega ω)
    (rootTransitive : M.TransitiveSet W)
    (stageTransitive : M.TransitiveSet X)
    (tipTransitive : M.TransitiveSet Y)
    (rootModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) rootCode W R)
    (stageModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) stageCode X P)
    (tipModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) tipCode Y S)
    (firstArrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω rootCode stageCode W X e)
    (tailArrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω stageCode tipCode X Y h)
    (hωW : M.mem ω W) (hωX : M.mem ω X)
    (rootFiniteMem : ∀ {n s}, M.mem n ω →
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n W → M.mem s W)
    (rootValueBound : ∀ {n s}, M.mem n ω →
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n W →
      ∃ A, M.mem A W ∧ Fn0_d n A s)
    (stageFiniteMem : ∀ {n s}, M.mem n ω →
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n X → M.mem s X)
    (stageValueBound : ∀ {n s}, M.mem n ω →
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n X →
      ∃ A, M.mem A X ∧ Fn0_d n A s)
    (rootHullSubset : M.MemberSubset rootHull W)
    (branch : It_comp_d e h f)
    (rootTailRows : Js_hull_rows_on_d (kp_pair_l (ZF.modelsKP Z)) ω W X hullTable rootHullGraph hullGraph
      e rootHull X)
    (tailRows : Js_hull_rows_on_d (kp_pair_l (ZF.modelsKP Z)) ω X Y hullTable hullGraph reflectedGraph
      h X Y) :
    Js_hull_rows_on_d (kp_pair_l (ZF.modelsKP Z)) ω W Y hullTable rootHullGraph reflectedGraph f rootHull Y := by
  intro n t s s' p x y hn ht hs hs' align hp px xy
  have hsW := hs.mono_target_l (kp_pair_l (ZF.modelsKP Z)) rootHullSubset
  obtain_dep ⟨sX, _, hsX⟩ := firstArrow.1.1.2.2 s (rootFiniteMem hn hsW)
  obtain_dep ⟨A, hA, hbound⟩ := rootValueBound hn hsW
  obtain_dep ⟨A', hA', hAA'⟩ := firstArrow.1.1.2.2 A hA
  have hsXFn : Fn0_d n A' sX :=
    (firstArrow.function_l Z hω rootTransitive stageTransitive rootModel stageModel
      (firstArrow.natural_l Z hω rootTransitive stageTransitive rootModel stageModel
        hωW n hn) hAA' hsX).mp hbound
  have hsXfun : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) sX n X :=
    (fn0_function_l (ZF.modelsKP Z) hsXFn).mono_target_l (kp_pair_l (ZF.modelsKP Z)) (stageTransitive A' hA')
  have alignX : ∀ j a b, M.PairMember (kp_pair_l (ZF.modelsKP Z)) j a s → Rd_entry_d a b e →
      M.PairMember (kp_pair_l (ZF.modelsKP Z)) j b sX := by
    intro j a b ja ab
    have hjω := hω.transitive (ZF.modelsKP Z) n hn j (hs.input_mem_of_pairMember ja)
    obtain_dep ⟨a', _, ha'⟩ := firstArrow.1.1.2.2 a
      (rootHullSubset a (hs.output_mem_of_pairMember ja))
    have moved := (firstArrow.entry_l Z hω rootTransitive stageTransitive rootModel stageModel
      (firstArrow.natural_l Z hω rootTransitive stageTransitive rootModel stageModel
        hωW j hjω) ha' hsX).mp ja
    have same : a' = b := firstArrow.1.1.1.2 a a' b ha' ab
    exact same ▸ moved
  obtain_dep ⟨xX, xxX, hxXy⟩ := (branch.2 x y).mp xy
  obtain_dep ⟨pX, hpX, hpXrow⟩ := rootTailRows hn ht hs hsXfun alignX hp px xxX
  obtain_dep ⟨sH, _, hsH⟩ := tailArrow.1.1.2.2 sX (stageFiniteMem hn hsXfun)
  obtain_dep ⟨B, hB, hboundX⟩ := stageValueBound hn hsXfun
  obtain_dep ⟨B', hB', hBB'⟩ := tailArrow.1.1.2.2 B hB
  have hsHFn : Fn0_d n B' sH :=
    (tailArrow.function_l Z hω stageTransitive tipTransitive stageModel tipModel
      (tailArrow.natural_l Z hω stageTransitive tipTransitive stageModel tipModel
        hωX n hn) hBB' hsH).mp hboundX
  have hsHfun : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) sH n Y :=
    (fn0_function_l (ZF.modelsKP Z) hsHFn).mono_target_l (kp_pair_l (ZF.modelsKP Z)) (tipTransitive B' hB')
  have alignH : ∀ j a b, M.PairMember (kp_pair_l (ZF.modelsKP Z)) j a sX → Rd_entry_d a b h →
      M.PairMember (kp_pair_l (ZF.modelsKP Z)) j b sH := by
    intro j a b ja ab
    have hjω := hω.transitive (ZF.modelsKP Z) n hn j (hsXfun.input_mem_of_pairMember ja)
    obtain_dep ⟨a', _, ha'⟩ := tailArrow.1.1.2.2 a (hsXfun.output_mem_of_pairMember ja)
    have moved := (tailArrow.entry_l Z hω stageTransitive tipTransitive stageModel tipModel
      (tailArrow.natural_l Z hω stageTransitive tipTransitive stageModel tipModel
        hωX j hjω) ha' hsH).mp ja
    have same : a' = b := tailArrow.1.1.1.2 a a' b ha' ab
    exact same ▸ moved
  obtain_dep ⟨q, hq, qy⟩ := tailRows hn ht hsXfun hsHfun alignH hpX hpXrow hxXy
  have sameTuple : sH = s' :=
    (fn0_of_function_l (ZF.modelsKP Z) hsHfun).ext_l Z.1
      (fn0_of_function_l (ZF.modelsKP Z) hs') (by
        intro i hi
        have hiω := hω.transitive (ZF.modelsKP Z) n hn i hi
        obtain_dep ⟨a, ha, ia⟩ := hs.2.2 i hi
        obtain_dep ⟨aX, _, haX⟩ := firstArrow.1.1.2.2 a
          (rootHullSubset a (hs.output_mem_of_pairMember ia))
        have iaX : M.PairMember (kp_pair_l (ZF.modelsKP Z)) i aX sX :=
          (firstArrow.entry_l Z hω rootTransitive stageTransitive rootModel stageModel
            (firstArrow.natural_l Z hω rootTransitive stageTransitive rootModel stageModel
              hωW i hiω) haX hsX).mp ia
        obtain_dep ⟨b, _, hb⟩ := tailArrow.1.1.2.2 aX (hsXfun.output_mem_of_pairMember iaX)
        have ib' := align i a b ia ((branch.2 a b).mpr ⟨aX, haX, hb⟩)
        have ibH := (tailArrow.entry_l Z hω stageTransitive tipTransitive stageModel tipModel
          (tailArrow.natural_l Z hω stageTransitive tipTransitive stageModel tipModel
            hωX i hiω) hb hsH).mp iaX
        exact ⟨b, ibH, ib'⟩)
  exact ⟨q, sameTuple ▸ hq, qy⟩

/-- Actual bounded-minimum and reflected-row readbacks give canonical root
rows on the shared label set.  This is the row-producing input consumed by
the old-root branch contradiction below. -/
theoremₛ js_old_root_canonical_rows_of_selected_input_l
    {ω rootCode stageCode W R X P e rootDefault tailDefault
      rootCodes tailCodes rootParams tailParams rootDomain tailDomain
      rootHullGraph hullGraph rootHull hullTable
      rootLevel stageLevel α β γ δ rootOrder stageOrder Cw : M.Domain}
    (hω : M.IsOmega ω) (hW : M.TransitiveSet W) (hX : M.TransitiveSet X)
    (rootModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) rootCode W R) (stageModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) stageCode X P)
    (firstArrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω rootCode stageCode W X e)
    (rootRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω rootCode W rootDefault rootCodes rootParams
      hullTable rootDomain rootHullGraph)
    (tailRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω stageCode X tailDefault tailCodes tailParams
      hullTable tailDomain hullGraph)
    (subA : M.MemberSubset rootHull W)
    (baseImage : Rd_entry_d rootDefault tailDefault e)
    (hωW : M.mem ω W)
    (pair : ∀ a b, M.mem a W → M.mem b W →
      ∃ code, M.mem code W ∧ Pair_d M code a b)
    (union : ∀ value, M.mem value W →
      ∃ code, M.mem code W ∧ M.IsUnionOf code value)
    (oa : M.IsOrdinal α) (sourceLevel : Ja_value_d rootLevel α W)
    (ob : M.IsOrdinal β) (targetLevel : Ja_value_d stageLevel β X)
    (og : M.IsOrdinal γ) (sourceOrder : Ra_order_value_d rootLevel γ W rootOrder)
    (od : M.IsOrdinal δ) (targetOrder : Ra_order_value_d stageLevel δ X stageOrder)
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) rootCode W rootLevel R)
    (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) stageCode X stageLevel P)
    (skolem : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) rootCode R stageCode P e sx.1 sy.1)
    (subCw : M.MemberSubset Cw W) (trCw : M.TransitiveSet Cw)
    (localize : ∀ {a i s w}, Js_early_skolem_witness_pack_d (ZF.modelsKP Z) rootLevel W
      rootDefault a i s w → M.mem w Cw)
    (sourceReadback : ∀ {t a i s p x n}, M.mem t hullTable → KPair_d M t a i →
      (kp_pair_l (ZF.modelsKP Z)).Codes p t s → M.PairMember (kp_pair_l (ZF.modelsKP Z)) p x rootHullGraph →
      Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω rootCode W rootDefault a i s x →
      M.mem n ω → M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n W →
      js_early_skolem_bounded_minimum_schema.toBinarySchema.denote
        (js_early_skolem_bounded_minimum_env rootLevel Cw rootOrder rootDefault a i) s x)
    (rowReadback : ∀ q y, M.PairMember (kp_pair_l (ZF.modelsKP Z)) q y hullGraph →
      ∃ p x, M.mem p rootDomain ∧ M.mem x W ∧
        M.PairMember (kp_pair_l (ZF.modelsKP Z)) p x rootHullGraph ∧ Rd_entry_d p q e ∧ Rd_entry_d x y e) :
    Js_hull_rows_on_d (kp_pair_l (ZF.modelsKP Z)) ω W X hullTable rootHullGraph hullGraph e rootHull X := by
  have sourceCertificate : ∀ {t a i s p x : M.Domain}, M.mem t hullTable →
      KPair_d M t a i → (kp_pair_l (ZF.modelsKP Z)).Codes p t s → M.PairMember (kp_pair_l (ZF.modelsKP Z)) p x rootHullGraph →
      Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω rootCode W rootDefault a i s x →
      Ra_sw_val_d (ZF.modelsKP Z) rootLevel W rootOrder rootDefault a i s x := by
    intro t a i s p x ht hti hp hpx witness
    exact js_skolem_source_canonical_of_bounded_minimum_readback_l Z rootRule
      subCw trCw (fun w => localize (a := a) (i := i) (s := s))
      hp hpx witness (fun _ hn hsn hw => sourceReadback ht hti hp hpx hw hn hsn)
  have valueBound {n s : M.Domain} (hn : M.mem n ω)
      (hs : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n W) :
      ∃ A, M.mem A W ∧ Fn0_d n A s :=
    (js_skolem_finite_source_inputs_of_pair_union_l Z hω hW pair union hωW rootRule).2.2 hn hs
  have labelImage := js_skolem_canonical_label_image_l Z hω hW hX
    rootModel stageModel firstArrow rootRule tailRule hωW pair union
  have ruleFixed : ∀ t, M.mem t hullTable → Rd_entry_d t t e := by
    intro t ht
    exact (labelImage.1 t t ht).mpr ⟨ht, rfl⟩
  have targetCertificate : ∀ {t a i s q z : M.Domain}, M.mem t hullTable →
      KPair_d M t a i → (kp_pair_l (ZF.modelsKP Z)).Codes q t s → M.PairMember (kp_pair_l (ZF.modelsKP Z)) q z hullGraph →
      Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω stageCode X tailDefault a i s z →
      Ra_sw_val_d (ZF.modelsKP Z) stageLevel X stageOrder tailDefault a i s z := by
    intro t a i s q z ht hti hq hz witness
    exact js_skolem_target_canonical_of_reflected_rows_l Z hω hW hX
      rootModel stageModel firstArrow rootRule tailRule
      (Selected := hullTable) (fun _ ht => ht) hωW baseImage valueBound ruleFixed
      oa sourceLevel ob targetLevel og sourceOrder od targetOrder sx sy skolem
      sourceCertificate rowReadback ht hti hq hz witness
  intro n t s s' p x y hn ht hs hs' align hp px xy
  exact js_skolem_hull_rows_on_canonical_minimum_l Z hω hW hX
    rootModel stageModel firstArrow rootRule tailRule
    (Selected := hullTable) (fun _ ht => ht) subA baseImage hωW pair union
    oa sourceLevel ob targetLevel og sourceOrder od targetOrder sx sy skolem
    sourceCertificate targetCertificate hn ht hs hs' align hp px xy

/-- The old-root contradiction with actual canonical-label readbacks in place
of the Round 63 arbitrary-witness functionality premise. -/
theoremₛ js_local_core_weasel_old_root_canonical_label_inputs_contradiction_l
    {ω zero one treeHeight treeTable modelTable mapTable extenderTable auxiliary
      degreesTable exchangeTable lambdaTable collapseTable terminalNode f
      rootCode W R tipCode Y S s i p e h κ ℓ F κImage image stageCode X P
      seed targetSeed rootDefault rootCodes rootParams rootDomain rootRuleGraph
      tailDefault tailCodeSet tailTupleSpace hullTable hullDomain hullGraph
      sourceAllowed targetAllowed rootLevel stageLevel α β γ δ rootOrder stageOrder
      Cw : M.Domain}
    (maps : Js_phalanx_actual_maps_d Z ω one treeTable modelTable mapTable collapseTable)
    (start : Js_cover_branch_start_d one treeHeight treeTable mapTable extenderTable zero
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
    (tailRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω stageCode X tailDefault tailCodeSet tailTupleSpace
      hullTable hullDomain hullGraph)
    (hωX : M.mem ω X)
    (pair : ∀ a b, M.mem a X → M.mem b X →
      ∃ code, M.mem code X ∧ Pair_d M code a b)
    (union : ∀ value, M.mem value X →
      ∃ code, M.mem code X ∧ M.IsUnionOf code value)
    (oa : M.IsOrdinal α) (sourceLevel : Ja_value_d rootLevel α W)
    (ob : M.IsOrdinal β) (targetLevel : Ja_value_d stageLevel β X)
    (og : M.IsOrdinal γ) (sourceOrder : Ra_order_value_d rootLevel γ W rootOrder)
    (od : M.IsOrdinal δ) (targetOrder : Ra_order_value_d stageLevel δ X stageOrder)
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) rootCode W rootLevel R)
    (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) stageCode X stageLevel P)
    (skolem : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) rootCode R stageCode P e sx.1 sy.1)
    (baseImage : Rd_entry_d rootDefault tailDefault e)
    (subCw : M.MemberSubset Cw W) (trCw : M.TransitiveSet Cw)
    (localize : ∀ {a i s w}, Js_early_skolem_witness_pack_d (ZF.modelsKP Z) rootLevel W
      rootDefault a i s w → M.mem w Cw)
    (sourceReadback : ∀ {t a i s p x n}, M.mem t hullTable → KPair_d M t a i →
      (kp_pair_l (ZF.modelsKP Z)).Codes p t s → M.PairMember (kp_pair_l (ZF.modelsKP Z)) p x rootRuleGraph →
      Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω rootCode W rootDefault a i s x →
      M.mem n ω → M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n W →
      js_early_skolem_bounded_minimum_schema.toBinarySchema.denote
        (js_early_skolem_bounded_minimum_env rootLevel Cw rootOrder rootDefault a i) s x)
    (rowReadback : ∀ q y, M.PairMember (kp_pair_l (ZF.modelsKP Z)) q y hullGraph →
      ∃ p x, M.mem p rootDomain ∧ M.mem x W ∧
        M.PairMember (kp_pair_l (ZF.modelsKP Z)) p x rootRuleGraph ∧ Rd_entry_d p q e ∧ Rd_entry_d x y e)
    (seedImage : Ev_image_d (kp_pair_l (ZF.modelsKP Z)) h seed targetSeed)
    (seedStage : M.MemberSubset seed X)
    (sourceDef : Js_thick_def_member_d (kp_pair_l (ZF.modelsKP Z)) ω X hullTable hullGraph sourceAllowed κ)
    (sourceSeedMem : M.mem seed sourceAllowed)
    (targetSeedMem : M.mem targetSeed targetAllowed) :
    False := by
  obtain_dep ⟨_, reflectedGraph, _, tailRows, _, rootContra⟩ :=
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
  obtain_dep ⟨finiteMem, _, valueBound⟩ :=
    js_skolem_finite_source_inputs_of_pair_union_l Z maps.omega stageTransitive
      pair union hωX tailRule
  have rootTailRows : Js_hull_rows_on_d (kp_pair_l (ZF.modelsKP Z)) ω W X hullTable rootRuleGraph hullGraph
      e W X :=
    js_old_root_canonical_rows_of_selected_input_l Z maps.omega
      rootTransitive stageTransitive rootModel stageModel firstArrow rootRule tailRule
      (fun _ h => h) baseImage hωW rootPair rootUnion
      oa sourceLevel ob targetLevel og sourceOrder od targetOrder sx sy skolem
      subCw trCw localize sourceReadback rowReadback
  have rootRows : Js_hull_rows_on_d (kp_pair_l (ZF.modelsKP Z)) ω W Y hullTable rootRuleGraph reflectedGraph f W Y :=
    js_old_root_hull_rows_on_of_branch_rows_l Z maps.omega
      rootTransitive stageTransitive tipTransitive rootModel stageModel tipModel
      firstArrow tailArrow hωW hωX
      rootFiniteMem rootValueBound finiteMem valueBound
      (fun _ h => h) branch rootTailRows tailRows
  exact rootContra (show Js_hull_rows_d (kp_pair_l (ZF.modelsKP Z)) ω W Y hullTable rootRuleGraph reflectedGraph f from rootRows)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

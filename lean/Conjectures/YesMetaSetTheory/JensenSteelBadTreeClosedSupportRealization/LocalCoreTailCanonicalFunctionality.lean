import Conjectures.YesMetaSetTheory.JensenSteelBadTreeClosedSupportRealization.LocalCoreOldRootCanonicalLabelInputs
import Conjectures.YesMetaSetTheory.JensenSteelBadTreeClosedSupportRealization.LocalCoreOldRootTailThickRule

/-! # Lemma 6.1：actual shared labels 上的规范尾见证函数性

`Ssk_wit_d` 是公式满足关系，而不是全局选择函数。本文件只在两个候选都
属于目标实际图行时证明它们相等：源侧有界最小式先给出源规范值，目标侧
反射行读回再给出两个目标规范值，最后由目标实际良序的唯一性识别返回值。
因此 canonical 侧始终是 `Ra_sw_val_d`，collapse/model 侧始终由
`Smem_d`、`Smap_d` 和实际图行成员性显式保留。 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 两个实际目标图行在同一规范标签上相等。

目标行的 `Ssk_wit_d` 先由反射行读回提升为目标 `Ra_sw_val_d`，再由目标
`Ra_order_value_d` 的实际良序唯一性比较。这里不声称任意 `Ssk_wit_d`
全局函数性；`hy` 与 `hz` 是不可删除的 actual-row 前提。 -/
theoremₛ js_tail_canonical_witness_functional_on_rows_l
    {ω c d X R Y S e u u' C C' V V' T T' D D' K K'
      Aₚ Bₚ α β γ δ L P Selected t a i s q y z : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X) (hY : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (arrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y e)
    (sourceRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω c X u C V T D K)
    (targetRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω d Y u' C' V' T' D' K')
    (selected : M.MemberSubset Selected T)
    (hωX : M.mem ω X) (baseImage : Rd_entry_d u u' e)
    (valueBound : ∀ {n s}, M.mem n ω → M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n X →
      ∃ A, M.mem A X ∧ Fn0_d n A s)
    (ruleFixed : ∀ t, M.mem t T → Rd_entry_d t t e)
    (oa : M.IsOrdinal α) (sourceLevel : Ja_value_d Aₚ α X)
    (ob : M.IsOrdinal β) (targetLevel : Ja_value_d Bₚ β Y)
    (og : M.IsOrdinal γ) (sourceOrder : Ra_order_value_d Aₚ γ X L)
    (od : M.IsOrdinal δ) (targetOrder : Ra_order_value_d Bₚ δ Y P)
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X Aₚ R) (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) d Y Bₚ S)
    (f : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) c R d S e sx.1 sy.1)
    (sourceCertificate : ∀ {t a i s p x : M.Domain}, M.mem t Selected →
      KPair_d M t a i → (kp_pair_l (ZF.modelsKP Z)).Codes p t s → M.PairMember (kp_pair_l (ZF.modelsKP Z)) p x K →
      Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c X u a i s x → Ra_sw_val_d (ZF.modelsKP Z) Aₚ X L u a i s x)
    (rowReadback : ∀ q y, M.PairMember (kp_pair_l (ZF.modelsKP Z)) q y K' →
      ∃ p x, M.mem p D ∧ M.mem x X ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) p x K ∧
        Rd_entry_d p q e ∧ Rd_entry_d x y e)
    (ht : M.mem t Selected) (hti : KPair_d M t a i)
    (hq : (kp_pair_l (ZF.modelsKP Z)).Codes q t s)
    (hy : M.PairMember (kp_pair_l (ZF.modelsKP Z)) q y K') (hz : M.PairMember (kp_pair_l (ZF.modelsKP Z)) q z K')
    (witnessY : Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω d Y u' a i s y)
    (witnessZ : Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω d Y u' a i s z) :
    y = z := by
  have yCanonical :=
    js_skolem_target_canonical_of_reflected_rows_l Z hω hX hY source target arrow
      sourceRule targetRule selected hωX baseImage valueBound ruleFixed
      oa sourceLevel ob targetLevel og sourceOrder od targetOrder sx sy f
      sourceCertificate rowReadback ht hti hq hy witnessY
  have zCanonical :=
    js_skolem_target_canonical_of_reflected_rows_l Z hω hX hY source target arrow
      sourceRule targetRule selected hωX baseImage valueBound ruleFixed
      oa sourceLevel ob targetLevel og sourceOrder od targetOrder sx sy f
      sourceCertificate rowReadback ht hti hq hz witnessZ
  exact Ra_sw_val_d.unique_l yCanonical zCanonical
    (ra_order_coherence_l (ZF.models_kpi_l Z) od targetOrder).2.1

/-- 源侧实际有界最小读回与目标侧反射行读回共同给出 actual-row 函数性。

本定理把 canonical minimum 的源读回展开为 `sourceCertificate`，再对两个
目标图行分别调用目标规范证书定理。它只量化 `hullTable` 上的共享标签，
并且要求 `hy`、`hz` 是同一个目标码 `q` 的实际图行。 -/
theoremₛ js_tail_canonical_witness_functional_of_selected_input_l
    {ω rootCode stageCode W R X P e rootDefault tailDefault
      rootCodes tailCodes rootParams tailParams rootDomain tailDomain
      rootHullGraph hullGraph hullTable rootLevel stageLevel α β γ δ
      rootOrder stageOrder Cw t a i s q y z : M.Domain}
    (hω : M.IsOmega ω) (hW : M.TransitiveSet W) (hX : M.TransitiveSet X)
    (rootModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) rootCode W R) (stageModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) stageCode X P)
    (firstArrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω rootCode stageCode W X e)
    (rootRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω rootCode W rootDefault rootCodes rootParams
      hullTable rootDomain rootHullGraph)
    (tailRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω stageCode X tailDefault tailCodes tailParams
      hullTable tailDomain hullGraph)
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
        M.PairMember (kp_pair_l (ZF.modelsKP Z)) p x rootHullGraph ∧ Rd_entry_d p q e ∧ Rd_entry_d x y e)
    (ht : M.mem t hullTable) (hti : KPair_d M t a i)
    (hq : (kp_pair_l (ZF.modelsKP Z)).Codes q t s)
    (hy : M.PairMember (kp_pair_l (ZF.modelsKP Z)) q y hullGraph) (hz : M.PairMember (kp_pair_l (ZF.modelsKP Z)) q z hullGraph)
    (witnessY : Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω stageCode X tailDefault a i s y)
    (witnessZ : Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω stageCode X tailDefault a i s z) :
    y = z := by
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
    (js_skolem_finite_source_inputs_of_pair_union_l Z hω hW pair union hωW
      rootRule).2.2 hn hs
  have ruleFixed : ∀ t, M.mem t hullTable → Rd_entry_d t t e :=
    js_skolem_rule_fixed_of_syntax_pair_union_l Z hω hW hX
      rootModel stageModel firstArrow rootRule hωW pair union
  exact js_tail_canonical_witness_functional_on_rows_l Z hω hW hX
    rootModel stageModel firstArrow rootRule tailRule
    (Selected := hullTable) (fun _ ht => ht) hωW baseImage valueBound ruleFixed
    oa sourceLevel ob targetLevel og sourceOrder od targetOrder sx sy skolem
    sourceCertificate rowReadback ht hti hq hy hz witnessY witnessZ

/-- The old tail consumer can be reached once actual row-completeness is
supplied.  The premise is deliberately explicit: it is the missing statement
that every relevant witness is a row of `hullGraph`; this file does not claim
it for an arbitrary `Ssk_d`. -/
theoremₛ js_local_core_weasel_old_root_tail_thick_rule_canonical_row_complete_contradiction_l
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
    (rowComplete : ∀ {t a i s y}, M.mem t hullTable → KPair_d M t a i →
      Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω stageCode X tailDefault a i s y →
      ∃ q, (kp_pair_l (ZF.modelsKP Z)).Codes q t s ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) q y hullGraph)
    (seedImage : Ev_image_d (kp_pair_l (ZF.modelsKP Z)) h seed targetSeed)
    (seedStage : M.MemberSubset seed X)
    (sourceDef : Js_thick_def_member_d (kp_pair_l (ZF.modelsKP Z)) ω X hullTable hullGraph sourceAllowed κ)
    (sourceSeedMem : M.mem seed sourceAllowed)
    (targetSeedMem : M.mem targetSeed targetAllowed) :
    False := by
  have firstArrow := maps.typed zero s e rootCode W R stageCode X P
    start.first_map rootRow stageRow rootModel.1 stageModel.1
  have tailFunctional : ∀ {t a i s y z}, M.mem t hullTable → KPair_d M t a i →
      Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω stageCode X tailDefault a i s y →
      Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω stageCode X tailDefault a i s z → y = z := by
    intro t a i s y z ht hti witnessY witnessZ
    obtain_dep ⟨qY, hqY, hy⟩ := rowComplete ht hti witnessY
    obtain_dep ⟨qZ, hqZ, hz⟩ := rowComplete ht hti witnessZ
    have same : qY = qZ := (kp_pair_l (ZF.modelsKP Z)).unique hqY hqZ
    subst qZ
    exact js_tail_canonical_witness_functional_of_selected_input_l Z maps.omega rootTransitive stageTransitive
      rootModel stageModel firstArrow rootRule tailRule baseImage hωW rootPair rootUnion
      oa sourceLevel ob targetLevel og sourceOrder od targetOrder sx sy skolem
      subCw trCw localize sourceReadback rowReadback ht hti hqY hy hz witnessY witnessZ
  exact js_local_core_weasel_old_root_tail_thick_rule_contradiction_l Z
    (auxiliary := auxiliary) (degreesTable := degreesTable) (exchangeTable := exchangeTable)
    (lambdaTable := lambdaTable) (ℓ := ℓ) (F := F) (κImage := κImage)
    maps start terminalMap rootRow rootModel rootTransitive tipRow tipModel tipTransitive
    stageRow stageModel stageTransitive terminalCritical tailFixed rootSeedImage seedRoot
    rootRule hωW rootPair rootUnion baseImage tailRule tailFunctional hωX pair union
    seedImage seedStage sourceDef sourceSeedMem targetSeedMem

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroNativeArchiveReadback.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessStrictShortNativeSupport
import Conjectures.YesMetaSetTheory.SharpMomegaIscWindowMeasureReadback.ActiveSequence

/-! # Claim 5.4 的主动窗原请求短截域 -/


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 当原操作列由已有主动窗的规范截取构成时，旧请求的两个坐标确定完成行
和短截域。原操作和原选行各自按其表的函数性回读。 -/
private theoremₛ js_cover_window_native_short_rule_l
    {ω a s i c A l r κ H G p ξ D domains selected C V : M.Domain}
    {old v : Fin 11 → M.Domain}
    (row : Js_cover_tree_row_d Z ω a s v)
    (ownerRow : Rd_entry_d i c (v 2)) (sequence : Rd_entry_d i A (v 10))
    (owned : M.mem r A) (completed : Rd_triple_d r l κ H)
    (selection : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) selected) (pick : Rd_entry_d i r selected)
    (window : Momega_short_row_d (kp_pair_l (ZF.modelsKP Z)) ω C V r ξ G)
    (payload : It_payload_d p κ ξ G)
    (appended : ∀ h x, Rd_entry_d h x (v 4) ↔ Rd_entry_d h x (old 4) ∨ h = i ∧ x = p)
    (domain : Rd_entry_d r D domains)
    (finite : ∀ a, M.mem a D ↔ ∃ n, M.mem n ω ∧ Fn0_d n ξ a) :
    Steel_indexed_application_d ω (v 2) (v 4) (v 10) selected i l ∧
      Js_cover_strict_short_rule_at_d i l selected domains v := by
  have move : Rd_entry_d i p (v 4) := (appended i p).mpr (Or.inr ⟨rfl, rfl⟩)
  have native := window.indexed_application_l Z completed payload ownerRow sequence pick owned move
  obtain_dep ⟨l₀, k₀, H₀, tag, _, short, cut, _⟩ := window
  obtain ⟨indexEq, criticalEq, fullEq⟩ := tag.unique_l completed
  subst l₀ k₀ H₀
  refine ⟨native, ?_⟩
  intro r' p' κ' μ' F' H' chosen rowTag operation readPayload
  have rowEq := selection.2 i r' r chosen pick
  have operationEq := row.tree.moves.2 i p' p operation move
  subst r' p'
  obtain ⟨_, critEq, fullEq⟩ := rowTag.unique_l completed
  subst κ' H'
  obtain ⟨_, lengthEq, graphEq⟩ := readPayload.unique_l payload
  subst μ' F'
  exact ⟨short, D, domain, fun a U =>
    (cut.entry_l (a := a) (U := U)).trans (and_congr_left fun _ => (finite a).symm)⟩

/-- 从共同阶段表读取原请求 `(r, ξ)`，以旧主动窗的截取条目回读两次
原续接的载荷。以该请求的 `ξ` 为字母表构造 `r ↦ D`，逐侧取得原截取
方程，再调用第 118 轮的严格短截首步。 -/
theoremₛ js_least_witness_first_active_move_of_canonical_short_input_domain_l
    {ω a s t i j k c d X R Y S K J root₀ root₁ A l r κ H q requests requestsAt graphs C V
      leftRows rightRows : M.Domain} {old v w : Fin 11 → M.Domain}
    (oldRow : Js_cover_tree_row_d Z ω a j old)
    (lower : Js_cover_tree_row_d Z ω a s v) (upper : Js_cover_tree_row_d Z ω a t w)
    (lowerNormal : It_pnice_d Z ω root₀ (v 0) (v 1) (v 2) (v 3) (v 4) (v 7))
    (upperNormal : It_pnice_d Z ω root₁ (w 0) (w 1) (w 2) (w 3) (w 4) (w 7))
    (height : old 0 = j) (lowerOld : Js_cover_tree_restriction_d old v)
    (upperOld : Js_cover_tree_restriction_d old w)
    (jv : M.mem j (v 0)) (jw : M.mem j (w 0)) (successor : M.SuccessorOf j i)
    (leftPred : It_pred_d (v 1) k j) (rightPred : It_pred_d (w 1) k j)
    (ownerRow : Rd_entry_d i c (old 2)) (parentRow : Rd_entry_d k d (old 2))
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K X R) (parent : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω J Y S)
    (ownerMem : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (parentMem : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (powers : Sc_power_d X)
    (source : Rd_entry_d i A (old 10)) (single : Js_cover_single_index_d A l)
    (owned : M.mem r A) (completed : Rd_triple_d r l κ H)
    (lowerSelection : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) leftRows) (upperSelection : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) rightRows)
    (lowerPick : Rd_entry_d i r leftRows) (upperPick : Rd_entry_d i r rightRows)
    (oldGraphTable : M.mem graphs X)
    (graphTable : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) graphs requests C)
    (graphRead : ∀ code G, Rd_entry_d code G graphs ↔ M.mem code requests ∧
      ∃ s η, KPair_d M code s η ∧ Momega_short_row_d (kp_pair_l (ZF.modelsKP Z)) ω C V s η G)
    (requestTable : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) requestsAt)
    (oldRequest : Rd_entry_d i q requestsAt)
    (sourceRequest : ∀ q', Rd_entry_d i q' requestsAt →
      M.mem q' requests ∧ ∃ η, KPair_d M q' r η)
    (lowerAppend : ∃ p, (∀ h x, Rd_entry_d h x (v 4) ↔
        Rd_entry_d h x (old 4) ∨ h = i ∧ x = p) ∧
      ∀ G, Rd_entry_d q G graphs → ∀ η, KPair_d M q r η → It_payload_d p κ η G)
    (upperAppend : ∃ p, (∀ h x, Rd_entry_d h x (w 4) ↔
        Rd_entry_d h x (old 4) ∨ h = i ∧ x = p) ∧
      ∀ G, Rd_entry_d q G graphs → ∀ η, KPair_d M q r η → It_payload_d p κ η G) :
    ∃ ξ D domains, KPair_d M q r ξ ∧ M.mem ξ X ∧ M.mem ξ l ∧
      (∀ q' η, Rd_entry_d i q' requestsAt → KPair_d M q' r η → η = ξ) ∧
      (∀ a, M.mem a D ↔ ∃ n, M.mem n ω ∧ Fn0_d n ξ a) ∧
      M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) domains ∧
      (∀ s D', Rd_entry_d s D' domains ↔ s = r ∧ D' = D) ∧
      Js_cover_strict_short_rule_at_d i l leftRows domains v ∧
      Js_cover_strict_short_rule_at_d i l rightRows domains w ∧
      (∀ p, Rd_entry_d i p (v 4) ↔ Rd_entry_d i p (w 4)) ∧
      (∀ b, Rd_entry_d j b (v 2) ↔ Rd_entry_d j b (w 2)) ∧
      (∀ f, It_map_d (v 3) k j f ↔ It_map_d (w 3) k j f) ∧
      (∃ ν, M.mem ν l ∧ Rd_entry_d i ν (v 7) ∧ Rd_entry_d i ν (w 7) ∧
        ∀ μ, (Rd_entry_d i μ (v 7) ∨ Rd_entry_d i μ (w 7)) → μ = ν) ∧
      (∀ h, Rd_entry_d h j (v 1) ↔ Rd_entry_d h j (w 1)) ∧
      (M.mem j (v 9) ↔ M.mem j (w 9)) := by
  obtain ⟨request, selectedRow⟩ := sourceRequest q oldRequest
  obtain_dep ⟨G, _, lookup⟩ := graphTable.2.2 q request
  obtain_dep ⟨_, r₀, ξ, key, window⟩ := (graphRead q G).mp lookup
  obtain_dep ⟨η, chosen⟩ := selectedRow
  have rowEq := (kpair_injective_l M key chosen).1
  subst r₀
  have requestCutoff (q' η' : M.Domain) (q'i : Rd_entry_d i q' requestsAt)
      (pair : KPair_d M q' r η') : η' = ξ := by
    have keyEq := requestTable.2 i q' q q'i oldRequest
    subst q'
    exact (kpair_injective_l M pair key).2
  have ξl : M.mem ξ l := by
    obtain_dep ⟨l₀, _, _, code, _, strict, _, _⟩ := window
    exact (code.unique_l completed).1 ▸ strict
  have qX := (rd_entry_transitive_l owner.transitive oldGraphTable lookup).1
  have ξX := (key.mem_l M owner.transitive qX).2
  obtain_dep ⟨D, space⟩ := ZF.fseq_space_exists_l (kp_pair_l (ZF.modelsKP Z)) Z owner.omega ξ
  have finite a : M.mem a D ↔ ∃ n, M.mem n ω ∧ Fn0_d n ξ a :=
    (space a).trans (exists_congr fun n => and_congr_right fun _ =>
      ⟨fn0_of_function_l (ZF.modelsKP Z), fn0_function_l (ZF.modelsKP Z)⟩)
  obtain_dep ⟨e, empty⟩ := KP.exists_empty (ZF.modelsKP Z)
  have noEntry (s U : M.Domain) : ¬ Rd_entry_d s U e :=
    fun ⟨p, _, hp⟩ => empty p hp
  have emptyFunction : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) e :=
    ⟨fun p hp => (empty p hp).elim, fun s U _ entry _ => (noEntry s U entry).elim⟩
  obtain_dep ⟨domains, domainFunction, read⟩ :=
    it_move_push_l (ZF.modelsKP Z) emptyFunction (noEntry r) (p := D)
  have domainRead s U : Rd_entry_d s U domains ↔ s = r ∧ U = D :=
    (read s U).trans ⟨fun h => h.elim (fun entry => (noEntry s U entry).elim) id, Or.inr⟩
  have domain := (domainRead r D).mpr ⟨rfl, rfl⟩
  obtain_dep ⟨_, lowerRead, lowerPayload⟩ := lowerAppend
  obtain_dep ⟨_, upperRead, upperPayload⟩ := upperAppend
  obtain ⟨lowerNative, lowerRule⟩ := js_cover_window_native_short_rule_l Z lower
    ((lowerOld.tables.model i c).mp ownerRow).2 ((lowerOld.predicates i A).mp source).2
    owned completed lowerSelection lowerPick window (lowerPayload G lookup ξ key)
    lowerRead domain finite
  obtain ⟨upperNative, upperRule⟩ := js_cover_window_native_short_rule_l Z upper
    ((upperOld.tables.model i c).mp ownerRow).2 ((upperOld.predicates i A).mp source).2
    owned completed upperSelection upperPick window (upperPayload G lookup ξ key)
    upperRead domain finite
  have agreement := js_least_witness_first_active_move_of_strict_short_native_archive_l Z
    oldRow lower upper lowerNormal upperNormal height lowerOld upperOld jv jw successor leftPred
    rightPred ownerRow parentRow owner parent ownerMem parentMem powers source lowerNative
    upperNative single domainFunction lowerRule upperRule
  exact ⟨ξ, D, domains, key, ξX, ξl, requestCutoff, finite, domainFunction, domainRead,
    lowerRule, upperRule, agreement⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

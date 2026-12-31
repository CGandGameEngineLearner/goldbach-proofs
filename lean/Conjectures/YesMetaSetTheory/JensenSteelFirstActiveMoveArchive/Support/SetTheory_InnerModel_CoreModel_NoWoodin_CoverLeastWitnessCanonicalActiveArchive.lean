import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroMeasureGraph.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessFirstActiveMoveAgreement
import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverComparisonDisagreementIndex

/-! # Claim 5.4 的完整活动行选取档案 -/


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 原索引应用只有完整和严格截短两个分支。局部完整应用规则排除后者，
    因而从原载荷及原短长度列回读档案值。 -/
private theoremₛ js_cover_choice_of_full_indexed_application_l
    {ω a s i j l selected support : M.Domain} {v : Fin 11 → M.Domain}
    (row : Js_cover_tree_row_d Z ω a s v)
    (step : It_step_d Z ω (v 1) (v 2) (v 3) (v 4) i j)
    (application : Steel_indexed_application_d ω (v 2) (v 4) (v 10) selected i l)
    (archive : ∀ r, Rd_entry_d i r selected → Rd_entry_d r l support)
    (full : ∀ p κ ν F, Rd_entry_d i p (v 4) → It_payload_d p κ ν F →
      Rd_entry_d i ν (v 7) ∧ ¬ M.mem ν l) :
    Js_cover_indexed_active_choice_d Z ω i j selected support v := by
  refine ⟨step, ⟨l, application⟩, ?_⟩
  obtain_dep ⟨_, _, _, p, κ, ν, F, _, _, _, _, _, _, move, payload, _, restriction⟩ :=
    application
  have original := full p κ ν F move payload
  have lengthEq : ν = l :=
    restriction.elim And.left (fun short => (original.2 short.1).elim)
  intro _ r p' κ' ν' F' _ _ picked move' payload'
  have operationEq := row.tree.moves.2 i p' p move' move
  subst p'
  have sameLength := (payload'.unique_l payload).2.1
  have lengthEq' : ν' = l := sameLength.trans lengthEq
  exact ⟨lengthEq'.symm ▸ archive r picked, sameLength.symm ▸ original.1⟩

/-- 从共同前缀的所属序列核对两份原索引应用。原最小分歧决定索引，
    该索引处的源序列唯一性决定完成行，完整应用规则决定载荷长度。 -/
theoremₛ js_least_witness_canonical_active_archive_l
    {ω a s t i j A B l m leftRows rightRows : M.Domain} {old v w : Fin 11 → M.Domain}
    (lower : Js_cover_tree_row_d Z ω a s v) (upper : Js_cover_tree_row_d Z ω a t w)
    (lowerOld : Js_cover_tree_restriction_d old v)
    (upperOld : Js_cover_tree_restriction_d old w)
    (source : Rd_entry_d i A (old 10))
    (lowerStep : It_step_d Z ω (v 1) (v 2) (v 3) (v 4) i j)
    (upperStep : It_step_d Z ω (w 1) (w 2) (w 3) (w 4) i j)
    (lowerNative : Steel_indexed_application_d ω (v 2) (v 4) (v 10) leftRows i l)
    (upperNative : Steel_indexed_application_d ω (w 2) (w 4) (w 10) rightRows i m)
    (lowerFirst : Js_cover_first_disagreement_d A B l)
    (upperFirst : Js_cover_first_disagreement_d A B m)
    (single : ∀ index, Js_cover_single_index_d A index)
    (lowerFull : ∀ p κ ν F, Rd_entry_d i p (v 4) → It_payload_d p κ ν F →
      Rd_entry_d i ν (v 7) ∧ ¬ M.mem ν l)
    (upperFull : ∀ p κ ν F, Rd_entry_d i p (w 4) → It_payload_d p κ ν F →
      Rd_entry_d i ν (w 7) ∧ ¬ M.mem ν m) :
    ∃ selected support, M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) selected ∧ M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) support ∧
      Js_cover_indexed_active_choice_d Z ω i j selected support v ∧
      Js_cover_indexed_active_choice_d Z ω i j selected support w := by
  obtain_dep ⟨c, A₀, r, p, κ, ν, F, H, owner, seq, _, owned, tag, move, payload,
    ol, restriction⟩ := lowerNative
  obtain_dep ⟨c', A₁, r', p', κ', ν', F', H', owner', seq', _, owned', tag', move', payload',
    om, restriction'⟩ := upperNative
  have sameA₀ := lower.predicates.2.1.2 i A₀ A seq ((lowerOld.predicates i A).mp source).2
  have sameA₁ := upper.predicates.2.1.2 i A₁ A seq' ((upperOld.predicates i A).mp source).2
  subst A₀ A₁
  have notBefore {k h : M.Domain} (first : Js_cover_first_disagreement_d A B k)
      (later : Js_cover_first_disagreement_d A B h) (before : M.mem k h) : False := by
    obtain_dep ⟨r₀, κ₀, H₀, code, differs⟩ := first.differs
    have agrees := later.below k r₀ κ₀ H₀ before code
    exact differs.elim (fun h => h.2 (agrees.mp h.1)) (fun h => h.2 (agrees.mpr h.1))
  have indexEq : l = m := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) ol om with same | before | after
    · exact same
    · exact (notBefore lowerFirst upperFirst before).elim
    · exact (notBefore upperFirst lowerFirst after).elim
  subst m
  have rowEq := single l r r' κ κ' H H' owned owned' tag tag'
  subst r'
  obtain_dep ⟨e, empty⟩ := KP.exists_empty (ZF.modelsKP Z)
  have noEntry (key val : M.Domain) : ¬ Rd_entry_d key val e :=
    fun ⟨q, _, hq⟩ => empty q hq
  have emptyFunction : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) e :=
    ⟨fun q hq => (empty q hq).elim, fun key val _ entry _ => (noEntry key val entry).elim⟩
  obtain_dep ⟨selected, selectedFunction, readSelected⟩ :=
    it_move_push_l (ZF.modelsKP Z) emptyFunction (noEntry i) (p := r)
  obtain_dep ⟨support, supportFunction, readSupport⟩ :=
    it_move_push_l (ZF.modelsKP Z) emptyFunction (noEntry r) (p := l)
  have pick : Rd_entry_d i r selected :=
    (readSelected i r).mpr (Or.inr ⟨rfl, rfl⟩)
  have length : Rd_entry_d r l support :=
    (readSupport r l).mpr (Or.inr ⟨rfl, rfl⟩)
  have archive (q : M.Domain) (hq : Rd_entry_d i q selected) : Rd_entry_d q l support :=
    selectedFunction.2 i r q pick hq ▸ length
  have left : Steel_indexed_application_d ω (v 2) (v 4) (v 10) selected i l :=
    ⟨c, A, r, p, κ, ν, F, H, owner, seq, pick, owned, tag, move, payload, ol, restriction⟩
  have right : Steel_indexed_application_d ω (w 2) (w 4) (w 10) selected i l :=
    ⟨c', A, r, p', κ', ν', F', H', owner', seq', pick, owned', tag', move', payload',
      om, restriction'⟩
  exact ⟨selected, support, selectedFunction, supportFunction,
    js_cover_choice_of_full_indexed_application_l Z lower lowerStep left archive lowerFull,
    js_cover_choice_of_full_indexed_application_l Z upper upperStep right archive upperFull⟩

/-- 将从两份原应用构造的档案交给第 116 轮活动步，取得原载荷、
    末模型、入箭头、短长度、树序及下降列的一致。 -/
theoremₛ js_least_witness_first_active_move_of_native_archive_l
    {ω a s t i j k c d X R Y S K J A B l m leftRows rightRows : M.Domain}
    {old v w : Fin 11 → M.Domain}
    (oldRow : Js_cover_tree_row_d Z ω a j old)
    (lower : Js_cover_tree_row_d Z ω a s v) (upper : Js_cover_tree_row_d Z ω a t w)
    (height : old 0 = j) (lowerOld : Js_cover_tree_restriction_d old v)
    (upperOld : Js_cover_tree_restriction_d old w)
    (jv : M.mem j (v 0)) (jw : M.mem j (w 0)) (successor : M.SuccessorOf j i)
    (leftPred : It_pred_d (v 1) k j) (rightPred : It_pred_d (w 1) k j)
    (ownerRow : Rd_entry_d i c (old 2)) (parentRow : Rd_entry_d k d (old 2))
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K X R) (parent : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω J Y S)
    (ownerMem : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (parentMem : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (powers : Sc_power_d X)
    (source : Rd_entry_d i A (old 10))
    (lowerStep : It_step_d Z ω (v 1) (v 2) (v 3) (v 4) i j)
    (upperStep : It_step_d Z ω (w 1) (w 2) (w 3) (w 4) i j)
    (lowerNative : Steel_indexed_application_d ω (v 2) (v 4) (v 10) leftRows i l)
    (upperNative : Steel_indexed_application_d ω (w 2) (w 4) (w 10) rightRows i m)
    (lowerFirst : Js_cover_first_disagreement_d A B l)
    (upperFirst : Js_cover_first_disagreement_d A B m)
    (single : ∀ index, Js_cover_single_index_d A index)
    (lowerFull : ∀ p κ ν F, Rd_entry_d i p (v 4) → It_payload_d p κ ν F →
      Rd_entry_d i ν (v 7) ∧ ¬ M.mem ν l)
    (upperFull : ∀ p κ ν F, Rd_entry_d i p (w 4) → It_payload_d p κ ν F →
      Rd_entry_d i ν (w 7) ∧ ¬ M.mem ν m) :
    (∀ p, Rd_entry_d i p (v 4) ↔ Rd_entry_d i p (w 4)) ∧
    (∀ b, Rd_entry_d j b (v 2) ↔ Rd_entry_d j b (w 2)) ∧
    (∀ f, It_map_d (v 3) k j f ↔ It_map_d (w 3) k j f) ∧
    (∃ ν, Rd_entry_d i ν (v 7) ∧ Rd_entry_d i ν (w 7)) ∧
    (∀ h, Rd_entry_d h j (v 1) ↔ Rd_entry_d h j (w 1)) ∧
    (M.mem j (v 9) ↔ M.mem j (w 9)) := by
  obtain_dep ⟨selected, support, selectedFunction, supportFunction, leftChoice, rightChoice⟩ :=
    js_least_witness_canonical_active_archive_l Z lower upper lowerOld upperOld source
      lowerStep upperStep lowerNative upperNative lowerFirst upperFirst single lowerFull upperFull
  exact js_least_witness_first_active_move_agreement_l Z oldRow lower upper height
    lowerOld upperOld jv jw successor leftPred rightPred ownerRow parentRow owner parent
    ownerMem parentMem powers selectedFunction supportFunction leftChoice rightChoice

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

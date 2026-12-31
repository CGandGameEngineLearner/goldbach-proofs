import Conjectures.YesMetaSetTheory.JensenSteelFirstActiveMoveArchive.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessCanonicalActiveArchive

/-! # Claim 5.4 的原严格短截活动步 -/


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 原短截规则按完成行给出所用截取域。原操作图由该域限制完成图，
    原操作码自身给出严格位于完成索引之下的短长度。 -/
def Js_cover_strict_short_rule_at_d
    (i l selected domains : M.Domain) (v : Fin 11 → M.Domain) : Prop :=
  ∀ r p κ ν F H, Rd_entry_d i r selected → Rd_triple_d r l κ H →
    Rd_entry_d i p (v 4) → It_payload_d p κ ν F →
    M.mem ν l ∧ ∃ D, Rd_entry_d r D domains ∧
      ∀ a U, Rd_entry_d a U F ↔ M.mem a D ∧ Rd_entry_d a U H

/-- 从原后继的活动边读出它实际载荷的全部有限支撑测度。 -/
private theoremₛ js_cover_short_native_payload_family_l
    {ω a s i j c X R K p κ ν F : M.Domain} {v : Fin 11 → M.Domain}
    (row : Js_cover_tree_row_d Z ω a s v)
    (step : It_step_d Z ω (v 1) (v 2) (v 3) (v 4) i j)
    (ownerRow : Rd_entry_d i c (v 2)) (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K X R)
    (ownerMem : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (powers : Sc_power_d X)
    (move : Rd_entry_d i p (v 4)) (payload : It_payload_d p κ ν F) :
    Em_source_d ω κ ν X F := by
  obtain_dep ⟨_, c₀, d, b, f, q, _, owner₀, _, _, _, move₀, operation⟩ := step
  have ownerEq := row.tree.models.2 i c₀ c owner₀ ownerRow
  have operationEq := row.tree.moves.2 i q p move₀ move
  subst c₀ q
  have active : It_active_d Z ω c d b f p := by
    rcases operation with ⟨empty, _⟩ | active
    · obtain_dep ⟨u, pair, _⟩ := payload
      obtain_dep ⟨t, tp, _⟩ := (kpair_union_l M pair κ).mpr (Or.inl rfl)
      exact (empty t tp).elim
    · exact active
  have locality := active.local_mem_l Z owner.omega owner.transitive ownerMem payload
  exact locality.measures_l Z owner.omega (owner.read_source_l Z) owner.code owner.theory
    (fun _ space _ spaceMem _ => powers space spaceMem)

include Z in
/-- 一点有限支撑读取短字母表的每一个元素。两张实际测度图有同样的条目时，
    测度族对有限支撑的总性和读法确定同一个支撑序数。 -/
private theoremₛ js_cover_short_support_eq_of_entries_l
    {ω κ X ν ν' F F' : M.Domain}
    (hω : M.IsOmega ω) (family : Em_source_d ω κ ν X F)
    (family' : Em_source_d ω κ ν' X F')
    (sameRows : ∀ a U, Rd_entry_d a U F ↔ Rd_entry_d a U F') : ν = ν' := by
  obtain_dep ⟨one, ⟨zero, _, successor⟩, oneω⟩ := hω.exists_ordinalOne_mem
  have subset {μ η G G' : M.Domain}
      (left : Em_source_d ω κ μ X G) (right : Em_source_d ω κ η X G')
      (transfer : ∀ a U, Rd_entry_d a U G → Rd_entry_d a U G') : M.MemberSubset μ η := by
    intro x hx
    obtainₛ a, function, value := ⟪one ↦ x⟫ using (kp_pair_l (ZF.modelsKP Z)) via hx
    have small : Fn0_d one μ a := fn0_of_function_l (ZF.modelsKP Z) function
    have atZero : Rd_entry_d zero x a := (value zero x).mpr ⟨successor.predecessor_mem, rfl⟩
    obtain_dep ⟨U, aU⟩ := left.total one a oneω small
    obtain_dep ⟨_, _, _, support, _, _⟩ := right.measure a U (transfer a U aU)
    exact (support.bound_l atZero).2
  exact Z.1.eq_of_same_members ν ν' fun x =>
    ⟨subset family family' (fun a U => (sameRows a U).mp) x,
      subset family' family (fun a U => (sameRows a U).mpr) x⟩

private theoremₛ js_cover_strict_short_entry_function_l {key value : M.Domain} :
    ∃ graph, M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) graph ∧ Rd_entry_d key value graph := by
  obtain_dep ⟨e, empty⟩ := KP.exists_empty (ZF.modelsKP Z)
  have noEntry (k a : M.Domain) : ¬ Rd_entry_d k a e :=
    fun ⟨q, _, hq⟩ => empty q hq
  have emptyFunction : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) e :=
    ⟨fun q hq => (empty q hq).elim, fun k a _ entry _ => (noEntry k a entry).elim⟩
  obtain_dep ⟨graph, function, read⟩ := it_move_push_l (ZF.modelsKP Z) emptyFunction (noEntry key) (p := value)
  exact ⟨graph, function, (read key value).mpr (Or.inr ⟨rfl, rfl⟩)⟩

/-- 回读任意原载荷时，操作列和载荷码的唯一性把它带回同一个短长度。 -/
private theoremₛ js_cover_strict_short_choice_l
    {ω a s i j l r p κ ν F selected support : M.Domain} {v : Fin 11 → M.Domain}
    (row : Js_cover_tree_row_d Z ω a s v)
    (step : It_step_d Z ω (v 1) (v 2) (v 3) (v 4) i j)
    (application : Steel_indexed_application_d ω (v 2) (v 4) (v 10) selected i l)
    (selection : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) selected) (pick : Rd_entry_d i r selected)
    (move : Rd_entry_d i p (v 4)) (payload : It_payload_d p κ ν F)
    (archived : Rd_entry_d r ν support) (original : Rd_entry_d i ν (v 7)) :
    Js_cover_indexed_active_choice_d Z ω i j selected support v := by
  refine ⟨step, ⟨l, application⟩, ?_⟩
  intro _ r' p' κ' ν' F' _ _ pick' move' payload'
  have rowEq := selection.2 i r' r pick' pick
  have operationEq := row.tree.moves.2 i p' p move' move
  subst r' p'
  have lengthEq := (payload'.unique_l payload).2.1
  exact ⟨lengthEq.symm ▸ archived, lengthEq.symm ▸ original⟩

/-- 共同旧前缀和共同索引识别完成行。每份原严格短截应用独立读回规则给出
    的截取域和实际载荷。域的函数性与原载荷上的有限支撑测度决定唯一短
    支撑，再将该支撑写入活动档案。 -/
theoremₛ js_least_witness_strict_short_native_archive_l
    {ω a s t i j c X R K A l leftRows rightRows domains : M.Domain}
    {old v w : Fin 11 → M.Domain}
    (lower : Js_cover_tree_row_d Z ω a s v) (upper : Js_cover_tree_row_d Z ω a t w)
    (lowerOld : Js_cover_tree_restriction_d old v) (upperOld : Js_cover_tree_restriction_d old w)
    (source : Rd_entry_d i A (old 10))
    (ownerRow : Rd_entry_d i c (old 2)) (ownerModel : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K X R)
    (ownerMem : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (powers : Sc_power_d X)
    (lowerStep : It_step_d Z ω (v 1) (v 2) (v 3) (v 4) i j)
    (upperStep : It_step_d Z ω (w 1) (w 2) (w 3) (w 4) i j)
    (lowerNative : Steel_indexed_application_d ω (v 2) (v 4) (v 10) leftRows i l)
    (upperNative : Steel_indexed_application_d ω (w 2) (w 4) (w 10) rightRows i l)
    (single : Js_cover_single_index_d A l)
    (domainFunction : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) domains)
    (lowerRule : Js_cover_strict_short_rule_at_d i l leftRows domains v)
    (upperRule : Js_cover_strict_short_rule_at_d i l rightRows domains w)
    (lowerLevels : ∀ ν, Rd_entry_d i ν (v 7) ↔
      ∃ p κ F, Rd_entry_d i p (v 4) ∧ It_payload_d p κ ν F)
    (upperLevels : ∀ ν, Rd_entry_d i ν (w 7) ↔
      ∃ p κ F, Rd_entry_d i p (w 4) ∧ It_payload_d p κ ν F) :
    ∃ ν selected support, M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) selected ∧ M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) support ∧ M.mem ν l ∧
      Rd_entry_d i ν (v 7) ∧ Rd_entry_d i ν (w 7) ∧
      (∀ μ, (Rd_entry_d i μ (v 7) ∨ Rd_entry_d i μ (w 7)) → μ = ν) ∧
      Js_cover_indexed_active_choice_d Z ω i j selected support v ∧
      Js_cover_indexed_active_choice_d Z ω i j selected support w := by
  obtain_dep ⟨c₀, A₀, r, p, κ, ν, F, H, owner, seq, pick, owned, tag, move, payload,
    ol, restriction⟩ := lowerNative
  obtain_dep ⟨c', A₁, r', p', κ', ν', F', H', owner', seq', pick', owned', tag', move', payload',
    ol', restriction'⟩ := upperNative
  have seqEq := lower.predicates.2.1.2 i A₀ A seq ((lowerOld.predicates i A).mp source).2
  have seqEq' := upper.predicates.2.1.2 i A₁ A seq' ((upperOld.predicates i A).mp source).2
  subst A₀ A₁
  have rowEq := single r r' κ κ' H H' owned owned' tag tag'
  subst r'
  obtain ⟨_, criticalEq, fullEq⟩ := tag.unique_l tag'
  subst κ' H'
  obtain ⟨νl, D, domain, cut⟩ := lowerRule r p κ ν F H pick tag move payload
  obtain ⟨ν'l, D', domain', cut'⟩ := upperRule r p' κ ν' F' H pick' tag' move' payload'
  have domainEq := domainFunction.2 r D D' domain domain'
  subst D'
  have short := restriction.resolve_left (fun h => KP.mem_irrefl_d (ZF.modelsKP Z) l (h.1 ▸ νl))
  have short' := restriction'.resolve_left (fun h => KP.mem_irrefl_d (ZF.modelsKP Z) l (h.1 ▸ ν'l))
  have family := js_cover_short_native_payload_family_l Z lower lowerStep
    ((lowerOld.tables.model i c).mp ownerRow).2 ownerModel ownerMem powers move payload
  have family' := js_cover_short_native_payload_family_l Z upper upperStep
    ((upperOld.tables.model i c).mp ownerRow).2 ownerModel ownerMem powers move' payload'
  have lengthEq := js_cover_short_support_eq_of_entries_l Z ownerModel.omega family family'
    (fun a U => (cut a U).trans (cut' a U).symm)
  subst ν'
  have lowerLength := (lowerLevels ν).mpr ⟨p, κ, F, move, payload⟩
  have upperLength := (upperLevels ν).mpr ⟨p', κ, F', move', payload'⟩
  obtain_dep ⟨selected, selection, chosen⟩ := js_cover_strict_short_entry_function_l Z
    (key := i) (value := r)
  obtain_dep ⟨support, supportFunction, archived⟩ := js_cover_strict_short_entry_function_l Z
    (key := r) (value := ν)
  have left : Steel_indexed_application_d ω (v 2) (v 4) (v 10) selected i l :=
    ⟨c₀, A, r, p, κ, ν, F, H, owner, seq, chosen, owned, tag, move, payload, ol, Or.inr short⟩
  have right : Steel_indexed_application_d ω (w 2) (w 4) (w 10) selected i l :=
    ⟨c', A, r, p', κ, ν, F', H, owner', seq', chosen, owned', tag', move', payload', ol', Or.inr short'⟩
  have unique (μ : M.Domain) (h : Rd_entry_d i μ (v 7) ∨ Rd_entry_d i μ (w 7)) : μ = ν :=
    h.elim (fun h => lower.tree.nus.2 i μ ν h lowerLength)
      (fun h => upper.tree.nus.2 i μ ν h upperLength)
  exact ⟨ν, selected, support, selection, supportFunction, νl,
    lowerLength, upperLength, unique,
    js_cover_strict_short_choice_l Z lower lowerStep left selection chosen move payload archived lowerLength,
    js_cover_strict_short_choice_l Z upper upperStep right selection chosen move' payload' archived upperLength⟩

/-- 在携带原正常支撑列的候选上读取两份实际后继，再把严格短截档案交给
    首次活动步消费者。目标模型和前驱的实际入箭头由该消费者识别。 -/
theoremₛ js_least_witness_first_active_move_of_strict_short_native_archive_l
    {ω a s t i j k c d X R Y S K J root₀ root₁ A l leftRows rightRows domains : M.Domain}
    {old v w : Fin 11 → M.Domain}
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
    (ownerMem : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (parentMem : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (powers : Sc_power_d X)
    (source : Rd_entry_d i A (old 10))
    (lowerNative : Steel_indexed_application_d ω (v 2) (v 4) (v 10) leftRows i l)
    (upperNative : Steel_indexed_application_d ω (w 2) (w 4) (w 10) rightRows i l)
    (single : Js_cover_single_index_d A l)
    (domainFunction : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) domains)
    (lowerRule : Js_cover_strict_short_rule_at_d i l leftRows domains v)
    (upperRule : Js_cover_strict_short_rule_at_d i l rightRows domains w) :
    (∀ p, Rd_entry_d i p (v 4) ↔ Rd_entry_d i p (w 4)) ∧
    (∀ b, Rd_entry_d j b (v 2) ↔ Rd_entry_d j b (w 2)) ∧
    (∀ f, It_map_d (v 3) k j f ↔ It_map_d (w 3) k j f) ∧
    (∃ ν, M.mem ν l ∧ Rd_entry_d i ν (v 7) ∧ Rd_entry_d i ν (w 7) ∧
      ∀ μ, (Rd_entry_d i μ (v 7) ∨ Rd_entry_d i μ (w 7)) → μ = ν) ∧
    (∀ h, Rd_entry_d h j (v 1) ↔ Rd_entry_d h j (w 1)) ∧
    (M.mem j (v 9) ↔ M.mem j (w 9)) := by
  obtain_dep ⟨ν, selected, support, selection, supportFunction, strict,
    lowerLength, upperLength, unique, leftChoice, rightChoice⟩ :=
    js_least_witness_strict_short_native_archive_l Z lower upper lowerOld upperOld
      source ownerRow owner ownerMem powers (lowerNormal.tree.steps i j jv successor)
      (upperNormal.tree.steps i j jw successor) lowerNative upperNative single
      domainFunction lowerRule upperRule (lowerNormal.levels i) (upperNormal.levels i)
  obtain ⟨move, target, edge, _, order, drop⟩ :=
    js_least_witness_first_active_move_agreement_l Z oldRow lower upper height
      lowerOld upperOld jv jw successor leftPred rightPred ownerRow parentRow owner parent
      ownerMem parentMem powers selection supportFunction leftChoice rightChoice
  exact ⟨move, target, edge, ⟨ν, strict, lowerLength, upperLength, unique⟩, order, drop⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

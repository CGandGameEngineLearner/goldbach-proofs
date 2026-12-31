import Conjectures.YesMetaSetTheory.JensenSteelOrderedCoverWitnessCuts.CoverLeastWitnessCoherentPrefixes
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxCanonicalLimitExtension.PhalanxLimitSparseMaps
import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement.PhalanxLimitTableMerge
import Conjectures.YesMetaSetTheory.SharpMomegaBoundedSequenceGraph.IndexedTreeCut
import YesMetaZFC.SetTheory.LargeCardinal.Extender.RankAgreement
import YesMetaZFC.SetTheory.LargeCardinal.Extender.StrengthAgreement
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BranchTail

/-! # Claim 5.4 的首次共同活动步 -/


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 在共同选取档案中读取一棵原树的活动步。选用表以操作阶段为键，
短长度表以完成行编码为键。所属序列和短长度列来自这棵树的原表。 -/
structure Js_cover_indexed_active_choice_d
    (Z : M.Models ZF) (ω i j selected support : M.Domain) (v : Fin 11 → M.Domain) : Prop where
  step : It_step_d Z ω (v 1) (v 2) (v 3) (v 4) i j
  indexed : ∃ L, Steel_indexed_application_d ω (v 2) (v 4) (v 10) selected i L
  short_read : ∀ A r p κ ν F, Rd_entry_d i A (v 10) → M.mem r A →
    Rd_entry_d i r selected → Rd_entry_d i p (v 4) → It_payload_d p κ ν F →
    Rd_entry_d r ν support ∧ Rd_entry_d i ν (v 7)

private theoremₛ js_cover_indexed_active_choice_readback_l
    {ω a s i j k c d A selected support : M.Domain} {v : Fin 11 → M.Domain}
    (row : Js_cover_tree_row_d Z ω a s v) (hj : M.mem j (v 0))
    (choice : Js_cover_indexed_active_choice_d Z ω i j selected support v)
    (pred : It_pred_d (v 1) k j)
    (owner : Rd_entry_d i c (v 2)) (parent : Rd_entry_d k d (v 2))
    (sequence : Rd_entry_d i A (v 10)) :
    ∃ r p κ ν L H F b f,
      Rd_entry_d i r selected ∧ Rd_triple_d r L κ H ∧
      Rd_entry_d i p (v 4) ∧ It_payload_d p κ ν F ∧
      Rd_entry_d r ν support ∧ Rd_entry_d i ν (v 7) ∧
      ((ν = L ∧ F = H) ∨
        (M.mem ν L ∧ ∀ a U, Rd_entry_d a U F ↔
          (∃ n, M.mem n ω ∧ Fn0_d n ν a) ∧ Rd_entry_d a U H)) ∧
      Rd_entry_d j b (v 2) ∧ It_map_d (v 3) k j f ∧ It_active_d Z ω c d b f p := by
  obtain_dep ⟨L, c₀, A₀, r, p, κ, ν, F, H, _, seq, sr, owned, code,
    op, payload, _, restriction⟩ := choice.indexed
  have sameSequence := row.predicates.2.1.2 i A₀ A seq sequence
  subst A₀
  obtain_dep ⟨k₀, c₁, d₀, b, f, q, pred₀, owner₀, parent₀, target, edge, move, step⟩ :=
    choice.step
  have sameParentIndex := It_pred_d.unique_l Z row.tree.order pred₀ pred hj
  have sameOwner := row.tree.models.2 i c₁ c owner₀ owner
  have sameOperation := row.tree.moves.2 i q p move op
  subst k₀ c₁ q
  have sameParent := row.tree.models.2 k d₀ d parent₀ parent
  subst d₀
  have active : It_active_d Z ω c d b f p := by
    rcases step with ⟨empty, _⟩ | active
    · obtain_dep ⟨u, pair, _⟩ := payload
      obtain_dep ⟨t, tp, _⟩ := (kpair_union_l M pair κ).mpr (Or.inl rfl)
      exact (empty t tp).elim
    · exact active
  obtain ⟨archived, original⟩ := choice.short_read A r p κ ν F sequence owned sr op payload
  exact ⟨r, p, κ, ν, L, H, F, b, f, sr, code, op, payload, archived, original,
    restriction, target, edge, active⟩

private theoremₛ js_cover_indexed_active_graph_unique_l
    {ω ν L H F F' : M.Domain}
    (graph : M.IsSetRelation (kp_pair_l (ZF.modelsKP Z)) F) (graph' : M.IsSetRelation (kp_pair_l (ZF.modelsKP Z)) F')
    (left : (ν = L ∧ F = H) ∨
      (M.mem ν L ∧ ∀ a U, Rd_entry_d a U F ↔
        (∃ n, M.mem n ω ∧ Fn0_d n ν a) ∧ Rd_entry_d a U H))
    (right : (ν = L ∧ F' = H) ∨
      (M.mem ν L ∧ ∀ a U, Rd_entry_d a U F' ↔
        (∃ n, M.mem n ω ∧ Fn0_d n ν a) ∧ Rd_entry_d a U H)) :
    F = F' := by
  rcases left with ⟨full, eq⟩ | ⟨short, read⟩
  · rcases right with ⟨_, eq'⟩ | ⟨short', _⟩
    · exact eq.trans eq'.symm
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) L (full ▸ short')).elim
  · rcases right with ⟨full, _⟩ | ⟨_, read'⟩
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) L (full ▸ short)).elim
    · exact graph.eq_of_pairMember_iff Z.1 graph' fun a U =>
        (read a U).trans (read' a U).symm

/-- 共同旧前缀给出所属者和实际前驱的同一码。两份原操作读取共同
档案后，在同一短图上施加真实超幂。所得目标与箭头是原树的条目。 -/
theoremₛ js_least_witness_first_active_move_agreement_l
    {ω a s t i j k c d X R Y S K J selected support : M.Domain}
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
    (selection : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) selected) (supportLength : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) support)
    (leftChoice : Js_cover_indexed_active_choice_d Z ω i j selected support v)
    (rightChoice : Js_cover_indexed_active_choice_d Z ω i j selected support w) :
    (∀ p, Rd_entry_d i p (v 4) ↔ Rd_entry_d i p (w 4)) ∧
    (∀ b, Rd_entry_d j b (v 2) ↔ Rd_entry_d j b (w 2)) ∧
    (∀ f, It_map_d (v 3) k j f ↔ It_map_d (w 3) k j f) ∧
    (∃ ν, Rd_entry_d i ν (v 7) ∧ Rd_entry_d i ν (w 7)) ∧
    (∀ h, Rd_entry_d h j (v 1) ↔ Rd_entry_d h j (w 1)) ∧
    (M.mem j (v 9) ↔ M.mem j (w 9)) := by
  have hi : M.mem i (old 0) := height.symm ▸ successor.predecessor_mem
  have hk : M.mem k (old 0) := height.symm ▸ leftPred.1
  obtain_dep ⟨A, sequence⟩ := (oldRow.predicates.2.2 i).mp hi
  obtain_dep ⟨r, p, κ, ν, L, H, F, b, f, picked, code, op, payload, archived, original,
    restriction, target, edge, active⟩ :=
    js_cover_indexed_active_choice_readback_l Z lower jv leftChoice leftPred
      ((lowerOld.tables.model i c).mp ownerRow).2
      ((lowerOld.tables.model k d).mp parentRow).2 ((lowerOld.predicates i A).mp sequence).2
  obtain_dep ⟨r', p', κ', ν', L', H', F', b', f', picked', code', op', payload', archived',
    original', restriction', target', edge', active'⟩ :=
    js_cover_indexed_active_choice_readback_l Z upper jw rightChoice rightPred
      ((upperOld.tables.model i c).mp ownerRow).2
      ((upperOld.tables.model k d).mp parentRow).2 ((upperOld.predicates i A).mp sequence).2
  have sameRow := selection.2 i r r' picked picked'
  subst r'
  obtain ⟨sameL, sameκ, sameH⟩ := code.unique_l code'
  have sameν := supportLength.2 r ν ν' archived archived'
  subst L' κ' H' ν'
  obtain_dep ⟨N, T, model, transitive⟩ := lower.literal j b target
  obtain_dep ⟨N', T', model', transitive'⟩ := upper.literal j b' target'
  obtain ⟨loc, agreement, ultra⟩ :=
    active.read_l Z owner parent ownerMem parentMem model transitive payload
  obtain ⟨loc', _, ultra'⟩ :=
    active'.read_l Z owner parent ownerMem parentMem model' transitive' payload'
  have sameGraph : F = F' :=
    js_cover_indexed_active_graph_unique_l Z
      (loc.function_l Z owner.transitive (owner.algebra_l (ZF.modelsKP Z)).pair ⟨c, ownerMem⟩).1
      (loc'.function_l Z owner.transitive (owner.algebra_l (ZF.modelsKP Z)).pair ⟨c, ownerMem⟩).1
      restriction restriction'
  subst F'
  have sameOperation : p = p' := by
    obtain_dep ⟨q, first, last⟩ := payload
    obtain_dep ⟨q', first', last'⟩ := payload'
    have sameTail := kpair_unique_l M Z.1 last last'
    subst q'
    exact kpair_unique_l M Z.1 first first'
  have ordinalκ : M.IsOrdinal κ := (loc.ordinals_l (ZF.modelsKP Z) owner.transitive owner.code).1
  obtain_dep ⟨_, κSource, _, _, localData⟩ := (it_local_mem_l (kp_pair_l (ZF.modelsKP Z)) owner.code).mp loc
  simp only [ex_short_m, ex_pre_m, Formula.satisfies_conj_iff,
    Formula.satisfies_mem_iff] at localData
  obtain_dep ⟨_, criticalOwner⟩ := owner.rebase_l κSource
    (ordinalκ.transitive ω localData.1.2.2.1)
    (sc_ordinal_small_l Z owner.omega owner.transitive ownerMem owner.theory κSource ordinalκ)
  obtain_dep ⟨_, criticalParent⟩ := agreement.subset_l.alphabet_l Z criticalOwner parent ordinalκ
  have family := (loc.measures_l Z owner.omega (criticalOwner.read_source_l Z)
    criticalOwner.code criticalOwner.theory
    (fun _ space _ spaceMem _ => powers space spaceMem)).transfer_l agreement
  obtain ⟨_, sameTarget, sameArrow⟩ :=
    it_ultra_unique_l Z criticalParent family parentMem model model' ultra ultra'
  subst p' b' f'
  have noDrop {z U : M.Domain} {u : Fin 11 → M.Domain}
      (row : Js_cover_tree_row_d Z ω a z u) (hj : M.mem j (u 0))
      (arrow : It_map_d (u 3) k j U) : ¬ M.mem j (u 9) := by
    intro drop
    have same := row.tree.map_drop k j U j arrow drop
      (row.tree.map_order k j U arrow) (row.tree.order.refl j hj)
    exact KP.mem_irrefl_d (ZF.modelsKP Z) k (same ▸ leftPred.1)
  refine ⟨?_, ?_, ?_, ⟨ν, original, original'⟩, ?_,
    iff_of_false (noDrop lower jv edge) (noDrop upper jw edge')⟩
  · intro q
    exact ⟨fun h => lower.tree.moves.2 i p q op h ▸ op',
      fun h => upper.tree.moves.2 i p q op' h ▸ op⟩
  · intro e
    exact ⟨fun h => lower.tree.models.2 j b e target h ▸ target',
      fun h => upper.tree.models.2 j b e target' h ▸ target⟩
  · intro g
    exact ⟨fun h => js_phalanx_sparse_map_unique_l Z lower.tree.maps edge h ▸ edge',
      fun h => js_phalanx_sparse_map_unique_l Z upper.tree.maps edge' h ▸ edge⟩
  · intro h
    have previous : Rd_entry_d h k (v 1) ↔ Rd_entry_d h k (w 1) :=
      ((lowerOld.tables.order h k).trans (and_iff_left hk)).symm.trans
        ((upperOld.tables.order h k).trans (and_iff_left hk))
    exact (leftPred.2 h).trans ((or_congr Iff.rfl previous).trans (rightPred.2 h).symm)


/-- 由活动步实际算出的各列补全新截取，再用有序截点定理比较另一个截取。
其余入箭头、施加初段、度数、交换值及谓词仍从原树读取。 -/
theoremₛ js_least_witness_nested_cut_of_first_active_move_l
    {ω a s t i j k c d X R Y S K J selected support exchangeValue degree predicate : M.Domain}
    {old v w u : Fin 11 → M.Domain}
    (oldRow : Js_cover_tree_row_d Z ω a j old)
    (lower : Js_cover_tree_row_d Z ω a s v) (upper : Js_cover_tree_row_d Z ω a t w)
    (height : old 0 = j) (lowerOld : Js_cover_tree_restriction_d old v)
    (upperOld : Js_cover_tree_restriction_d old w)
    (last : M.SuccessorOf (v 0) j) (jw : M.mem j (w 0)) (successor : M.SuccessorOf j i)
    (leftPred : It_pred_d (v 1) k j) (rightPred : It_pred_d (w 1) k j)
    (ownerRow : Rd_entry_d i c (old 2)) (parentRow : Rd_entry_d k d (old 2))
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K X R) (parent : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω J Y S)
    (ownerMem : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (parentMem : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (powers : Sc_power_d X)
    (selection : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) selected) (supportLength : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) support)
    (leftChoice : Js_cover_indexed_active_choice_d Z ω i j selected support v)
    (rightChoice : Js_cover_indexed_active_choice_d Z ω i j selected support w)
    (incoming : ∀ h f, h ≠ k → (It_map_d (v 3) h j f ↔ It_map_d (w 3) h j f))
    (lowerApplied : Rd_entry_d j d (v 5)) (upperApplied : Rd_entry_d j d (w 5))
    (lowerLambda : Rd_entry_d i exchangeValue (v 8)) (upperLambda : Rd_entry_d i exchangeValue (w 8))
    (lowerDegree : Rd_entry_d j degree (v 6)) (upperDegree : Rd_entry_d j degree (w 6))
    (lowerPredicate : Rd_entry_d j predicate (v 10))
    (upperPredicate : Rd_entry_d j predicate (w 10))
    (cut : Js_cover_tree_restriction_d u w)
    (inside : M.MemberSubset (v 0) (u 0)) :
    Js_cover_tree_restriction_d v w ∧ Js_cover_tree_restriction_d v u := by
  obtain ⟨move, model, edge, ⟨ν, lowerNu, upperNu⟩, order, drop⟩ :=
    js_least_witness_first_active_move_agreement_l Z oldRow lower upper height lowerOld upperOld
      last.predecessor_mem jw successor leftPred rightPred ownerRow parentRow owner parent
      ownerMem parentMem powers selection supportLength leftChoice rightChoice
  have entryEq {P Q key val : M.Domain}
      (left : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) P) (right : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Q)
      (p : Rd_entry_d key val P) (q : Rd_entry_d key val Q)
      (b : M.Domain) : Rd_entry_d key b P ↔ Rd_entry_d key b Q :=
    ⟨fun h => left.2 key val b p h ▸ q, fun h => right.2 key val b q h ▸ p⟩
  have nodeRead (P : (Fin 11 → M.Domain) → M.Domain → Prop)
      (oldV : ∀ k, P old k ↔ M.mem k (old 0) ∧ P v k)
      (oldW : ∀ k, P old k ↔ M.mem k (old 0) ∧ P w k)
      (bound : ∀ k, P v k → M.mem k (v 0))
      (top : P v j ↔ P w j) :
      ∀ k, P v k ↔ M.mem k (v 0) ∧ P w k := by
    intro k
    have agrees (hk : M.mem k (v 0)) : P v k ↔ P w k := by
      rcases (last k).mp hk with before | same
      · have oldK : M.mem k (old 0) := height.symm ▸ before
        exact ((oldV k).trans (and_iff_right oldK)).symm.trans
          ((oldW k).trans (and_iff_right oldK))
      · have eq := Z.1.eq_of_same_members k j same
        subst k
        exact top
    exact ⟨fun h => ⟨bound k h, (agrees (bound k h)).mp h⟩,
      fun ⟨hk, h⟩ => (agrees hk).mpr h⟩
  have successorRead (P : (Fin 11 → M.Domain) → M.Domain → Prop)
      (oldV : ∀ k, P old k ↔ (∃ n, M.mem n (old 0) ∧ M.SuccessorOf n k) ∧ P v k)
      (oldW : ∀ k, P old k ↔ (∃ n, M.mem n (old 0) ∧ M.SuccessorOf n k) ∧ P w k)
      (bound : ∀ k, P v k → ∃ n, M.mem n (v 0) ∧ M.SuccessorOf n k)
      (top : P v i ↔ P w i) :
      ∀ k, P v k ↔ (∃ n, M.mem n (v 0) ∧ M.SuccessorOf n k) ∧ P w k := by
    intro k
    have agrees (enabled : ∃ n, M.mem n (v 0) ∧ M.SuccessorOf n k) : P v k ↔ P w k := by
      obtain ⟨n, hn, step⟩ := enabled
      rcases (last n).mp hn with before | same
      · have oldK : ∃ n, M.mem n (old 0) ∧ M.SuccessorOf n k :=
          ⟨n, height.symm ▸ before, step⟩
        exact ((oldV k).trans (and_iff_right oldK)).symm.trans
          ((oldW k).trans (and_iff_right oldK))
      · have eq := Z.1.eq_of_same_members n j same
        subst n
        have oi := (lower.tree.order.ordinal.mem last.predecessor_mem).mem successor.predecessor_mem
        have ki : k = i := (successor.predecessor_eq Z.1 oi step).symm
        subst k
        exact top
    exact ⟨fun h => ⟨bound k h, (agrees (bound k h)).mp h⟩,
      fun ⟨hk, h⟩ => (agrees hk).mpr h⟩
  have restriction : Js_cover_tree_restriction_d v w := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro k n
      exact (nodeRead (fun row n => Rd_entry_d k n (row 1))
        (fun n => (lowerOld.tables.order k n).trans and_comm)
        (fun n => (upperOld.tables.order k n).trans and_comm)
        (fun n h => (lower.tree.order.bound k n h).2) (order k) n).trans and_comm
    · intro n b
      exact nodeRead (fun row n => Rd_entry_d n b (row 2))
        (fun n => lowerOld.tables.model n b) (fun n => upperOld.tables.model n b)
        (fun n h => (lower.tree.model_domain n).mpr ⟨b, h⟩) (model b) n
    · intro k₀ n f
      have top : It_map_d (v 3) k₀ j f ↔ It_map_d (w 3) k₀ j f := by
        by_cases eq : k₀ = k
        · subst k₀
          exact edge f
        · exact incoming k₀ f eq
      exact nodeRead (fun row n => It_map_d (row 3) k₀ n f)
        (fun n => lowerOld.tables.map k₀ n f) (fun n => upperOld.tables.map k₀ n f)
        (fun n h => (lower.tree.order.bound k₀ n (lower.tree.map_order k₀ n f h)).2) top n
    · intro k p
      exact successorRead (fun row k => Rd_entry_d k p (row 4))
        (fun k => lowerOld.tables.move k p) (fun k => upperOld.tables.move k p)
        (fun k h => ((lower.tree.move_domain k).mp ⟨p, h⟩).2) (move p) k
    · intro n b
      exact nodeRead (fun row n => Rd_entry_d n b (row 5))
        (fun n => lowerOld.tables.applied n b) (fun n => upperOld.tables.applied n b)
        (fun n h => (lower.tree.applied_bound n b h).1)
        (entryEq lower.tree.applied upper.tree.applied lowerApplied upperApplied b) n
    · intro n d
      exact nodeRead (fun row n => Rd_entry_d n d (row 6))
        (fun n => lowerOld.tables.degree n d) (fun n => upperOld.tables.degree n d)
        (fun n h => (lower.tree.degree_domain n).mpr ⟨d, h⟩)
        (entryEq lower.tree.degrees upper.tree.degrees lowerDegree upperDegree d) n
    · intro k b
      exact successorRead (fun row k => Rd_entry_d k b (row 7))
        (fun k => lowerOld.tables.nu k b) (fun k => upperOld.tables.nu k b)
        (fun k h => (lower.tree.nu_domain k).mp ⟨b, h⟩)
        (entryEq lower.tree.nus upper.tree.nus lowerNu upperNu b) k
    · intro k b
      exact successorRead (fun row k => Rd_entry_d k b (row 8))
        (fun k => lowerOld.tables.lambda k b) (fun k => upperOld.tables.lambda k b)
        (fun k h => (lower.tree.lambda_domain k).mp ⟨b, h⟩)
        (entryEq lower.tree.lambdas upper.tree.lambdas lowerLambda upperLambda b) k
    · intro n
      exact (nodeRead (fun row n => M.mem n (row 9))
        (fun n => (lowerOld.tables.drop n).trans and_comm)
        (fun n => (upperOld.tables.drop n).trans and_comm)
        (fun n h => (lower.tree.drop_bound n h).1) drop n).trans and_comm
    · intro n b
      exact nodeRead (fun row n => Rd_entry_d n b (row 10))
        (fun n => lowerOld.predicates n b) (fun n => upperOld.predicates n b)
        (fun n h => (lower.predicates.2.2 n).mpr ⟨b, h⟩)
        (entryEq lower.predicates.2.1 upper.predicates.2.1 lowerPredicate upperPredicate b) n
  exact ⟨restriction, Js_cover_tree_restriction_d.of_ordered_cuts_l restriction cut inside⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

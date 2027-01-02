import Conjectures.YesMetaSetTheory.JensenSteelShortUltrapowerImageDiagonal.StackNonuniversalBirthStrategyRegistration
import Conjectures.YesMetaSetTheory.NeemanPenaltyCriticalSchedule.TreePrefixRead


/-! # Jensen–Steel 4.24 Claim 2 的原极限应答回读 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 原上方策略将位置延长一个结点。各列保留原位置的限制读数。 -/
structure Js_stack_limit_reply_d
    (ω root s T Q J len U W K : M.Domain) : Prop where
  successor : M.SuccessorOf len s
  tree : ∃ E, It_tree_core_d Z ω root len U W K E
  terminal : ∃ c Y S, Rd_entry_d s c W ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) c Y S
  order : ∀ i j, Rd_entry_d i j T ↔ Rd_entry_d i j U ∧ M.mem j s
  model : ∀ i c, Rd_entry_d i c Q ↔ M.mem i s ∧ Rd_entry_d i c W
  map : ∀ i j f, It_map_d J i j f ↔ M.mem j s ∧ It_map_d K i j f

/-- 由原终点的严格前驱及原映射列取得上方应答的枝与实际入腿。 -/
theoremₛ js_stack_branch_realizer_of_limit_reply_l
    {ω root s T Q J len U W K B : M.Domain}
    (limit : M.IsLimitOrdinal s)
    (reply : Js_stack_limit_reply_d Z ω root s T Q J len U W K)
    (readB : ∀ i, M.mem i B ↔ M.mem i s ∧ Rd_entry_d i s U) :
    It_branch_d s T B ∧ ∃ Y S P, It_realizer_d Z B Q J Y S P ∧ Wf_rel_d Y S := by
  obtain_dep ⟨E, tree⟩ := reply.tree
  obtain_dep ⟨T₀, Q₀, J₀, _E₀, B₀, c, Y, S, P, _, row, branch, index, cone, _, _,
    orderRead, modelRead, mapRead, _⟩ :=
    tree.limit_prefix_read_l Z reply.successor.predecessor_mem limit
  have sameBranch := Z.1.eq_of_same_members B₀ B fun i => (index i).trans (readB i).symm
  subst B₀
  have order i j := (reply.order i j).trans (orderRead i j).symm
  have model i d := (reply.model i d).trans (modelRead i d).symm
  have map i j f := (reply.map i j f).trans (mapRead i j f).symm
  have prefixBranch : It_branch_d s T B :=
    ⟨branch.subset, fun i j hi hj => (branch.chain i j hi hj).imp
      (order i j).mpr (order j i).mpr,
      fun i j ij hj => branch.down i j ((order i j).mp ij) hj, branch.cofinal⟩
  obtain_dep ⟨d, V, R, hit, literal⟩ := reply.terminal
  have sameCode := tree.diagram.model_function.2 s d c hit row
  have terminalWF : It_wf_d (kp_pair_l (ZF.modelsKP Z)) c := sameCode ▸ it_wf_mem_l (ZF.modelsKP Z) literal
  have realizer := cone.toIt_embedding_d.realizer_l Z tree.omega
  refine ⟨prefixBranch, Y, S, P, ⟨realizer.function, realizer.domain, ?_, ?_⟩,
    terminalWF.read_l (kp_pair_l (ZF.modelsKP Z)) cone.model⟩
  · intro i f d X R hf hd mx
    exact realizer.maps i f d X R hf ((model i d).mp hd) mx
  · intro i j f p q hf hp hq
    exact realizer.commute i j f p q ((map i j f).mp hf) hp hq

/-- 原位置复制图及原策略选出的实际后继树图。后者仍以原上方位置为索引。 -/
structure Js_stack_countable_prefix_replies_d (ω root D D' H Fcopy Freply : M.Domain) : Prop where
  positions : Fn0_d D D' Fcopy
  copies : ∀ t t', Rd_entry_d t t' Fcopy →
    ∃ s T Q J T' Q' J', Rd_quad_d t s T Q J ∧ Rd_quad_d t' s T' Q' J' ∧
      M.IsLimitOrdinal s ∧ (∃ f, M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f s ω) ∧
      Js_stack_initial_segment_copy_d Z ω s T Q J T' Q' J'
  replies : Fn0_d D' H Freply
  legal : ∀ t' r, Rd_entry_d t' r Freply →
    ∃ s T Q J len U W K, Rd_quad_d t' s T Q J ∧ Rd_quad_d r len U W K ∧
      M.IsLimitOrdinal s ∧ Js_stack_limit_reply_d Z ω root s T Q J len U W K

private set_predicate Js_stack_limit_reply_branch_d / js_stack_limit_reply_branch_m (F t B) in M
    using Z.1 :=
  ⟪∃ r s T Q J len U W K, rd_entry0_sat_l(t, r, F) ∧
    Rd_quad_d(t, s, T, Q, J) ∧ Rd_quad_d(r, len, U, W, K) ∧
    (∀ i, i ∈ B ↔ i ∈ s ∧ rd_entry0_sat_l(i, s, U))⟫

/-- 按实际终点的唯一严格前驱集构造内部应答函数。复制图和位置码直接沿用。 -/
theoremₛ js_stack_countable_position_copy_of_limit_replies_l
    {ω root D D' H Fcopy Freply : M.Domain}
    (plays : Js_stack_countable_prefix_replies_d Z ω root D D' H Fcopy Freply) :
    ∃ A Fresponse, Js_stack_countable_position_copy_d Z ω D D' A Fcopy Fresponse ∧
      ∀ t B, Rd_entry_d t B Fresponse ↔ M.mem t D' ∧
        ∃ r s T Q J len U W K, Rd_entry_d t r Freply ∧
          Rd_quad_d t s T Q J ∧ Rd_quad_d r len U W K ∧
          ∀ i, M.mem i B ↔ M.mem i s ∧ Rd_entry_d i s U := by
  obtainₛ A, _range, Fresponse, function, read :=
    ⟪t ∈ D' ↦ B | Js_stack_limit_reply_branch_d(Freply, t, B)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro t ht
    obtain_dep ⟨r, _, hit⟩ := plays.replies.2.1 t ht
    obtain_dep ⟨s, T, Q, J, len, U, W, K, code, answer, _, _⟩ := plays.legal t r hit
    obtainₛ B, branch := ⟪i ∈ s | Rd_entry_d(i, s, U)⟫
    exact ⟨B, r, s, T, Q, J, len, U, W, K, hit, code, answer, branch⟩
  case unique =>
    intro t _ B B' first second
    obtain_dep ⟨r, s, T, Q, J, len, U, W, K, hit, code, answer, branch⟩ := first
    obtain_dep ⟨r', s', T', Q', J', len', U', W', K', hit', code', answer', branch'⟩ := second
    have sameReply := (fn0_function_l (ZF.modelsKP Z) plays.replies).1.2 t r' r hit' hit
    subst r'
    have sameLength := (code'.unique_l code).1
    have sameOrder := (answer'.unique_l answer).2.1
    subst s' U'
    exact Z.1.eq_of_same_members B B' fun i => (branch i).trans (branch' i).symm
  refine ⟨A, Fresponse, ⟨plays.positions, fn0_of_function_l (ZF.modelsKP Z) function, plays.copies, ?_⟩, read⟩
  intro t B s T Q J response code
  obtain_dep ⟨_, r, s', T', Q', J', len, U, W, K, hit, position, answer, branch⟩ :=
    (read t B).mp response
  obtain ⟨rfl, rfl, rfl, rfl⟩ := position.unique_l code
  obtain_dep ⟨s₀, T₀, Q₀, J₀, len₀, U₀, W₀, K₀, position₀, answer₀, limit, reply⟩ :=
    plays.legal t r hit
  obtain ⟨rfl, rfl, rfl, rfl⟩ := position₀.unique_l code
  obtain ⟨rfl, rfl, rfl, rfl⟩ := answer₀.unique_l answer
  exact js_stack_branch_realizer_of_limit_reply_l Z limit reply branch

/-- 在原出生后继反证中，登记使用原右末模型的实际应答树产生的应答图。 -/
theoremₛ js_stack_nonuniversal_successor_cut_of_limit_replies_l
    {ω Ω F N Rrel G n C E U b δ lam R : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω Ω F N Rrel)
    (next : Js_internal_cardinal_successor_d Z N Ω lam)
    (on : M.IsOrdinal n) (last : Ja_value_d G n N)
    (acceptable : Ra_acceptable_d (ZF.modelsKP Z) G n) (indexed : Je_seq_indexed_d G)
    (cardinalΩ : ∀ ξ f, M.mem ξ Ω → M.mem f N → ¬ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ξ Ω)
    (base : Ra_level_d G R) (rU : M.MemberSubset R U)
    (ob : M.IsOrdinal b) (oδ : M.IsOrdinal δ)
    (stack : Ja_value_d G b U) (height : Ra_height_d δ U) (ΩU : M.mem Ω U)
    (passive : Je_seq_passive_cut_d G δ E) (bound : M.MemberSubset δ lam)
    (legal : M.Domain → M.Domain → Prop)
    (copiesAndReplies : ∀ {root i V r η P T : M.Domain}, Smem_d (kp_pair_l (ZF.modelsKP Z)) root N Rrel →
      Js_stack_birth_archive_candidate_d Z ω Ω G N R i V r η P T →
      ∃ D D' H Fcopy Freply, (∀ t, M.mem t D ↔ legal r t) ∧
        Js_stack_countable_prefix_replies_d Z ω root D D' H Fcopy Freply)
    (registerCandidate : ∀ {i V r η P T D A Ψ : M.Domain},
      Js_stack_birth_archive_candidate_d Z ω Ω G N R i V r η P T →
      (∀ t, M.mem t D ↔ legal r t) → Js_stack_countable_limit_responses_d Z ω D A Ψ →
      ∃ r', M.mem r' C ∧ Rd_quad_d r' V η P T)
    (members : ∀ x, M.mem x U ↔
      ∃ r V η P T, M.mem r C ∧ Rd_quad_d r V η P T ∧ M.mem x V) :
    ∃ β L, M.mem β n ∧ M.mem L N ∧ M.IsLimitOrdinal β ∧
      Ja_value_d G β L ∧ Ra_height_d lam L ∧ U = L ∧ δ = lam ∧ Je_seq_passive_cut_d G lam E := by
  obtain_dep ⟨root, model⟩ := source.code
  refine js_stack_nonuniversal_successor_cut_of_copied_responses_l Z source next on last
    acceptable indexed cardinalΩ base rU ob oδ stack height ΩU passive bound legal ?_
      registerCandidate members
  intro i V r η P T candidate
  obtain_dep ⟨D, D', H, Fcopy, Freply, positions, plays⟩ := copiesAndReplies model candidate
  obtain_dep ⟨A, Fresponse, copied, _⟩ := js_stack_countable_position_copy_of_limit_replies_l Z plays
  exact ⟨D, D', A, Fcopy, Fresponse, positions, copied⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

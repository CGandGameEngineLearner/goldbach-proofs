import Conjectures.YesMetaSetTheory.JensenSteelLimitTreeCoreFromPrefix.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessLimitCoreFromPrefixes
import Conjectures.YesMetaSetTheory.JensenSteelOrderedCoverWitnessCuts.CoverLeastWitnessCoherentPrefixes
import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement.CoverLeastWitnessTerminalBranches

/-! # Claim 5.4：从实际极限核心与前缀策略入腿生产共同锥

本叶不接受既定共同锥、复制表或复制档案。首先，同一原树的两个最短见证
前缀若以同一节点为末节点，则其末模型码、底层集合与 Membership 关系由
原模型表的函数性及 `smdl_unique_l` 唯一确定。其次，给定包含极限节点的
实际 `It_tree_core_d`，用 `limit_prefix_read_l` 读出该极限节点的规范锥；
每条最短前缀的策略入腿若进入同一极限，便由真实模型行读回成为这个锥的
初等入腿。因此输出是实际直极限的共同锥模型，而不是对既有锥的拉回。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 不同最短见证前缀共享同一末节点时，末模型图完全一致。 -/
theoremₛ js_least_witness_terminal_model_agrees_of_shared_pivot_l
    {ω a δ F B W : M.Domain} {u : Fin 11 → M.Domain}
    (source : Js_cover_terminal_branch_record_d Z ω a δ F B W u)
    {n r m t : M.Domain} {v w : Fin 11 → M.Domain}
    (nr : Rd_entry_d n r F) (mt : Rd_entry_d m t F)
    (codev : Rt_tuple_d v r) (codew : Rt_tuple_d w t)
    {i d e X R Y S : M.Domain}
    (_lastv : M.SuccessorOf (v 0) i) (_lastw : M.SuccessorOf (w 0) i)
    (rowv : Rd_entry_d i d (v 2)) (roww : Rd_entry_d i e (w 2))
    (modelv : Smdl_d (kp_pair_l (ZF.modelsKP Z)) d X R) (modelw : Smdl_d (kp_pair_l (ZF.modelsKP Z)) e Y S) :
    d = e ∧ X = Y ∧ R = S := by
  have cv := source.family.row_cut_l Z nr codev
  have cw := source.family.row_cut_l Z mt codew
  have rowvU : Rd_entry_d i d (u 2) :=
    (cv.restriction.tables.model i d).mp rowv |>.2
  have rowwU : Rd_entry_d i e (u 2) :=
    (cw.restriction.tables.model i e).mp roww |>.2
  have de : d = e := source.family.ambient.tree.models.2 i d e rowvU rowwU
  subst e
  have eq := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) modelw modelv
  exact ⟨rfl, eq.1.symm, eq.2.symm⟩

/-- 实际极限核心与前缀策略的非下降入腿共同生产 passive 候选的共同锥。

    `readModels` 是实际核心对原前缀并模型行的读回；`prefixStrategyLegs`
    是前缀策略给每个最短见证末节点进入极限 `δ` 的真实映射。核心图本身
    保证这些映射为初等映射。结论同时给出极限锥、其实际入腿图读回、良基
    分支条件，以及每个最短见证末模型进入同一锥模型的初等入腿。 -/
theoremₛ js_least_witness_passive_limit_common_cone_of_actual_prefix_legs_l
    {ω c₀ a δ F B W β T Q G E : M.Domain} {u V : Fin 11 → M.Domain}
    (source : Js_cover_terminal_branch_record_d Z ω a δ F B W u)
    (un : Js_cover_prefix_union_d F δ V)
    (core : It_tree_core_d Z ω c₀ β T Q G E)
    (hδ : M.mem δ β) (limit : M.IsLimitOrdinal δ)
    (readModels : ∀ i c, M.mem i δ →
      (Rd_entry_d i c Q ↔ Rd_entry_d i c (V 2)))
    (prefixStrategyLegs : ∀ {n r : M.Domain} {v : Fin 11 → M.Domain} {i : M.Domain},
      Rd_entry_d n r F → Rt_tuple_d v r → M.SuccessorOf (v 0) i →
      ∃ f, It_map_d G i δ f) :
    ∃ U₀ Q₀ G₀ E₀ B c X R P,
      It_tree_core_d Z ω c₀ δ U₀ Q₀ G₀ E₀ ∧
      It_branch_d δ U₀ B ∧
      It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B Q₀ G₀ c X R P ∧
      (∀ i f, Rd_entry_d i f P ↔ M.mem i B ∧ It_map_d G i δ f) ∧
      (Wf_rel_d X R → It_wf_branch_d Z ω δ U₀ Q₀ G₀ B) ∧
      ∀ {n r : M.Domain} {v : Fin 11 → M.Domain},
        Rd_entry_d n r F → Rt_tuple_d v r →
        ∃ i d Y S,
          M.SuccessorOf (v 0) i ∧ Rd_entry_d i d (v 2) ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) d Y S ∧
          M.mem i B ∧ ∃ p, Rd_entry_d i p P ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω d c Y X p := by
  obtain_dep ⟨U₀, Q₀, G₀, E₀, B, c, X, R, P, prefixCore, _row, branch, readB,
      cone, readP, wf, _orderRead, modelRead, _mapRead, _moveRead⟩ :=
    core.limit_prefix_read_l Z hδ limit
  refine ⟨U₀, Q₀, G₀, E₀, B, c, X, R, P, prefixCore, branch, cone, readP, wf, ?_⟩
  intro n r v nr code
  have cv := source.family.row_cut_l Z nr code
  obtain ⟨i, d, Y, S, last, row, model, _agree⟩ := cv.witness
  obtain_dep ⟨f, hf⟩ := prefixStrategyLegs nr code last
  have edge : Rd_entry_d i δ T := core.diagram.map_bound_l Z hf
  have hiδ : M.mem i δ := cv.row.bounded i last.predecessor_mem
  have hiB : M.mem i B := (readB i).mpr ⟨hiδ, edge⟩
  have rowV : Rd_entry_d i d (V 2) :=
    ((un.restriction nr code).tables.model i d).mp row |>.2
  have rowQ : Rd_entry_d i d Q := (readModels i d hiδ).mpr rowV
  have rowQ₀ : Rd_entry_d i d Q₀ := (modelRead i d).mpr ⟨hiδ, rowQ⟩
  have hp : Rd_entry_d i f P := (readP i f).mpr ⟨hiB, hf⟩
  exact ⟨i, d, Y, S, last, row, model, hiB, f, hp,
    cone.elementary i f d Y S hp rowQ₀ model⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

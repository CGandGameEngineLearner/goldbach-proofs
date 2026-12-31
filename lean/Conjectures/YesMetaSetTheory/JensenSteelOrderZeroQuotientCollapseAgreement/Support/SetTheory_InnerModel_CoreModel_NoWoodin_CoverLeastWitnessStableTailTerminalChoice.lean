import Conjectures.YesMetaSetTheory.JensenSteelStagewiseTauRestrictedStackSelection.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessLimitStableTailMaps
import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessLimitActiveTopSuccessor
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroQuotientCollapseAgreement.Support.IterationFrameCoreExtension

/-!
# Claim 5.4：稳定枝尾在原活动终端上的保持

本叶消费 `js_least_witness_limit_stable_tail_assembly_l` 已经生产的含顶极限图、
枝尾成员性、旧图映射读回和旧前驱列读回，不重新构造或输出稳定枝尾。实际活动
应用给出极限结点 `s` 上的所属模型、其下父模型 `d`、目标模型 `b`、超幂箭头
`j` 和操作码 `p`；载荷 `It_payload_d p κ ν G` 保留原扩张子索引 `κ`、短索引
`ν` 与短图 `G`。

`it_tree_extend_core_l` 随后把这一真实活动行登记为 `s` 的
正常后继步。新结论不仅是重新包装该步：同一操作码在新操作列中唯一，且稳定
枝尾 `H` 上的每个原映射和原前驱列都穿过含顶极限图与后继图逐点保持。这里不
假定最终树可迭代、不输入终端成功证书，也不处理被动分支。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

include Z

/-- 将已构造稳定枝尾的读回接入真实活动终端。

    `limitCore` 是长度 `α` 的含顶极限树，`succ : M.SuccessorOf α s` 表明
    `s` 是其极限顶。`tailInside`、`tailMaps`、`tailPreds` 分别消费稳定枝尾
    装配的枝包含、含顶极限图对旧图的精确读回、以及含顶极限树序对旧树序的
    精确读回；`parentTail` 保证本次活动步的父结点位于同一稳定枝尾。

    输出包含实际后继图、`It_step_d`、扩展、同一载荷的唯一操作登记，以及
    `H` 上原映射与原前驱列在新图中的保持。定理不输出 `H` 或枝尾几何。 -/
theoremₛ js_least_witness_limit_stable_tail_active_terminal_choice_l
    {ω c₀ α s k H κ ν G owner d b j p Y S Yb Sb
      Ulim Qlim Glim Elim Torig Gorig : M.Domain}
    (limitCore : It_tree_core_d Z ω c₀ α Ulim Qlim Glim Elim)
    (limit : M.IsLimitOrdinal s)
    (tailInside : ∀ x, M.mem x H → M.mem x s)
    (tailMaps : ∀ x y f, M.mem x H → M.mem y H →
      (It_map_d Glim x y f ↔ It_map_d Gorig x y f))
    (tailPreds : ∀ x y, M.mem y H →
      (It_pred_d Ulim x y ↔ It_pred_d Torig x y))
    (parentTail : M.mem k H)
    (succ : M.SuccessorOf α s)
    (sourceRow : Rd_entry_d s owner Qlim)
    (parentRow : Rd_entry_d k d Qlim)
    (limitModel : Smdl_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (targetModel : Smdl_d (kp_pair_l (ZF.modelsKP Z)) b Yb Sb)
    (application : Js_least_witness_limit_active_top_application_d Z (kp_pair_l (ZF.modelsKP Z))
      ω κ ν G owner d b j p) :
    ∃ β U Q' G' E',
      It_tree_core_d Z ω c₀ β U Q' G' E' ∧
      It_step_d Z ω U Q' G' E' s α ∧
      It_extension_d α s k Ulim Qlim Glim Elim β U Q' G' E' ∧
      Rd_entry_d s p E' ∧
      It_payload_d p κ ν G ∧
      (∀ q, Rd_entry_d s q E' → q = p) ∧
      M.mem k s ∧
      (∀ x y f, M.mem x H → M.mem y H →
        (It_map_d G' x y f ↔ It_map_d Gorig x y f)) ∧
      (∀ x y, M.mem y H →
        (It_pred_d U x y ↔ It_pred_d Torig x y)) := by
  have ultraMap : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω d b Y Yb j :=
    application.ultra.elementary_l Z limitModel targetModel
  obtain_dep ⟨β, U, Q', G', E', hβ, nextCore, orderRead, modelRead, mapRead,
      moveRead, _edge, _⟩ :=
    it_tree_extend_core_l Z limitCore succ sourceRow parentRow limitModel targetModel
      ultraMap (Or.inr application.active)
  have extension : It_extension_d α s k Ulim Qlim Glim Elim β U Q' G' E' :=
    ⟨hβ, orderRead,
      fun i a old => (modelRead i a).mpr (Or.inl old), mapRead,
      fun i a old => (moveRead i a).mpr (Or.inl old),
      fun i a different => (moveRead i a).trans
        ⟨fun row => row.elim id (fun added => (different added.1).elim), Or.inl⟩⟩
  have step : It_step_d Z ω U Q' G' E' s α :=
    nextCore.steps s α hβ.predecessor_mem succ
  have moved : Rd_entry_d s p E' :=
    (moveRead s p).mpr (Or.inr ⟨rfl, rfl⟩)
  have moveUnique : ∀ q, Rd_entry_d s q E' → q = p :=
    fun q hq => nextCore.move_function.2 s q p hq moved
  have parentMem : M.mem k s := tailInside k parentTail
  have finalTailMaps (x y f : M.Domain) (hx : M.mem x H) (hy : M.mem y H) :
      It_map_d G' x y f ↔ It_map_d Gorig x y f := by
    have hyα : M.mem y α :=
      limitCore.diagram.order.ordinal.transitive s succ.predecessor_mem y
        (tailInside y hy)
    exact (mapRead x y f hyα).trans (tailMaps x y f hx hy)
  have successorPreds {x y : M.Domain} (hy : M.mem y s) :
      It_pred_d U x y ↔ It_pred_d Ulim x y := by
    have belowNew {t : M.Domain} (ht : M.mem t s) : t ≠ α := by
      intro eq
      exact KP.mem_irrefl_d (ZF.modelsKP Z) α
        (eq ▸ limitCore.diagram.order.ordinal.transitive s succ.predecessor_mem t ht)
    have edgeRead {t : M.Domain} (ht : M.mem t s) (r : M.Domain) :
        Rd_entry_d r t U ↔ Rd_entry_d r t Ulim := by
      refine (orderRead r t).trans ?_
      constructor
      · rintro (old | ⟨eq, _⟩)
        · exact old
        · exact (belowNew ht eq).elim
      · exact Or.inl
    constructor
    · rintro ⟨hxy, hpred⟩
      have hx : M.mem x s := limit.1.transitive y hy x hxy
      refine ⟨hxy, fun r => ?_⟩
      exact (edgeRead hy r).symm.trans
        ((hpred r).trans (or_congr Iff.rfl (edgeRead hx r)))
    · rintro ⟨hxy, hpred⟩
      have hx : M.mem x s := limit.1.transitive y hy x hxy
      refine ⟨hxy, fun r => ?_⟩
      exact (edgeRead hy r).trans
        ((hpred r).trans (or_congr Iff.rfl (edgeRead hx r).symm))
  have finalTailPreds (x y : M.Domain) (hy : M.mem y H) :
      It_pred_d U x y ↔ It_pred_d Torig x y :=
    (successorPreds (tailInside y hy)).trans (tailPreds x y hy)
  exact ⟨β, U, Q', G', E', nextCore, step, extension,
    moved, application.payload, moveUnique, parentMem, finalTailMaps, finalTailPreds⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

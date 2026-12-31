import Conjectures.YesMetaSetTheory.JensenSteelStagewiseTauRestrictedStackSelection.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessLimitStableTailMaps
import Conjectures.YesMetaSetTheory.IterationLimitPrefix.Proof
import Conjectures.YesMetaSetTheory.NeemanPenaltyCriticalSchedule.TreePrefixRead

/-
# Claim 5.4：从原连续前缀生产含顶树核心

既有稳定尾装配已经给出极限锥、含顶图和旧腿读回，但没有把原前缀的操作图
装入 `It_tree_core_d`。本叶使用 `limit_prefix_read_l` 的真实前缀操作图，先
证明添入极限顶后的操作定义域、旧后继步和旧极限条件，再输出完整树核心。
极限顶没有操作；旧操作逐行保留，不假定新旧操作图相等。

稳定尾版本同时保留第 100 轮生产的尾段几何，并把含顶图上的尾段映射、前驱列、
顶模型行和父模型行交给第 102 轮活动顶消费者。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

include Z

/-- 原前缀的真实操作图在添入极限顶后仍满足完整树核心。

    新高度是原极限高度的序数后继。操作图直接取前缀树的操作图；其定义域
    正好是旧后继结点，因为极限顶不可能是任何结点的序数后继。输出还给出
    旧序、旧模型行、旧映射和旧 `It_step_d` 的双向读回。 -/
theoremₛ js_least_witness_limit_top_core_of_prefix_l
    {ω c₀ α U₀ Q₀ G₀ E₀ B d X R P : M.Domain}
    (oldCore : It_tree_core_d Z ω c₀ α U₀ Q₀ G₀ E₀)
    (limit : M.IsLimitOrdinal α)
    (branch : It_branch_d α U₀ B)
    (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B Q₀ G₀ d X R P) :
    ∃ β U Q' G' e,
      M.SuccessorOf β α ∧
      It_tree_core_d Z ω c₀ β U Q' G' E₀ ∧
      (∀ i j, Rd_entry_d i j U ↔ Rd_entry_d i j U₀ ∨
        j = α ∧ (i = α ∨ M.mem i B)) ∧
      (∀ i c, Rd_entry_d i c Q' ↔ Rd_entry_d i c Q₀ ∨ i = α ∧ c = d) ∧
      (∀ i j f, It_map_d G' i j f ↔ It_finish_d α G₀ P e i j f) ∧
      (∀ i j, M.mem j α → (Rd_entry_d i j U ↔ Rd_entry_d i j U₀)) ∧
      (∀ i c, M.mem i α → (Rd_entry_d i c Q' ↔ Rd_entry_d i c Q₀)) ∧
      (∀ i j f, M.mem j α → (It_map_d G' i j f ↔ It_map_d G₀ i j f)) ∧
      (∀ p, ¬ Rd_entry_d α p E₀) ∧
      (∀ i j, M.mem j α → M.SuccessorOf j i →
        (It_step_d Z ω U Q' G' E₀ i j ↔ It_step_d Z ω U₀ Q₀ G₀ E₀ i j)) := by
  obtain_dep ⟨β, U, Q', G', e, hβ, diagram, readU, readQ, readG⟩ :=
    it_limit_diagram_l Z oldCore.omega oldCore.diagram limit branch cone
  have no : ¬ M.mem α α := fun h =>
    oldCore.diagram.order.ordinal.wellOrder.linear.irrefl α h h
  have older (η : M.Domain) (hη : M.mem η β) : M.mem η α ∨ η = α :=
    ((hβ η).mp hη).imp_right (Z.1.eq_of_same_members η α)
  have belowSuccessor {η i : M.Domain} (hη : M.mem η β)
      (hs : M.SuccessorOf η i) : M.mem η α := by
    rcases older η hη with h | rfl
    · exact h
    · exact (it_successor_not_limit_l Z.1
        (oldCore.diagram.order.ordinal.mem hs.predecessor_mem) hs limit).elim
  have oldOrder (i j : M.Domain) (hj : M.mem j α) :
      Rd_entry_d i j U ↔ Rd_entry_d i j U₀ :=
    (readU i j).trans
      ⟨fun h => h.elim id (fun h => (no (h.1 ▸ hj)).elim), Or.inl⟩
  have oldModel (i c : M.Domain) (hi : M.mem i α) :
      Rd_entry_d i c Q' ↔ Rd_entry_d i c Q₀ :=
    (readQ i c).trans
      ⟨fun h => h.elim id (fun h => (no (h.1 ▸ hi)).elim), Or.inl⟩
  have oldMap (i j f : M.Domain) (hj : M.mem j α) :
      It_map_d G' i j f ↔ It_map_d G₀ i j f := by
    refine (readG i j f).trans ⟨?_, Or.inl⟩
    intro h
    rcases h with h | ⟨eq, _⟩
    · exact h
    · exact (no (eq ▸ hj)).elim
  have noMove (p : M.Domain) : ¬ Rd_entry_d α p E₀ := by
    intro hp
    obtain_dep ⟨j, hj, hs⟩ := (oldCore.move_domain α).mp ⟨p, hp⟩
    exact KP.mem_irrefl_d (ZF.modelsKP Z) α
      (oldCore.diagram.order.ordinal.transitive j hj α hs.predecessor_mem)
  have moveDomain (i : M.Domain) :
      (∃ p, Rd_entry_d i p E₀) ↔ ∃ j, M.mem j β ∧ M.SuccessorOf j i := by
    constructor
    · rintro ⟨p, hp⟩
      obtain_dep ⟨j, hj, hs⟩ := (oldCore.move_domain i).mp ⟨p, hp⟩
      exact ⟨j, (hβ j).mpr (Or.inl hj), hs⟩
    · rintro ⟨j, hj, hs⟩
      obtain_dep ⟨p, hp⟩ :=
        (oldCore.move_domain i).mpr ⟨j, belowSuccessor hj hs, hs⟩
      exact ⟨p, hp⟩
  have root (z : M.Domain) (hz : ∀ x, ¬ M.mem x z) : Rd_entry_d z c₀ Q' :=
    (readQ z c₀).mpr (Or.inl (oldCore.root z hz))
  have stepForward (i j : M.Domain) (hj : M.mem j β) (hs : M.SuccessorOf j i) :
      It_step_d Z ω U₀ Q₀ G₀ E₀ i j → It_step_d Z ω U Q' G' E₀ i j := by
    intro old
    have hjα : M.mem j α := belowSuccessor hj hs
    obtain_dep ⟨k, c, d, b, f, p, ⟨hkj, pred⟩, hc, hd, hb, hf, hp, valid⟩ :=
      old
    have hiα : M.mem i α :=
      oldCore.diagram.order.ordinal.transitive j hjα i hs.predecessor_mem
    have hkα : M.mem k α :=
      oldCore.diagram.order.ordinal.transitive j hjα k hkj
    have pred' : It_pred_d U k j :=
      ⟨hkj, fun l => (oldOrder l j hjα).trans
        ((pred l).trans (or_congr Iff.rfl (oldOrder l k hkα).symm))⟩
    exact_pack ⟨k, c, d, b, f, p, pred',
      (oldModel i c hiα).mpr hc, (oldModel k d hkα).mpr hd,
      (oldModel j b hjα).mpr hb, (oldMap k j f hjα).mpr hf, hp, valid⟩
  have stepBackward (i j : M.Domain) (hj : M.mem j β) (hs : M.SuccessorOf j i) :
      It_step_d Z ω U Q' G' E₀ i j → It_step_d Z ω U₀ Q₀ G₀ E₀ i j := by
    have hjα : M.mem j α := belowSuccessor hj hs
    rintro ⟨k, c, d, b, f, p, ⟨hkj, pred⟩, hc, hd, hb, hf, hp, valid⟩
    have hiα : M.mem i α :=
      oldCore.diagram.order.ordinal.transitive j hjα i hs.predecessor_mem
    have hkα : M.mem k α :=
      oldCore.diagram.order.ordinal.transitive j hjα k hkj
    have pred' : It_pred_d U₀ k j :=
      ⟨hkj, fun l => (oldOrder l j hjα).symm.trans
        ((pred l).trans (or_congr Iff.rfl (oldOrder l k hkα)))⟩
    exact_pack ⟨k, c, d, b, f, p, pred',
      (oldModel i c hiα).mp hc, (oldModel k d hkα).mp hd,
      (oldModel j b hjα).mp hb, (oldMap k j f hjα).mp hf, hp, valid⟩
  have stepRead (i j : M.Domain) (hj : M.mem j α) (hs : M.SuccessorOf j i) :
      It_step_d Z ω U Q' G' E₀ i j ↔ It_step_d Z ω U₀ Q₀ G₀ E₀ i j := by
    have hjβ : M.mem j β := (hβ j).mpr (Or.inl hj)
    exact ⟨stepBackward i j hjβ hs, stepForward i j hjβ hs⟩
  have limits (δ : M.Domain) (hδ : M.mem δ β) (hl : M.IsLimitOrdinal δ) :
      It_limit_d U Q' G' δ := by
    rcases older δ hδ with hδα | eq
    · intro c X R hc tag y hy
      obtain_dep ⟨i, hi, hiδ, f, hf, x, hxy⟩ :=
        oldCore.limits δ hδα hl c X R ((oldModel δ c hδα).mp hc) tag y hy
      exact_pack ⟨i, hi, (oldOrder i δ hδα).mpr hiδ,
        f, (oldMap i δ f hδα).mpr hf, x, hxy⟩
    · subst δ
      intro c X R hc tag y hy
      have hcd : c = d := by
        rcases (readQ α c).mp hc with old | ⟨_, eq⟩
        · exact (no ((oldCore.diagram.model_domain α).mpr ⟨c, old⟩)).elim
        · exact eq
      subst c
      obtain_dep ⟨X', R', model'⟩ := diagram.models α d hc
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M tag model'.1
      obtain ⟨rfl, rfl⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) model' cone.model
      obtain_dep ⟨i, f, x, hif, hxy⟩ := cone.cover y hy
      have hiB : M.mem i B := (cone.domain i).mpr ⟨f, hif⟩
      have hiα : M.mem i α := branch.subset i hiB
      have hiEdge : Rd_entry_d i α U :=
        (readU i α).mpr (Or.inr ⟨rfl, Or.inr hiB⟩)
      have hmap : It_map_d G' i α f :=
        (readG i α f).mpr (Or.inr ⟨rfl, Or.inr hif⟩)
      exact_pack ⟨i, hiα, hiEdge, f, hmap, x, hxy⟩
  have core : It_tree_core_d Z ω c₀ β U Q' G' E₀ :=
    { omega := oldCore.omega
      diagram := diagram
      root := root
      move_function := oldCore.move_function
      move_domain := moveDomain
      steps := fun i j hj hs => stepForward i j hj hs (oldCore.steps i j (belowSuccessor hj hs) hs)
      limits := limits }
  exact ⟨β, U, Q', G', e, hβ, core, readU, readQ, readG,
    oldOrder, oldModel, oldMap, noMove, stepRead⟩

/-- 第 100 轮稳定尾段与第 102 轮所需含顶核心之间的实际生产接口。

    输出保留旧稳定尾段的读取式，并新增完整 `It_tree_core_d`、顶模型行、
    所选父模型行、尾段映射/前驱列读回以及极限顶无操作。活动顶消费者只需
    再提供真实活动应用及当前父结点位于尾段等实际数据。 -/
theoremₛ js_least_witness_limit_stable_tail_core_from_prefixes_l
    {ω c₀ a s F B W Δ : M.Domain} {u U V : Fin 11 → M.Domain}
    (source : Js_cover_branch_source_d Z ω a s F B W u)
    (un : Js_cover_prefix_union_d F s U)
    (ambient : Js_cover_tree_row_d Z ω a (V 0) V)
    (cut : Js_cover_tree_restriction_d U V)
    (normal : It_tree_core_d Z ω c₀ (V 0) (V 1) (V 2) (V 3) (V 4))
    (hs : M.mem s (V 0))
    (limit : M.IsLimitOrdinal s) (finite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Δ)
    (readDrop : ∀ i, M.mem i Δ ↔
      M.mem i s ∧ Rd_entry_d i s (V 1) ∧ M.mem i (V 9))
    (dropSteps : ∀ r, M.mem r (V 9) → ∃ i, M.SuccessorOf r i) :
    ∃ (J H B i U₀ Q₀ G₀ E₀ parentModel d Y S P β U Q' G' e : M.Domain),
      It_tree_core_d Z ω c₀ β U Q' G' E₀ ∧
      M.SuccessorOf β s ∧
      (∀ j, M.mem j J ↔ M.mem j s ∧ Rd_entry_d j s (V 1)) ∧
      It_branch_d s (V 1) J ∧
      M.mem i s ∧
      (∀ r, M.mem r Δ → M.mem r i) ∧
      (∀ j, M.mem j H ↔ M.mem j J ∧ (i = j ∨ M.mem i j) ∧
        ∀ r, M.mem r Δ → M.mem r j) ∧
      Di_order_d H B ∧
      (∀ p q, Rd_entry_d p q B ↔
        M.mem p H ∧ M.mem q H ∧ Rd_entry_d p q (V 1)) ∧
      (∀ x, M.mem x s → ∃ j, M.mem j H ∧ (x = j ∨ M.mem x j)) ∧
      (∀ j, M.mem j H → ¬ M.mem j (V 9)) ∧
      (∀ p q, M.mem p H → M.mem q H →
        ((∃ f, It_map_d (V 3) p q f) ∨ ∃ f, It_map_d (V 3) q p f)) ∧
      Rd_entry_d s d Q' ∧ Rd_entry_d i parentModel Q' ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) d Y S ∧
      It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω J Q₀ G₀ d Y S P ∧
      (∀ x, M.mem x H → M.mem x s) ∧
      (∀ p q f, M.mem p H → M.mem q H →
        (It_map_d G' p q f ↔ It_map_d (V 3) p q f)) ∧
      (∀ p q, M.mem q H → (It_pred_d U p q ↔ It_pred_d (V 1) p q)) ∧
      (∀ i p, Rd_entry_d i p E₀ ↔
        (∃ j, M.mem j s ∧ M.SuccessorOf j i) ∧ Rd_entry_d i p (V 4)) ∧
      (∀ p, ¬ Rd_entry_d s p E₀) := by
  obtain_dep ⟨J, H, B, next, i, parentModel, targetModel, incoming,
      readJ, branchJ, pred, nextS, iS, dropsBelow, readH, directed, readB,
      cofinalTail, tailNoDrop, _, _, pairLegs, parentRow, targetRow, stepEdge⟩ :=
    js_least_witness_limit_stable_tail_maps_l Z source un ambient cut normal hs
      limit finite readDrop dropSteps
  obtain_dep ⟨U₀, Q₀, G₀, E₀, J', d, Y, S, P, prefixCore, row, branchJ',
      readJ', cone, readP, wf, readU₀, readQ₀, readG₀, moveRead⟩ :=
    normal.limit_prefix_read_l Z hs limit
  have sameJ : J' = J := by
    apply Z.1.eq_of_same_members
    intro j
    exact (readJ' j).trans (readJ j).symm
  subst J'
  obtain_dep ⟨β, U, Q', G', e, hβ, core, readU, readQ, readG,
      oldOrder, oldModel, oldMap, noMove, stepRead⟩ :=
    js_least_witness_limit_top_core_of_prefix_l Z prefixCore limit branchJ' cone
  have oldOrderExact {p q : M.Domain} (hq : M.mem q s) :
      Rd_entry_d p q U ↔ Rd_entry_d p q (V 1) :=
    (oldOrder p q hq).trans ((readU₀ p q).trans (and_iff_left hq))
  have oldModelExact {p c : M.Domain} (hp : M.mem p s) :
      Rd_entry_d p c Q' ↔ Rd_entry_d p c (V 2) := by
    constructor
    · intro hc
      exact ((readQ₀ p c).mp ((oldModel p c hp).mp hc)).2
    · intro hc
      exact (oldModel p c hp).mpr ((readQ₀ p c).mpr ⟨hp, hc⟩)
  have oldMapExact {p q : M.Domain} (hq : M.mem q s) (f : M.Domain) :
      It_map_d G' p q f ↔ It_map_d (V 3) p q f :=
    (oldMap p q f hq).trans ((readG₀ p q f).trans (and_iff_right hq))
  have oldPredExact {p q : M.Domain} (hq : M.mem q s) :
      It_pred_d U p q ↔ It_pred_d (V 1) p q := by
    have edgeRead {t : M.Domain} (ht : M.mem t s) (r : M.Domain) :
        Rd_entry_d r t U ↔ Rd_entry_d r t (V 1) := oldOrderExact ht
    constructor
    · rintro ⟨hpq, hpred⟩
      have hp : M.mem p s := limit.1.transitive q hq p hpq
      refine ⟨hpq, fun r => ?_⟩
      exact (edgeRead hq r).symm.trans
        ((hpred r).trans (or_congr Iff.rfl (edgeRead hp r)))
    · rintro ⟨hpq, hpred⟩
      have hp : M.mem p s := limit.1.transitive q hq p hpq
      refine ⟨hpq, fun r => ?_⟩
      exact (edgeRead hq r).trans
        ((hpred r).trans (or_congr Iff.rfl (edgeRead hp r).symm))
  have tailInside (x : M.Domain) (hx : M.mem x H) : M.mem x s :=
    branchJ.subset x ((readH x).mp hx).1
  have topRow : Rd_entry_d s d Q' :=
    (readQ s d).mpr (Or.inr ⟨rfl, rfl⟩)
  have parentRow' : Rd_entry_d i parentModel Q' :=
    (oldModelExact iS).mpr parentRow
  have tailMaps (p q f : M.Domain) (hp : M.mem p H) (hq : M.mem q H) :
      It_map_d G' p q f ↔ It_map_d (V 3) p q f :=
    oldMapExact (tailInside q hq) f
  have tailPreds (p q : M.Domain) (hq : M.mem q H) :
      It_pred_d U p q ↔ It_pred_d (V 1) p q :=
    oldPredExact (tailInside q hq)
  exact ⟨J, H, B, i, U₀, Q₀, G₀, E₀, parentModel, d, Y, S, P, β, U, Q', G', e,
    core, hβ, readJ, branchJ, iS, dropsBelow, readH, directed, readB,
    cofinalTail, tailNoDrop, pairLegs, topRow, parentRow', cone.model, cone,
    tailInside, tailMaps, tailPreds, moveRead, noMove⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

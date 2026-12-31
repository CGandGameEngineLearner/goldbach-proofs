import Conjectures.YesMetaSetTheory.JensenSteelTauRestrictedStackSelection.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessLimitBranchPredecessorSelection
import Conjectures.YesMetaSetTheory.IterationLimitPrefix.Proof
import Conjectures.YesMetaSetTheory.NeemanPenaltyCriticalSchedule.TreePrefixRead
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.LimitDiagram

/-!
# Claim 5.4：真实极限枝的稳定尾段与原迭代腿

第 100 轮的真实前驱选择给出有限下降集之上的下界。本叶把该下界与同一
正常树的极限前驱枝相交，得到显式共尾尾段；尾段上的树序只从原树序读取，
成对腿也只读取同一原图表。随后在实际极限锥上调用 `it_limit_diagram_l`，
并证明旧腿与旧前驱列在含顶扩展中的双向读回。

下边界本身若是后继，它的直接前驱可以落在尾段之外；本文只断言尾段
内部严格高于下边界的节点保留其直接前驱，不把这一边界情形误称为完整
前驱封闭性。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}}

section ZF

variable (Z : M.Models ZF)

include Z

/-- 极限节点的真实直接前驱组成一条共尾枝；成员性精确读取“属于极限且树边通向极限”。 -/
theoremₛ js_cover_limit_predecessor_branch_l
    {a α T Q G E A K N L D s : M.Domain}
    (tree : Js_phalanx_tables_d Z a α T Q G E A K N L D)
    (hs : M.mem s α) (limit : M.IsLimitOrdinal s) :
    ∃ J, (∀ i, M.mem i J ↔ M.mem i s ∧ Rd_entry_d i s T) ∧
      It_branch_d s T J := by
  obtainₛ J, readJ' := ⟪i ∈ s | Rd_entry_d(i, s, T)⟫
  have readJ i : M.mem i J ↔ M.mem i s ∧ Rd_entry_d i s T :=
    readJ' i
  refine ⟨J, readJ, ?_⟩
  refine ⟨fun i hi => ((readJ i).mp hi).1, ?_, ?_, ?_⟩
  · intro i j hi hj
    exact tree.order.chain i j s ((readJ i).mp hi).2 ((readJ j).mp hj).2
  · intro i j ij hj
    have jTop := ((readJ j).mp hj).2
    have jS := ((readJ j).mp hj).1
    have iS : M.mem i s := by
      rcases tree.order.forward i j ij with eq | lt
      · exact eq.symm ▸ jS
      · exact limit.1.transitive j jS i lt
    exact (readJ i).mpr ⟨iS, tree.order.trans i j s ij jTop⟩
  · intro i hi
    obtain_dep ⟨t, ht, it⟩ := limit.2.2 i hi
    obtain_dep ⟨j, hj, jTop, tj⟩ := tree.order.cofinal s hs limit t ht
    refine ⟨j, (readJ j).mpr ⟨hj, jTop⟩, ?_⟩
    rcases tj with rfl | tj
    · exact Or.inr it
    · exact Or.inr ((limit.1.mem hj).transitive t tj i it)

/-- 第 100 轮前驱选择、实际有限下降与同一正常树共同生产稳定尾段及成对原腿。

    `J` 是极限 `s` 的真实直接前驱枝。`H` 从 `J` 中取下界 `i` 以上并包含
    所有有限下降点的节点，因此共尾且无下降。树序关系 `B` 是原树序在 `H`
    上的精确限制；任意两个尾段节点由 `It_order_d.chain` 比较，绝不把任意
    序数大小当作树边。 -/
theoremₛ js_least_witness_limit_stable_tail_maps_l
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
    ∃ J H B next i parentModel targetModel incoming,
      (∀ j, M.mem j J ↔ M.mem j s ∧ Rd_entry_d j s (V 1)) ∧
      It_branch_d s (V 1) J ∧
      It_pred_d (V 1) i next ∧
      M.mem next s ∧ M.mem i s ∧
      (∀ r, M.mem r Δ → M.mem r i) ∧
      (∀ j, M.mem j H ↔ M.mem j J ∧ (i = j ∨ M.mem i j) ∧
        ∀ r, M.mem r Δ → M.mem r j) ∧
      Di_order_d H B ∧
      (∀ p q, Rd_entry_d p q B ↔
        M.mem p H ∧ M.mem q H ∧ Rd_entry_d p q (V 1)) ∧
      (∀ x, M.mem x s → ∃ j, M.mem j H ∧ (x = j ∨ M.mem x j)) ∧
      (∀ j, M.mem j H → ¬ M.mem j (V 9)) ∧
      (∀ {j next}, M.mem j H → M.SuccessorOf next j →
        M.mem next J → M.mem next H) ∧
      (∀ {next pred}, M.mem next H → M.SuccessorOf next pred →
        It_pred_d (V 1) pred next →
        M.mem pred J ∧ (M.mem i next → M.mem pred H)) ∧
      (∀ p q, M.mem p H → M.mem q H →
        (∃ f, It_map_d (V 3) p q f) ∨ ∃ f, It_map_d (V 3) q p f) ∧
      Rd_entry_d i parentModel (V 2) ∧
      Rd_entry_d next targetModel (V 2) ∧
      It_map_d (V 3) i next incoming := by
  obtain_dep ⟨_branch, next, i, parentModel, targetModel, incoming,
      _selectedBranch, _nextHeight, nextS, _nextBranch, pred, dropsBelow, _aNext,
      parentRow, targetRow, stepEdge⟩ :=
    js_least_witness_limit_branch_predecessor_above_finite_drops_l
      Z source un ambient cut normal hs limit finite readDrop dropSteps
  have iS : M.mem i s := limit.1.transitive next nextS i pred.1
  obtain_dep ⟨J, readJ, branchJ⟩ :=
    js_cover_limit_predecessor_branch_l Z ambient.tree hs limit
  obtainₛ H, readH' := ⟪j ∈ J | (i = j ∨ i ∈ j) ∧
    (∀ r ∈ Δ, r ∈ j)⟫
  have readH j : M.mem j H ↔ M.mem j J ∧ (i = j ∨ M.mem i j) ∧
      ∀ r, M.mem r Δ → M.mem r j :=
    readH' j
  have boundTwo (x y : M.Domain) (hx : M.mem x s) (hy : M.mem y s) :
      ∃ z, M.mem z s ∧ (x = z ∨ M.mem x z) ∧ (y = z ∨ M.mem y z) := by
    rcases limit.1.compare_eq_l Z.1 hx hy with eq | xy | yx
    · exact ⟨y, hy, Or.inl eq, Or.inl rfl⟩
    · exact ⟨y, hy, Or.inr xy, Or.inl rfl⟩
    · exact ⟨x, hx, Or.inl rfl, Or.inr yx⟩
  have cofinalTail (x : M.Domain) (hx : M.mem x s) :
      ∃ j, M.mem j H ∧ (x = j ∨ M.mem x j) := by
    obtain_dep ⟨t, ht, xt⟩ := limit.2.2 x hx
    obtain_dep ⟨z, hz, tz, iz⟩ := boundTwo t i ht iS
    obtain_dep ⟨j, hj, jTop, zj⟩ := ambient.tree.order.cofinal s hs limit z hz
    have jJ : M.mem j J := (readJ j).mpr ⟨hj, jTop⟩
    have leTrans {q r y : M.Domain} (hy : M.mem y s)
        (qr : q = r ∨ M.mem q r) (ry : r = y ∨ M.mem r y) :
        q = y ∨ M.mem q y := by
      rcases qr with rfl | qr
      · exact ry
      · rcases ry with rfl | ry
        · exact Or.inr qr
        · exact Or.inr ((limit.1.mem hy).transitive r ry q qr)
    have tj := leTrans hj tz zj
    have xj := leTrans hj (Or.inr xt) tj
    have ij := leTrans hj iz zj
    refine ⟨j, (readH j).mpr ⟨jJ, ij, ?_⟩, xj⟩
    intro r hr
    rcases ij with rfl | ij
    · exact dropsBelow r hr
    · exact (limit.1.mem hj).transitive i ij r (dropsBelow r hr)
  let treeOrder := V 1
  obtainₛ B, _relation, readB := ⟪p, q ∈ H | Rd_entry_d(p, q, treeOrder)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have reflB (j : M.Domain) (hj : M.mem j H) : Rd_entry_d j j B :=
    (readB j j).mpr ⟨hj, hj, ambient.tree.order.refl j
      (ambient.tree.order.ordinal.transitive s hs j
        (branchJ.subset j ((readH j).mp hj).1))⟩
  have directed : Di_order_d H B := by
    refine ⟨reflB, ?_, ?_, ?_⟩
    · intro p q r pq qr
      obtain ⟨hp, _, oldPQ⟩ := (readB p q).mp pq
      obtain ⟨_, hr, oldQR⟩ := (readB q r).mp qr
      exact (readB p r).mpr ⟨hp, hr, ambient.tree.order.trans p q r oldPQ oldQR⟩
    · intro p q pq
      obtain ⟨hp, hq, _⟩ := (readB p q).mp pq
      exact ⟨hp, hq⟩
    · intro p q hp hq
      have pTop := ((readJ p).mp ((readH p).mp hp).1).2
      have qTop := ((readJ q).mp ((readH q).mp hq).1).2
      rcases ambient.tree.order.chain p q s pTop qTop with pq | qp
      · exact ⟨q, hq, (readB p q).mpr ⟨hp, hq, pq⟩, reflB q hq⟩
      · exact ⟨p, hp, reflB p hp, (readB q p).mpr ⟨hq, hp, qp⟩⟩
  have tailNoDrop (j : M.Domain) (hj : M.mem j H) : ¬ M.mem j (V 9) := by
    intro hd
    obtain ⟨jJ, _ij, below⟩ := (readH j).mp hj
    have jS := branchJ.subset j jJ
    have jTop := ((readJ j).mp jJ).2
    have jΔ : M.mem j Δ := (readDrop j).mpr ⟨jS, jTop, hd⟩
    exact KP.mem_irrefl_d (ZF.modelsKP Z) j (below j jΔ)
  have successorPreserved {j next : M.Domain} (hj : M.mem j H)
      (succ : M.SuccessorOf next j) (nextJ : M.mem next J) : M.mem next H := by
    obtain ⟨_, ij, below⟩ := (readH j).mp hj
    have nextS := branchJ.subset next nextJ
    have iNext : i = next ∨ M.mem i next := by
      rcases ij with rfl | ij
      · exact Or.inr succ.predecessor_mem
      · exact Or.inr ((limit.1.mem nextS).transitive j succ.predecessor_mem i ij)
    refine (readH next).mpr ⟨nextJ, iNext, ?_⟩
    intro r hr
    exact (limit.1.mem nextS).transitive j succ.predecessor_mem r (below r hr)
  have predecessorPreserved {next pred : M.Domain} (hnext : M.mem next H)
      (succ : M.SuccessorOf next pred) (predCol : It_pred_d (V 1) pred next) :
      M.mem pred J ∧ (M.mem i next → M.mem pred H) := by
    have nextJ := ((readH next).mp hnext).1
    have nextS := branchJ.subset next nextJ
    have nextTop := ((readJ next).mp nextJ).2
    have predS : M.mem pred s :=
      limit.1.transitive next nextS pred succ.predecessor_mem
    have predV0 : M.mem pred (V 0) :=
      ambient.tree.order.ordinal.transitive s hs pred predS
    have predEdge : Rd_entry_d pred next (V 1) :=
      (predCol.2 pred).mpr (Or.inr (ambient.tree.order.refl pred predV0))
    have predJ : M.mem pred J := (readJ pred).mpr
      ⟨predS, ambient.tree.order.trans pred next s predEdge nextTop⟩
    refine ⟨predJ, ?_⟩
    intro iNext
    have iPred : i = pred ∨ M.mem i pred :=
      ((succ i).mp iNext).elim Or.inr
        (fun eq => Or.inl (Z.1.eq_of_same_members i pred eq))
    refine (readH pred).mpr ⟨predJ, iPred, ?_⟩
    intro r hr
    rcases iPred with rfl | iPred
    · exact dropsBelow r hr
    · exact (limit.1.mem predS).transitive i iPred r (dropsBelow r hr)
  have pairLegs (p q : M.Domain) (hp : M.mem p H) (hq : M.mem q H) :
      (∃ f, It_map_d (V 3) p q f) ∨ ∃ f, It_map_d (V 3) q p f := by
    have pTop := ((readJ p).mp ((readH p).mp hp).1).2
    have qTop := ((readJ q).mp ((readH q).mp hq).1).2
    rcases ambient.tree.order.chain p q s pTop qTop with pq | qp
    · exact Or.inl (normal.diagram.map_l Z pq)
    · exact Or.inr (normal.diagram.map_l Z qp)
  exact ⟨J, H, B, next, i, parentModel, targetModel, incoming,
    readJ, branchJ, pred, nextS, iS, dropsBelow, readH, directed, readB,
    cofinalTail, tailNoDrop, successorPreserved, predecessorPreserved, pairLegs,
    parentRow, targetRow, stepEdge⟩

/-- 稳定尾段与真实极限锥的实际装配消费者：添入极限顶，并精确读回旧腿和旧前驱列。 -/
theoremₛ js_least_witness_limit_stable_tail_assembly_l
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
    ∃ J H B i U₀ Q₀ G₀ d Y S P β U' Q' G' e,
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
        (∃ f, It_map_d (V 3) p q f) ∨ ∃ f, It_map_d (V 3) q p f) ∧
      Rd_entry_d s d (V 2) ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) d Y S ∧
      It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω J Q₀ G₀ d Y S P ∧
      (∀ i f, Rd_entry_d i f P ↔ M.mem i J ∧ It_map_d (V 3) i s f) ∧
      M.SuccessorOf β s ∧
      It_diagram_d (kp_pair_l (ZF.modelsKP Z)) ω β U' Q' G' ∧
      (∀ i j, Rd_entry_d i j U' ↔ Rd_entry_d i j U₀ ∨
        j = s ∧ (i = s ∨ M.mem i J)) ∧
      (∀ i j f, It_map_d G' i j f ↔ It_finish_d s G₀ P e i j f) ∧
      (∀ p q f, M.mem p H → M.mem q H →
        (It_map_d G' p q f ↔ It_map_d (V 3) p q f)) ∧
      (∀ p q, M.mem q s → (It_pred_d U' p q ↔ It_pred_d (V 1) p q)) := by
  obtain_dep ⟨J, H, B, _next, i, _parentModel, _targetModel, _incoming,
      readJ, branchJ, _pred, _nextS, iS, dropsBelow, readH, directed, readB,
      cofinalTail, tailNoDrop, _successorPreserved, _predecessorPreserved,
      pairLegs, _parentRow, _targetRow, _stepEdge⟩ :=
    js_least_witness_limit_stable_tail_maps_l
      Z source un ambient cut normal hs limit finite readDrop dropSteps
  obtain_dep ⟨U₀, Q₀, G₀, _E₀, J', d, Y, S, P, prefixCore, row, branchJ',
      readJ', cone, readP, _wf, readU₀, _readQ₀, readG₀, _moveRead⟩ :=
    normal.limit_prefix_read_l Z hs limit
  have sameJ : J' = J := by
    apply Z.1.eq_of_same_members
    intro j
    exact (readJ' j).trans (readJ j).symm
  subst J'
  obtain_dep ⟨β, U', Q', G', e, succβ, nextDiagram, readU, _readQ, readG⟩ :=
    it_limit_diagram_l Z prefixCore.omega prefixCore.diagram limit branchJ' cone
  have prefixMapExact {p q : M.Domain} (hq : M.mem q s) (f : M.Domain) :
      It_map_d G' p q f ↔ It_map_d G₀ p q f := by
    constructor
    · intro hf
      rcases (readG p q f).mp hf with old | ⟨eq, _⟩
      · exact old
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) s (eq ▸ hq)).elim
    · intro hf
      exact (readG p q f).mpr (Or.inl hf)
  have prefixEdgeRead {q : M.Domain} (hq : M.mem q s) (r : M.Domain) :
      Rd_entry_d r q U' ↔ Rd_entry_d r q U₀ := by
    refine (readU r q).trans ?_
    constructor
    · rintro (old | ⟨eq, _⟩)
      · exact old
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) s (eq ▸ hq)).elim
    · exact Or.inl
  have oldMapExact {p q : M.Domain} (hq : M.mem q s) (f : M.Domain) :
      It_map_d G' p q f ↔ It_map_d (V 3) p q f :=
    (prefixMapExact (p := p) (q := q) hq f).trans
      ((readG₀ p q f).trans (and_iff_right hq))
  have oldPredExact {p q : M.Domain} (hq : M.mem q s) :
      It_pred_d U' p q ↔ It_pred_d (V 1) p q := by
    have edgeRead {t : M.Domain} (ht : M.mem t s) (r : M.Domain) :
        Rd_entry_d r t U' ↔ Rd_entry_d r t (V 1) :=
      (prefixEdgeRead ht r).trans ((readU₀ r t).trans (and_iff_left ht))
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
  refine ⟨J, H, B, i, U₀, Q₀, G₀, d, Y, S, P, β, U', Q', G', e,
    readJ, branchJ, iS, dropsBelow, readH, directed, readB, cofinalTail,
    tailNoDrop, pairLegs, row, cone.model, cone, readP, succβ, nextDiagram, readU,
    readG, ?_, fun p q hq => oldPredExact (p := p) (q := q) hq⟩
  · intro p q f _ hq
    exact oldMapExact (branchJ.subset q ((readH q).mp hq).1) f

end ZF

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

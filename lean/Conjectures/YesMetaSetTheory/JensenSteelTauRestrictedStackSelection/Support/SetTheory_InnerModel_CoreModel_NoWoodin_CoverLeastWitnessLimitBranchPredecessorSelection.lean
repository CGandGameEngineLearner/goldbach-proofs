import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement.CoverLeastWitnessCofinalBranch
import Conjectures.YesMetaSetTheory.JensenSteelMultirootPhalanxLimitTail.PhalanxLimitTail
import Conjectures.YesMetaSetTheory.JensenSteelSourceLocalLowEnumeration.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessLimitInclusivePrefixProduction

/-!
# Claim 5.4：极限枝上有限下降集之上的真实前驱

本叶从实际分支源、实际正规树行和有限下降档案生产一个枝上的序数后继节点，
并读取它的真实树前驱。所选节点在实际枝上满足最小性，因此它是后继节点。
真实前驱保留所有有限下降点，并用于构造包含标记列的实际前缀。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}}

section ZF

variable (Z : M.Models ZF)

include Z in
/-- 在非空极限序数中，任一实际节点都没有即时树前驱列。 -/
theoremₛ js_it_pred_not_of_isLimitOrdinal_l
    {α T k δ : M.Domain}
    (order : It_order_d α T) (hδ : M.mem δ α)
    (limit : M.IsLimitOrdinal δ) (pred : It_pred_d T k δ) : False := by
  obtain_dep ⟨t, htδ, kt⟩ := limit.2.2 k pred.1
  obtain_dep ⟨j, hjδ, hjEdge, above⟩ := order.cofinal δ hδ limit t htδ
  have kj : M.mem k j := above.elim (fun eq => eq ▸ kt)
    (fun tj => (limit.1.mem hjδ).transitive t tj k kt)
  rcases (pred.2 j).mp hjEdge with eq | jk
  · subst j
    exact KP.mem_irrefl_d (ZF.modelsKP Z) δ hjδ
  · rcases order.forward j k jk with eq | member
    · exact KP.mem_irrefl_d (ZF.modelsKP Z) j (eq.symm ▸ kj)
    · exact KP.mem_irrefl_d (ZF.modelsKP Z) j
        ((limit.1.mem hjδ).transitive k kj j member)

/-- 实际分支源与正规树行生产有限下降集之上的真实枝前驱。

    `cut` 把实际并枝读回较大的正规树；`normal.steps` 提供所选序数后继节点
    的真实前驱、模型行和映射。输出不包含任何预先选定的前驱。 -/
theoremₛ js_least_witness_limit_branch_predecessor_above_finite_drops_l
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
    ∃ b next i parentModel targetModel incoming,
      It_branch_d s (U 1) b ∧
      M.mem next (V 0) ∧ M.mem next s ∧ M.mem next b ∧
      It_pred_d (V 1) i next ∧
      (∀ r, M.mem r Δ → M.mem r i) ∧
      M.mem a next ∧
      Rd_entry_d i parentModel (V 2) ∧
      Rd_entry_d next targetModel (V 2) ∧
      It_map_d (V 3) i next incoming := by
  obtain_dep ⟨b, branch⟩ := source.union_l Z un
  have noDrop : ¬ M.mem s (V 9) := by
    intro hd
    obtain_dep ⟨i, step⟩ := dropSteps s hd
    exact it_successor_not_limit_l Z.1 (limit.1.mem step.predecessor_mem) step limit
  obtain_dep ⟨H, _B, readH, _order, _readB, cofinal, _available⟩ :=
    js_phalanx_limit_tail_l Z ambient.tree ambient.maps hs source.family.root
      limit finite readDrop noDrop
  obtain_dep ⟨h, hh, _⟩ := cofinal a source.family.root
  obtain ⟨hS, _hEdge, haH, dropsBelowH⟩ := (readH h).mp hh
  obtain_dep ⟨t, htS, ht⟩ := limit.2.2 h hS
  obtain_dep ⟨l, lb, tl⟩ := branch.cofinal t htS
  have lS : M.mem l s := branch.subset l lb
  have hl : M.mem h l := tl.elim (fun eq => eq ▸ ht)
    (fun htl => (limit.1.mem lS).transitive t htl h ht)
  have strictBranchAbove (x : M.Domain) (hx : M.mem x s) :
      ∃ y, M.mem y b ∧ M.mem x y := by
    obtain_dep ⟨bound, boundS, xBound⟩ := limit.2.2 x hx
    obtain_dep ⟨y, yB, le⟩ := branch.cofinal bound boundS
    exact ⟨y, yB, le.elim (fun eq => eq ▸ xBound)
      (fun lt => (limit.1.mem (branch.subset y yB)).transitive bound lt x xBound)⟩
  obtainₛ candidates, readCandidates := ⟪j ∈ b | l ∈ j⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtain_dep ⟨y, yB, ly⟩ := strictBranchAbove l lS
  obtain_dep ⟨next, nextCandidates, minimal⟩ :=
    KP.mem_minimal_exists_d (ZF.modelsKP Z) ⟨y, (readCandidates y).mpr ⟨yB, ly⟩⟩
  obtain_dep ⟨nextB, lNext⟩ := (readCandidates next).mp nextCandidates
  have nextS : M.mem next s := branch.subset next nextB
  have nextα : M.mem next (V 0) := ambient.tree.order.ordinal.transitive s hs next nextS
  have nextOrd : M.IsOrdinal next := limit.1.mem nextS
  have nextNotLimit : ¬ M.IsLimitOrdinal next := by
    intro nextLimit
    obtain_dep ⟨v, vNext, lv⟩ := nextLimit.2.2 l lNext
    obtain_dep ⟨j, jNext, edge, vj⟩ := normal.diagram.order.cofinal next nextα nextLimit v vNext
    have lj : M.mem l j := vj.elim (fun eq => eq ▸ lv)
      (fun lt => (nextOrd.mem jNext).transitive v lt l lv)
    have oldEdge : Rd_entry_d j next (U 1) :=
      (cut.tables.order j next).mpr ⟨edge, by simpa [un.length] using nextS⟩
    exact minimal j ((readCandidates j).mpr ⟨branch.down j next oldEdge nextB, lj⟩) jNext
  have nextSuccessor : ∃ previous, M.SuccessorOf next previous := by
    rcases nextOrd.classify Z.1 with empty | ⟨previous, _, succ⟩ | nextLimit
    · exact (empty l lNext).elim
    · exact ⟨previous, succ⟩
    · exact (nextNotLimit nextLimit).elim
  obtain_dep ⟨previous, succ⟩ := nextSuccessor
  obtain_dep ⟨i, _sourceModel, parentModel, targetModel, incoming, _move,
      pred, _sourceRow, parentRow, targetRow, incomingEdge, _moveRow, _step⟩ :=
    normal.steps previous next nextα succ
  have lEdge : Rd_entry_d l next (U 1) := by
    rcases branch.chain l next lb nextB with edge | reverse
    · exact edge
    · have raw := ((cut.tables.order next l).mp reverse).1
      rcases normal.diagram.order.forward next l raw with eq | nextL
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) l (eq ▸ lNext)).elim
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) next (nextOrd.transitive l lNext next nextL)).elim
  have lNewEdge := ((cut.tables.order l next).mp lEdge).1
  have li : Rd_entry_d l i (V 1) :=
    ((pred.2 l).mp lNewEdge).resolve_left (fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) next (eq ▸ lNext))
  have hi : M.mem h i := (normal.diagram.order.forward l i li).elim (fun eq => eq ▸ hl)
    (fun lt => (nextOrd.mem pred.1).transitive l lt h hl)
  have dropsBelow : ∀ r, M.mem r Δ → M.mem r i := by
    intro r hr
    exact (nextOrd.mem pred.1).transitive h hi r (dropsBelowH r hr)
  have aNext : M.mem a next :=
    nextOrd.transitive l lNext a ((limit.1.mem lS).transitive h hl a haH)
  exact ⟨b, next, i, parentModel, targetModel, incoming,
    branch, nextα, nextS, nextB, pred, dropsBelow, aNext,
    parentRow, targetRow, incomingEdge⟩

/-- 把有限下降档案生产的前驱实际送入既有 inclusive-initialSegment 接口。

    这里额外要求正规树高度 `α` 本身为极限，以便在 `next` 之后选取仍属于
    原树的 ordinal successor 高度。若实际正规树以极限节点收尾，则本接口不适用；
    该情形需要另外限制图或推广 initialSegment 高度接口。 -/
theoremₛ js_least_witness_limit_branch_predecessor_inclusive_prefix_l
    {ω c₀ a s F B W Δ : M.Domain} {u U V : Fin 11 → M.Domain}
    (source : Js_cover_branch_source_d Z ω a s F B W u)
    (un : Js_cover_prefix_union_d F s U)
    (ambient : Js_cover_tree_row_d Z ω a (V 0) V)
    (cut : Js_cover_tree_restriction_d U V)
    (normal : It_tree_core_d Z ω c₀ (V 0) (V 1) (V 2) (V 3) (V 4))
    (hs : M.mem s (V 0))
    (limit : M.IsLimitOrdinal s) (ambientLimit : M.IsLimitOrdinal (V 0))
    (finite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Δ)
    (readDrop : ∀ i, M.mem i Δ ↔
      M.mem i s ∧ Rd_entry_d i s (V 1) ∧ M.mem i (V 9))
    (dropSteps : ∀ r, M.mem r (V 9) → ∃ i, M.SuccessorOf r i) :
    ∃ b height next i parentModel U' Q' G' E' A' K' N' L' D' incoming,
      It_branch_d s (U 1) b ∧ M.mem next b ∧
      It_pred_d (V 1) i next ∧
      (∀ r, M.mem r Δ → M.mem r i) ∧
      Rd_entry_d i parentModel (V 2) ∧
      Js_phalanx_tables_d Z a height U' Q' G' E' A' K' N' L' D' ∧
      Js_phalanx_restriction_d height (V 1) (V 2) (V 3) (V 4) (V 5)
        (V 6) (V 7) (V 8) (V 9) U' Q' G' E' A' K' N' L' D' ∧
      M.mem next height ∧ It_pred_d U' i next ∧
      Rd_entry_d i parentModel Q' ∧ It_map_d G' i next incoming := by
  obtain_dep ⟨b, next, i, parentModel, _targetModel, _stepIncoming,
      branch, nextα, _nextS, nextB, pred, dropsBelow, aNext, parentRow,
      _targetRow, _stepEdge⟩ :=
    js_least_witness_limit_branch_predecessor_above_finite_drops_l
      Z source un ambient cut normal hs limit finite readDrop dropSteps
  have nextOrd : M.IsOrdinal next := ambient.tree.order.ordinal.mem nextα
  obtain_dep ⟨height, _, heightSucc⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) nextOrd
  have afterRoots : M.mem a height := (heightSucc a).mpr (Or.inl aNext)
  obtain_dep ⟨U', Q', G', E', A', K', N', L', D', incoming,
      prefixTree, restriction, nextHeight, _predecessorHeight, prefixPred, prefixRow,
      prefixIncoming, _orderRead⟩ :=
    js_least_witness_limit_inclusive_prefix_data_l Z ambient.tree normal.diagram
      ambientLimit nextα heightSucc afterRoots pred parentRow
  exact ⟨b, height, next, i, parentModel, U', Q', G', E', A', K', N', L', D',
    incoming, branch, nextB, pred, dropsBelow, parentRow, prefixTree, restriction,
    nextHeight, prefixPred, prefixRow, prefixIncoming⟩

end ZF

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

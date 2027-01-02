import YesMetaZFC.SetTheory.LargeCardinal.Iteration.StepSyntax
import YesMetaZFC.SetTheory.InnerModel.Recursion.Graph
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Construction
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroPrefixCofinality.CoverCriticalDownstairsMssStageRegistry

/-! # MSS 有界阶段档案的实际后继追加

本文件证明一个实际的档案生产步骤。给定已构造的前段档案、当前后继阶段的
复制图和从旧档案读取前驱复制的局部方块，把新阶段的有序对编码进内部集合，
并证明扩展后的对象仍是阶段档案。旧行的类型、配对和极限/后继资料从旧档案
搬运，新行的模型类型来自当前实际复制图，局部后继交换律来自当前活动步骤。

这项结果消费 `js_cover_downstairs_mss_native_normal_copy_l` 的实际输出形状，
并为 `js_cover_downstairs_mss_stage_registry_l` 提供一次可继续迭代的档案扩展。
它没有构造所有阶段上的超幂选择；完整 MSS 运行仍须用递归和 Replacement
把逐步扩展组织成整个有界档案。
-/


namespace Conjectures.YesMetaSetTheory

open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.InnerModel.NoWoodin
open Definitional.Project Internal LargeCardinal InnerModel

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 将一个新后继阶段的实测复制行追加到 MSS 档案。

`successor` 保存当前活动阶段的原入腿、复制后模型行和交换律，其前驱行
仍从旧档案 `A` 读取。证明会把这条前驱行搬到新档案，然后把新 `(阶段, 图)`
配对写进内部函数。 -/
theorem JensenSteelMssStageArchiveSuccessor
    {ω a Scope Scope' A s s' k code : M.Domain} {v w : Fin 11 → M.Domain}
    (archive : Js_cover_mss_stage_archive_d Z ω a Scope A v w)
    (scopeRead : ∀ i, M.mem i Scope' ↔ M.mem i Scope ∨ i = s)
    (fresh : ¬ M.mem s Scope)
    (newAboveOld : ∀ t, M.mem t Scope → ¬ M.mem s t)
    (oldLimitTailsBounded : ∀ i i' q C,
      M.mem a i → Js_cover_mss_archive_entry_d A i i' q →
      Js_cover_mss_limit_registry_row_d Scope A C i i' q v w →
      M.MemberSubset C Scope)
    (stageBound : M.mem s (v 0))
    (pair : KPair_d M code s' k)
    (typed : ∃ c X R d Y S, Rd_entry_d s c (v 2) ∧ Rd_entry_d s' d (w 2) ∧
      Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) d Y S ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y k)
    (successor : Js_cover_mss_successor_registry_row_d Z ω A s s' k v w) :
    ∃ A', Js_cover_mss_stage_archive_d Z ω a Scope' A' v w := by
  obtain_dep ⟨A', function', read'⟩ := it_move_push_l (ZF.modelsKP Z) archive.function
    (by
      intro x old
      exact fresh ((archive.domain s).mpr ⟨x, old⟩)) (p := code)

  have liftEntry {i j p : M.Domain}
      (entry : Js_cover_mss_archive_entry_d A i j p) :
      Js_cover_mss_archive_entry_d A' i j p := by
    obtain_dep ⟨row, old, pairing⟩ := entry
    exact ⟨row, (read' i row).mpr (Or.inl old), pairing⟩

  have domain' : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) Scope' A' := by
    intro i
    constructor
    · intro inside
      rcases (scopeRead i).mp inside with old | same
      · obtain_dep ⟨row, edge⟩ := (archive.domain i).mp old
        exact ⟨row, (read' i row).mpr (Or.inl edge)⟩
      · subst i
        exact ⟨code, (read' s code).mpr (Or.inr ⟨rfl, rfl⟩)⟩
    · rintro ⟨row, edge⟩
      rcases (read' i row).mp edge with old | added
      · exact (scopeRead i).mpr (Or.inl ((archive.domain i).mpr ⟨row, old⟩))
      · rcases added with ⟨rfl, rfl⟩
        exact (scopeRead i).mpr (Or.inr rfl)

  have layout' : ∀ i row, Rd_entry_d i row A' → ∃ j p, KPair_d M row j p := by
    intro i row edge
    rcases (read' i row).mp edge with old | added
    · exact archive.layout i row old
    · rcases added with ⟨rfl, rfl⟩
      exact ⟨s', k, pair⟩

  have typed' : Js_cover_mss_archive_typed_d Z ω A' v w := by
    intro i j p entry
    obtain_dep ⟨row, edge, pairing⟩ := entry
    rcases (read' i row).mp edge with old | added
    · exact archive.typed i j p ⟨row, old, pairing⟩
    · rcases added with ⟨rfl, rfl⟩
      have same := kpair_injective_l M pairing pair
      rcases same with ⟨rfl, rfl⟩
      exact typed

  have liftSuccessor {i i' q : M.Domain}
      (row : Js_cover_mss_successor_registry_row_d Z ω A i i' q v w) :
      Js_cover_mss_successor_registry_row_d Z ω A' i i' q v w := by
    rcases row with ⟨β, β', π, j, j', c, X, R, c', X', R', d, Y, S, d', Y', S',
      predRow, pred, left, right, leftRoot, rightRoot, leftTip, rightTip,
      rootModel, rootModel', tipModel, tipModel', leftArrow, rightArrow, tipCopy, square⟩
    exact ⟨β, β', π, j, j', c, X, R, c', X', R', d, Y, S, d', Y', S',
      liftEntry predRow, pred, left, right, leftRoot, rightRoot, leftTip, rightTip,
      rootModel, rootModel', tipModel, tipModel', leftArrow, rightArrow, tipCopy, square⟩

  have liftLimit {i i' q C : M.Domain} (targetScope : M.mem i Scope)
      (tailScope : M.MemberSubset C Scope)
      (row : Js_cover_mss_limit_registry_row_d Scope A C i i' q v w) :
      Js_cover_mss_limit_registry_row_d Scope' A' C i i' q v w := by
    constructor
    · intro t f inScope' before edge
      rcases (scopeRead t).mp inScope' with inScope | same
      · obtain_dep ⟨u, u', p, leg, f₀, g₀, uC, tu, us, u's, oldEntry, tf₀, ug, u'g⟩ :=
          row.anchor t f inScope before edge
        exact ⟨u, u', p, leg, f₀, g₀, uC, tu, us, u's,
          liftEntry oldEntry, tf₀, ug, u'g⟩
      · subst t
        exact False.elim (newAboveOld i targetScope before)
    · intro t t' p f₀ g₀ x x' y y' tC ts t's entry tf₀ g₀' xy xx' x'y'
      have tScope := tailScope t tC
      obtain_dep ⟨rowCode, edge, pairing⟩ := entry
      rcases (read' t rowCode).mp edge with old | added
      · exact row.commute t t' p f₀ g₀ x x' y y' tC ts t's
          ⟨rowCode, old, pairing⟩ tf₀ g₀' xy xx' x'y'
      · rcases added with ⟨rfl, _⟩
        exact False.elim (fresh tScope)

  have localRows' : ∀ i i' q, M.mem a i →
      Js_cover_mss_archive_entry_d A' i i' q →
      Js_cover_mss_successor_registry_row_d Z ω A' i i' q v w ∨
        ∃ C, Js_cover_mss_limit_registry_row_d Scope' A' C i i' q v w := by
    intro i i' q root entry
    obtain_dep ⟨rowCode, edge, pairing⟩ := entry
    rcases (read' i rowCode).mp edge with old | added
    · rcases archive.localRows i i' q root ⟨rowCode, old, pairing⟩ with
        successorRow | ⟨C, limitRow⟩
      · exact Or.inl (liftSuccessor successorRow)
      · refine Or.inr ⟨C, ?_⟩
        have targetScope := (archive.domain i).mpr ⟨rowCode, old⟩
        have tailScope := oldLimitTailsBounded i i' q C root
          ⟨rowCode, old, pairing⟩ limitRow
        exact liftLimit targetScope tailScope limitRow
    · rcases added with ⟨rfl, rfl⟩
      have same := kpair_injective_l M pairing pair
      rcases same with ⟨rfl, rfl⟩
      exact Or.inl (liftSuccessor successor)

  refine ⟨A', ⟨?_, function', domain', layout', typed', localRows'⟩⟩
  intro i inside
  rcases (scopeRead i).mp inside with old | same
  · exact archive.bounded i old
  · subst i
    exact stageBound


import Conjectures.YesMetaSetTheory.JensenSteelCollapseInternalCofinality.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessPassivePrefixFullRestriction
import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement.CoverLeastWitnessPassiveTerminalEdges
import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement.PhalanxCoverPrefixCertify
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxCanonicalLimitExtension.PhalanxConstructedLimit
import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement.PhalanxLimitTableMerge

/-! # Claim 5.4：实际合并边的前缀来源

本叶不接收第 108 轮 full restriction 的 `readT`、`readQ`、`readG`、
`readF` 或 `readDegree`。原 terminal 记录先给出实际并枝；规范直极限在
本叶内部构造，再由 `js_phalanx_merge_limit_with_keys_l` 沿该枝执行实际
合并。新树序、模型列、映射列、度数列和映射键均从这次合并取得，谓词列
由同一序数序列追加。最后把这些真实数据送入第 108 轮的完整限制生产者。

这里不从 `js_phalanx_cover_extend_limit_readback_l` 或实际合并包装定理
投影读回，也不把公共锥作为输入。
-/


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 原策略的实际合并边生产完整限制所需的全部列读回。公共锥由原枝的
    规范极限构造在本定理内部产生；模型列与顶边读回直接来自实际合并。 -/
theoremₛ js_cover_actual_merge_edge_prefix_data_l
    {ω a δ F B W Δ : M.Domain} {u U : Fin 11 → M.Domain}
    (source : Js_cover_terminal_branch_record_d Z ω a δ F B W u)
    (un : Js_cover_prefix_union_d F δ U)
    (limit : M.IsLimitOrdinal δ)
    (finite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Δ)
    (readDrop : ∀ b, It_branch_d δ (U 1) b →
      (∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β) →
      ∀ i, M.mem i Δ ↔ M.mem i b ∧ M.mem i (U 9))
    (wellFounded : ∀ b, It_branch_d δ (U 1) b →
      (∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β) →
      ∀ B J X p H R q C V,
        (∀ i, M.mem i B ↔ Js_phalanx_limit_index_d a b (U 1) (U 9) i) →
        (∀ i j, Rd_entry_d i j J ↔
          M.mem i B ∧ M.mem j B ∧ Rd_entry_d i j (U 1)) →
        It_system_d B J (U 2) (U 3) X p H R →
        Di_limit_d X p H R q C V → Di_classes_d X H q → Wf_rel_d C V)
    (k newPredicate : M.Domain) :
    ∃ b β T' Q' G' Degree' F' d Y S A',
      (∀ x, M.mem x b ↔ ∃ r γ, Rd_entry_d r γ B ∧ M.mem x γ) ∧
      M.SuccessorOf β δ ∧
      Js_phalanx_tables_d Z a β T' Q' G' (U 4) (U 5) Degree' (U 7) (U 8) (U 9) ∧
      Js_phalanx_actual_maps_d Z ω a T' Q' G' (U 9) ∧
      (∀ r f, Rd_entry_d r f G' → ∃ i j, KPair_d M r i j) ∧
      M.IsSequenceOfLength (kp_pair_l (ZF.modelsKP Z)) F' β ∧
      (∀ i j, Rd_entry_d i j T' ↔
        Rd_entry_d i j (U 1) ∨ j = δ ∧ (i = δ ∨ M.mem i b)) ∧
      (∀ i c, Rd_entry_d i c Q' ↔ Rd_entry_d i c (U 2) ∨ i = δ ∧ c = d) ∧
      (∀ i j f, M.mem j δ → (It_map_d G' i j f ↔ It_map_d (U 3) i j f)) ∧
      (∀ i B, Rd_entry_d i B F' ↔ Rd_entry_d i B (U 10) ∨ i = δ ∧ B = A') ∧
      (∀ i n, Rd_entry_d i n Degree' ↔ Rd_entry_d i n (U 6) ∨ i = δ ∧ n = k) ∧
      Rd_entry_d δ d Q' ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S ∧ M.TransitiveSet Y := by
  have family := source.family.to_cover_prefix_family_l Z
  obtain_dep ⟨b, branch, readB⟩ := source.union_readback_l Z un
  have certified := un.certify_l Z family
  have tree := certified.tree
  have predicates := certified.predicates
  rw [un.length] at tree predicates
  obtain_dep ⟨_, _, _, _, _, _, _, _, _, d, Y, S, _, _, _,
      readLimitB, _, _, _, _, collapse, target, cone, _, _, _⟩ :=
    js_phalanx_construct_limit_l Z tree certified.maps limit branch finite
      (readDrop b branch readB) certified.literal (wellFounded b branch readB)
  obtain_dep ⟨β, T', Q', G', Degree', _, next, newTree, newMaps, _, readT, readQ,
      readGFinish, readDegree, _, keys⟩ :=
    js_phalanx_merge_limit_with_keys_l Z (k := k) tree certified.maps limit branch
      readLimitB cone
  have readG : ∀ i j f, M.mem j δ →
      (It_map_d G' i j f ↔ It_map_d (U 3) i j f) := by
    intro i j f hj
    have different : j ≠ δ := fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) δ (eq ▸ hj)
    exact (readGFinish i j f).trans
      ⟨fun row => row.elim id (fun h => (different h.1).elim), Or.inl⟩
  obtain_dep ⟨F', newPredicates, readF⟩ :=
    Structure.IsSequenceOfLength.exists_append (value := newPredicate) (ZF.modelsKP Z) (kp_pair_l (ZF.modelsKP Z)) predicates
      newTree.order.ordinal next
  have row : Rd_entry_d δ d Q' := (readQ δ d).mpr (Or.inr ⟨rfl, rfl⟩)
  exact ⟨b, β, T', Q', G', Degree', F', d, Y, S, newPredicate, readB, next,
    newTree, newMaps, keys, newPredicates, readT, readQ, readG, readF, readDegree,
    row, target, collapse.transitive⟩

/-- 第 108 轮 full restriction 的真实消费者：实际合并边先生产各列读回，
    随后正式生产者生成合并行、原并表限制和完整 phalanx 限制。 -/
theoremₛ js_cover_actual_merge_row_full_restriction_of_merge_edge_l
    {ω a δ F B W Δ E : M.Domain} {u U : Fin 11 → M.Domain}
    (source : Js_cover_terminal_branch_record_d Z ω a δ F B W u)
    (un : Js_cover_prefix_union_d F δ U)
    (moveEq : E = U 4)
    (limit : M.IsLimitOrdinal δ)
    (finite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Δ)
    (readDrop : ∀ b, It_branch_d δ (U 1) b →
      (∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β) →
      ∀ i, M.mem i Δ ↔ M.mem i b ∧ M.mem i (U 9))
    (wellFounded : ∀ b, It_branch_d δ (U 1) b →
      (∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β) →
      ∀ B J X p H R q C V,
        (∀ i, M.mem i B ↔ Js_phalanx_limit_index_d a b (U 1) (U 9) i) →
        (∀ i j, Rd_entry_d i j J ↔
          M.mem i B ∧ M.mem j B ∧ Rd_entry_d i j (U 1)) →
        It_system_d B J (U 2) (U 3) X p H R →
        Di_limit_d X p H R q C V → Di_classes_d X H q → Wf_rel_d C V)
    (k newPredicate : M.Domain) :
    ∃ β T' Q' G' Degree' F' d Y S, ∃ U' : Fin 11 → M.Domain,
      U' = (fun i => [β, T', Q', G', U 4, U 5, Degree', U 7, U 8, U 9, F'].get i) ∧
      Js_cover_tree_row_d Z ω a β U' ∧
      Js_cover_tree_restriction_d U U' ∧
      U' 9 = U 9 ∧ Rd_entry_d δ d (U' 2) ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S ∧ M.TransitiveSet Y ∧
      Js_phalanx_restriction_d β T' Q' G' (U 4) (U 5) Degree' (U 7) (U 8) (U 9)
        (U' 1) (U' 2) (U' 3) (U' 4) (U' 5) (U' 6) (U' 7) (U' 8) (U' 9) := by
  have family := source.family.to_cover_prefix_family_l Z
  obtain_dep ⟨_, β, T', Q', G', Degree', F', d, Y, S, _, _, _, tree, maps,
      keys, predicates, readT, readQ, readG, readF, readDegree, row, target, transY⟩ :=
    js_cover_actual_merge_edge_prefix_data_l Z source un limit finite readDrop
      wellFounded k newPredicate
  obtain_dep ⟨U', rowEq, ambientNew, cutUU', sameDrops, rowNew, _full⟩ :=
    js_cover_actual_merge_row_full_restriction_l Z un family tree moveEq maps keys
      predicates readT readQ readG readF readDegree row target transY
  refine ⟨β, T', Q', G', Degree', F', d, Y, S, U', rowEq, ambientNew,
    cutUU', sameDrops, rowNew, target, transY, ?_⟩
  subst U'
  exact tree.full_restriction_l Z

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

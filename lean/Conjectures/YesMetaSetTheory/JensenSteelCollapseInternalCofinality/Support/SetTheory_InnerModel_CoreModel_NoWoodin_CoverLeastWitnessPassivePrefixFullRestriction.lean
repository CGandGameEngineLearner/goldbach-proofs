import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement.CoverLeastWitnessPassiveActualMerge
import Conjectures.YesMetaSetTheory.JensenSteelCollapsingActualInitialCut.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessPassiveConeFromActualPrefix
import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement.CoverLeastWitnessPassiveLimitComparisonWF
import Conjectures.YesMetaSetTheory.JensenSteelMultirootPhalanxPrefixLimit.PhalanxTablesPrefix

/-! # Claim 5.4：实际合并行与核心前缀的完整限制

本叶不输入全局限制、公共锥或相同终值。先由真实 phalanx 表在完整高度上
构造自限制；再把 `js_cover_actual_merge_row_l` 生成的实际合并行装入该限制。
随后只用这条限制的 `model` 与 `order` 字段读回原前缀并的模型列和极限顶边，
并由实际末顶记录生产全部策略入腿，交给既有实际极限锥消费者。

核心仍须带有同高度的真实 phalanx 表证书；本叶证明的是该实际表与合并行
之间的完整限制，而不是把限制本身作为新公理或输入。
-/


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 完整高度上的真实 phalanx 表就是自身的逐列限制。所有定义域条件均直接
    取自原表；这里不涉及极限顶模型或终值相等。 -/
theoremₛ Js_phalanx_tables_d.full_restriction_l
    {a α T Q G E A K N L D : M.Domain}
    (tree : Js_phalanx_tables_d Z a α T Q G E A K N L D) :
    Js_phalanx_restriction_d α T Q G E A K N L D
      T Q G E A K N L D := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    exact ⟨fun hij => ⟨hij, (tree.order.bound i j hij).2⟩, And.left⟩
  · intro i c
    exact ⟨fun hic => ⟨(tree.model_domain i).mpr ⟨c, hic⟩, hic⟩, And.right⟩
  · intro i j f
    exact ⟨fun hf => ⟨(tree.order.bound i j (tree.map_order i j f hf)).2, hf⟩,
      And.right⟩
  · intro i p
    constructor
    · intro hp
      have h := (tree.move_domain i).mp ⟨p, hp⟩
      exact ⟨h.2, hp⟩
    · exact And.right
  · intro j b
    exact ⟨fun hb => ⟨(tree.applied_bound j b hb).1, hb⟩, And.right⟩
  · intro j k
    exact ⟨fun hk => ⟨(tree.degree_domain j).mpr ⟨k, hk⟩, hk⟩, And.right⟩
  · intro i ν
    constructor
    · intro hiν
      exact ⟨(tree.nu_domain i).mp ⟨ν, hiν⟩, hiν⟩
    · exact And.right
  · intro i lambdaValue
    constructor
    · intro hLambda
      exact ⟨(tree.lambda_domain i).mp ⟨lambdaValue, hLambda⟩, hLambda⟩
    · exact And.right
  · intro i
    exact ⟨fun hi => ⟨hi, (tree.drop_bound i hi).1⟩, And.left⟩

/-- 实际合并行生成与完整限制合并为一个生产者。`moveEq` 只说明核心操作列
    正是原并表的操作列；其余九列限制由真实 phalanx 表的自限制给出。 -/
theoremₛ js_cover_actual_merge_row_full_restriction_l
    {ω a s F β T' Q' G' E Degree' F' d Y S A b k : M.Domain}
    {U : Fin 11 → M.Domain}
    (un : Js_cover_prefix_union_d F s U)
    (family : Js_cover_prefix_family_d Z ω a s F)
    (tree : Js_phalanx_tables_d Z a β T' Q' G' (U 4) (U 5) Degree' (U 7) (U 8) (U 9))
    (moveEq : E = U 4)
    (maps : Js_phalanx_actual_maps_d Z ω a T' Q' G' (U 9))
    (mapKeys : ∀ r f, Rd_entry_d r f G' → ∃ i j, KPair_d M r i j)
    (predicates : M.IsSequenceOfLength (kp_pair_l (ZF.modelsKP Z)) F' β)
    (readT : ∀ i j, Rd_entry_d i j T' ↔
      Rd_entry_d i j (U 1) ∨ j = s ∧ (i = s ∨ M.mem i b))
    (readQ : ∀ i c, Rd_entry_d i c Q' ↔ Rd_entry_d i c (U 2) ∨ i = s ∧ c = d)
    (readG : ∀ i j f, M.mem j s → (It_map_d G' i j f ↔ It_map_d (U 3) i j f))
    (readF : ∀ i B, Rd_entry_d i B F' ↔ Rd_entry_d i B (U 10) ∨ i = s ∧ B = A)
    (readDegree : ∀ i n, Rd_entry_d i n Degree' ↔ Rd_entry_d i n (U 6) ∨ i = s ∧ n = k)
    (row : Rd_entry_d s d Q')
    (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (transY : M.TransitiveSet Y) :
    ∃ U' : Fin 11 → M.Domain,
      U' = (fun i => [β, T', Q', G', U 4, U 5, Degree', U 7, U 8, U 9, F'].get i) ∧
      Js_cover_tree_row_d Z ω a β U' ∧
      Js_cover_tree_restriction_d U U' ∧
      U' 9 = U 9 ∧ Rd_entry_d s d (U' 2) ∧
      Js_phalanx_restriction_d β T' Q' G' E
        (U' 5) (U' 6) (U' 7) (U' 8) (U' 9)
        (U' 1) (U' 2) (U' 3) (U' 4) (U' 5) (U' 6) (U' 7) (U' 8) (U' 9) := by
  obtain_dep ⟨U', rowEq, ambientNew, cutUU', sameDrops, rowNew⟩ :=
    js_cover_actual_merge_row_l Z un family tree maps mapKeys predicates
      readT readQ readG readF readDegree row target transY
  refine ⟨U', rowEq, ambientNew, cutUU', sameDrops, rowNew, ?_⟩
  subst U'
  rw [moveEq]
  exact tree.full_restriction_l Z

/-- 完整限制在共同前身 `u` 上恰好消除被动极限消费者的两项外给读回：
    低于 `δ` 的模型列，以及合并行指向极限顶 `δ` 的树边。 -/
theoremₛ js_least_witness_passive_prefix_readbacks_of_full_restriction_l
    {ω a δ F B W γ T Q G E A K N L D : M.Domain}
    {u V U : Fin 11 → M.Domain}
    (source : Js_cover_terminal_branch_record_d Z ω a δ F B W u)
    (union : Js_cover_prefix_union_d F δ V)
    (extension : Js_cover_tree_restriction_d u U)
    (nextHeight : M.SuccessorOf γ δ)
    (limit : M.IsLimitOrdinal δ)
    (compat : Js_phalanx_restriction_d γ T Q G E A K N L D
      (U 1) (U 2) (U 3) (U 4) (U 5) (U 6) (U 7) (U 8) (U 9)) :
    (∀ i c, M.mem i δ → (Rd_entry_d i c Q ↔ Rd_entry_d i c (V 2))) ∧
    (∀ i, Rd_entry_d i δ (U 1) → Rd_entry_d i δ T) := by
  have family := source.family.to_cover_prefix_family_l Z
  have oldRestrict {n r : M.Domain} {v : Fin 11 → M.Domain}
      (nr : Rd_entry_d n r F) (code : Rt_tuple_d v r) :
      Js_cover_tree_restriction_d v u :=
    (source.family.row_cut_l Z nr code).restriction
  obtain_dep ⟨_, sameAmbient⟩ :=
    family.actual_union_ambient_l Z union source.family.ambient oldRestrict
  have ambientHeight : u 0 = δ := by
    rw [← sameAmbient]
    exact union.length
  have heightOrdinal : M.IsOrdinal γ :=
    KP.successor_isOrdinal (ZF.modelsKP Z) limit.1 nextHeight
  have insideNext (i : M.Domain) (hi : M.mem i δ) : M.mem i γ :=
    heightOrdinal.transitive δ nextHeight.predecessor_mem i hi
  refine ⟨?_, ?_⟩
  · intro i c hi
    have hiu : M.mem i (u 0) := by
      rw [ambientHeight]
      exact hi
    have hiγ := insideNext i hi
    have throughStrategy : Rd_entry_d i c (u 2) ↔ Rd_entry_d i c (U 2) :=
      (extension.tables.model i c).trans (and_iff_right hiu)
    have throughCore : Rd_entry_d i c (u 2) ↔ Rd_entry_d i c Q :=
      throughStrategy.trans ((compat.model i c).trans (and_iff_right hiγ))
    rw [sameAmbient]
    exact throughCore.symm
  · intro i hi
    exact ((compat.order i δ).mp hi).1

/-- 第 107 轮锥构造的直接消费者：实际合并行生产者给出完整限制，限制给出
    模型列和顶边读回，实际末顶再给出全部策略入腿，最后生产规范被动极限锥。
    本定理不输入 `compat`、`readModels`、`readTopOrder`、公共锥或相同终值。 -/
theoremₛ js_least_witness_passive_limit_common_cone_of_actual_merge_full_restriction_l
    {ω c₀ a δ F B W β T' Q' G' E Degree' F' d Y S A b k : M.Domain}
    {u U : Fin 11 → M.Domain}
    (source : Js_cover_terminal_branch_record_d Z ω a δ F B W u)
    (un : Js_cover_prefix_union_d F δ U)
    (core : It_tree_core_d Z ω c₀ β T' Q' G' E)
    (heightMem : M.mem δ β)
    (nextHeight : M.SuccessorOf β δ)
    (limit : M.IsLimitOrdinal δ)
    (tree : Js_phalanx_tables_d Z a β T' Q' G' (U 4) (U 5) Degree' (U 7) (U 8) (U 9))
    (moveEq : E = U 4)
    (maps : Js_phalanx_actual_maps_d Z ω a T' Q' G' (U 9))
    (mapKeys : ∀ r f, Rd_entry_d r f G' → ∃ i j, KPair_d M r i j)
    (predicates : M.IsSequenceOfLength (kp_pair_l (ZF.modelsKP Z)) F' β)
    (readT : ∀ i j, Rd_entry_d i j T' ↔
      Rd_entry_d i j (U 1) ∨ j = δ ∧ (i = δ ∨ M.mem i b))
    (readQ : ∀ i c, Rd_entry_d i c Q' ↔ Rd_entry_d i c (U 2) ∨ i = δ ∧ c = d)
    (readG : ∀ i j f, M.mem j δ → (It_map_d G' i j f ↔ It_map_d (U 3) i j f))
    (readF : ∀ i B, Rd_entry_d i B F' ↔ Rd_entry_d i B (U 10) ∨ i = δ ∧ B = A)
    (readDegree : ∀ i n, Rd_entry_d i n Degree' ↔ Rd_entry_d i n (U 6) ∨ i = δ ∧ n = k)
    (row : Rd_entry_d δ d Q')
    (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (transY : M.TransitiveSet Y)
    (readBranch : ∀ i, M.mem i b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem i β) :
    ∃ U₀ Q₀ G₀ E₀ B c X R P,
      It_tree_core_d Z ω c₀ δ U₀ Q₀ G₀ E₀ ∧
      It_branch_d δ U₀ B ∧
      It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B Q₀ G₀ c X R P ∧
      (∀ i f, Rd_entry_d i f P ↔ M.mem i B ∧ It_map_d G' i δ f) ∧
      (Wf_rel_d X R → It_wf_branch_d Z ω δ U₀ Q₀ G₀ B) ∧
      ∀ {n r : M.Domain} {v : Fin 11 → M.Domain},
        Rd_entry_d n r F → Rt_tuple_d v r →
        ∃ i d Y S,
          M.SuccessorOf (v 0) i ∧ Rd_entry_d i d (v 2) ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) d Y S ∧
          M.mem i B ∧ ∃ p, Rd_entry_d i p P ∧
            Smap_d (kp_pair_l (ZF.modelsKP Z)) ω d c Y X p := by
  have family := source.family.to_cover_prefix_family_l Z
  obtain_dep ⟨U', rowEq, _ambientNew, cutUU', _sameDrops, _rowNew, full⟩ :=
    js_cover_actual_merge_row_full_restriction_l Z un family tree moveEq maps mapKeys
      predicates readT readQ readG readF readDegree row target transY
  have oldRestrict {n r : M.Domain} {v : Fin 11 → M.Domain}
      (nr : Rd_entry_d n r F) (code : Rt_tuple_d v r) :
      Js_cover_tree_restriction_d v u :=
    (source.family.row_cut_l Z nr code).restriction
  obtain_dep ⟨_, sameAmbient⟩ :=
    family.actual_union_ambient_l Z un source.family.ambient oldRestrict
  have extension : Js_cover_tree_restriction_d u U' := by
    rw [← sameAmbient]
    exact cutUU'
  subst U'
  obtain_dep ⟨readModels, readTopOrder⟩ :=
    js_least_witness_passive_prefix_readbacks_of_full_restriction_l
      Z source un extension nextHeight limit full
  have prefixStrategyLegs : ∀ {n r : M.Domain} {v : Fin 11 → M.Domain} {i : M.Domain},
      Rd_entry_d n r F → Rt_tuple_d v r →
      M.SuccessorOf (v 0) i → ∃ f, It_map_d G' i δ f := by
    intro n r v i nr code last
    have hit := source.tip_mem_of_readback_l Z readBranch nr code last
    have edge : Rd_entry_d i δ
        ((fun i => [β, T', Q', G', U 4, U 5, Degree', U 7, U 8, U 9, F'].get i) 1) :=
      (readT i δ).mpr (Or.inr ⟨rfl, Or.inr hit⟩)
    exact core.diagram.map_l Z (readTopOrder i edge)
  exact js_least_witness_passive_limit_common_cone_of_actual_prefix_legs_l
    Z source un core heightMem limit readModels prefixStrategyLegs

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

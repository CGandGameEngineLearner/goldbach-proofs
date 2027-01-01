import Conjectures.YesMetaSetTheory.JensenSteelBadTreeClosedSupportRealization.CoverLeastWitnessPassiveTerminalEdges
import Conjectures.YesMetaSetTheory.JensenSteelBadTreeClosedSupportRealization.PhalanxCoverPrefixCertify
import Conjectures.YesMetaSetTheory.JensenSteelBadTreeClosedSupportRealization.PhalanxCoverLimitLayer
import Conjectures.YesMetaSetTheory.JensenSteelPrefixAndLocalSourceBounds.CoverLeastWitnessCanonicalCodeCarrier

/-! # Claim 5.4：实际合并行上的 passive limit

本文件把原前缀并、terminal 记录的并枝和规范传递极限接到 Round 63 的
passive terminal 消费者。覆盖层构造保留 `js_phalanx_merge_limit_l` 对同一
`T'` 的树序读回；并表的旧行限制由原记录逐列读回。新极限模型的源证书仍
作为消费者的一项显式前提，不用空操作或假设旧阶段来冒充。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ Js_cover_tree_row_d.actual_restriction_self_l
    {ω a s : M.Domain} {u : Fin 11 → M.Domain}
    (row : Js_cover_tree_row_d Z ω a s u) : Js_cover_tree_restriction_d u u := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i j
    exact ⟨fun h => ⟨h, (row.tree.order.bound i j h).2⟩, And.left⟩
  · intro i c
    exact ⟨fun h => ⟨(row.tree.model_domain i).mpr ⟨c, h⟩, h⟩, And.right⟩
  · intro i j f
    exact ⟨fun h => ⟨(row.tree.order.bound i j (row.tree.map_order i j f h)).2, h⟩, And.right⟩
  · intro i p
    constructor
    · intro h
      obtain ⟨j, hj, step⟩ := ((row.tree.move_domain i).mp ⟨p, h⟩).2
      exact ⟨⟨j, hj, step⟩, h⟩
    · exact And.right
  · intro j b
    exact ⟨fun h => ⟨(row.tree.applied_bound j b h).1, h⟩, And.right⟩
  · intro j k
    exact ⟨fun h => ⟨(row.tree.degree_domain j).mpr ⟨k, h⟩, h⟩, And.right⟩
  · intro i ν
    constructor
    · intro h
      exact ⟨(row.tree.nu_domain i).mp ⟨ν, h⟩, h⟩
    · exact And.right
  · intro i lam
    constructor
    · intro h
      exact ⟨(row.tree.lambda_domain i).mp ⟨lam, h⟩, h⟩
    · exact And.right
  · intro i
    exact ⟨fun h => ⟨h, (row.tree.drop_bound i h).1⟩, And.left⟩
  · intro i A
    exact ⟨fun h => ⟨(row.predicates.2.2 i).mpr ⟨A, h⟩, h⟩, And.right⟩

/-- 原记录逐列限制到同一环境行时，实际并表也限制到该环境行；
    同高度唯一性随后给出两行相等。 -/
theoremₛ Js_cover_prefix_family_d.actual_union_ambient_l
    {ω a s F : M.Domain} {U u : Fin 11 → M.Domain}
    (family : Js_cover_prefix_family_d Z ω a s F)
    (un : Js_cover_prefix_union_d F s U)
    (ambient : Js_cover_tree_row_d Z ω a s u)
    (oldRestrict : ∀ {n r : M.Domain} {v : Fin 11 → M.Domain},
      Rd_entry_d n r F → Rt_tuple_d v r → Js_cover_tree_restriction_d v u) :
    Js_cover_tree_restriction_d U u ∧ U = u := by
  have localize (scope : M.Domain → Prop) (value : (Fin 11 → M.Domain) → Prop)
      (unionRead : value U ↔ ∃ n r, ∃ w : Fin 11 → M.Domain,
        Rd_entry_d n r F ∧ Rt_tuple_d w r ∧ value w)
      (scopeRead : ∀ {w : Fin 11 → M.Domain}, Js_cover_tree_row_d Z ω a s w →
        value w → scope (w 0))
      (restrictRead : ∀ {w : Fin 11 → M.Domain}, Js_cover_tree_row_d Z ω a s w →
        Js_cover_tree_restriction_d w u → (value w ↔ scope (w 0) ∧ value u))
      (weaken : ∀ {height}, M.MemberSubset height s → scope height → scope s)
      (cover : scope (U 0) → ∃ n r, ∃ w : Fin 11 → M.Domain,
        Rd_entry_d n r F ∧ Rt_tuple_d w r ∧ scope (w 0)) :
      value U ↔ scope (U 0) ∧ value u := by
    constructor
    · intro h
      obtain_dep ⟨n, r, w, nr, code, hw⟩ := unionRead.mp h
      have row := family.row_l Z nr code
      have bounded : scope (U 0) := by
        rw [un.length]
        exact weaken row.bounded (scopeRead row hw)
      exact ⟨bounded, ((restrictRead row (oldRestrict nr code)).mp hw).2⟩
    · rintro ⟨hs, hu⟩
      obtain_dep ⟨n, r, w, nr, code, hsw⟩ := cover hs
      have hw := (restrictRead (family.row_l Z nr code) (oldRestrict nr code)).mpr ⟨hsw, hu⟩
      exact unionRead.mpr ⟨n, r, w, nr, code, hw⟩
  have membershipCover (x : M.Domain) (hx : M.mem x (U 0)) :
      ∃ n r, ∃ w : Fin 11 → M.Domain,
        Rd_entry_d n r F ∧ Rt_tuple_d w r ∧ M.mem x (w 0) := by
    have hx' : M.mem x s := by rwa [← un.length]
    exact family.covers x hx'
  have predecessorCover (i : M.Domain) (hx : ∃ j, M.mem j (U 0) ∧ M.SuccessorOf j i) :
      ∃ n r, ∃ w : Fin 11 → M.Domain,
        Rd_entry_d n r F ∧ Rt_tuple_d w r ∧ ∃ j, M.mem j (w 0) ∧ M.SuccessorOf j i := by
    obtain ⟨j, hj, step⟩ := hx
    obtain_dep ⟨n, r, w, nr, code, hjw⟩ := membershipCover j hj
    exact ⟨n, r, w, nr, code, j, hjw, step⟩
  have dropRead (i : M.Domain) : M.mem i (U 9) ↔ ∃ n r, ∃ w : Fin 11 → M.Domain,
      Rd_entry_d n r F ∧ Rt_tuple_d w r ∧ M.mem i (w 9) :=
    (un.member 9 i).trans
      ⟨fun ⟨w, n, r, nr, code, hi⟩ => ⟨n, r, w, nr, code, hi⟩,
        fun ⟨n, r, w, nr, code, hi⟩ => ⟨w, n, r, nr, code, hi⟩⟩
  have widenPredecessor (i : M.Domain) {height : M.Domain} (sub : M.MemberSubset height s) :
      (∃ j, M.mem j height ∧ M.SuccessorOf j i) → ∃ j, M.mem j s ∧ M.SuccessorOf j i :=
    fun ⟨j, bound, step⟩ => ⟨j, sub j bound, step⟩
  have cut : Js_cover_tree_restriction_d U u := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro i j
      exact (localize (M.mem j ·) (fun w => Rd_entry_d i j (w 1)) (un.entries_l 1)
        (fun row ij => (row.tree.order.bound i j ij).2)
        (fun _ restriction => (restriction.tables.order i j).trans and_comm) (fun sub => sub j) (membershipCover j)).trans and_comm
    · intro i c
      exact localize (M.mem i ·) (fun w => Rd_entry_d i c (w 2)) (un.entries_l 2)
        (fun row ic => (row.tree.model_domain i).mpr ⟨c, ic⟩)
        (fun row restriction => restriction.tables.model i c) (fun sub => sub i) (membershipCover i)
    · intro i j f
      exact localize (M.mem j ·) (fun w => It_map_d (w 3) i j f) (un.maps_l)
        (fun row edge => (row.tree.order.bound i j (row.tree.map_order i j f edge)).2)
        (fun row restriction => restriction.tables.map i j f) (fun sub => sub j) (membershipCover j)
    · intro i p
      exact localize (fun α => ∃ j, M.mem j α ∧ M.SuccessorOf j i)
        (fun w => Rd_entry_d i p (w 4)) (un.entries_l 4)
        (fun row ip => ((row.tree.move_domain i).mp ⟨p, ip⟩).2)
        (fun row restriction => restriction.tables.move i p) (widenPredecessor i) (predecessorCover i)
    · intro j b
      exact localize (M.mem j ·) (fun w => Rd_entry_d j b (w 5)) (un.entries_l 5)
        (fun row jb => (row.tree.applied_bound j b jb).1)
        (fun row restriction => restriction.tables.applied j b) (fun sub => sub j) (membershipCover j)
    · intro j k
      exact localize (M.mem j ·) (fun w => Rd_entry_d j k (w 6)) (un.entries_l 6)
        (fun row jk => (row.tree.degree_domain j).mpr ⟨k, jk⟩)
        (fun row restriction => restriction.tables.degree j k) (fun sub => sub j) (membershipCover j)
    · intro i ν
      exact localize (fun α => ∃ j, M.mem j α ∧ M.SuccessorOf j i)
        (fun w => Rd_entry_d i ν (w 7)) (un.entries_l 7)
        (fun row iν => (row.tree.nu_domain i).mp ⟨ν, iν⟩)
        (fun row restriction => restriction.tables.nu i ν) (widenPredecessor i) (predecessorCover i)
    · intro i lam
      exact localize (fun α => ∃ j, M.mem j α ∧ M.SuccessorOf j i)
        (fun w => Rd_entry_d i lam (w 8)) (un.entries_l 8)
        (fun row ilam => (row.tree.lambda_domain i).mp ⟨lam, ilam⟩)
        (fun row restriction => restriction.tables.lambda i lam) (widenPredecessor i) (predecessorCover i)
    · intro i
      exact (localize (M.mem i ·) (fun w => M.mem i (w 9)) (dropRead i)
        (fun row hi => (row.tree.drop_bound i hi).1)
        (fun _ restriction => (restriction.tables.drop i).trans and_comm) (fun sub => sub i) (membershipCover i)).trans and_comm
    · intro i A
      exact localize (M.mem i ·) (fun w => Rd_entry_d i A (w 10)) (un.entries_l 10)
        (fun row iA => (row.predicates.2.2 i).mpr ⟨A, iA⟩)
        (fun row restriction => restriction.predicates i A) (fun sub => sub i) (membershipCover i)
  have heightU : u 0 = s := by
    apply Z.1.eq_of_same_members
    intro i
    constructor
    · exact ambient.bounded i
    · intro hi
      obtain_dep ⟨n, r, v, nr, code, hiv⟩ := family.covers i hi
      have row := family.row_l Z nr code
      have edgeV := row.tree.order.refl i hiv
      have edgeU := ((oldRestrict nr code).tables.order i i).mp edgeV |>.1
      exact (ambient.tree.order.bound i i edgeU).2
  have height : U 0 = u 0 := un.length.trans heightU.symm
  have same : U = u := Js_cover_tree_restriction_d.unique_of_height_l Z
    (un.certify_l Z family) ambient cut (ambient.actual_restriction_self_l Z) height
  exact ⟨cut, same⟩

/-- 把同一次极限合并读回的十一列装成覆盖行，并认证原并表的逐列限制。 -/
theoremₛ js_cover_actual_merge_row_l
    {ω a s F β T' Q' G' Degree' F' d Y S A b k : M.Domain}
    {U : Fin 11 → M.Domain}
    (un : Js_cover_prefix_union_d F s U)
    (family : Js_cover_prefix_family_d Z ω a s F)
    (tree : Js_phalanx_tables_d Z a β T' Q' G' (U 4) (U 5) Degree' (U 7) (U 8) (U 9))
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
      Js_cover_tree_row_d Z ω a β U' ∧ Js_cover_tree_restriction_d U U' ∧
      U' 9 = U 9 ∧ Rd_entry_d s d (U' 2) := by
  have certified := un.certify_l Z family
  have no : ¬ M.mem s (U 0) := by
    rw [un.length]
    exact KP.mem_irrefl_d (ZF.modelsKP Z) s
  let U' : Fin 11 → M.Domain := fun i =>
    [β, T', Q', G', U 4, U 5, Degree', U 7, U 8, U 9, F'].get i
  have ambient : Js_cover_tree_row_d Z ω a β U' := by
    refine ⟨?_, tree, maps, ?_, ?_, predicates⟩
    · intro x hx
      exact hx
    · intro r f rf
      exact mapKeys r f rf
    · intro i c ic
      rcases (readQ i c).mp ic with old | ⟨_, code⟩
      · exact certified.literal i c old
      · rw [code]
        exact ⟨Y, S, target, transY⟩
  have cut : Js_cover_tree_restriction_d U U' := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro i j
      constructor
      · intro old
        exact ⟨(readT i j).mpr (Or.inl old), (certified.tree.order.bound i j old).2⟩
      · rintro ⟨row, bound⟩
        rcases (readT i j).mp row with old | ⟨eq, _⟩
        · exact old
        · exact (no (eq ▸ bound)).elim
    · intro i c
      constructor
      · intro old
        exact ⟨(certified.tree.model_domain i).mpr ⟨c, old⟩, (readQ i c).mpr (Or.inl old)⟩
      · rintro ⟨bound, row⟩
        rcases (readQ i c).mp row with old | ⟨eq, _⟩
        · exact old
        · exact (no (eq ▸ bound)).elim
    · intro i j f
      constructor
      · intro old
        have bound := (certified.tree.order.bound i j (certified.tree.map_order i j f old)).2
        exact ⟨bound, (readG i j f (un.length ▸ bound)).mpr old⟩
      · rintro ⟨bound, map⟩
        exact (readG i j f (un.length ▸ bound)).mp map
    · intro i p
      constructor
      · intro ip
        obtain ⟨j, hj, step⟩ := ((certified.tree.move_domain i).mp ⟨p, ip⟩).2
        exact ⟨⟨j, hj, step⟩, ip⟩
      · rintro ⟨_, ip⟩
        exact ip
    · intro j b
      exact ⟨fun jb => ⟨(certified.tree.applied_bound j b jb).1, jb⟩, And.right⟩
    · intro j degree
      constructor
      · intro old
        exact ⟨(certified.tree.degree_domain j).mpr ⟨degree, old⟩,
          (readDegree j degree).mpr (Or.inl old)⟩
      · rintro ⟨bound, entry⟩
        rcases (readDegree j degree).mp entry with old | ⟨eq, _⟩
        · exact old
        · exact (no (eq ▸ bound)).elim
    · intro i ν
      constructor
      · intro iν
        exact ⟨(certified.tree.nu_domain i).mp ⟨ν, iν⟩, iν⟩
      · exact And.right
    · intro i lam
      constructor
      · intro ilam
        exact ⟨(certified.tree.lambda_domain i).mp ⟨lam, ilam⟩, ilam⟩
      · exact And.right
    · intro i
      exact ⟨fun hi => ⟨hi, (certified.tree.drop_bound i hi).1⟩, And.left⟩
    · intro i A
      constructor
      · intro old
        exact ⟨(certified.predicates.2.2 i).mpr ⟨A, old⟩,
          (readF i A).mpr (Or.inl old)⟩
      · rintro ⟨bound, new⟩
        rcases (readF i A).mp new with old | ⟨eq, _⟩
        · exact old
        · exact (no (eq ▸ bound)).elim
  exact ⟨U', rfl, ambient, cut, rfl, row⟩

/-- 原前缀并、terminal 并枝与规范极限的实际装配。旧步骤、极限、源和
    交换界从原并表读回；唯一保留为新行显式输入的是极限模型 `d` 的源证书。 -/
theoremₛ js_least_witness_passive_limit_actual_merge_agreement_l
    {ω a δ F B W κ Ebar τ V h cut Δ : M.Domain} {u U : Fin 11 → M.Domain}
    (source : Js_cover_terminal_branch_record_d Z ω a δ F B W u)
    (un : Js_cover_prefix_union_d F δ U)
    (k : M.Domain)
    (limit : M.IsLimitOrdinal δ)
    (finite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Δ)
    (readDrop : ∀ b, It_branch_d δ (U 1) b →
      (∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β) →
      ∀ i, M.mem i Δ ↔ M.mem i b ∧ M.mem i (U 9))
    (wellFounded : ∀ b, It_branch_d δ (U 1) b →
      (∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β) →
      ∀ B J X p H R q C W,
        (∀ i, M.mem i B ↔ Js_phalanx_limit_index_d a b (U 1) (U 9) i) →
        (∀ i j, Rd_entry_d i j J ↔ M.mem i B ∧ M.mem j B ∧ Rd_entry_d i j (U 1)) →
        It_system_d B J (U 2) (U 3) X p H R → Di_limit_d X p H R q C W →
        Di_classes_d X H q → Wf_rel_d C W)
    (oldCoherent : ∀ b, It_branch_d δ (U 1) b →
      (∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β) →
      ∀ {n r i j f x y : M.Domain} {v : Fin 11 → M.Domain},
        Rd_entry_d n r F → Rt_tuple_d v r →
        Js_phalanx_limit_index_d a b (U 1) (U 9) i →
        Js_phalanx_limit_index_d a b (U 1) (U 9) j →
        It_map_d (v 3) i j f → Rd_entry_d x y f →
        (Js_cover_stage_mark_d (v 10) i x ↔ Js_cover_stage_mark_d (v 10) j y))
    (oτ : M.IsOrdinal τ) (reflected : Ja_value_d Ebar τ V)
    (anchors : ∀ b, It_branch_d δ (U 1) b →
      (∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β) →
      ∀ x, M.mem x V → ∃ i A, Js_phalanx_limit_index_d a b (U 1) (U 9) i ∧
        M.mem x A ∧ M.TransitiveSet A ∧
        (∀ y, M.mem y A → (Js_cover_stage_mark_d (U 10) i y ↔ M.mem y Ebar)) ∧
        (∀ j f, Js_phalanx_limit_index_d a b (U 1) (U 9) j → It_map_d (U 3) i j f →
          ∀ y, M.mem y A → Rd_entry_d y y f))
    (κLimit : M.IsLimitOrdinal κ) (κW : M.mem κ W) (transW : M.TransitiveSet W)
    (κcut : M.MemberSubset κ cut)
    (cofinal : ∀ ξ, M.mem ξ κ → ∃ n r,
      Rd_entry_d n r F ∧ M.MemberSubset ξ n)
    (thresholdOrdinal : ∀ n r, Rd_entry_d n r F → M.IsOrdinal n)
    (dropSteps : ∀ i, M.mem i (U 9) → ∃ j, M.SuccessorOf i j)
    (steps : ∀ i stage, M.mem stage (U 0) → M.mem a stage →
      M.SuccessorOf stage i → It_step_d Z ω (U 1) (U 2) (U 3) (U 4) i stage)
    (limits : ∀ stage, M.mem stage (U 0) → M.mem a stage →
      M.IsLimitOrdinal stage → It_limit_d (U 1) (U 2) (U 3) stage)
    (sources : ∀ i code, Rd_entry_d i code (U 2) → It_source_d Z ω code)
    (first : Js_first_exchange_d (U 1) (U 4) (U 7))
    (exchange : Rd_entry_d h cut (U 7)) (hδ : M.mem h δ) (oCut : M.IsOrdinal cut) :
    ∃ (b β T' Q' G' Degree' F' d Y S A C : M.Domain) (U' : Fin 11 → M.Domain),
      It_branch_d δ (U 1) b ∧
      (∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β) ∧
      U' = (fun i => [β, T', Q', G', U 4, U 5, Degree', U 7, U 8, U 9, F'].get i) ∧
      M.SuccessorOf β δ ∧
      Js_phalanx_tables_d Z a β T' Q' G' (U 4) (U 5) Degree' (U 7) (U 8) (U 9) ∧
      Js_phalanx_actual_maps_d Z ω a T' Q' G' (U 9) ∧ It_limit_d T' Q' G' δ ∧
      (∀ i j, Rd_entry_d i j T' ↔
        Rd_entry_d i j (U 1) ∨ j = δ ∧ (i = δ ∨ M.mem i b)) ∧
      (∀ r f, Rd_entry_d r f G' → ∃ i j, KPair_d M r i j) ∧
      M.IsSequenceOfLength (kp_pair_l (ZF.modelsKP Z)) F' β ∧
      (∀ i c, Rd_entry_d i c Q' ↔ Rd_entry_d i c (U 2) ∨ i = δ ∧ c = d) ∧
      (∀ i B, Rd_entry_d i B F' ↔ Rd_entry_d i B (U 10) ∨ i = δ ∧ B = A) ∧
      (∀ i f x y, M.mem i δ → It_map_d G' i δ f → Rd_entry_d x y f →
        (Js_cover_stage_mark_d (U 10) i x ↔ M.mem y A)) ∧
      Rd_entry_d δ d Q' ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S ∧ M.TransitiveSet Y ∧ M.MemberSubset V Y ∧
      Ja_value_d A τ V ∧ Ra_cut_d A V C ∧ Ra_cut_d Ebar V C ∧
      Js_cover_tree_row_d Z ω a β U' ∧
      Js_cover_tree_restriction_d u U' ∧ U' 9 = U 9 ∧
      ∀ targetSource : It_source_d Z ω d,
        Js_least_witness_agrees_d W Y κ ∧
          ∃ Qdom r, Fn0_d Qdom Y r ∧ ∀ ξ, M.mem ξ κ → ∃ i model X R incoming,
            Js_least_witness_limit_leg_d Z ω δ (U' 1) (U' 2) (U' 3) d Y S W ξ
              i model X R incoming ∧ It_project_d r i incoming := by
  have family := source.family.to_cover_prefix_family_l Z
  obtain_dep ⟨b, branch, readB⟩ :=
    source.union_readback_l Z un
  have certified := un.certify_l Z family
  have tree := certified.tree
  have predicates := certified.predicates
  rw [un.length] at tree predicates
  have coherent {i j f x y : M.Domain}
      (hi : Js_phalanx_limit_index_d a b (U 1) (U 9) i)
      (hj : Js_phalanx_limit_index_d a b (U 1) (U 9) j)
      (edge : It_map_d (U 3) i j f) (value : Rd_entry_d x y f) :
      Js_cover_stage_mark_d (U 10) i x ↔ Js_cover_stage_mark_d (U 10) j y := by
    obtain_dep ⟨n, r, v, nr, code, oldEdge⟩ := un.maps_l.mp edge
    have oldRow := family.row_l Z nr code
    have bounds := oldRow.tree.order.bound i j (oldRow.tree.map_order i j f oldEdge)
    have readMark (h z : M.Domain) (bound : M.mem h (v 0)) :
        Js_cover_stage_mark_d (v 10) h z ↔ Js_cover_stage_mark_d (U 10) h z := by
      constructor
      · rintro ⟨A, row, mem⟩
        exact ⟨A, (((un.restriction nr code).predicates h A).mp row).2, mem⟩
      · rintro ⟨A, row, mem⟩
        exact ⟨A, ((un.restriction nr code).predicates h A).mpr ⟨bound, row⟩, mem⟩
    exact (readMark i x bounds.1).symm.trans
      ((oldCoherent b branch readB nr code hi hj oldEdge value).trans (readMark j y bounds.2))
  obtain_dep ⟨β, T', Q', G', Degree', F', d, Y, S, A, C, next, newTree, newMaps, cover,
    newPredicates, readQ, readF, stable, target, transY, sub, layer, cutA, refCut,
    readT, readG, keys, readDegree⟩ :=
    js_phalanx_cover_extend_limit_readback_l Z k tree certified.maps limit branch
      finite (readDrop b branch readB) certified.literal (wellFounded b branch readB)
      predicates coherent oτ reflected (anchors b branch readB)
  have row := (readQ δ d).mpr (Or.inr ⟨rfl, rfl⟩)
  let U' : Fin 11 → M.Domain := fun i =>
    [β, T', Q', G', U 4, U 5, Degree', U 7, U 8, U 9, F'].get i
  obtain_dep ⟨new, rowEq, ambientNew, cutUU', sameDrops, rowNew⟩ :=
    js_cover_actual_merge_row_l Z un family newTree newMaps keys newPredicates
      readT readQ readG readF readDegree row target transY
  change new = U' at rowEq
  subst new
  have oldRestrict {n r : M.Domain} {v : Fin 11 → M.Domain}
      (nr : Rd_entry_d n r F) (code : Rt_tuple_d v r) :
      Js_cover_tree_restriction_d v u :=
    (source.family.row_cut_l Z nr code).restriction
  obtain_dep ⟨_, sameAmbient⟩ :=
    family.actual_union_ambient_l Z un source.family.ambient oldRestrict
  have extension : Js_cover_tree_restriction_d u U' := by
    rw [← sameAmbient]
    exact cutUU'
  have edgeOld {i j : M.Domain} (hj : M.mem j δ) :
      Rd_entry_d i j T' ↔ Rd_entry_d i j (U 1) := by
    have different : j ≠ δ := by
      intro eq
      subst j
      exact KP.mem_irrefl_d (ZF.modelsKP Z) δ hj
    exact (readT i j).trans
      ⟨fun h => h.elim id (fun h => (different h.1).elim), Or.inl⟩
  have predRead {i j : M.Domain} (hj : M.mem j δ) :
      It_pred_d T' i j ↔ It_pred_d (U 1) i j := by
    constructor
    · rintro ⟨hi, h⟩
      have hiδ := limit.1.transitive j hj i hi
      refine ⟨hi, fun k => ?_⟩
      exact (edgeOld hj).symm.trans ((h k).trans (or_congr Iff.rfl (edgeOld hiδ)))
    · rintro ⟨hi, h⟩
      have hiδ := limit.1.transitive j hj i hi
      refine ⟨hi, fun k => ?_⟩
      exact (edgeOld hj).trans ((h k).trans (or_congr Iff.rfl (edgeOld hiδ).symm))
  have beforeOrTip (i : M.Domain) (hi : M.mem i β) : M.mem i δ ∨ i = δ :=
    ((next i).mp hi).elim Or.inl (fun same => Or.inr (Z.1.eq_of_same_members i δ same))
  have stepsNew : ∀ i stage, M.mem stage β → M.mem a stage →
      M.SuccessorOf stage i → It_step_d Z ω (U' 1) (U' 2) (U' 3) (U' 4) i stage := by
    intro i stage hβ ha succ
    rcases beforeOrTip stage hβ with hδ | rfl
    · obtain_dep ⟨parent, c, d₀, b₀, j, p, pred, ic, parentRow, stageRow, map, move, kind⟩ :=
        steps i stage (un.length.symm ▸ hδ) ha succ
      exact ⟨parent, c, d₀, b₀, j, p, (predRead hδ).mpr pred,
        (readQ i c).mpr (Or.inl ic), (readQ parent d₀).mpr (Or.inl parentRow),
        (readQ stage b₀).mpr (Or.inl stageRow), (readG parent stage j hδ).mpr map,
        move, kind⟩
    · exact (it_successor_not_limit_l Z.1 (limit.1.mem succ.predecessor_mem) succ limit).elim
  have limitsNew : ∀ stage, M.mem stage β → M.mem a stage →
      M.IsLimitOrdinal stage → It_limit_d (U' 1) (U' 2) (U' 3) stage := by
    intro stage hβ ha stageLimit
    rcases beforeOrTip stage hβ with hδ | rfl
    · intro c X R hc pair y hy
      have oldRow : Rd_entry_d stage c (U 2) := by
        rcases (readQ stage c).mp hc with old | ⟨eq, _⟩
        · exact old
        · exact (KP.mem_irrefl_d (ZF.modelsKP Z) δ (eq ▸ hδ)).elim
      obtain_dep ⟨i, hi, edge, f, map, x, xy⟩ :=
        limits stage (un.length.symm ▸ hδ) ha stageLimit c X R oldRow pair y hy
      exact ⟨i, hi, (readT i stage).mpr (Or.inl edge),
        f, (readG i stage f hδ).mpr map, x, xy⟩
    · exact cover
  have firstNew : Js_first_exchange_d (U' 1) (U' 4) (U' 7) := by
    intro i s p κ₀ L F succ move payload k hk
    have hsβ : M.mem s β := by
      obtain_dep ⟨j, hj, step⟩ := ((newTree.move_domain i).mp ⟨p, move⟩).2
      have eq : j = s := Z.1.eq_of_same_members j s (fun x => (step x).trans (succ x).symm)
      subst j
      exact hj
    have hsδ : M.mem s δ := by
      rcases beforeOrTip s hsβ with hsδ | rfl
      · exact hsδ
      · exact (it_successor_not_limit_l Z.1 (limit.1.mem succ.predecessor_mem) succ limit).elim
    exact (predRead hsδ).trans (first i s p κ₀ L F succ move payload k hk)
  have sourcesNew (targetSource : It_source_d Z ω d) :
      ∀ i code, Rd_entry_d i code (U' 2) → It_source_d Z ω code := by
    intro i code hc
    rcases (readQ i code).mp hc with old | ⟨rfl, rfl⟩
    · exact sources i code old
    · exact targetSource
  refine ⟨b, β, T', Q', G', Degree', F', d, Y, S, A, C, U', branch, readB, rfl,
    next, newTree, newMaps,
    cover, readT, keys, newPredicates, readQ, readF, stable, rowNew, target, transY, sub, layer, cutA,
    refCut, ambientNew, extension, sameDrops, ?_⟩
  intro targetSource
  exact js_least_witness_passive_limit_terminal_agreement_l Z
    (source := source) (ambient := ambientNew) (extension := extension)
    (un := un) (readB := readB) (mergeRead := readT) (sameDrops := sameDrops)
    (oldDrop := readDrop b branch readB) (hδs := next.predecessor_mem)
    (haδ := by simpa [un.length] using family.root)
    (limit := limit) (κLimit := κLimit) (κW := κW) (transW := transW) (κcut := κcut)
    (cofinal := cofinal) (thresholdOrdinal := thresholdOrdinal) (dropSteps := dropSteps)
    (finite := finite) (steps := stepsNew) (limits := limitsNew)
    (sources := sourcesNew targetSource) (first := firstNew) (exchange := exchange)
    (hδ := hδ) (oCut := oCut) (row := rowNew) (target := target) (transY := transY)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

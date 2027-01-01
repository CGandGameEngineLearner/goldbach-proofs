import Conjectures.YesMetaSetTheory.JensenSteelCollapseThickContinuity.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessActualMergePrefixOrigin
import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement.CoverLeastWitnessPassiveLimitComparisonWF
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxCanonicalLimitExtension.PhalanxCleanBranch

/-! # Claim 5.4：实际合并顶点的原分支与共尾最短截点

本叶消费第 109 轮的实际合并边生产者和完整限制生产者，不另取公共锥。
第一层从 terminal 记录读回实际并枝，并在合并树中证明原枝上的树序、映射
以及通向极限顶点的树边。第二层用原树的无下降共尾枝选一个实际阶段，再把
该阶段送入同树最短见证比较；所得截点的末节点仍在原枝上，并具有进入合并
顶点的真实初等入腿。模型列限制只通过既有完整限制生产者消费，不在本叶
重新证明。
-/


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 实际合并树保留原并枝上的旧树序和旧映射，并把每个原枝节点接入极限顶点。
    完整行限制由第 109 轮生产者给出；本定理只增加该枝的图形读回。 -/
theoremₛ js_cover_actual_merge_branch_graph_l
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
    ∃ b β T' Q' G' Degree' F' d Y S A',
      ∃ U' : Fin 11 → M.Domain,
        U' = (fun i => [β, T', Q', G', U 4, U 5, Degree', U 7, U 8, U 9, F'].get i) ∧
        It_branch_d δ (U 1) b ∧
        (∀ x, M.mem x b ↔ ∃ r γ, Rd_entry_d r γ B ∧ M.mem x γ) ∧
        Js_cover_tree_row_d Z ω a β U' ∧
        Js_cover_tree_restriction_d U U' ∧
        M.SuccessorOf β δ ∧
        Js_phalanx_tables_d Z a β T' Q' G' (U 4) (U 5) Degree' (U 7) (U 8) (U 9) ∧
        Js_phalanx_actual_maps_d Z ω a T' Q' G' (U 9) ∧
        (∀ i j, Rd_entry_d i j T' ↔
          Rd_entry_d i j (U 1) ∨ j = δ ∧ (i = δ ∨ M.mem i b)) ∧
        Rd_entry_d δ d (U' 2) ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S ∧
        Rd_entry_d δ A' (U' 10) ∧
        (∀ i j, M.mem i b → M.mem j b →
          (Rd_entry_d i j T' ↔ Rd_entry_d i j (U 1))) ∧
        (∀ i j f, M.mem i b → M.mem j b →
          (It_map_d G' i j f ↔ It_map_d (U 3) i j f)) ∧
        (∀ i, M.mem i b → Rd_entry_d i δ T') := by
  obtain_dep ⟨branchB, branch, readBranchB⟩ := source.union_readback_l Z un
  obtain_dep ⟨mergeB, β, T', Q', G', Degree', F', d, Y, S, mergePredicate,
      readB, next, tree, maps, keys, predicates, readT, readQ, readG, readF,
      readDegree, row, target, transY⟩ :=
    js_cover_actual_merge_edge_prefix_data_l Z source un limit finite readDrop
      wellFounded k newPredicate
  have sameBranch : mergeB = branchB :=
    Z.1.eq_of_same_members mergeB branchB
      (fun x => (readB x).trans (readBranchB x).symm)
  subst mergeB
  have family := source.family.to_cover_prefix_family_l Z
  obtain_dep ⟨U', rowEq, ambientNew, cutUU', _sameDrops, rowNew, _full⟩ :=
    js_cover_actual_merge_row_full_restriction_l Z un family tree moveEq maps keys
      predicates readT readQ readG readF readDegree row target transY
  have oldOrder : ∀ i j, M.mem i branchB → M.mem j branchB →
      (Rd_entry_d i j T' ↔ Rd_entry_d i j (U 1)) := by
    intro i j _hi hj
    have hjδ := branch.subset j hj
    have different : j ≠ δ := fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) δ (eq ▸ hjδ)
    exact (readT i j).trans
      ⟨fun entry => entry.elim id (fun extra => (different extra.1).elim), Or.inl⟩
  have oldMaps : ∀ i j f, M.mem i branchB → M.mem j branchB →
      (It_map_d G' i j f ↔ It_map_d (U 3) i j f) := by
    intro i j f _hi hj
    exact readG i j f (branch.subset j hj)
  have terminalEdge : ∀ i, M.mem i branchB → Rd_entry_d i δ T' := by
    intro i hi
    exact (readT i δ).mpr (Or.inr ⟨rfl, Or.inr hi⟩)
  have predicateRow : Rd_entry_d δ mergePredicate (U' 10) := by
    rw [rowEq]
    exact (readF δ mergePredicate).mpr (Or.inr ⟨rfl, rfl⟩)
  exact ⟨branchB, β, T', Q', G', Degree', F', d, Y, S, mergePredicate,
    U', rowEq, branch, readBranchB, ambientNew, cutUU', next, tree, maps,
    readT, rowNew, target, predicateRow, oldOrder, oldMaps, terminalEdge⟩

/-- A cut of the original union is a cut of the actual merge row. -/
private theorem js_merge_cone_compose_restrictions_l
    {v u w : Fin 11 → M.Domain}
    (vu : Js_cover_tree_restriction_d v u) (uw : Js_cover_tree_restriction_d u w)
    (inside : M.MemberSubset (v 0) (u 0)) : Js_cover_tree_restriction_d v w := by
  have left {P A B : Prop} (h : A → B) : (A ∧ B ∧ P) ↔ A ∧ P :=
    ⟨fun x => ⟨x.1, x.2.2⟩, fun x => ⟨x.1, h x.1, x.2⟩⟩
  have right {P A B : Prop} (h : A → B) : ((P ∧ B) ∧ A) ↔ P ∧ A :=
    ⟨fun x => ⟨x.1.1, x.2⟩, fun x => ⟨⟨x.1, h x.2⟩, x.2⟩⟩
  have step i (h : ∃ j, M.mem j (v 0) ∧ M.SuccessorOf j i) :
      ∃ j, M.mem j (u 0) ∧ M.SuccessorOf j i := by
    obtain_dep ⟨j, hj, next⟩ := h
    exact ⟨j, inside j hj, next⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i j
    rw [vu.tables.order, uw.tables.order]
    exact right (inside j)
  · intro i c
    rw [vu.tables.model, uw.tables.model]
    exact left (inside i)
  · intro i j f
    rw [vu.tables.map, uw.tables.map]
    exact left (inside j)
  · intro i p
    rw [vu.tables.move, uw.tables.move]
    exact left (step i)
  · intro i x
    rw [vu.tables.applied, uw.tables.applied]
    exact left (inside i)
  · intro i n
    rw [vu.tables.degree, uw.tables.degree]
    exact left (inside i)
  · intro i n
    rw [vu.tables.nu, uw.tables.nu]
    exact left (step i)
  · intro i n
    rw [vu.tables.lambda, uw.tables.lambda]
    exact left (step i)
  · intro i
    rw [vu.tables.drop, uw.tables.drop]
    exact right (inside i)
  · intro i A
    rw [vu.predicates, uw.predicates]
    exact left (inside i)

/-- 原并枝上的任一起点都能被最短见证比较抬到共尾截点。每个截点的末节点
    仍在原枝上，并实际限制到合并行、具有进入极限顶点的初等入腿。 -/
theoremₛ js_cover_actual_merge_branch_cofinal_cuts_l
    {ω a δ F B W Δ κ : M.Domain} {u U U' : Fin 11 → M.Domain}
    {b β T' Q' G' Degree' F' d Y S : M.Domain}
    (source : Js_cover_terminal_branch_record_d Z ω a δ F B W u)
    (un : Js_cover_prefix_union_d F δ U)
    (rowEq : U' = (fun i => [β, T', Q', G', U 4, U 5, Degree', U 7, U 8, U 9, F'].get i))
    (branch : It_branch_d δ (U 1) b)
    (readB : ∀ x, M.mem x b ↔ ∃ r γ, Rd_entry_d r γ B ∧ M.mem x γ)
    (ambient : Js_cover_tree_row_d Z ω a β U')
    (cutUU' : Js_cover_tree_restriction_d U U')
    (next : M.SuccessorOf β δ)
    (tree : Js_phalanx_tables_d Z a β T' Q' G' (U 4) (U 5) Degree' (U 7) (U 8) (U 9))
    (maps : Js_phalanx_actual_maps_d Z ω a T' Q' G' (U 9))
    (readT : ∀ i j, Rd_entry_d i j T' ↔
      Rd_entry_d i j (U 1) ∨ j = δ ∧ (i = δ ∨ M.mem i b))
    (oldOrder : ∀ i j, M.mem i b → M.mem j b →
      (Rd_entry_d i j T' ↔ Rd_entry_d i j (U 1)))
    (oldMaps : ∀ i j f, M.mem i b → M.mem j b →
      (It_map_d G' i j f ↔ It_map_d (U 3) i j f))
    (terminalEdge : ∀ i, M.mem i b → Rd_entry_d i δ T')
    (row : Rd_entry_d δ d (U' 2))
    (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (limit : M.IsLimitOrdinal δ)
    (finite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Δ)
    (readDrop : ∀ branchSet, It_branch_d δ (U 1) branchSet →
      (∀ x, M.mem x branchSet ↔ ∃ r γ, Rd_entry_d r γ B ∧ M.mem x γ) →
      ∀ i, M.mem i Δ ↔ M.mem i branchSet ∧ M.mem i (U 9))
    (oκ : M.IsOrdinal κ)
    (cofinal : ∀ ξ, M.mem ξ κ → ∃ n r,
      Rd_entry_d n r F ∧ M.MemberSubset ξ n)
    (thresholdOrdinal : ∀ n r, Rd_entry_d n r F → M.IsOrdinal n)
    (κW : M.mem κ W)
    (transW : M.TransitiveSet W) :
    ∀ stage, M.mem stage δ →
      ∃ t, M.mem t b ∧ (stage = t ∨ M.mem stage t) ∧
        ∀ ξ, M.mem ξ κ →
          ∃ n r v i model X R incoming,
            Rd_entry_d n r F ∧ Rt_tuple_d v r ∧
            M.MemberSubset ξ n ∧ M.SuccessorOf (v 0) i ∧
            (t = i ∨ M.mem t i) ∧ M.mem i b ∧
            Js_cover_tree_restriction_d v U' ∧
            Rd_entry_d i model (U' 2) ∧
            Rd_entry_d i δ (U' 1) ∧
            It_map_d (U' 3) i δ incoming ∧
            Smdl_d (kp_pair_l (ZF.modelsKP Z)) model X R ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω model d X Y incoming ∧
            Js_least_witness_agrees_d W X n ∧
            (∀ x, M.mem x ξ → M.mem x X) ∧
            (∀ x, M.mem x ξ → (M.mem x W ↔ M.mem x X)) ∧
            (∃ middle, It_map_d (U' 3) t i middle ∧ It_map_d (U 3) t i middle) := by
  have family := source.family.to_cover_prefix_family_l Z
  have certified := un.certify_l Z family
  have oldTree := certified.tree
  rw [un.length] at oldTree
  obtain_dep ⟨Clean, J, readClean, _cleanOrder, _readJ, cleanCofinal,
      _cleanAvailable⟩ :=
    js_phalanx_clean_branch_l Z oldTree certified.maps limit branch
      finite (readDrop b branch readB)
  subst U'
  intro stage hstage
  obtain_dep ⟨t, htClean, stage_t⟩ := cleanCofinal stage hstage
  have htB : M.mem t b := ((readClean t).mp htClean).1
  have cleanT : Js_phalanx_limit_index_d a b (U 1) (U 9) t :=
    (readClean t).mp htClean
  refine ⟨t, htB, Or.inr stage_t, ?_⟩
  intro ξ hξ
  obtain_dep ⟨n, r, v, i, model, X, R, nr, code, ξn, last, ti, rowV,
      lower, agreement⟩ :=
    source.family.record_above_l Z oκ cofinal thresholdOrdinal
      (branch.subset t htB) hξ
  have cutV := source.family.row_cut_l Z nr code
  have hiδ : M.mem i δ := cutV.row.bounded i last.predecessor_mem
  have hiB : M.mem i b := source.tip_mem_of_readback_l Z readB nr code last
  have tiEdge : Rd_entry_d t i (U 1) := by
    rcases branch.chain t i htB hiB with tiEdge | itEdge
    · exact tiEdge
    · rcases oldTree.order.forward i t itEdge with eq | hit
      · subst i
        exact oldTree.order.refl t (branch.subset t htB)
      · rcases ti with eq | hti
        · subst i
          exact (KP.mem_irrefl_d (ZF.modelsKP Z) t hit).elim
        · exact (KP.mem_irrefl_d (ZF.modelsKP Z) t
            ((limit.1.mem (branch.subset t htB)).transitive i hit t hti)).elim
  have hiClean : Js_phalanx_limit_index_d a b (U 1) (U 9) i := by
    refine ⟨hiB, ?_⟩
    intro r hr ir rne blocked
    apply cleanT.2 r hr (oldTree.order.trans t i r tiEdge ir) _ blocked
    intro eq
    subst r
    rcases oldTree.order.forward t i tiEdge with h | h
    · exact rne h
    · rcases oldTree.order.forward i t ir with eq | it
      · exact rne eq.symm
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) t
          ((limit.1.mem (branch.subset t htB)).transitive i it t h)).elim
  have middleAvailable : ∃ middle, It_map_d G' t i middle := by
    apply maps.available t i ((readT t i).mpr (Or.inl tiEdge))
    intro r tr ri rne blocked
    have riOld : Rd_entry_d r i (U 1) := by
      rcases (readT r i).mp ri with old | ⟨eq, _⟩
      · exact old
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) δ (eq ▸ hiδ)).elim
    have hrB : M.mem r b := branch.down r i riOld hiB
    have trOld : Rd_entry_d t r (U 1) := by
      rcases (readT t r).mp tr with old | ⟨eq, _⟩
      · exact old
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) δ (eq ▸ (branch.subset r hrB))).elim
    exact cleanT.2 r hrB trOld rne blocked
  obtain_dep ⟨middle, hMiddle⟩ := middleAvailable
  have edge : Rd_entry_d i δ T' := terminalEdge i hiB
  have available : ∃ incoming, It_map_d G' i δ incoming := by
    apply maps.available i δ edge
    intro r ir rδ rne blocked
    by_cases hrδ : r = δ
    · subst r
      rcases blocked with hδa | hδa | hδD
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) δ
          (limit.1.transitive a source.family.root δ hδa)).elim
      · have hδδ : M.mem δ δ := by
          simpa only [← hδa] using source.family.root
        exact (KP.mem_irrefl_d (ZF.modelsKP Z) δ hδδ).elim
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) δ (oldTree.drop_bound δ hδD).1).elim
    · have hrB : M.mem r b := by
        rcases (readT r δ).mp rδ with old | ⟨_, eq | hrB⟩
        · exact (KP.mem_irrefl_d (ZF.modelsKP Z) δ (oldTree.order.bound r δ old).2).elim
        · exact (hrδ eq).elim
        · exact hrB
      have oldIr : Rd_entry_d i r (U 1) := by
        rcases (readT i r).mp ir with old | ⟨eq, _⟩
        · exact old
        · exact (hrδ eq).elim
      exact hiClean.2 r hrB oldIr rne blocked
  obtain_dep ⟨incoming, hIncoming⟩ := available
  have subVU : M.MemberSubset (v 0) (U 0) := by
    rw [un.length]
    exact cutV.row.bounded
  have cutVU := js_merge_cone_compose_restrictions_l (un.restriction nr code) cutUU' subVU
  have rowU : Rd_entry_d i model Q' :=
    ((cutVU.tables.model i model).mp rowV).2
  have incomingMap : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω model d X Y incoming :=
    maps.typed i δ incoming model X R d Y S hIncoming rowU row lower target.1
  have ξW : M.mem ξ W := transW κ κW ξ hξ
  have agreementξ : ∀ x, M.mem x ξ → (M.mem x W ↔ M.mem x X) :=
    fun x hx => agreement x (ξn x hx)
  have closed : ∀ x, M.mem x ξ → M.mem x X :=
    fun x hx => (agreementξ x hx).mp (transW ξ ξW x hx)
  exact ⟨n, r, v, i, model, X, R, incoming, nr, code, ξn, last, ti, hiB,
    cutVU, rowU, edge, hIncoming, lower, incomingMap, agreement, closed, agreementξ,
    ⟨middle, hMiddle, (oldMaps t i middle htB hiB).mp hMiddle⟩⟩

/-- 第 109 轮实际合并证书的直接消费者：先生产原分支图，再生产每个原枝
    起点之上的共尾最短截点及进入合并顶点的真实初等入腿。 -/
theoremₛ js_cover_actual_merge_branch_cofinal_cuts_of_merge_graph_l
    {ω a δ F B W Δ E κ : M.Domain} {u U : Fin 11 → M.Domain}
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
    (k newPredicate : M.Domain)
    (oκ : M.IsOrdinal κ)
    (cofinal : ∀ ξ, M.mem ξ κ → ∃ n r,
      Rd_entry_d n r F ∧ M.MemberSubset ξ n)
    (thresholdOrdinal : ∀ n r, Rd_entry_d n r F → M.IsOrdinal n)
    (κW : M.mem κ W)
    (transW : M.TransitiveSet W) :
    ∃ b β T' Q' G' Degree' F' d Y S A',
      ∃ U' : Fin 11 → M.Domain,
        U' = (fun i => [β, T', Q', G', U 4, U 5, Degree', U 7, U 8, U 9, F'].get i) ∧
        It_branch_d δ (U 1) b ∧
        (∀ x, M.mem x b ↔ ∃ r γ, Rd_entry_d r γ B ∧ M.mem x γ) ∧
        Js_cover_tree_row_d Z ω a β U' ∧
        Js_cover_tree_restriction_d U U' ∧
        M.SuccessorOf β δ ∧
        Js_phalanx_tables_d Z a β T' Q' G' (U 4) (U 5) Degree' (U 7) (U 8) (U 9) ∧
        Js_phalanx_actual_maps_d Z ω a T' Q' G' (U 9) ∧
        (∀ i j, Rd_entry_d i j T' ↔
          Rd_entry_d i j (U 1) ∨ j = δ ∧ (i = δ ∨ M.mem i b)) ∧
        Rd_entry_d δ d (U' 2) ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S ∧
        Rd_entry_d δ A' (U' 10) ∧
        ∀ stage, M.mem stage δ →
          ∃ t, M.mem t b ∧ (stage = t ∨ M.mem stage t) ∧
            ∀ ξ, M.mem ξ κ →
              ∃ n r v i model X R incoming,
                Rd_entry_d n r F ∧ Rt_tuple_d v r ∧
                M.MemberSubset ξ n ∧ M.SuccessorOf (v 0) i ∧
                (t = i ∨ M.mem t i) ∧ M.mem i b ∧
                Js_cover_tree_restriction_d v U' ∧
                Rd_entry_d i model (U' 2) ∧
                Rd_entry_d i δ (U' 1) ∧
                It_map_d (U' 3) i δ incoming ∧
                Smdl_d (kp_pair_l (ZF.modelsKP Z)) model X R ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω model d X Y incoming ∧
                Js_least_witness_agrees_d W X n ∧
                (∀ x, M.mem x ξ → M.mem x X) ∧
                (∀ x, M.mem x ξ → (M.mem x W ↔ M.mem x X)) ∧
                (∃ middle, It_map_d (U' 3) t i middle ∧ It_map_d (U 3) t i middle) := by
  obtain_dep ⟨b, β, T', Q', G', Degree', F', d, Y, S, A', U', rowEq,
      branch, readB, ambient, cutUU', next, tree, maps,
      readT, row, target, predicateRow, oldOrder, oldMaps, terminalEdge⟩ :=
    js_cover_actual_merge_branch_graph_l Z source un moveEq limit finite readDrop
      wellFounded k newPredicate
  refine ⟨b, β, T', Q', G', Degree', F', d, Y, S, A', U', rowEq,
    branch, readB, ambient, cutUU', next, tree, maps, readT, row, target, predicateRow, ?_⟩
  exact js_cover_actual_merge_branch_cofinal_cuts_l Z source un rowEq branch readB
    ambient cutUU' next tree maps readT oldOrder oldMaps terminalEdge row target limit finite readDrop
    oκ cofinal thresholdOrdinal κW transW

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

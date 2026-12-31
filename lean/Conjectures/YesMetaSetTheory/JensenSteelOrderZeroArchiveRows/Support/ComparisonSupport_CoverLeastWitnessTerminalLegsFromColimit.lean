import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroArchiveRows.Support.ComparisonSupport_CoverLeastWitnessTerminalCopyProduction
import Conjectures.YesMetaSetTheory.JensenSteelMultirootPhalanxLimitTail.PhalanxLimitTail

/-! # Claim 5.4：从实际尾段几何生产终端入腿

先用真实的上侧加顶树、有限下降集和选定枝边构造极限尾段。原共尾指标集
中的每个点逐一满足尾段的四项几何条件，再由尾段的实际映射可得性取得
进入终端的映射。最后把这些映射直接送入既有 terminal-copy 消费者；不假设
终端锥、映射图读回或两条枝相等。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 从真实的上侧尾段几何生产共尾指标集的终端入腿。

`readDrop` 是精确的有限下降集读回。`aboveRoot` 与 `aboveDrops` 分别表示
指标在末根和所有下降点之上；`tipEdges` 是同一选定枝通往终端的真实树边。
`js_phalanx_limit_tail_l` 的 `readH` 把这四项条件合并为尾段成员性，随后
其实际映射可得性给出 `j → δ` 的地图。 -/
theoremₛ js_cover_terminal_upper_legs_of_selected_tail_l
    {ω a α T Q G E Applied Degree N L D δ Δ Idx : M.Domain}
    (tree : Js_phalanx_tables_d Z a α T Q G E Applied Degree N L D)
    (maps : Js_phalanx_actual_maps_d Z ω a T Q G D)
    (hδ : M.mem δ α) (haδ : M.mem a δ) (limit : M.IsLimitOrdinal δ)
    (finite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Δ)
    (readDrop : ∀ i, M.mem i Δ ↔
      M.mem i δ ∧ Rd_entry_d i δ T ∧ M.mem i D)
    (insideIdx : M.MemberSubset Idx δ)
    (aboveRoot : ∀ j, M.mem j Idx → M.mem a j)
    (aboveDrops : ∀ j, M.mem j Idx → M.MemberSubset Δ j)
    (tipEdges : ∀ j, M.mem j Idx → Rd_entry_d j δ T)
    (dropSteps : ∀ r, M.mem r D → ∃ i, M.SuccessorOf r i) :
    ∀ j, M.mem j Idx → ∃ f, It_map_d G j δ f := by
  have noDrop : ¬ M.mem δ D := by
    intro hd
    obtain_dep ⟨i, step⟩ := dropSteps δ hd
    exact it_successor_not_limit_l Z.1 (limit.1.mem step.predecessor_mem) step limit
  obtain_dep ⟨H, _, readH, _, _, _, available⟩ :=
    js_phalanx_limit_tail_l Z tree maps hδ haδ limit finite readDrop noDrop
  intro j hj
  have hjH : M.mem j H := (readH j).mpr
    ⟨insideIdx j hj, tipEdges j hj, aboveRoot j hj, aboveDrops j hj⟩
  exact available j δ hjH (tipEdges j hj) (tree.order.refl δ hδ)

/-- 用实际尾段生产者替换最新 terminal-copy 结果中的 `upperLegs` 前提。

每个原共尾指标先从下侧实际入腿和 `mergeRead` 读回为选定并枝成员，再取得
上侧选定树边。尾段生产者据此验证其在 `δ` 下、在枝上、在末根及所有下降点
之上，并生产终端映射。结论保持最新结果不变；没有终端锥或映射图读回前提，
也没有两条枝相等的假设。 -/
theoremₛ js_cover_terminal_actual_limit_of_prefix_archive_of_selected_tail_l
    {ω a δ F B W β α T Q G E Applied Degree N L D Idx Δ Harc d' Y' S' : M.Domain}
    {u V Urow : Fin 11 → M.Domain}
    (source : Js_cover_terminal_branch_record_d Z ω a δ F B W u)
    (un : Js_cover_prefix_union_d F δ V)
    (lowerTop : Js_phalanx_tables_d Z a β T Q G E Applied Degree N L D)
    (upperTree : Js_phalanx_tables_d Z a α
      (Urow 1) (Urow 2) (Urow 3) (Urow 4) (Urow 5)
      (Urow 6) (Urow 7) (Urow 8) (Urow 9))
    (δupper : M.mem δ α)
    (successorRows : ∀ i j, M.mem j δ → M.mem a j → M.SuccessorOf j i →
      ∃ k c b b₀ d p κ L F degree c' b' b₀' d' p' κ' L' F' degree',
        Js_phalanx_applied_step_d (V 1) (V 2) (V 4) (V 5) (V 6) (V 9)
          i j k c b b₀ d p κ L F degree ∧
        Js_phalanx_applied_step_d (Urow 1) (Urow 2) (Urow 4) (Urow 5) (Urow 6) (Urow 9)
          i j k c' b' b₀' d' p' κ' L' F' degree' ∧
        (b₀ = b → b₀' = b'))
    (limitRows : ∀ ell, M.mem ell δ → M.mem a ell → M.IsLimitOrdinal ell →
      ∃ B₀, M.MemberSubset B₀ ell ∧
        (∀ i, M.mem i ell → ∃ j, M.mem j B₀ ∧ (i = j ∨ M.mem i j)) ∧
        (∀ j, M.mem j B₀ → ∃ f, It_map_d (V 3) j ell f) ∧
        (∀ j, M.mem j B₀ → ∃ f, It_map_d (Urow 3) j ell f))
    (limit : M.IsLimitOrdinal δ)
    (insideIdx : M.MemberSubset Idx δ)
    (cofinalIdx : ∀ i, M.mem i δ →
      ∃ j, M.mem j Idx ∧ (i = j ∨ M.mem i j))
    (lowerLegs : ∀ j, M.mem j Idx → ∃ f, It_map_d G j δ f)
    (mergeRead : ∀ {b : M.Domain}, It_branch_d δ (V 1) b →
      (∀ x, M.mem x b ↔ ∃ r γ, Rd_entry_d r γ B ∧ M.mem x γ) →
      ∀ i j, Rd_entry_d i j T ↔
        Rd_entry_d i j (V 1) ∨ j = δ ∧ (i = δ ∨ M.mem i b))
    (finite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Δ)
    (readDrop : ∀ b, It_branch_d δ (V 1) b →
      (∀ x, M.mem x b ↔ ∃ r γ, Rd_entry_d r γ B ∧ M.mem x γ) →
      ∀ i, M.mem i Δ ↔ M.mem i b ∧ M.mem i (V 9))
    (upperRoot : M.mem a δ)
    (upperReadDrop : ∀ i, M.mem i Δ ↔
      M.mem i δ ∧ Rd_entry_d i δ (Urow 1) ∧ M.mem i (Urow 9))
    (upperAboveRoot : ∀ j, M.mem j Idx → M.mem a j)
    (upperAboveDrops : ∀ j, M.mem j Idx → M.MemberSubset Δ j)
    (upperTipEdges : ∀ {b : M.Domain}, It_branch_d δ (V 1) b →
      (∀ x, M.mem x b ↔ ∃ r γ, Rd_entry_d r γ B ∧ M.mem x γ) →
      ∀ i, M.mem i b → Rd_entry_d i δ (Urow 1))
    (archive : Js_cover_prefix_copy_archive_d Z ω F (Urow 2) (Urow 3) Harc)
    (upperMaps : Js_phalanx_actual_maps_d Z ω a (Urow 1) (Urow 2) (Urow 3) (Urow 9))
    (dropSteps : ∀ r, M.mem r (Urow 9) → ∃ i, M.SuccessorOf r i)
    (coverage : It_limit_d (Urow 1) (Urow 2) (Urow 3) δ)
    (upperLiteral : ∀ i c, Rd_entry_d i c (Urow 2) → It_mem_d (kp_pair_l (ZF.modelsKP Z)) c)
    (row : Rd_entry_d δ d' (Urow 2)) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d' Y' S') :
    ∃ Fcopy b B' P' B₀ J A p H R q C Vlim d Y S e r P j,
      M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) b Fcopy ∧
      Js_cover_copy_rows_d Z ω b (V 2) (V 3) (Urow 2) (Urow 3) Fcopy ∧
      (∀ index value : M.Domain, Rd_entry_d index value Fcopy ↔
        M.mem index b ∧
        ∃ n s packed, Rd_entry_d n s Harc ∧ Rt_tuple_d (n := 11) packed s ∧
          Rd_entry_d index value (packed (Fin.last 11))) ∧
      It_branch_d δ (V 1) b ∧
      (∀ x, M.mem x b ↔ ∃ r γ, Rd_entry_d r γ B ∧ M.mem x γ) ∧
      (∀ i, M.mem i B' ↔ Js_phalanx_limit_index_d a b (Urow 1) (Urow 9) i) ∧
      It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B' (Urow 2) (Urow 3) d' Y' S' P' ∧
      (∀ i f, Rd_entry_d i f P' ↔ M.mem i δ ∧ It_map_d (Urow 3) i δ f) ∧
      (∀ i, M.mem i B₀ ↔ Js_phalanx_limit_index_d a b (V 1) (V 9) i) ∧
      M.MemberSubset B₀ B' ∧
      (∀ i k, Rd_entry_d i k J ↔ M.mem i B₀ ∧ M.mem k B₀ ∧ Rd_entry_d i k (V 1)) ∧
      It_system_d B₀ J (V 2) (V 3) A p H R ∧
      Di_limit_d A p H R q C Vlim ∧ Di_classes_d A H q ∧ Wf_rel_d C Vlim ∧
      Wc_graph_d C Vlim e ∧ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e C Y ∧
      Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S ∧ M.TransitiveSet Y ∧ Di_limit_d A p H R r Y S ∧
      It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B₀ (V 2) (V 3) d Y S P ∧
      (∀ t y, Rd_entry_d t y r ↔ M.mem t A ∧ ∃ z, Rd_entry_d t z q ∧ Rd_entry_d z y e) ∧
      (∀ i f, Rd_entry_d i f P ↔ M.mem i B₀ ∧ It_project_d r i f) ∧
      Smap_d (kp_pair_l (ZF.modelsKP Z)) ω d d' Y Y' j ∧
      ∀ i f u v x x' y y', Rd_entry_d i f P → Rd_entry_d i u Fcopy → Rd_entry_d i v P' →
        Rd_entry_d x y f → Rd_entry_d x x' u → Rd_entry_d x' y' v → Rd_entry_d y y' j := by
  obtain_dep ⟨b, branch, readB⟩ := source.union_readback_l Z un
  have family := source.family.to_cover_prefix_family_l Z
  have certified := un.certify_l Z family
  have tree := un.length ▸ certified.tree
  have branchMem : ∀ j, M.mem j Idx → M.mem j b := by
    intro j hj
    obtain_dep ⟨f, hf⟩ := lowerLegs j hj
    have edge := lowerTop.map_order j δ f hf
    rcases (mergeRead branch readB j δ).mp edge with old | ⟨_, eq | jB⟩
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) δ (tree.order.bound j δ old).2).elim
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) δ (eq ▸ insideIdx j hj)).elim
    · exact jB
  have tipEdges : ∀ j, M.mem j Idx → Rd_entry_d j δ (Urow 1) := by
    intro j hj
    exact upperTipEdges branch readB j (branchMem j hj)
  have upperLegs : ∀ j, M.mem j Idx → ∃ f, It_map_d (Urow 3) j δ f :=
    js_cover_terminal_upper_legs_of_selected_tail_l Z upperTree upperMaps δupper
      upperRoot limit finite upperReadDrop insideIdx upperAboveRoot upperAboveDrops
      tipEdges dropSteps
  exact js_cover_terminal_actual_limit_of_prefix_archive_l Z
    (source := source) (un := un) (lowerTop := lowerTop) (upperTree := upperTree)
    (δupper := δupper) (successorRows := successorRows) (limitRows := limitRows)
    (limit := limit) (insideIdx := insideIdx) (cofinalIdx := cofinalIdx)
    (lowerLegs := lowerLegs) (upperLegs := upperLegs) (mergeRead := mergeRead)
    (finite := finite) (readDrop := readDrop) (archive := archive)
    (upperMaps := upperMaps) (dropSteps := dropSteps) (coverage := coverage)
    (upperLiteral := upperLiteral) (row := row) (target := target)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroArchiveRows.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessActualMergeComparisonWellFounded
import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement.CoverLeastWitnessPassivePrefixCopyProduction

/-!
# Claim 5.4：由原前缀复制方形生产极限复制行

本叶不假定极限处的完整复制表，也不假定每个极限高度上的双侧映射列。
它先把严格较长原前缀 `β` 上的真实复制表限制到并长 `δ`，再把下侧每个
极限共尾尾段的同一条实际入腿送入复制方形，得到上侧同指标的入腿。

所得来源引理直接替换第 112 轮良基性与稳定尾锥接口中的 `limitRows`，
并同时供应这两个接口原先单独要求的、定义域为 `δ` 的复制表。
-/


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 严格较长原前缀上的复制表限制到并长；类型与交换方形都沿实际并表回读。 -/
theoremₛ js_cover_limit_copy_rows_of_prefix_squares_l
    {ω a δ F B W β T Q G E A K N L D Fcopy : M.Domain}
    {u V Urow : Fin 11 → M.Domain}
    (source : Js_cover_terminal_branch_record_d Z ω a δ F B W u)
    (un : Js_cover_prefix_union_d F δ V)
    (lowerTop : Js_phalanx_tables_d Z a β T Q G E A K N L D)
    (δlower : M.mem δ β)
    (readModels : ∀ i c, M.mem i δ →
      (Rd_entry_d i c Q ↔ Rd_entry_d i c (V 2)))
    (readMaps : ∀ i j f, M.mem j δ →
      (It_map_d G i j f ↔ It_map_d (V 3) i j f))
    (copy : Js_cover_copy_rows_d Z ω β Q G (Urow 2) (Urow 3) Fcopy) :
    Js_cover_copy_rows_d Z ω δ (V 2) (V 3) (Urow 2) (Urow 3) Fcopy := by
  have certified := un.certify_l Z (source.family.to_cover_prefix_family_l Z)
  have tree := un.length ▸ certified.tree
  have oldBound := lowerTop.order.ordinal.transitive δ δlower
  refine ⟨copy.function, fun i hi => copy.total i (oldBound i hi), ?_, ?_⟩
  · intro i p c X R d Y S ip ic id lower upper
    have hi : M.mem i δ := (tree.model_domain i).mpr ⟨c, ic⟩
    exact copy.typed i p c X R d Y S ip ((readModels i c hi).mpr ic) id lower upper
  · intro i j f hi hj hf
    exact copy.square i j f (oldBound i hi) (oldBound j hj) ((readMaps i j f hj).mpr hf)

/-- 每个极限高度复用下侧同一条共尾尾段；复制方形逐点生产上侧同指标入腿。 -/
theoremₛ js_cover_limit_rows_of_prefix_squares_l
    {ω a δ F B W β T Q G E A K N L D Fcopy : M.Domain}
    {u V Urow : Fin 11 → M.Domain}
    (source : Js_cover_terminal_branch_record_d Z ω a δ F B W u)
    (un : Js_cover_prefix_union_d F δ V)
    (lowerTop : Js_phalanx_tables_d Z a β T Q G E A K N L D)
    (δlower : M.mem δ β)
    (readModels : ∀ i c, M.mem i δ →
      (Rd_entry_d i c Q ↔ Rd_entry_d i c (V 2)))
    (readMaps : ∀ i j f, M.mem j δ →
      (It_map_d G i j f ↔ It_map_d (V 3) i j f))
    (lowerLimitRows : ∀ ell, M.mem ell δ → M.mem a ell → M.IsLimitOrdinal ell →
      ∃ J, M.MemberSubset J ell ∧
        (∀ i, M.mem i ell → ∃ j, M.mem j J ∧ (i = j ∨ M.mem i j)) ∧
        (∀ j, M.mem j J → ∃ f, It_map_d (V 3) j ell f))
    (limit : M.IsLimitOrdinal δ)
    (copy : Js_cover_copy_rows_d Z ω β Q G (Urow 2) (Urow 3) Fcopy) :
    ∀ ell, M.mem ell δ → M.mem a ell → M.IsLimitOrdinal ell →
      ∃ B₀, M.MemberSubset B₀ ell ∧
        (∀ i, M.mem i ell → ∃ j, M.mem j B₀ ∧ (i = j ∨ M.mem i j)) ∧
        (∀ j, M.mem j B₀ → ∃ f, It_map_d (V 3) j ell f) ∧
        (∀ j, M.mem j B₀ → ∃ f, It_map_d (Urow 3) j ell f) := by
  have prefixCopy := js_cover_limit_copy_rows_of_prefix_squares_l Z
    (source := source) (un := un) (lowerTop := lowerTop) (δlower := δlower)
    (readModels := readModels) (readMaps := readMaps) (copy := copy)
  intro ell hell ha hlim
  obtain_dep ⟨J, bound, above, legs⟩ := lowerLimitRows ell hell ha hlim
  refine ⟨J, bound, above, legs, ?_⟩
  intro j hj
  obtain_dep ⟨f, hf⟩ := legs j hj
  obtain_dep ⟨g, hg, _⟩ := prefixCopy.square j ell f
    (limit.1.transitive ell hell j (bound j hj)) hell hf
  exact ⟨g, hg⟩

/-- 从每条原前缀的复制档案读取极限行；同一 `ell` 的上下两侧复用同一个 `J`。 -/
theoremₛ js_cover_limit_rows_of_prefix_archive_l
    {ω a δ F B W Harc : M.Domain}
    {u V Urow : Fin 11 → M.Domain}
    (source : Js_cover_terminal_branch_record_d Z ω a δ F B W u)
    (un : Js_cover_prefix_union_d F δ V)
    (lowerLimitRows : ∀ ell, M.mem ell δ → M.mem a ell → M.IsLimitOrdinal ell →
      ∃ J, M.MemberSubset J ell ∧
        (∀ i, M.mem i ell → ∃ j, M.mem j J ∧ (i = j ∨ M.mem i j)) ∧
        (∀ j, M.mem j J → ∃ f, It_map_d (V 3) j ell f))
    (limit : M.IsLimitOrdinal δ)
    (archive : Js_cover_prefix_copy_archive_d Z ω F (Urow 2) (Urow 3) Harc) :
    ∀ ell, M.mem ell δ → M.mem a ell → M.IsLimitOrdinal ell →
      ∃ B₀, M.MemberSubset B₀ ell ∧
        (∀ i, M.mem i ell → ∃ j, M.mem j B₀ ∧ (i = j ∨ M.mem i j)) ∧
        (∀ j, M.mem j B₀ → ∃ f, It_map_d (V 3) j ell f) ∧
        (∀ j, M.mem j B₀ → ∃ f, It_map_d (Urow 3) j ell f) := by
  have family := source.family.to_cover_prefix_family_l Z
  intro ell hell ha hlim
  obtain_dep ⟨J, bound, above, legs⟩ := lowerLimitRows ell hell ha hlim
  refine ⟨J, bound, above, legs, ?_⟩
  intro j hj
  obtain_dep ⟨f, hf⟩ := legs j hj
  obtain_dep ⟨n, r, v, nr, code, hellV⟩ := family.covers ell hell
  have rowV := family.row_l Z nr code
  have hjV : M.mem j (v 0) :=
    rowV.tree.order.ordinal.transitive ell hellV j (bound j hj)
  have hfV : It_map_d (v 3) j ell f :=
    ((un.restriction nr code).tables.map j ell f).mpr ⟨hellV, hf⟩
  obtain_dep ⟨s, packed, record⟩ := archive.rows n r v nr code
  obtain_dep ⟨g, hg, _⟩ := record.copy.square j ell f hjV hellV hfV
  exact ⟨g, hg⟩

private theoremₛ js_cover_limit_copy_rows_of_prefix_archive_l
    {ω a δ F B W Harc : M.Domain}
    {u V Urow : Fin 11 → M.Domain}
    (source : Js_cover_terminal_branch_record_d Z ω a δ F B W u)
    (un : Js_cover_prefix_union_d F δ V)
    (archive : Js_cover_prefix_copy_archive_d Z ω F (Urow 2) (Urow 3) Harc) :
    ∃ Fcopy, M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) δ Fcopy ∧
      Js_cover_copy_rows_d Z ω δ (V 2) (V 3) (Urow 2) (Urow 3) Fcopy := by
  obtain_dep ⟨Fcopy, domain, rows, _⟩ :=
    js_cover_prefix_copy_rows_union_l Z (source.family.to_cover_prefix_family_l Z) un archive
  exact ⟨Fcopy, domain, rows⟩

/-- 第 112 轮实际比较证据：用原前缀方形替换独立的 `limitRows` 与极限复制表。 -/
theoremₛ js_cover_actual_merge_comparison_evidence_of_prefix_squares_l
    {ω a δ F B W β α T Q G E A K N L D Idx Δ Fcopy d' Y' S' : M.Domain}
    {u V Urow : Fin 11 → M.Domain}
    (source : Js_cover_terminal_branch_record_d Z ω a δ F B W u)
    (un : Js_cover_prefix_union_d F δ V)
    (lowerTop : Js_phalanx_tables_d Z a β T Q G E A K N L D)
    (upperTree : Js_phalanx_tables_d Z a α
      (Urow 1) (Urow 2) (Urow 3) (Urow 4) (Urow 5)
      (Urow 6) (Urow 7) (Urow 8) (Urow 9))
    (δlower : M.mem δ β) (δupper : M.mem δ α)
    (readModels : ∀ i c, M.mem i δ →
      (Rd_entry_d i c Q ↔ Rd_entry_d i c (V 2)))
    (readMaps : ∀ i j f, M.mem j δ →
      (It_map_d G i j f ↔ It_map_d (V 3) i j f))
    (lowerLimitRows : ∀ ell, M.mem ell δ → M.mem a ell → M.IsLimitOrdinal ell →
      ∃ J, M.MemberSubset J ell ∧
        (∀ i, M.mem i ell → ∃ j, M.mem j J ∧ (i = j ∨ M.mem i j)) ∧
        (∀ j, M.mem j J → ∃ f, It_map_d (V 3) j ell f))
    (successorRows : ∀ i j, M.mem j δ → M.mem a j → M.SuccessorOf j i →
      ∃ k c b b₀ d p κ L F degree c' b' b₀' d' p' κ' L' F' degree',
        Js_phalanx_applied_step_d (V 1) (V 2) (V 4) (V 5) (V 6) (V 9)
          i j k c b b₀ d p κ L F degree ∧
        Js_phalanx_applied_step_d (Urow 1) (Urow 2) (Urow 4) (Urow 5) (Urow 6) (Urow 9)
          i j k c' b' b₀' d' p' κ' L' F' degree' ∧
        (b₀ = b → b₀' = b'))
    (limit : M.IsLimitOrdinal δ)
    (insideIdx : M.MemberSubset Idx δ)
    (cofinalIdx : ∀ i, M.mem i δ →
      ∃ j, M.mem j Idx ∧ (i = j ∨ M.mem i j))
    (lowerLegs : ∀ j, M.mem j Idx → ∃ f, It_map_d G j δ f)
    (mergeRead : ∀ {b : M.Domain}, It_branch_d δ (V 1) b →
      (∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β) →
      ∀ i j, Rd_entry_d i j T ↔
        Rd_entry_d i j (V 1) ∨ j = δ ∧ (i = δ ∨ M.mem i b))
    (finite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Δ)
    (readDrop : ∀ b, It_branch_d δ (V 1) b →
      (∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β) →
      ∀ i, M.mem i Δ ↔ M.mem i b ∧ M.mem i (V 9))
    (upperReadDrop : ∀ i, M.mem i Δ ↔
      M.mem i δ ∧ Rd_entry_d i δ (Urow 1) ∧ M.mem i (Urow 9))
    (upperAboveRoot : ∀ j, M.mem j Idx → M.mem a j)
    (upperAboveDrops : ∀ j, M.mem j Idx → M.MemberSubset Δ j)
    (upperTipEdges : ∀ {b : M.Domain}, It_branch_d δ (V 1) b →
      (∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β) →
      ∀ i, M.mem i b → Rd_entry_d i δ (Urow 1))
    (upperMaps : Js_phalanx_actual_maps_d Z ω a (Urow 1) (Urow 2) (Urow 3) (Urow 9))
    (dropStepsUpper : ∀ r, M.mem r (Urow 9) → ∃ i, M.SuccessorOf r i)
    (coverage : It_limit_d (Urow 1) (Urow 2) (Urow 3) δ)
    (upperLiteral : ∀ i c, Rd_entry_d i c (Urow 2) → It_mem_d (kp_pair_l (ZF.modelsKP Z)) c)
    (row : Rd_entry_d δ d' (Urow 2)) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d' Y' S')
    (copy : Js_cover_copy_rows_d Z ω β Q G (Urow 2) (Urow 3) Fcopy) :
    ∃ b B₀ J A₀ p H R q C₀ V₀ d Y S e r j,
      It_branch_d δ (V 1) b ∧
      (∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β) ∧
      (∀ i, M.mem i B₀ ↔ Js_phalanx_limit_index_d a b (V 1) (V 9) i) ∧
      (∀ i k, Rd_entry_d i k J ↔
        M.mem i B₀ ∧ M.mem k B₀ ∧ Rd_entry_d i k (V 1)) ∧
      It_system_d B₀ J (V 2) (V 3) A₀ p H R ∧
      Di_limit_d A₀ p H R q C₀ V₀ ∧ Di_classes_d A₀ H q ∧
      Wf_rel_d C₀ V₀ ∧ Wc_graph_d C₀ V₀ e ∧
      M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e C₀ Y ∧
      Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S ∧ M.TransitiveSet Y ∧
      Di_limit_d A₀ p H R r Y S ∧
      (∀ t y, Rd_entry_d t y r ↔ M.mem t A₀ ∧
        ∃ z, Rd_entry_d t z q ∧ Rd_entry_d z y e) ∧
      Smap_d (kp_pair_l (ZF.modelsKP Z)) ω d d' Y Y' j ∧
      ∀ u v x y, Rd_entry_d u v S → Rd_entry_d u x j → Rd_entry_d v y j →
        Rd_entry_d x y S' := by
  have prefixCopy := js_cover_limit_copy_rows_of_prefix_squares_l Z
    (source := source) (un := un) (lowerTop := lowerTop) (δlower := δlower)
    (readModels := readModels) (readMaps := readMaps) (copy := copy)
  have limitRows := js_cover_limit_rows_of_prefix_squares_l Z
    (source := source) (un := un) (lowerTop := lowerTop) (δlower := δlower)
    (readModels := readModels) (readMaps := readMaps)
    (lowerLimitRows := lowerLimitRows) (limit := limit) (copy := copy)
  exact js_cover_actual_merge_comparison_evidence_of_limit_copy_l Z
    (source := source) (un := un) (lowerTop := lowerTop) (upperTree := upperTree)
    (δupper := δupper) (successorRows := successorRows) (limitRows := limitRows)
    (limit := limit) (insideIdx := insideIdx) (cofinalIdx := cofinalIdx)
    (lowerLegs := lowerLegs) (mergeRead := mergeRead) (finite := finite)
    (readDrop := readDrop) (upperReadDrop := upperReadDrop)
    (upperAboveRoot := upperAboveRoot) (upperAboveDrops := upperAboveDrops)
    (upperTipEdges := upperTipEdges) (upperMaps := upperMaps)
    (dropStepsUpper := dropStepsUpper) (coverage := coverage)
    (upperLiteral := upperLiteral) (row := row) (target := target) (copy := prefixCopy)

/-- 第 112 轮良基性消费者：只保留原前缀复制、单侧极限行和实际回读。 -/
theoremₛ js_least_witness_actual_merge_comparison_wf_of_prefix_squares_l
    {ω a δ F B W β α T Q G E A K N L D Idx Δ Fcopy d' Y' S' : M.Domain}
    {u V Urow : Fin 11 → M.Domain}
    (source : Js_cover_terminal_branch_record_d Z ω a δ F B W u)
    (un : Js_cover_prefix_union_d F δ V)
    (lowerTop : Js_phalanx_tables_d Z a β T Q G E A K N L D)
    (upperTree : Js_phalanx_tables_d Z a α
      (Urow 1) (Urow 2) (Urow 3) (Urow 4) (Urow 5)
      (Urow 6) (Urow 7) (Urow 8) (Urow 9))
    (δlower : M.mem δ β) (δupper : M.mem δ α)
    (readModels : ∀ i c, M.mem i δ →
      (Rd_entry_d i c Q ↔ Rd_entry_d i c (V 2)))
    (readMaps : ∀ i j f, M.mem j δ →
      (It_map_d G i j f ↔ It_map_d (V 3) i j f))
    (lowerLimitRows : ∀ ell, M.mem ell δ → M.mem a ell → M.IsLimitOrdinal ell →
      ∃ J, M.MemberSubset J ell ∧
        (∀ i, M.mem i ell → ∃ j, M.mem j J ∧ (i = j ∨ M.mem i j)) ∧
        (∀ j, M.mem j J → ∃ f, It_map_d (V 3) j ell f))
    (successorRows : ∀ i j, M.mem j δ → M.mem a j → M.SuccessorOf j i →
      ∃ k c b b₀ d p κ L F degree c' b' b₀' d' p' κ' L' F' degree',
        Js_phalanx_applied_step_d (V 1) (V 2) (V 4) (V 5) (V 6) (V 9)
          i j k c b b₀ d p κ L F degree ∧
        Js_phalanx_applied_step_d (Urow 1) (Urow 2) (Urow 4) (Urow 5) (Urow 6) (Urow 9)
          i j k c' b' b₀' d' p' κ' L' F' degree' ∧
        (b₀ = b → b₀' = b'))
    (limit : M.IsLimitOrdinal δ)
    (insideIdx : M.MemberSubset Idx δ)
    (cofinalIdx : ∀ i, M.mem i δ →
      ∃ j, M.mem j Idx ∧ (i = j ∨ M.mem i j))
    (lowerLegs : ∀ j, M.mem j Idx → ∃ f, It_map_d G j δ f)
    (mergeRead : ∀ {b : M.Domain}, It_branch_d δ (V 1) b →
      (∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β) →
      ∀ i j, Rd_entry_d i j T ↔
        Rd_entry_d i j (V 1) ∨ j = δ ∧ (i = δ ∨ M.mem i b))
    (finite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Δ)
    (readDrop : ∀ b, It_branch_d δ (V 1) b →
      (∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β) →
      ∀ i, M.mem i Δ ↔ M.mem i b ∧ M.mem i (V 9))
    (upperReadDrop : ∀ i, M.mem i Δ ↔
      M.mem i δ ∧ Rd_entry_d i δ (Urow 1) ∧ M.mem i (Urow 9))
    (upperAboveRoot : ∀ j, M.mem j Idx → M.mem a j)
    (upperAboveDrops : ∀ j, M.mem j Idx → M.MemberSubset Δ j)
    (upperTipEdges : ∀ {b : M.Domain}, It_branch_d δ (V 1) b →
      (∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β) →
      ∀ i, M.mem i b → Rd_entry_d i δ (Urow 1))
    (upperMaps : Js_phalanx_actual_maps_d Z ω a (Urow 1) (Urow 2) (Urow 3) (Urow 9))
    (dropStepsUpper : ∀ r, M.mem r (Urow 9) → ∃ i, M.SuccessorOf r i)
    (coverage : It_limit_d (Urow 1) (Urow 2) (Urow 3) δ)
    (upperLiteral : ∀ i c, Rd_entry_d i c (Urow 2) → It_mem_d (kp_pair_l (ZF.modelsKP Z)) c)
    (row : Rd_entry_d δ d' (Urow 2)) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d' Y' S')
    (copy : Js_cover_copy_rows_d Z ω β Q G (Urow 2) (Urow 3) Fcopy) :
    ∀ b, It_branch_d δ (V 1) b →
      (∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β) →
      ∀ B₀ J X p H R q C W,
        (∀ i, M.mem i B₀ ↔ Js_phalanx_limit_index_d a b (V 1) (V 9) i) →
        (∀ i j, Rd_entry_d i j J ↔
          M.mem i B₀ ∧ M.mem j B₀ ∧ Rd_entry_d i j (V 1)) →
        It_system_d B₀ J (V 2) (V 3) X p H R →
        Di_limit_d X p H R q C W → Di_classes_d X H q → Wf_rel_d C W := by
  have prefixCopy := js_cover_limit_copy_rows_of_prefix_squares_l Z
    (source := source) (un := un) (lowerTop := lowerTop) (δlower := δlower)
    (readModels := readModels) (readMaps := readMaps) (copy := copy)
  have limitRows := js_cover_limit_rows_of_prefix_squares_l Z
    (source := source) (un := un) (lowerTop := lowerTop) (δlower := δlower)
    (readModels := readModels) (readMaps := readMaps)
    (lowerLimitRows := lowerLimitRows) (limit := limit) (copy := copy)
  exact js_least_witness_actual_merge_comparison_wf_of_limit_copy_l Z
    (source := source) (un := un) (lowerTop := lowerTop) (upperTree := upperTree)
    (δupper := δupper) (successorRows := successorRows) (limitRows := limitRows)
    (limit := limit) (insideIdx := insideIdx) (cofinalIdx := cofinalIdx)
    (lowerLegs := lowerLegs) (mergeRead := mergeRead) (finite := finite)
    (readDrop := readDrop) (upperReadDrop := upperReadDrop)
    (upperAboveRoot := upperAboveRoot) (upperAboveDrops := upperAboveDrops)
    (upperTipEdges := upperTipEdges) (upperMaps := upperMaps)
    (dropStepsUpper := dropStepsUpper) (coverage := coverage)
    (upperLiteral := upperLiteral) (row := row) (target := target) (copy := prefixCopy)

/-- 第 112 轮稳定尾锥消费者：模型下降、度数下降与无下降尾锥原样保留。 -/
theoremₛ js_cover_actual_merge_stable_tail_cone_no_drop_of_prefix_squares_l
    {ω a δ F B W β α T Q G E A K N L D Idx Δ Fcopy d' Y' S' : M.Domain}
    {u V Urow : Fin 11 → M.Domain}
    (source : Js_cover_terminal_branch_record_d Z ω a δ F B W u)
    (un : Js_cover_prefix_union_d F δ V)
    (lowerTop : Js_phalanx_tables_d Z a β T Q G E A K N L D)
    (upperTree : Js_phalanx_tables_d Z a α
      (Urow 1) (Urow 2) (Urow 3) (Urow 4) (Urow 5)
      (Urow 6) (Urow 7) (Urow 8) (Urow 9))
    (δlower : M.mem δ β) (δupper : M.mem δ α)
    (readModels : ∀ i c, M.mem i δ →
      (Rd_entry_d i c Q ↔ Rd_entry_d i c (V 2)))
    (readMaps : ∀ i j f, M.mem j δ →
      (It_map_d G i j f ↔ It_map_d (V 3) i j f))
    (lowerLimitRows : ∀ ell, M.mem ell δ → M.mem a ell → M.IsLimitOrdinal ell →
      ∃ J, M.MemberSubset J ell ∧
        (∀ i, M.mem i ell → ∃ j, M.mem j J ∧ (i = j ∨ M.mem i j)) ∧
        (∀ j, M.mem j J → ∃ f, It_map_d (V 3) j ell f))
    (successorRows : ∀ i j, M.mem j δ → M.mem a j → M.SuccessorOf j i →
      ∃ k c b b₀ d p κ L F degree c' b' b₀' d' p' κ' L' F' degree',
        Js_phalanx_applied_step_d (V 1) (V 2) (V 4) (V 5) (V 6) (V 9)
          i j k c b b₀ d p κ L F degree ∧
        Js_phalanx_applied_step_d (Urow 1) (Urow 2) (Urow 4) (Urow 5) (Urow 6) (Urow 9)
          i j k c' b' b₀' d' p' κ' L' F' degree' ∧
        (b₀ = b → b₀' = b'))
    (limit : M.IsLimitOrdinal δ)
    (insideIdx : M.MemberSubset Idx δ)
    (cofinalIdx : ∀ i, M.mem i δ →
      ∃ j, M.mem j Idx ∧ (i = j ∨ M.mem i j))
    (lowerLegs : ∀ j, M.mem j Idx → ∃ f, It_map_d G j δ f)
    (mergeRead : ∀ {b : M.Domain}, It_branch_d δ (V 1) b →
      (∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β) →
      ∀ i j, Rd_entry_d i j T ↔
        Rd_entry_d i j (V 1) ∨ j = δ ∧ (i = δ ∨ M.mem i b))
    (finite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Δ)
    (readDrop : ∀ b, It_branch_d δ (V 1) b →
      (∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β) →
      ∀ i, M.mem i Δ ↔ M.mem i b ∧ M.mem i (V 9))
    (upperReadDrop : ∀ i, M.mem i Δ ↔
      M.mem i δ ∧ Rd_entry_d i δ (Urow 1) ∧ M.mem i (Urow 9))
    (upperAboveRoot : ∀ j, M.mem j Idx → M.mem a j)
    (upperAboveDrops : ∀ j, M.mem j Idx → M.MemberSubset Δ j)
    (upperTipEdges : ∀ {b : M.Domain}, It_branch_d δ (V 1) b →
      (∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β) →
      ∀ i, M.mem i b → Rd_entry_d i δ (Urow 1))
    (upperMaps : Js_phalanx_actual_maps_d Z ω a (Urow 1) (Urow 2) (Urow 3) (Urow 9))
    (dropStepsUpper : ∀ r, M.mem r (Urow 9) → ∃ i, M.SuccessorOf r i)
    (coverage : It_limit_d (Urow 1) (Urow 2) (Urow 3) δ)
    (upperLiteral : ∀ i c, Rd_entry_d i c (Urow 2) → It_mem_d (kp_pair_l (ZF.modelsKP Z)) c)
    (row : Rd_entry_d δ d' (Urow 2)) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d' Y' S')
    (copy : Js_cover_copy_rows_d Z ω β Q G (Urow 2) (Urow 3) Fcopy)
    (k : M.Domain)
    (dropSteps : ∀ i, M.mem i (V 9) → ∃ j, M.SuccessorOf i j) :
    ∃ β T' Q' G' Degree' d Y S b H Btail F P,
      M.SuccessorOf β δ ∧
      Js_phalanx_tables_d Z a β T' Q' G' (V 4) (V 5) Degree' (V 7) (V 8) (V 9) ∧
      Js_phalanx_actual_maps_d Z ω a T' Q' G' (V 9) ∧
      It_limit_d T' Q' G' δ ∧
      (∀ i j, Rd_entry_d i j T' ↔
        Rd_entry_d i j (V 1) ∨ j = δ ∧ (i = δ ∨ M.mem i b)) ∧
      (∀ i c, Rd_entry_d i c Q' ↔ Rd_entry_d i c (V 2) ∨ i = δ ∧ c = d) ∧
      It_branch_d δ (V 1) b ∧
      (∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β) ∧
      (∀ i, M.mem i H ↔ M.mem i δ ∧ Rd_entry_d i δ T' ∧
        M.mem a i ∧ M.MemberSubset Δ i) ∧
      Di_order_d H Btail ∧
      (∀ i j, Rd_entry_d i j Btail ↔ M.mem i H ∧ M.mem j H ∧ Rd_entry_d i j T') ∧
      (∀ i, M.mem i δ → ∃ j, M.mem j H ∧ M.mem i j) ∧
      (∀ i, M.mem i H → ¬ M.mem i (V 9)) ∧
      (∀ i j f, It_map_d F i j f ↔ Rd_entry_d i j Btail ∧ It_map_d G' i j f) ∧
      (∀ i j, Rd_entry_d i j Btail → ∃ f, It_map_d F i j f) ∧
      It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω H Q' F d Y S P ∧
      (∀ i f, Rd_entry_d i f P ↔ M.mem i H ∧ It_map_d G' i δ f) ∧
      (∀ {i j f g x y}, Rd_entry_d i j Btail → Rd_entry_d i f P → Rd_entry_d j g P →
        Rd_entry_d x y f → ∃ z, Rd_entry_d z y g) ∧
      (∀ i, M.mem i H → ∃ model X R incoming : M.Domain,
        Rd_entry_d i model Q' ∧ It_map_d G' i δ incoming ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) model X R ∧
        Smap_d (kp_pair_l (ZF.modelsKP Z)) ω model d X Y incoming) ∧
      Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S ∧
      M.TransitiveSet Y ∧ M.MemberSubset H δ := by
  have prefixCopy := js_cover_limit_copy_rows_of_prefix_squares_l Z
    (source := source) (un := un) (lowerTop := lowerTop) (δlower := δlower)
    (readModels := readModels) (readMaps := readMaps) (copy := copy)
  have limitRows := js_cover_limit_rows_of_prefix_squares_l Z
    (source := source) (un := un) (lowerTop := lowerTop) (δlower := δlower)
    (readModels := readModels) (readMaps := readMaps)
    (lowerLimitRows := lowerLimitRows) (limit := limit) (copy := copy)
  exact js_cover_actual_merge_stable_tail_cone_no_drop_of_strategy_graph_l Z
    (source := source) (un := un) (lowerTop := lowerTop) (upperTree := upperTree)
    (δupper := δupper) (successorRows := successorRows) (limitRows := limitRows)
    (limit := limit) (insideIdx := insideIdx) (cofinalIdx := cofinalIdx)
    (lowerLegs := lowerLegs) (mergeRead := mergeRead) (finite := finite)
    (readDrop := readDrop) (upperReadDrop := upperReadDrop)
    (upperAboveRoot := upperAboveRoot) (upperAboveDrops := upperAboveDrops)
    (upperTipEdges := upperTipEdges) (upperMaps := upperMaps)
    (dropStepsUpper := dropStepsUpper) (coverage := coverage)
    (upperLiteral := upperLiteral) (row := row) (target := target) (copy := prefixCopy)
    (k := k) (dropSteps := dropSteps)

/-- 前缀档案版实际比较证据：极限复制表和双侧极限行都由原前缀记录产生。 -/
theoremₛ js_cover_actual_merge_comparison_evidence_of_prefix_archive_l
    {ω a δ F B W β α T Q G E A K N L D Idx Δ Harc d' Y' S' : M.Domain}
    {u V Urow : Fin 11 → M.Domain}
    (source : Js_cover_terminal_branch_record_d Z ω a δ F B W u)
    (un : Js_cover_prefix_union_d F δ V)
    (lowerTop : Js_phalanx_tables_d Z a β T Q G E A K N L D)
    (upperTree : Js_phalanx_tables_d Z a α
      (Urow 1) (Urow 2) (Urow 3) (Urow 4) (Urow 5)
      (Urow 6) (Urow 7) (Urow 8) (Urow 9))
    (δupper : M.mem δ α)
    (lowerLimitRows : ∀ ell, M.mem ell δ → M.mem a ell → M.IsLimitOrdinal ell →
      ∃ J, M.MemberSubset J ell ∧
        (∀ i, M.mem i ell → ∃ j, M.mem j J ∧ (i = j ∨ M.mem i j)) ∧
        (∀ j, M.mem j J → ∃ f, It_map_d (V 3) j ell f))
    (successorRows : ∀ i j, M.mem j δ → M.mem a j → M.SuccessorOf j i →
      ∃ k c b b₀ d p κ L F degree c' b' b₀' d' p' κ' L' F' degree',
        Js_phalanx_applied_step_d (V 1) (V 2) (V 4) (V 5) (V 6) (V 9)
          i j k c b b₀ d p κ L F degree ∧
        Js_phalanx_applied_step_d (Urow 1) (Urow 2) (Urow 4) (Urow 5) (Urow 6) (Urow 9)
          i j k c' b' b₀' d' p' κ' L' F' degree' ∧
        (b₀ = b → b₀' = b'))
    (limit : M.IsLimitOrdinal δ)
    (insideIdx : M.MemberSubset Idx δ)
    (cofinalIdx : ∀ i, M.mem i δ →
      ∃ j, M.mem j Idx ∧ (i = j ∨ M.mem i j))
    (lowerLegs : ∀ j, M.mem j Idx → ∃ f, It_map_d G j δ f)
    (mergeRead : ∀ {b : M.Domain}, It_branch_d δ (V 1) b →
      (∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β) →
      ∀ i j, Rd_entry_d i j T ↔
        Rd_entry_d i j (V 1) ∨ j = δ ∧ (i = δ ∨ M.mem i b))
    (finite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Δ)
    (readDrop : ∀ b, It_branch_d δ (V 1) b →
      (∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β) →
      ∀ i, M.mem i Δ ↔ M.mem i b ∧ M.mem i (V 9))
    (upperReadDrop : ∀ i, M.mem i Δ ↔
      M.mem i δ ∧ Rd_entry_d i δ (Urow 1) ∧ M.mem i (Urow 9))
    (upperAboveRoot : ∀ j, M.mem j Idx → M.mem a j)
    (upperAboveDrops : ∀ j, M.mem j Idx → M.MemberSubset Δ j)
    (upperTipEdges : ∀ {b : M.Domain}, It_branch_d δ (V 1) b →
      (∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β) →
      ∀ i, M.mem i b → Rd_entry_d i δ (Urow 1))
    (upperMaps : Js_phalanx_actual_maps_d Z ω a (Urow 1) (Urow 2) (Urow 3) (Urow 9))
    (dropStepsUpper : ∀ r, M.mem r (Urow 9) → ∃ i, M.SuccessorOf r i)
    (coverage : It_limit_d (Urow 1) (Urow 2) (Urow 3) δ)
    (upperLiteral : ∀ i c, Rd_entry_d i c (Urow 2) → It_mem_d (kp_pair_l (ZF.modelsKP Z)) c)
    (row : Rd_entry_d δ d' (Urow 2)) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d' Y' S')
    (archive : Js_cover_prefix_copy_archive_d Z ω F (Urow 2) (Urow 3) Harc) :
    ∃ b B₀ J A₀ p H R q C₀ V₀ d Y S e r j,
      It_branch_d δ (V 1) b ∧
      (∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β) ∧
      (∀ i, M.mem i B₀ ↔ Js_phalanx_limit_index_d a b (V 1) (V 9) i) ∧
      (∀ i k, Rd_entry_d i k J ↔
        M.mem i B₀ ∧ M.mem k B₀ ∧ Rd_entry_d i k (V 1)) ∧
      It_system_d B₀ J (V 2) (V 3) A₀ p H R ∧
      Di_limit_d A₀ p H R q C₀ V₀ ∧ Di_classes_d A₀ H q ∧
      Wf_rel_d C₀ V₀ ∧ Wc_graph_d C₀ V₀ e ∧
      M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e C₀ Y ∧
      Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S ∧ M.TransitiveSet Y ∧
      Di_limit_d A₀ p H R r Y S ∧
      (∀ t y, Rd_entry_d t y r ↔ M.mem t A₀ ∧
        ∃ z, Rd_entry_d t z q ∧ Rd_entry_d z y e) ∧
      Smap_d (kp_pair_l (ZF.modelsKP Z)) ω d d' Y Y' j ∧
      ∀ u v x y, Rd_entry_d u v S → Rd_entry_d u x j → Rd_entry_d v y j →
        Rd_entry_d x y S' := by
  have limitRows := js_cover_limit_rows_of_prefix_archive_l Z
    (source := source) (un := un) (lowerLimitRows := lowerLimitRows)
    (limit := limit) (archive := archive)
  obtain_dep ⟨_, _, prefixCopy⟩ :=
    js_cover_limit_copy_rows_of_prefix_archive_l Z source un archive
  exact js_cover_actual_merge_comparison_evidence_of_limit_copy_l Z
    (source := source) (un := un) (lowerTop := lowerTop) (upperTree := upperTree)
    (δupper := δupper) (successorRows := successorRows) (limitRows := limitRows)
    (limit := limit) (insideIdx := insideIdx) (cofinalIdx := cofinalIdx)
    (lowerLegs := lowerLegs) (mergeRead := mergeRead) (finite := finite)
    (readDrop := readDrop) (upperReadDrop := upperReadDrop)
    (upperAboveRoot := upperAboveRoot) (upperAboveDrops := upperAboveDrops)
    (upperTipEdges := upperTipEdges) (upperMaps := upperMaps)
    (dropStepsUpper := dropStepsUpper) (coverage := coverage)
    (upperLiteral := upperLiteral) (row := row) (target := target) (copy := prefixCopy)

/-- 前缀档案版良基性消费者：保留原结论，只替换极限复制证据的来源。 -/
theoremₛ js_least_witness_actual_merge_comparison_wf_of_prefix_archive_l
    {ω a δ F B W β α T Q G E A K N L D Idx Δ Harc d' Y' S' : M.Domain}
    {u V Urow : Fin 11 → M.Domain}
    (source : Js_cover_terminal_branch_record_d Z ω a δ F B W u)
    (un : Js_cover_prefix_union_d F δ V)
    (lowerTop : Js_phalanx_tables_d Z a β T Q G E A K N L D)
    (upperTree : Js_phalanx_tables_d Z a α
      (Urow 1) (Urow 2) (Urow 3) (Urow 4) (Urow 5)
      (Urow 6) (Urow 7) (Urow 8) (Urow 9))
    (δupper : M.mem δ α)
    (lowerLimitRows : ∀ ell, M.mem ell δ → M.mem a ell → M.IsLimitOrdinal ell →
      ∃ J, M.MemberSubset J ell ∧
        (∀ i, M.mem i ell → ∃ j, M.mem j J ∧ (i = j ∨ M.mem i j)) ∧
        (∀ j, M.mem j J → ∃ f, It_map_d (V 3) j ell f))
    (successorRows : ∀ i j, M.mem j δ → M.mem a j → M.SuccessorOf j i →
      ∃ k c b b₀ d p κ L F degree c' b' b₀' d' p' κ' L' F' degree',
        Js_phalanx_applied_step_d (V 1) (V 2) (V 4) (V 5) (V 6) (V 9)
          i j k c b b₀ d p κ L F degree ∧
        Js_phalanx_applied_step_d (Urow 1) (Urow 2) (Urow 4) (Urow 5) (Urow 6) (Urow 9)
          i j k c' b' b₀' d' p' κ' L' F' degree' ∧
        (b₀ = b → b₀' = b'))
    (limit : M.IsLimitOrdinal δ)
    (insideIdx : M.MemberSubset Idx δ)
    (cofinalIdx : ∀ i, M.mem i δ →
      ∃ j, M.mem j Idx ∧ (i = j ∨ M.mem i j))
    (lowerLegs : ∀ j, M.mem j Idx → ∃ f, It_map_d G j δ f)
    (mergeRead : ∀ {b : M.Domain}, It_branch_d δ (V 1) b →
      (∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β) →
      ∀ i j, Rd_entry_d i j T ↔
        Rd_entry_d i j (V 1) ∨ j = δ ∧ (i = δ ∨ M.mem i b))
    (finite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Δ)
    (readDrop : ∀ b, It_branch_d δ (V 1) b →
      (∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β) →
      ∀ i, M.mem i Δ ↔ M.mem i b ∧ M.mem i (V 9))
    (upperReadDrop : ∀ i, M.mem i Δ ↔
      M.mem i δ ∧ Rd_entry_d i δ (Urow 1) ∧ M.mem i (Urow 9))
    (upperAboveRoot : ∀ j, M.mem j Idx → M.mem a j)
    (upperAboveDrops : ∀ j, M.mem j Idx → M.MemberSubset Δ j)
    (upperTipEdges : ∀ {b : M.Domain}, It_branch_d δ (V 1) b →
      (∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β) →
      ∀ i, M.mem i b → Rd_entry_d i δ (Urow 1))
    (upperMaps : Js_phalanx_actual_maps_d Z ω a (Urow 1) (Urow 2) (Urow 3) (Urow 9))
    (dropStepsUpper : ∀ r, M.mem r (Urow 9) → ∃ i, M.SuccessorOf r i)
    (coverage : It_limit_d (Urow 1) (Urow 2) (Urow 3) δ)
    (upperLiteral : ∀ i c, Rd_entry_d i c (Urow 2) → It_mem_d (kp_pair_l (ZF.modelsKP Z)) c)
    (row : Rd_entry_d δ d' (Urow 2)) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d' Y' S')
    (archive : Js_cover_prefix_copy_archive_d Z ω F (Urow 2) (Urow 3) Harc) :
    ∀ b, It_branch_d δ (V 1) b →
      (∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β) →
      ∀ B₀ J X p H R q C W,
        (∀ i, M.mem i B₀ ↔ Js_phalanx_limit_index_d a b (V 1) (V 9) i) →
        (∀ i j, Rd_entry_d i j J ↔
          M.mem i B₀ ∧ M.mem j B₀ ∧ Rd_entry_d i j (V 1)) →
        It_system_d B₀ J (V 2) (V 3) X p H R →
        Di_limit_d X p H R q C W → Di_classes_d X H q → Wf_rel_d C W := by
  have limitRows := js_cover_limit_rows_of_prefix_archive_l Z
    (source := source) (un := un) (lowerLimitRows := lowerLimitRows)
    (limit := limit) (archive := archive)
  obtain_dep ⟨_, _, prefixCopy⟩ :=
    js_cover_limit_copy_rows_of_prefix_archive_l Z source un archive
  exact js_least_witness_actual_merge_comparison_wf_of_limit_copy_l Z
    (source := source) (un := un) (lowerTop := lowerTop) (upperTree := upperTree)
    (δupper := δupper) (successorRows := successorRows) (limitRows := limitRows)
    (limit := limit) (insideIdx := insideIdx) (cofinalIdx := cofinalIdx)
    (lowerLegs := lowerLegs) (mergeRead := mergeRead) (finite := finite)
    (readDrop := readDrop) (upperReadDrop := upperReadDrop)
    (upperAboveRoot := upperAboveRoot) (upperAboveDrops := upperAboveDrops)
    (upperTipEdges := upperTipEdges) (upperMaps := upperMaps)
    (dropStepsUpper := dropStepsUpper) (coverage := coverage)
    (upperLiteral := upperLiteral) (row := row) (target := target) (copy := prefixCopy)

/-- 前缀档案版稳定尾锥消费者：模型下降、度数下降和无下降尾锥均原样保留。 -/
theoremₛ js_cover_actual_merge_stable_tail_cone_no_drop_of_prefix_archive_l
    {ω a δ F B W β α T Q G E A K N L D Idx Δ Harc d' Y' S' : M.Domain}
    {u V Urow : Fin 11 → M.Domain}
    (source : Js_cover_terminal_branch_record_d Z ω a δ F B W u)
    (un : Js_cover_prefix_union_d F δ V)
    (lowerTop : Js_phalanx_tables_d Z a β T Q G E A K N L D)
    (upperTree : Js_phalanx_tables_d Z a α
      (Urow 1) (Urow 2) (Urow 3) (Urow 4) (Urow 5)
      (Urow 6) (Urow 7) (Urow 8) (Urow 9))
    (δupper : M.mem δ α)
    (lowerLimitRows : ∀ ell, M.mem ell δ → M.mem a ell → M.IsLimitOrdinal ell →
      ∃ J, M.MemberSubset J ell ∧
        (∀ i, M.mem i ell → ∃ j, M.mem j J ∧ (i = j ∨ M.mem i j)) ∧
        (∀ j, M.mem j J → ∃ f, It_map_d (V 3) j ell f))
    (successorRows : ∀ i j, M.mem j δ → M.mem a j → M.SuccessorOf j i →
      ∃ k c b b₀ d p κ L F degree c' b' b₀' d' p' κ' L' F' degree',
        Js_phalanx_applied_step_d (V 1) (V 2) (V 4) (V 5) (V 6) (V 9)
          i j k c b b₀ d p κ L F degree ∧
        Js_phalanx_applied_step_d (Urow 1) (Urow 2) (Urow 4) (Urow 5) (Urow 6) (Urow 9)
          i j k c' b' b₀' d' p' κ' L' F' degree' ∧
        (b₀ = b → b₀' = b'))
    (limit : M.IsLimitOrdinal δ)
    (insideIdx : M.MemberSubset Idx δ)
    (cofinalIdx : ∀ i, M.mem i δ →
      ∃ j, M.mem j Idx ∧ (i = j ∨ M.mem i j))
    (lowerLegs : ∀ j, M.mem j Idx → ∃ f, It_map_d G j δ f)
    (mergeRead : ∀ {b : M.Domain}, It_branch_d δ (V 1) b →
      (∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β) →
      ∀ i j, Rd_entry_d i j T ↔
        Rd_entry_d i j (V 1) ∨ j = δ ∧ (i = δ ∨ M.mem i b))
    (finite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Δ)
    (readDrop : ∀ b, It_branch_d δ (V 1) b →
      (∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β) →
      ∀ i, M.mem i Δ ↔ M.mem i b ∧ M.mem i (V 9))
    (upperReadDrop : ∀ i, M.mem i Δ ↔
      M.mem i δ ∧ Rd_entry_d i δ (Urow 1) ∧ M.mem i (Urow 9))
    (upperAboveRoot : ∀ j, M.mem j Idx → M.mem a j)
    (upperAboveDrops : ∀ j, M.mem j Idx → M.MemberSubset Δ j)
    (upperTipEdges : ∀ {b : M.Domain}, It_branch_d δ (V 1) b →
      (∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β) →
      ∀ i, M.mem i b → Rd_entry_d i δ (Urow 1))
    (upperMaps : Js_phalanx_actual_maps_d Z ω a (Urow 1) (Urow 2) (Urow 3) (Urow 9))
    (dropStepsUpper : ∀ r, M.mem r (Urow 9) → ∃ i, M.SuccessorOf r i)
    (coverage : It_limit_d (Urow 1) (Urow 2) (Urow 3) δ)
    (upperLiteral : ∀ i c, Rd_entry_d i c (Urow 2) → It_mem_d (kp_pair_l (ZF.modelsKP Z)) c)
    (row : Rd_entry_d δ d' (Urow 2)) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d' Y' S')
    (archive : Js_cover_prefix_copy_archive_d Z ω F (Urow 2) (Urow 3) Harc)
    (k : M.Domain)
    (dropSteps : ∀ i, M.mem i (V 9) → ∃ j, M.SuccessorOf i j) :
    ∃ β T' Q' G' Degree' d Y S b H Btail F P,
      M.SuccessorOf β δ ∧
      Js_phalanx_tables_d Z a β T' Q' G' (V 4) (V 5) Degree' (V 7) (V 8) (V 9) ∧
      Js_phalanx_actual_maps_d Z ω a T' Q' G' (V 9) ∧
      It_limit_d T' Q' G' δ ∧
      (∀ i j, Rd_entry_d i j T' ↔
        Rd_entry_d i j (V 1) ∨ j = δ ∧ (i = δ ∨ M.mem i b)) ∧
      (∀ i c, Rd_entry_d i c Q' ↔ Rd_entry_d i c (V 2) ∨ i = δ ∧ c = d) ∧
      It_branch_d δ (V 1) b ∧
      (∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β) ∧
      (∀ i, M.mem i H ↔ M.mem i δ ∧ Rd_entry_d i δ T' ∧
        M.mem a i ∧ M.MemberSubset Δ i) ∧
      Di_order_d H Btail ∧
      (∀ i j, Rd_entry_d i j Btail ↔ M.mem i H ∧ M.mem j H ∧ Rd_entry_d i j T') ∧
      (∀ i, M.mem i δ → ∃ j, M.mem j H ∧ M.mem i j) ∧
      (∀ i, M.mem i H → ¬ M.mem i (V 9)) ∧
      (∀ i j f, It_map_d F i j f ↔ Rd_entry_d i j Btail ∧ It_map_d G' i j f) ∧
      (∀ i j, Rd_entry_d i j Btail → ∃ f, It_map_d F i j f) ∧
      It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω H Q' F d Y S P ∧
      (∀ i f, Rd_entry_d i f P ↔ M.mem i H ∧ It_map_d G' i δ f) ∧
      (∀ {i j f g x y}, Rd_entry_d i j Btail → Rd_entry_d i f P → Rd_entry_d j g P →
        Rd_entry_d x y f → ∃ z, Rd_entry_d z y g) ∧
      (∀ i, M.mem i H → ∃ model X R incoming : M.Domain,
        Rd_entry_d i model Q' ∧ It_map_d G' i δ incoming ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) model X R ∧
        Smap_d (kp_pair_l (ZF.modelsKP Z)) ω model d X Y incoming) ∧
      Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S ∧
      M.TransitiveSet Y ∧ M.MemberSubset H δ := by
  have limitRows := js_cover_limit_rows_of_prefix_archive_l Z
    (source := source) (un := un) (lowerLimitRows := lowerLimitRows)
    (limit := limit) (archive := archive)
  obtain_dep ⟨_, _, prefixCopy⟩ :=
    js_cover_limit_copy_rows_of_prefix_archive_l Z source un archive
  exact js_cover_actual_merge_stable_tail_cone_no_drop_of_strategy_graph_l Z
    (source := source) (un := un) (lowerTop := lowerTop) (upperTree := upperTree)
    (δupper := δupper) (successorRows := successorRows) (limitRows := limitRows)
    (limit := limit) (insideIdx := insideIdx) (cofinalIdx := cofinalIdx)
    (lowerLegs := lowerLegs) (mergeRead := mergeRead) (finite := finite)
    (readDrop := readDrop) (upperReadDrop := upperReadDrop)
    (upperAboveRoot := upperAboveRoot) (upperAboveDrops := upperAboveDrops)
    (upperTipEdges := upperTipEdges) (upperMaps := upperMaps)
    (dropStepsUpper := dropStepsUpper) (coverage := coverage)
    (upperLiteral := upperLiteral) (row := row) (target := target) (copy := prefixCopy)
    (k := k) (dropSteps := dropSteps)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

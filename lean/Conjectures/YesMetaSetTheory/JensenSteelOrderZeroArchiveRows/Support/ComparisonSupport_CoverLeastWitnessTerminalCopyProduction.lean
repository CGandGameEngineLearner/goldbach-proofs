import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement.CoverLeastWitnessPassiveLimitComparisonWF
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroArchiveRows.Support.ComparisonSupport_SpecialPhalanxCopyActualLimit
import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement.CoverLeastWitnessPassiveComparisonCopyRows

/-! # Claim 5.4 的共尾枝复制及实际终端因子

从历段复制记录分离共尾枝上的实际复制图。用共同的后继几何与较早极限的
共尾腿同步树序，然后从上方极限行构造锥，令原枝极限与复制图在终端交换。
-/


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 同一有向系统的两个实际极限由共同代表唯一确定终端比较图。
    这里没有终端复制表，也没有使用策略选枝。 -/
theoremₛ js_cover_terminal_limit_compare_l
    {A p T R q C S r D V : M.Domain}
    (left : Di_limit_d A p T R q C S)
    (right : Di_limit_d A p T R r D V) :
    ∃ g, M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) g C D ∧
      (∀ x c d, Rd_entry_d x c q → Rd_entry_d x d r → Rd_entry_d c d g) ∧
      (∀ a b c d, Rd_entry_d a c g → Rd_entry_d b d g →
        (Rd_entry_d a b S ↔ Rd_entry_d c d V)) ∧
      ∀ g', Fn0_d C D g' →
        (∀ x c d, Rd_entry_d x c q → Rd_entry_d x d r → Rd_entry_d c d g') →
        g' = g := by
  exact di_compare_limits_l Z left right

include Z in
/-- 共同代表比较图双向运输直接极限的良基性。
    选枝若另需唯一性或良基性输入，应作为独立假设在本定理之外使用。 -/
theoremₛ js_cover_terminal_limit_wf_iff_l
    {A p T R q C S r D V : M.Domain}
    (left : Di_limit_d A p T R q C S)
    (right : Di_limit_d A p T R r D V) :
    Wf_rel_d C S ↔ Wf_rel_d D V := by
  obtain_dep ⟨g, bijective, _, atom, _⟩ :=
    js_cover_terminal_limit_compare_l Z left right
  obtain_dep ⟨f, inverse, _, reverseAtom, _⟩ :=
    js_cover_terminal_limit_compare_l Z right left
  constructor
  · intro wellfounded
    exact wf_of_map_l Z wellfounded (fn0_of_function_l (ZF.modelsKP Z) inverse.1.1)
      (fun a b c d ab ac bd => (reverseAtom a b c d ac bd).mp ab)
  · intro wellfounded
    exact wf_of_map_l Z wellfounded (fn0_of_function_l (ZF.modelsKP Z) bijective.1.1)
      (fun a b c d ab ac bd => (atom a b c d ac bd).mp ab)

/-- 直接从 proper-initialSegment 复制档案产生共尾枝 `b` 上的标准复制行。
    分离谓词同时读取档案末槽与 `b` 的成员性，因此定义域是 `b`，不会先构造
    定义域为 `δ` 的终端前缀表。 -/
theoremₛ js_cover_branch_copy_rows_of_prefix_archive_l
    {ω a δ F Q' G' H b : M.Domain} {U : Fin 11 → M.Domain}
    (family : Js_cover_prefix_family_d Z ω a δ F)
    (un : Js_cover_prefix_union_d F δ U)
    (archive : Js_cover_prefix_copy_archive_d Z ω F Q' G' H)
    (branch : It_branch_d δ (U 1) b) :
    ∃ Fcopy, M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) b Fcopy ∧
      Js_cover_copy_rows_d Z ω b (U 2) (U 3) Q' G' Fcopy ∧
      ∀ index value : M.Domain, Rd_entry_d index value Fcopy ↔
        M.mem index b ∧
        ∃ n s packed, Rd_entry_d n s H ∧ Rt_tuple_d (n := 11) packed s ∧
          Rd_entry_d index value (packed (Fin.last 11)) := by
  obtain_dep ⟨bound, transitive, archiveMem, _⟩ := ZF.tc_exists_l (kp_pair_l (ZF.modelsKP Z)) Z H
  obtainₛ Fcopy, separated := ⟪pair ∈ bound |
    Tg_run_value_d[11, (Fin.last 11 : Fin 12)] (H, pair) ∧
      ∃ i q, kpair_sat_l(pair, i, q) ∧ i ∈ b⟫ using (kp_pair_l (ZF.modelsKP Z))
  have readMem pair : M.mem pair Fcopy ↔
      ∃ n s packed, Rd_entry_d n s H ∧ Rt_tuple_d (n := 11) packed s ∧
        M.mem pair (packed (Fin.last 11)) ∧
        ∃ i q, KPair_d M pair i q ∧ M.mem i b := by
    constructor
    · intro member
      obtain_dep ⟨⟨packed, n, s, archiveRow, archiveCode, entry⟩, i, q, pairCode, ib⟩ :=
        ((separated pair).mp member).2
      exact ⟨n, s, packed, archiveRow, archiveCode, entry, i, q, pairCode, ib⟩
    · rintro ⟨n, s, packed, archiveRow, archiveCode, member, i, q, pairCode, ib⟩
      obtain_dep ⟨key, tag, row⟩ := archiveRow
      have codeMem := (tag.mem_l M transitive (transitive H archiveMem key row)).2
      have boundMem := transitive (packed (Fin.last 11))
        (Rt_tuple_d.members_l archiveCode transitive codeMem (Fin.last 11)) pair member
      exact (separated pair).mpr
        ⟨boundMem, ⟨packed, n, s, ⟨key, tag, row⟩, archiveCode, member⟩,
          i, q, pairCode, ib⟩
  have readF index value : Rd_entry_d index value Fcopy ↔
      M.mem index b ∧
      ∃ n s packed, Rd_entry_d n s H ∧ Rt_tuple_d (n := 11) packed s ∧
        Rd_entry_d index value (packed (Fin.last 11)) := by
    constructor
    · rintro ⟨pair, pairCode, member⟩
      obtain_dep ⟨n, s, packed, archiveRow, archiveCode, graphMember, i, q, kp, ib⟩ :=
        (readMem pair).mp member
      obtain_dep ⟨indexEq, _⟩ := kpair_injective_l M pairCode kp
      subst i
      exact ⟨ib, n, s, packed, archiveRow, archiveCode, ⟨pair, pairCode, graphMember⟩⟩
    · rintro ⟨ib, n, s, packed, archiveRow, archiveCode, graphEntry⟩
      obtain_dep ⟨pair, pairCode, graphMember⟩ := graphEntry
      exact ⟨pair, pairCode, (readMem pair).mpr
        ⟨n, s, packed, archiveRow, archiveCode, graphMember, index, value, pairCode, ib⟩⟩
  have native {index value : M.Domain} (entry : Rd_entry_d index value Fcopy) :
      ∃ n r s original packed,
        Js_cover_prefix_copy_record_d Z ω F Q' G' H n r s original packed ∧
        Rd_entry_d index value (packed (Fin.last 11)) ∧ M.mem index b := by
    obtain_dep ⟨ib, n, s, packed, archiveRow, archiveCode, graphEntry⟩ :=
      (readF index value).mp entry
    obtain_dep ⟨r, original, record⟩ := archive.records n s packed archiveRow archiveCode
    exact ⟨n, r, s, original, packed, record, graphEntry, ib⟩
  have function : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Fcopy := by
    refine ⟨?_, ?_⟩
    · intro pair member
      obtain_dep ⟨n, s, packed, archiveRow, archiveCode, graphMember, _⟩ :=
        (readMem pair).mp member
      obtain_dep ⟨r, original, record⟩ := archive.records n s packed archiveRow archiveCode
      exact record.copy.function.1 pair graphMember
    · intro index first second firstEntry secondEntry
      obtain_dep ⟨n₁, r₁, s₁, original₁, packed₁, record₁, firstNative, _⟩ := native firstEntry
      obtain_dep ⟨n₂, r₂, s₂, original₂, packed₂, record₂, secondNative, _⟩ := native secondEntry
      rcases family.length_compare_l Z record₁.originalRow record₂.originalRow
        record₁.originalCode record₂.originalCode with firstIncluded | secondIncluded
      · have firstUpper := archive.retain record₁ record₂ firstIncluded firstNative
        have secondUpper := secondNative
        exact record₂.copy.function.2 index first second firstUpper secondUpper
      · have firstUpper := firstNative
        have secondUpper := archive.retain record₂ record₁ secondIncluded secondNative
        exact record₁.copy.function.2 index first second firstUpper secondUpper
  have transfer {n r m t s q : M.Domain}
      {lowerOriginal upperOriginal : Fin 11 → M.Domain}
      {lowerPacked upperPacked : Fin 12 → M.Domain}
      (lower : Js_cover_prefix_copy_record_d Z ω F Q' G' H n r s
        lowerOriginal lowerPacked)
      (upper : Js_cover_prefix_copy_record_d Z ω F Q' G' H m t q
        upperOriginal upperPacked)
      {index value : M.Domain}
      (indexUpper : M.mem index (upperOriginal 0))
      (entry : Rd_entry_d index value (lowerPacked (Fin.last 11))) :
      Rd_entry_d index value (upperPacked (Fin.last 11)) := by
    rcases family.length_compare_l Z lower.originalRow upper.originalRow
      lower.originalCode upper.originalCode with lowerIncluded | upperIncluded
    · exact archive.retain lower upper lowerIncluded entry
    · obtain_dep ⟨nativeValue, upperNative⟩ := upper.copy.total index indexUpper
      have upperInLower := archive.retain upper lower upperIncluded upperNative
      have same := lower.copy.function.2 index value nativeValue entry upperInLower
      rw [same]
      exact upperNative
  have total index (indexMem : M.mem index b) :
      ∃ value, Rd_entry_d index value Fcopy := by
    obtain_dep ⟨n, r, original, originalRow, originalCode, indexOriginal⟩ :=
      family.covers index (branch.subset index indexMem)
    obtain_dep ⟨s, packed, record⟩ := archive.rows n r original originalRow originalCode
    obtain_dep ⟨value, nativeEntry⟩ := record.copy.total index indexOriginal
    exact ⟨value, (readF index value).mpr
      ⟨indexMem, n, s, packed, record.archiveRow, record.archiveCode, nativeEntry⟩⟩
  have domain : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) b Fcopy := by
    intro index
    constructor
    · exact total index
    · rintro ⟨value, entry⟩
      obtain_dep ⟨n, r, s, original, packed, record, nativeEntry, indexMem⟩ := native entry
      exact indexMem
  refine ⟨Fcopy, domain, ⟨function, total, ?_, ?_⟩, readF⟩
  · intro index value lowerCode lowerModel lowerRelation upperCode upperModel
      upperRelation graphEntry lowerRow upperRow lowerModelData upperModelData
    obtain_dep ⟨n, r, s, original, packed, record, nativeEntry, _⟩ := native graphEntry
    obtain_dep ⟨n₂, r₂, original₂, originalRow₂, originalCode₂, lowerNative⟩ :=
      (un.entries_l 2).mp lowerRow
    obtain_dep ⟨s₂, packed₂, record₂⟩ :=
      archive.rows n₂ r₂ original₂ originalRow₂ originalCode₂
    have indexOriginal₂ : M.mem index (original₂ 0) :=
      ((family.row_l Z originalRow₂ originalCode₂).tree.model_domain index).mpr
        ⟨lowerCode, lowerNative⟩
    have nativeEntry₂ := transfer record record₂ indexOriginal₂ nativeEntry
    exact record₂.copy.typed index value lowerCode lowerModel lowerRelation
      upperCode upperModel upperRelation nativeEntry₂ lowerNative upperRow
      lowerModelData upperModelData
  · intro index target arrow indexMem targetMem edge
    obtain_dep ⟨n, r, original, originalRow, originalCode, nativeEdge⟩ :=
      un.maps_l.mp edge
    obtain_dep ⟨s, packed, record⟩ := archive.rows n r original originalRow originalCode
    have originalTree := family.row_l Z originalRow originalCode
    have edgeOrder := originalTree.tree.map_order index target arrow nativeEdge
    obtain_dep ⟨indexOriginal, targetOriginal⟩ :=
      originalTree.tree.order.bound index target edgeOrder
    obtain_dep ⟨upperArrow, upperEdge, nativeSquare⟩ :=
      record.copy.square index target arrow indexOriginal targetOriginal nativeEdge
    refine ⟨upperArrow, upperEdge, ?_⟩
    intro lowerValue upperValue lowerEntry upperEntry leftDomain oldArrow
      rightDomain oldRight
    obtain_dep ⟨n₃, r₃, s₃, original₃, packed₃, record₃, lowerSource, _⟩ :=
      native lowerEntry
    obtain_dep ⟨n₄, r₄, s₄, original₄, packed₄, record₄, upperSource, _⟩ :=
      native upperEntry
    have lowerNative := transfer record₃ record indexOriginal lowerSource
    have upperNative := transfer record₄ record targetOriginal upperSource
    exact nativeSquare lowerValue upperValue lowerNative upperNative leftDomain oldArrow
      rightDomain oldRight

/-- proper-initialSegment 档案直接产生共尾枝复制行，再送入既有实际极限消费者。
    输出保留下侧直接极限、上侧实际锥、初等终端因子和完整三腿交换证书；
    不先构造定义域为 `δ` 的复制表。 -/
theoremₛ js_cover_terminal_actual_limit_of_prefix_archive_l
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
    (upperLegs : ∀ j, M.mem j Idx → ∃ f, It_map_d (Urow 3) j δ f)
    (mergeRead : ∀ {b : M.Domain}, It_branch_d δ (V 1) b →
      (∀ x, M.mem x b ↔ ∃ r γ, Rd_entry_d r γ B ∧ M.mem x γ) →
      ∀ i j, Rd_entry_d i j T ↔
        Rd_entry_d i j (V 1) ∨ j = δ ∧ (i = δ ∨ M.mem i b))
    (finite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Δ)
    (readDrop : ∀ b, It_branch_d δ (V 1) b →
      (∀ x, M.mem x b ↔ ∃ r γ, Rd_entry_d r γ B ∧ M.mem x γ) →
      ∀ i, M.mem i Δ ↔ M.mem i b ∧ M.mem i (V 9))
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
  obtain_dep ⟨Fcopy, domain, branchCopy, readF⟩ :=
    js_cover_branch_copy_rows_of_prefix_archive_l Z family un archive branch
  have certified := un.certify_l Z family
  have tree := un.length ▸ certified.tree
  have steps : ∀ i j, M.mem j δ → M.mem a j → M.SuccessorOf j i →
      Js_cover_copy_successor_d (V 1) (Urow 1) (V 9) (Urow 9) j := by
    intro i j hj ha succ
    obtain_dep ⟨k, c, b, b₀, d, p, κ, L, F, degree,
      c', b', b₀', d', p', κ', L', F', degree', old, copied, sameSource⟩ :=
      successorRows i j hj ha succ
    exact Js_phalanx_applied_step_d.copy_geometry_l old copied sameSource
  have limits : ∀ ell, M.mem ell δ → M.mem a ell → M.IsLimitOrdinal ell →
      ∀ i, M.mem i ell → ∃ j, M.mem j ell ∧ Rd_entry_d j ell (V 1) ∧
        Rd_entry_d j ell (Urow 1) ∧ (i = j ∨ M.mem i j) := by
    intro ell hell ha hlim i hi
    obtain_dep ⟨B₀, inside, cofinal, oldLegs, copiedLegs⟩ := limitRows ell hell ha hlim
    obtain_dep ⟨j, hj, above⟩ := cofinal i hi
    obtain_dep ⟨f, hf⟩ := oldLegs j hj
    obtain_dep ⟨g, hg⟩ := copiedLegs j hj
    exact ⟨j, inside j hj, tree.map_order j ell f hf,
      upperTree.map_order j ell g hg, above⟩
  have selected : ∀ i, M.mem i δ →
      ∃ j, M.mem j b ∧ Rd_entry_d j δ (Urow 1) ∧ (i = j ∨ M.mem i j) := by
    intro i hi
    obtain_dep ⟨j, hj, above⟩ := cofinalIdx i hi
    obtain_dep ⟨f, hf⟩ := lowerLegs j hj
    have edge := lowerTop.map_order j δ f hf
    have inBranch : M.mem j b := by
      rcases (mergeRead branch readB j δ).mp edge with old | ⟨_, eq | jB⟩
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) δ (tree.order.bound j δ old).2).elim
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) δ (eq ▸ insideIdx j hj)).elim
      · exact jB
    obtain_dep ⟨g, hg⟩ := upperLegs j hj
    exact ⟨j, inBranch, upperTree.map_order j δ g hg, above⟩
  obtain_dep ⟨B', P', B₀, J, A, p, H, R, q, C, Vlim, d, Y, S, e, r, P, j,
    readUpper, upper, incoming, readIndex, subset, readJ, system, lowerQuotient,
    classes, lowerWF, collapse, bijection, target₀, transY, upperQuotient, cone,
    readR, readP, map, commute⟩ :=
    js_cover_special_copy_actual_limit_l Z tree certified.maps limit branch finite
      (readDrop b branch readB) certified.literal upperTree upperMaps δupper steps limits
      selected dropSteps coverage upperLiteral row target branchCopy
  exact ⟨Fcopy, b, B', P', B₀, J, A, p, H, R, q, C, Vlim, d, Y, S, e, r, P, j,
    domain, branchCopy, readF, branch, readB, readUpper, upper, incoming, readIndex,
    subset, readJ, system, lowerQuotient, classes, lowerWF, collapse, bijection,
    target₀, transY, upperQuotient, cone, readR, readP, map, commute⟩

/-- 两个实际共尾锥若其模型载体也是同一系统的两个直接极限载体，则共同代表
    产生终端比较图，并证明同阶段代表的终端入腿交换。

    `lowerRep` 与 `upperRep` 只是锥腿到直接极限投影的代表读回；它们不包含
    复制表、上方树序边或已同意的终端树。 -/
theoremₛ js_cover_terminal_legs_commute_of_common_representatives_l
    {ω B Q G d Y S P d' Y' S' P' A p H R q r : M.Domain}
    (lowerCone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B Q G d Y S P)
    (upperCone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B Q G d' Y' S' P')
    (left : Di_limit_d A p H R q Y S)
    (right : Di_limit_d A p H R r Y' S')
    (lowerRep : ∀ i f x y, Rd_entry_d i f P → Rd_entry_d x y f →
      ∃ a, KPair_d M a i x ∧ Rd_entry_d a y q)
    (upperRep : ∀ i f x y, Rd_entry_d i f P' → Rd_entry_d x y f →
      ∃ a, KPair_d M a i x ∧ Rd_entry_d a y r) :
    ∃ g, M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) g Y Y' ∧
      Smdl_d (kp_pair_l (ZF.modelsKP Z)) d Y S ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) d' Y' S' ∧
      ∀ i f g₀ x y y', Rd_entry_d i f P → Rd_entry_d i g₀ P' →
        Rd_entry_d x y f → Rd_entry_d x y' g₀ → Rd_entry_d y y' g := by
  obtain_dep ⟨g, bijective, common, _, _⟩ :=
    js_cover_terminal_limit_compare_l Z left right
  refine ⟨g, bijective, lowerCone.model, upperCone.model, ?_⟩
  intro i f g₀ x y y' hf hg₀ hxy hxy'
  obtain_dep ⟨a, ha, hay⟩ := lowerRep i f x y hf hxy
  obtain_dep ⟨b, hb, hby'⟩ := upperRep i g₀ x y' hg₀ hxy'
  have hab : a = b := kpair_unique_l M Z.1 ha hb
  subst b
  exact common a y y' hay hby'

/-- 下侧实际极限以共尾锥模型为载体时，既有带标号因子定理直接产生从下侧锥
    模型到上侧实际共尾锥模型的初等终端因子。输出律是上方终端入腿的交换律。 -/
theoremₛ js_cover_terminal_elementary_factor_of_actual_cone_l
    {ω B J Q G A p H R q d Y W P d' Y' W' P' D F : M.Domain}
    (hω : M.IsOmega ω) (family : Fn0_d D F Q)
    (stageRows : ∀ i, M.mem i B → ∃ a X S, Rd_entry_d i a Q ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) a X S)
    (system : It_system_d B J Q G A p H R)
    (elementary : Di_elementary_d (kp_pair_l (ZF.modelsKP Z)) ω J A p H R)
    (limit : Di_limit_d A p H R q Y W)
    (lowerCone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B Q G d Y W P)
    (upperCone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B Q G d' Y' W' P') :
    ∃ j, Smap_d (kp_pair_l (ZF.modelsKP Z)) ω d d' Y Y' j ∧
      ∀ a i x f z y, KPair_d M a i x → Rd_entry_d i f P' →
        Rd_entry_d a z q → Rd_entry_d x y f → Rd_entry_d z y j := by
  exact js_cover_labelled_factor_l Z hω family stageRows system elementary limit
    lowerCone.model upperCone.toIt_embedding_d

/-- 实际消费者：把上方共尾锥的良基性沿真实初等终端因子拉回下侧极限，
    同时保留该因子的上方终端入腿交换律。 -/
theoremₛ js_cover_terminal_lower_limit_wf_of_actual_upper_cone_l
    {ω B J Q G A p H R q d Y W P d' Y' W' P' D F : M.Domain}
    (hω : M.IsOmega ω) (family : Fn0_d D F Q)
    (stageRows : ∀ i, M.mem i B → ∃ a X S, Rd_entry_d i a Q ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) a X S)
    (system : It_system_d B J Q G A p H R)
    (elementary : Di_elementary_d (kp_pair_l (ZF.modelsKP Z)) ω J A p H R)
    (limit : Di_limit_d A p H R q Y W)
    (lowerCone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B Q G d Y W P)
    (upperCone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B Q G d' Y' W' P')
    (upperWF : Wf_rel_d Y' W') :
    ∃ j, Smap_d (kp_pair_l (ZF.modelsKP Z)) ω d d' Y Y' j ∧
      (∀ a i x f z y, KPair_d M a i x → Rd_entry_d i f P' →
        Rd_entry_d a z q → Rd_entry_d x y f → Rd_entry_d z y j) ∧
      Wf_rel_d Y W := by
  obtain_dep ⟨j, map, law⟩ :=
    js_cover_terminal_elementary_factor_of_actual_cone_l Z hω family stageRows
      system elementary limit lowerCone upperCone
  refine ⟨j, map, law, ?_⟩
  exact wf_of_map_l Z upperWF (fn0_of_function_l (ZF.modelsKP Z) map.1.1)
    (fun a b c d rel ac bd =>
      (map.relation_l (kp_pair_l (ZF.modelsKP Z)) Z hω lowerCone.model upperCone.model ac bd).mp rel)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

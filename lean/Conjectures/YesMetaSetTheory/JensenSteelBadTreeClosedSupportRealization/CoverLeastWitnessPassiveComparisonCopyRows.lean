import Conjectures.YesMetaSetTheory.JensenSteelBadTreeClosedSupportRealization.CoverLeastWitnessPassiveStrategyCone

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}}

structure Js_cover_prefix_copy_record_d
    (Z : M.Models ZF) (ω F Q' G' H n r s : M.Domain)
    (original : Fin 11 → M.Domain) (packed : Fin 12 → M.Domain) : Prop where
  originalRow : Rd_entry_d n r F
  originalCode : Rt_tuple_d original r
  archiveRow : Rd_entry_d n s H
  archiveCode : Rt_tuple_d (n := 11) packed s
  align : ∀ slot : Fin 11, packed (Fin.castSucc slot) = original slot
  copy : Js_cover_copy_rows_d Z ω (original 0) (original 2) (original 3)
    Q' G' (packed (Fin.last 11))
  domain : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) (original 0)
    (packed (Fin.last 11))

structure Js_cover_prefix_copy_archive_d
    (Z : M.Models ZF) (ω F Q' G' H : M.Domain) : Prop where
  rows : ∀ n r original, Rd_entry_d n r F → Rt_tuple_d original r →
    ∃ s packed, Js_cover_prefix_copy_record_d Z ω F Q' G' H n r s original packed
  records : ∀ n s packed, Rd_entry_d n s H → Rt_tuple_d (n := 11) packed s →
    ∃ r original, Js_cover_prefix_copy_record_d Z ω F Q' G' H n r s original packed
  retain : ∀ {n r m t s q : M.Domain}
      {lowerOriginal upperOriginal : Fin 11 → M.Domain}
      {lowerPacked upperPacked : Fin 12 → M.Domain}
      (_lower : Js_cover_prefix_copy_record_d Z ω F Q' G' H n r s
        lowerOriginal lowerPacked)
      (_upper : Js_cover_prefix_copy_record_d Z ω F Q' G' H m t q
        upperOriginal upperPacked)
      (_included : M.MemberSubset (lowerOriginal 0) (upperOriginal 0)),
      ∀ {index value : M.Domain},
        Rd_entry_d index value (lowerPacked (Fin.last 11)) →
        Rd_entry_d index value (upperPacked (Fin.last 11))

variable (Z : M.Models ZF)

theoremₛ js_cover_prefix_copy_rows_union_l
    {ω a δ F Q' G' H : M.Domain} {U : Fin 11 → M.Domain}
    (family : Js_cover_prefix_family_d Z ω a δ F)
    (un : Js_cover_prefix_union_d F δ U)
    (archive : Js_cover_prefix_copy_archive_d Z ω F Q' G' H) :
    ∃ Fcopy, M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) δ Fcopy ∧
      Js_cover_copy_rows_d Z ω δ (U 2) (U 3) Q' G' Fcopy ∧
      ∀ index value : M.Domain, Rd_entry_d index value Fcopy ↔
        ∃ n s packed, Rd_entry_d n s H ∧ Rt_tuple_d (n := 11) packed s ∧
          Rd_entry_d index value (packed (Fin.last 11)) := by
  obtain_dep ⟨bound, transitive, archiveMem, _⟩ := ZF.tc_exists_l (kp_pair_l (ZF.modelsKP Z)) Z H
  obtainₛ Fcopy, separated := ⟪pair ∈ bound |
    Tg_run_value_d[11, (Fin.last 11 : Fin 12)] (H, pair)⟫
  have readMem pair : M.mem pair Fcopy ↔
      ∃ n s packed, Rd_entry_d n s H ∧ Rt_tuple_d (n := 11) packed s ∧
        M.mem pair (packed (Fin.last 11)) := by
    constructor
    · intro member
      obtain_dep ⟨packed, n, s, archiveRow, archiveCode, entry⟩ :=
        ((separated pair).mp member).2
      exact ⟨n, s, packed, archiveRow, archiveCode, entry⟩
    · rintro ⟨n, s, packed, archiveRow, archiveCode, member⟩
      obtain_dep ⟨key, tag, row⟩ := archiveRow
      have codeMem := (tag.mem_l M transitive (transitive H archiveMem key row)).2
      have boundMem := transitive (packed (Fin.last 11))
        (Rt_tuple_d.members_l archiveCode transitive codeMem (Fin.last 11)) pair member
      exact (separated pair).mpr ⟨boundMem, packed, n, s, ⟨key, tag, row⟩, archiveCode, member⟩
  have readF index value : Rd_entry_d index value Fcopy ↔
      ∃ n s packed, Rd_entry_d n s H ∧ Rt_tuple_d (n := 11) packed s ∧
        Rd_entry_d index value (packed (Fin.last 11)) := by
    constructor
    · rintro ⟨pair, pairCode, member⟩
      obtain_dep ⟨n, s, packed, archiveRow, archiveCode, graphMember⟩ :=
        (readMem pair).mp member
      exact ⟨n, s, packed, archiveRow, archiveCode, ⟨pair, pairCode, graphMember⟩⟩
    · rintro ⟨n, s, packed, archiveRow, archiveCode, graphEntry⟩
      obtain_dep ⟨pair, pairCode, graphMember⟩ := graphEntry
      exact ⟨pair, pairCode, (readMem pair).mpr
        ⟨n, s, packed, archiveRow, archiveCode, graphMember⟩⟩
  have native {index value : M.Domain} (entry : Rd_entry_d index value Fcopy) :
      ∃ n r s original packed,
        Js_cover_prefix_copy_record_d Z ω F Q' G' H n r s original packed ∧
        Rd_entry_d index value (packed (Fin.last 11)) := by
    obtain_dep ⟨n, s, packed, archiveRow, archiveCode, graphEntry⟩ :=
      (readF index value).mp entry
    obtain_dep ⟨r, original, record⟩ := archive.records n s packed archiveRow archiveCode
    exact ⟨n, r, s, original, packed, record, graphEntry⟩
  have function : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Fcopy := by
    refine ⟨?_, ?_⟩
    · intro pair member
      obtain_dep ⟨n, s, packed, archiveRow, archiveCode, graphMember⟩ :=
        (readMem pair).mp member
      obtain_dep ⟨r, original, record⟩ := archive.records n s packed archiveRow archiveCode
      exact record.copy.function.1 pair graphMember
    · intro index first second firstEntry secondEntry
      obtain_dep ⟨n₁, r₁, s₁, original₁, packed₁, record₁, firstNative⟩ := native firstEntry
      obtain_dep ⟨n₂, r₂, s₂, original₂, packed₂, record₂, secondNative⟩ := native secondEntry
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
  have total index (indexMem : M.mem index δ) :
      ∃ value, Rd_entry_d index value Fcopy := by
    obtain_dep ⟨n, r, original, originalRow, originalCode, indexOriginal⟩ :=
      family.covers index indexMem
    obtain_dep ⟨s, packed, record⟩ := archive.rows n r original originalRow originalCode
    obtain_dep ⟨value, nativeEntry⟩ := record.copy.total index indexOriginal
    exact ⟨value, (readF index value).mpr
      ⟨n, s, packed, record.archiveRow, record.archiveCode, nativeEntry⟩⟩
  have domain : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) δ Fcopy := by
    intro index
    constructor
    · exact total index
    · rintro ⟨value, entry⟩
      obtain_dep ⟨n, r, s, original, packed, record, nativeEntry⟩ := native entry
      have indexOriginal := (record.domain index).mpr ⟨value, nativeEntry⟩
      exact (family.row_l Z record.originalRow record.originalCode).bounded
        index indexOriginal
  refine ⟨Fcopy, domain, ⟨function, total, ?_, ?_⟩, readF⟩
  · intro index value lowerCode lowerModel lowerRelation upperCode upperModel
      upperRelation graphEntry lowerRow upperRow lowerModelData upperModelData
    obtain_dep ⟨n, r, s, original, packed, record, nativeEntry⟩ := native graphEntry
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
    obtain_dep ⟨n₃, r₃, s₃, original₃, packed₃, record₃, lowerSource⟩ :=
      native lowerEntry
    obtain_dep ⟨n₄, r₄, s₄, original₄, packed₄, record₄, upperSource⟩ :=
      native upperEntry
    have lowerNative := transfer record₃ record indexOriginal lowerSource
    have upperNative := transfer record₄ record targetOriginal upperSource
    exact nativeSquare lowerValue upperValue lowerNative upperNative leftDomain
      oldArrow rightDomain oldRight

theoremₛ js_least_witness_passive_limit_common_of_prefix_copy_archive_l
    {ω a δ F B W Δ B' Q' G' H d' Y' S' P' : M.Domain} {u U : Fin 11 → M.Domain}
    (source : Js_cover_terminal_branch_record_d Z ω a δ F B W u)
    (un : Js_cover_prefix_union_d F δ U)
    (limit : M.IsLimitOrdinal δ) (finite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Δ)
    (readDrop : ∀ b, It_branch_d δ (U 1) b →
      (∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β) →
      ∀ i, M.mem i Δ ↔ M.mem i b ∧ M.mem i (U 9))
    (archive : Js_cover_prefix_copy_archive_d Z ω F Q' G' H)
    (live : ∀ b, It_branch_d δ (U 1) b →
      (∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β) →
      ∀ i, Js_phalanx_limit_index_d a b (U 1) (U 9) i → M.mem i B')
    (upperRows : ∀ i, M.mem i B' → ∃ c X R,
      Rd_entry_d i c Q' ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d' Y' S')
    (upper : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B' Q' G' d' Y' S' P') :
    ∃ Fcopy b₀ B₀ d Y S P,
      M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) δ Fcopy ∧
      Js_cover_copy_rows_d Z ω δ (U 2) (U 3) Q' G' Fcopy ∧
      (∀ index value : M.Domain, Rd_entry_d index value Fcopy ↔
        ∃ n s packed, Rd_entry_d n s H ∧ Rt_tuple_d (n := 11) packed s ∧
          Rd_entry_d index value (packed (Fin.last 11))) ∧
      It_branch_d δ (U 1) b₀ ∧
      (∀ {n r i : M.Domain} {v : Fin 11 → M.Domain},
        Rd_entry_d n r F → Rt_tuple_d v r → M.SuccessorOf (v 0) i → M.mem i b₀) ∧
      (∀ i, M.mem i B₀ ↔ Js_phalanx_limit_index_d a b₀ (U 1) (U 9) i) ∧
      Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S ∧
      It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B₀ (U 2) (U 3) d Y S P := by
  have family := source.family.to_cover_prefix_family_l Z
  obtain_dep ⟨Fcopy, domain, copy, readF⟩ :=
    js_cover_prefix_copy_rows_union_l Z family un archive
  obtain_dep ⟨b₀, B₀, d, Y, S, P, branch, tips, readIndex, target₀, cone⟩ :=
    js_least_witness_passive_limit_common_of_copy_l Z
      (source := source) (un := un) (limit := limit) (finite := finite)
      (readDrop := readDrop) (copy := copy) (live := live)
      (upperRows := upperRows) (target := target) (upper := upper)
  exact ⟨Fcopy, b₀, B₀, d, Y, S, P, domain, copy, readF, branch, tips,
    readIndex, target₀, cone⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

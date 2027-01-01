import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullReassignment.LocalCoreOldRootSourceContinuityFromBranch
import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackConstructionAncestryAtFirstMovement


/-! # 引理 6.1 的原活动行与构造档案

从原操作表读取施加的载荷，从同一操作的选用表读取完成行。较高的认证候选
把原候选的被动行及其主动顶行都读作严格被动行，因而可沿同一行追回原构造的
临界点禁用条件。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Ideal Stacking

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

private theoremₛ js_old_root_row_in_higher_passive_l (K : M.Models KP)
    {X η P A Y ζ Q B row : M.Domain}
    (oζ : M.IsOrdinal ζ) (higher : M.mem η ζ)
    (comparison : Js_stack_sequence_comparison_d X η P A Y ζ Q B)
    (owned : M.mem row P ∨ M.mem row A) : M.mem row Q := by
  rcases comparison with ⟨_, equal, _, _⟩ | ⟨_, _, cut, top⟩ |
    ⟨_, lower, _, _⟩
  · exact (KP.mem_irrefl_d K ζ (equal ▸ higher)).elim
  · rcases owned with passive | active
    · exact ((cut row).mp passive).1
    · exact ((top row).mp active).1
  · exact (KP.mem_irrefl_d K ζ (oζ.transitive η higher ζ lower)).elim

/-- 晚活动箭头的实际扩张子可以是完整行，也可以只用它的有限支撑片段。
两种情形都把同一个完整行送入原候选并栈，临界点仍是原载荷中的临界点。 -/
theoremₛ js_old_root_source_tail_archive_of_original_owners_l
    {ω one β T Q G E Applied Degrees N L D terminal owners rows Cfamily archive :
      M.Domain}
    (tree : Js_phalanx_tables_d (ZFC.models_zf_l V) one β T Q G E Applied Degrees N L D)
    (indexed : Steel_indexed_moves_d (ZFC.models_zf_l V) ω Q E owners rows)
    (ownerOrigin : ∀ {v i c A}, Rd_entry_d v terminal T → M.SuccessorOf v i →
      M.mem one i → Rd_entry_d i c Q → Rd_entry_d i A owners →
      ∃ candidate X η P top, M.mem candidate Cfamily ∧
        Rd_quad_d candidate X η P top ∧
        ∀ row, M.mem row A → M.mem row P ∨ M.mem row top)
    (ordinal : ∀ {candidate X η P top}, M.mem candidate Cfamily →
      Rd_quad_d candidate X η P top → M.IsOrdinal η)
    (higher : ∀ {candidate X η P top}, M.mem candidate Cfamily →
      Rd_quad_d candidate X η P top →
      ∃ next Y ζ B top', M.mem next Cfamily ∧ Rd_quad_d next Y ζ B top' ∧ M.mem η ζ)
    (comparable : ∀ {c d X η P A Y ζ B top}, M.mem c Cfamily → M.mem d Cfamily →
      Rd_quad_d c X η P A → Rd_quad_d d Y ζ B top →
      Js_stack_sequence_comparison_d X η P A Y ζ B top)
    (unionRead : ∀ row, M.mem row archive ↔ ∃ candidate X η P top,
      M.mem candidate Cfamily ∧ Rd_quad_d candidate X η P top ∧ M.mem row P) :
    Js_old_root_source_tail_archive_d V ω one T Q G E terminal archive := by
  intro v i k c d e j p κ len F vt successor pred oneK
    ownerRow _parentRow _targetRow _edge move _active payload
  have iβ := tree.order.ordinal.transitive v (tree.order.bound v terminal vt).1
    i successor.predecessor_mem
  have late : M.mem one i := by
    rcases (successor k).mp pred.1 with earlier | same
    · exact (tree.order.ordinal.mem iβ).transitive k earlier one oneK
    · exact ((ZFC.models_zf_l V).1.eq_of_same_members k i same) ▸ oneK
  obtain_dep ⟨index, app⟩ := indexed.total i p κ len F move payload
  obtain_dep ⟨c', A, row, q, point, support, graph, full, ownerRow', ownerSeq,
    _chosen, own, tag, otherMove, otherPayload, _olim, restriction⟩ := app
  have sameOwner := tree.models.2 i c' c ownerRow' ownerRow
  have sameMove := tree.moves.2 i q p otherMove move
  subst c' q
  obtain ⟨sameCritical, sameSupport, sameGraph⟩ := otherPayload.unique_l payload
  subst point support graph
  obtain_dep ⟨candidate, X, η, P, top, cand, candData, readOwner⟩ :=
    ownerOrigin vt successor late ownerRow' ownerSeq
  obtain_dep ⟨next, Y, ζ, B, top', nextMem, nextData, ηζ⟩ := higher cand candData
  have inHigher := js_old_root_row_in_higher_passive_l (ZF.modelsKP (ZFC.models_zf_l V))
    (ordinal nextMem nextData) ηζ (comparable cand nextMem candData nextData) (readOwner row own)
  have inArchive := (unionRead row).mpr ⟨next, Y, ζ, B, top', nextMem, nextData, inHigher⟩
  exact ⟨row, index, full, inArchive, tag, restriction⟩

/-- 由原候选的认证截点读回整条旧根枝的连续性。比较侧的同一完整行进入并栈后，
原构造的活动行禁止项作用于其实际临界点。 -/
theoremₛ js_old_root_source_seed_continuity_of_original_owners_l
    {ω zero one β T Q G E Applied Degrees N L D α τ terminal f s i p e h rootCode W R a b
      owners rows Cfamily archive cRoot cLength cTree cModels cMaps cMoves cOwners cRows :
      M.Domain}
    (tree : Js_phalanx_tables_d (ZFC.models_zf_l V) one β T Q G E Applied Degrees N L D)
    (maps : Js_phalanx_actual_maps_d (ZFC.models_zf_l V) ω one T Q G D)
    (steps : ∀ i v, Rd_entry_d v terminal T → M.mem v β → M.mem one v →
      M.SuccessorOf v i → It_step_d (ZFC.models_zf_l V) ω T Q G E i v)
    (limits : ∀ v, Rd_entry_d v terminal T → M.mem v β → M.mem one v →
      M.IsLimitOrdinal v → It_limit_d T Q G v)
    (sources : ∀ i c, Rd_entry_d i c Q → It_source_d (ZFC.models_zf_l V) ω c)
    (literal : ∀ i c, Rd_entry_d i c Q → It_mem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c)
    (empty : ∀ x, ¬ M.mem x zero) (second : M.SuccessorOf one zero)
    (first : Js_first_exchange_d T E N) (exchange : Rd_entry_d zero α N)
    (ατ : α = τ ∨ M.mem α τ)
    (start : Js_cover_branch_start_d one β T G E zero terminal s i p e h)
    (terminalMap : It_map_d G zero terminal f)
    (rootRow : Rd_entry_d zero rootCode Q) (root : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) rootCode W R)
    (tw : M.TransitiveSet W)
    (indexed : Steel_indexed_moves_d (ZFC.models_zf_l V) ω Q E owners rows)
    (ownerOrigin : ∀ {v i c A}, Rd_entry_d v terminal T → M.SuccessorOf v i →
      M.mem one i → Rd_entry_d i c Q → Rd_entry_d i A owners →
      ∃ candidate X η P top, M.mem candidate Cfamily ∧
        Rd_quad_d candidate X η P top ∧
        ∀ row, M.mem row A → M.mem row P ∨ M.mem row top)
    (ordinal : ∀ {candidate X η P top}, M.mem candidate Cfamily →
      Rd_quad_d candidate X η P top → M.IsOrdinal η)
    (higher : ∀ {candidate X η P top}, M.mem candidate Cfamily →
      Rd_quad_d candidate X η P top →
      ∃ next Y ζ B top', M.mem next Cfamily ∧ Rd_quad_d next Y ζ B top' ∧ M.mem η ζ)
    (comparable : ∀ {c d X η P A Y ζ B top}, M.mem c Cfamily → M.mem d Cfamily →
      Rd_quad_d c X η P A → Rd_quad_d d Y ζ B top →
      Js_stack_sequence_comparison_d X η P A Y ζ B top)
    (unionRead : ∀ row, M.mem row archive ↔ ∃ candidate X η P top,
      M.mem candidate Cfamily ∧ Rd_quad_d candidate X η P top ∧ M.mem row P)
    (construction : It_tree_core_d (ZFC.models_zf_l V) ω cRoot cLength cTree cModels cMaps cMoves)
    (constructionMoves : Steel_indexed_moves_d (ZFC.models_zf_l V) ω cModels cMoves cOwners cRows)
    (readback : Js_stack_candidate_certified_cutpoint_readback_d (ZFC.models_zf_l V) ω cRoot cLength cTree
      cModels cMaps cMoves cOwners cRows Cfamily)
    (forbidden : ∀ {stage index row point full},
      Js_stack_active_critical_row_d (ZFC.models_zf_l V) ω cLength cTree cModels cMaps cMoves
        cOwners cRows stage index row point full → ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ point)
    (ambient : M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ a) (image : Rd_entry_d a b f) :
    ∀ y, M.mem y b → ∃ x z, M.mem x a ∧ Rd_entry_d x z f ∧ M.mem y z := by
  have trace := js_old_root_source_tail_archive_of_original_owners_l V tree indexed
    ownerOrigin ordinal higher comparable unionRead
  have avoid {row index point full : M.Domain} (member : M.mem row archive)
      (tag : Rd_triple_d row index point full) : ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ point := by
    obtain_dep ⟨candidate, X, η, P, top, cand, candData, passive⟩ := (unionRead row).mp member
    obtain_dep ⟨stage, actual⟩ := js_stack_candidate_certified_cutpoint_active_rows_l (ZFC.models_zf_l V)
      construction constructionMoves readback cand candData passive tag
    exact forbidden actual
  exact js_old_root_source_seed_continuity_from_branch_l V tree maps steps limits sources
    literal empty second first exchange ατ start terminalMap rootRow root tw
    (Or.inr ⟨archive, trace, fun {row index point full} member tag =>
      avoid (row := row) (index := index) (point := point) (full := full) member tag⟩) ambient image

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

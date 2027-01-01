import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroTotalCandidateGeometry.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverCriticalDownstairsOriginalCopyMap
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullStageReplay.Support.ComparisonSupport_CoverComparisonSynchronous
import YesMetaZFC.Model.SetTheory.Internal.Hereditary
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BranchTail

/-! # Claim 5.23 原操作行沿原尾腿的 Σ₁ 读回 -/


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

-- 矩阵的坐标依次为内部见证、操作列、阶段、载荷、临界点、长度和短图。
private noncomputable def js_downstairs_archive_payload_matrix_m : Formula 1 7 :=
  .conj (rd_entry0_m (.bound 2) (.bound 3) (.bound 1))
    (.conj (kpair0_m (.bound 3) (.bound 4) .newest)
      (kpair0_m .newest (.bound 5) (.bound 6)))

private theorem js_downstairs_archive_payload_matrix_delta_l :
    js_downstairs_archive_payload_matrix_m.IsDelta0 :=
  .conj (rd_entry0_delta_l ..) (.conj (kpair0_delta_l ..) (kpair0_delta_l ..))

private noncomputable def js_downstairs_archive_payload_query_m : Formula 1 6 :=
  .existsE js_downstairs_archive_payload_matrix_m

private theorem js_downstairs_archive_payload_query_closed_l :
    js_downstairs_archive_payload_query_m.FreeClosed :=
  ⟨rd_entry0_m_freeClosed _ _ _ rfl rfl rfl,
    kpair0_m_freeClosed _ _ _ rfl rfl rfl, kpair0_m_freeClosed _ _ _ rfl rfl rfl⟩

private theoremₛ js_downstairs_archive_payload_matrix_sat_l
    (hZF : M.Models ZF) (η : Env M 7) :
    Formula.satisfies η js_downstairs_archive_payload_matrix_m ↔
      Rd_entry_d (η.bound 2) (η.bound 3) (η.bound 1) ∧
      KPair_d M (η.bound 3) (η.bound 4) (η.bound 0) ∧
      KPair_d M (η.bound 0) (η.bound 5) (η.bound 6) := by
  simp only [js_downstairs_archive_payload_matrix_m, Formula.satisfies_conj_iff,
    rd_entry0_sat_l hZF.1, kpair0_sat_l hZF.1] <;> rfl

/-- 配对见证属于载荷的传递闭包，因而该 Σ₁ 查询可在原成员载体内读取。 -/
private theoremₛ js_downstairs_archive_payload_query_sat_l {C U W : M.Domain}
    (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) C U W) (trans : M.TransitiveSet U)
    (η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := W) model.1.2.1) 6) :
    Formula.satisfies η js_downstairs_archive_payload_query_m ↔
      Rd_entry_d (η.bound 1).val (η.bound 2).val (η.bound 0).val ∧
      It_payload_d (η.bound 2).val (η.bound 3).val (η.bound 4).val (η.bound 5).val := by
  have matrix (ξ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := W) model.1.2.1) 7) :
      Formula.satisfies ξ js_downstairs_archive_payload_matrix_m ↔
        Rd_entry_d (ξ.bound 2).val (ξ.bound 3).val (ξ.bound 1).val ∧
        KPair_d M (ξ.bound 3).val (ξ.bound 4).val (ξ.bound 0).val ∧
        KPair_d M (ξ.bound 0).val (ξ.bound 5).val (ξ.bound 6).val :=
    (smem_delta_image_l (kp_pair_l (ZF.modelsKP Z)) model trans js_downstairs_archive_payload_matrix_delta_l ξ).trans
      (js_downstairs_archive_payload_matrix_sat_l Z (image_env_l Subtype.val ξ))
  simp only [js_downstairs_archive_payload_query_m, Formula.satisfies_exists_iff, matrix]
  change (∃ r : {x : M.Domain // M.mem x U},
      Rd_entry_d (η.bound 1).val (η.bound 2).val (η.bound 0).val ∧
      KPair_d M (η.bound 2).val (η.bound 3).val r.val ∧
      KPair_d M r.val (η.bound 4).val (η.bound 5).val) ↔ _
  constructor
  · rintro ⟨r, entry, outer, inner⟩
    exact ⟨entry, ⟨r.val, outer, inner⟩⟩
  · intro h
    obtain_dep ⟨r, outer, inner⟩ := h.2
    have hr := (outer.mem_l M trans (η.bound 2).property).2
    exact ⟨⟨r, hr⟩, h.1, outer, inner⟩

/-- 用原图列中 `ρ` 的实际端点搬运整个操作查询。自由参数在同一条原腿上
    配对，存在见证由原成员语义读取。 -/
theoremₛ js_cover_downstairs_archive_payload_query_l
    {ω a₀ T₀ Q₀ G₀ Drops₀ u₀ v₀ C C' U V W W' ρ
      E E' i i' p p' κ κ' L L' F F' : M.Domain}
    (maps : Js_phalanx_actual_maps_d Z ω a₀ T₀ Q₀ G₀ Drops₀)
    (leg : It_map_d G₀ u₀ v₀ ρ) (uRow : Rd_entry_d u₀ C Q₀) (vRow : Rd_entry_d v₀ C' Q₀)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) C U W) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) C' V W')
    (trans : M.TransitiveSet U) (trans' : M.TransitiveSet V)
    (movesImage : Rd_entry_d E E' ρ) (stageImage : Rd_entry_d i i' ρ)
    (operationImage : Rd_entry_d p p' ρ) (criticalImage : Rd_entry_d κ κ' ρ)
    (lengthImage : Rd_entry_d L L' ρ) (extenderImage : Rd_entry_d F F' ρ) :
    (Rd_entry_d i p E ∧ It_payload_d p κ L F) ↔
      (Rd_entry_d i' p' E' ∧ It_payload_d p' κ' L' F') := by
  have map := maps.typed u₀ v₀ ρ C U W C' V W' leg uRow vRow source.1 target.1
  let x : Fin 6 → M.Domain := fun j => [E, i, p, κ, L, F].get j
  let y : Fin 6 → M.Domain := fun j => [E', i', p', κ', L', F'].get j
  have paired (j : Fin 6) : M.PairMember (kp_pair_l (ZF.modelsKP Z)) (x j) (y j) ρ :=
    fin_cases (p := fun t => M.PairMember (kp_pair_l (ZF.modelsKP Z)) (x t) (y t) ρ) movesImage
      (fin_cases stageImage (fin_cases operationImage
        (fin_cases criticalImage (fin_cases lengthImage
          (fin_cases extenderImage (fun t => False.elim (Fin.elim0 t))))))) j
  let ξ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := W) source.1.2.1) 6 :=
    ⟨fun j => ⟨x j, map.1.1.input_mem_of_pairMember (paired j)⟩,
      fun _ => ⟨E, map.1.1.input_mem_of_pairMember movesImage⟩⟩
  let η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := W') target.1.2.1) 6 :=
    ⟨fun j => ⟨y j, map.1.1.output_mem_of_pairMember (paired j)⟩,
      fun _ => ⟨E', map.1.1.output_mem_of_pairMember movesImage⟩⟩
  have moved := smap_source_l (kp_pair_l (ZF.modelsKP Z)) Z maps.omega source.1 target.1 map
    js_downstairs_archive_payload_query_m js_downstairs_archive_payload_query_closed_l ξ η paired
  exact (js_downstairs_archive_payload_query_sat_l Z source trans ξ).symm.trans
    (moved.trans (js_downstairs_archive_payload_query_sat_l Z target trans' η))

private theoremₛ js_downstairs_archive_active_row_l
    {ω a α T Q G E Applied Degree Nu Lam Drops i s β b c e p κ L F : M.Domain}
    (rows : Js_phalanx_tables_d Z a α T Q G E Applied Degree Nu Lam Drops)
    (step : It_step_d Z ω T Q G E i s)
    (hs : M.mem s α) (chosenPred : It_pred_d T β s)
    (ownerRow : Rd_entry_d i b Q) (parentRow : Rd_entry_d β c Q)
    (targetRow : Rd_entry_d s e Q) (operation : Rd_entry_d i p E)
    (payload : It_payload_d p κ L F) :
    ∃ j, It_map_d G β s j ∧ It_active_d Z ω b c e j p := by
  obtain_dep ⟨k, b₀, c₀, e₀, j, p₀, pred, ib, kc, se, edge, ip, kind⟩ := step
  have samePred := pred.unique_l Z rows.order chosenPred hs
  subst k
  have sameOwner := rows.models.2 i b₀ b ib ownerRow
  have sameParent := rows.models.2 β c₀ c kc parentRow
  have sameTarget := rows.models.2 s e₀ e se targetRow
  have sameMove := rows.moves.2 i p₀ p ip operation
  subst b₀ c₀ e₀ p₀
  refine ⟨j, edge, ?_⟩
  rcases kind with ⟨empty, _⟩ | active
  · obtain_dep ⟨r, pair, _⟩ := payload
    obtain_dep ⟨t, ht, _⟩ := (kpair_union_l M pair κ).mpr (Or.inl rfl)
    exact (empty t ht).elim
  · exact active

/-- 最小分歧选中下方原载荷后，把登记的操作查询沿原尾腿送到上方。
    上方操作列的函数性识别本步的实际载荷，两个实际活动箭头随后进入原复制图。 -/
theoremₛ js_cover_downstairs_native_normal_copy_from_archive_leg_l
    {ω κ κ' KX KY KN KN' X R Y S N T N' T' c d b b' π σ e e'
      a α τ Q G E Applied Degree Nu Lam Drops i s β
      a' α' τ' Q' G' E' Applied' Degree' Nu' Lam' Drops' i' s' β'
      Seq Choice A B bound a₀ T₀ Q₀ G₀ Drops₀ u₀ v₀ C C' U V W W' ρ high high' : M.Domain}
    (lower : Js_phalanx_tables_d Z a α τ Q G E Applied Degree Nu Lam Drops)
    (upper : Js_phalanx_tables_d Z a' α' τ' Q' G' E' Applied' Degree' Nu' Lam' Drops')
    (lowerStep : It_step_d Z ω τ Q G E i s) (upperStep : It_step_d Z ω τ' Q' G' E' i' s')
    (hs : M.mem s α) (hs' : M.mem s' α')
    (lowerPred : It_pred_d τ β s) (upperPred : It_pred_d τ' β' s')
    (lowerRoot : Rd_entry_d β c Q) (upperRoot : Rd_entry_d β' d Q')
    (lowerOwner : Rd_entry_d i b Q) (upperOwner : Rd_entry_d i' b' Q')
    (lowerTarget : Rd_entry_d s e Q) (upperTarget : Rd_entry_d s' e' Q')
    (parent : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω KX X R) (parent' : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω KY Y S)
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω KN N T) (owner' : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω KN' N' T')
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) b N T) (mn' : Smem_d (kp_pair_l (ZF.modelsKP Z)) b' N' T')
    (root : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y π) (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X π κ κ')
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b b' N N' σ)
    (boundOrdinal : M.IsOrdinal bound)
    (candidate : ∃ l, M.mem l bound ∧ Js_cover_sequence_disagree_d A B l)
    (selection : ∀ l, M.mem l bound → Js_cover_first_disagreement_d A B l →
      ∃ p L F, Js_cover_indexed_move_d ω Q E Nu Seq Choice i A p κ L l F)
    (archiveMaps : Js_phalanx_actual_maps_d Z ω a₀ T₀ Q₀ G₀ Drops₀)
    (archiveLeg : It_map_d G₀ u₀ v₀ ρ)
    (archiveFrom : Rd_entry_d u₀ C Q₀) (archiveTo : Rd_entry_d v₀ C' Q₀)
    (archiveSource : Smem_d (kp_pair_l (ZF.modelsKP Z)) C U W) (archiveTarget : Smem_d (kp_pair_l (ZF.modelsKP Z)) C' V W')
    (transArchive : M.TransitiveSet U) (transArchive' : M.TransitiveSet V)
    (archiveCritical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) U ρ high high') (below : M.mem κ high)
    (archiveOwnerRows : M.MemberSubset σ ρ)
    (stageImage : Rd_entry_d i i' ρ) (movesImage : Rd_entry_d E E' ρ) :
    ∃ l p L F p' L' F' j j' q q' H Rel0 H' Rel0' k,
      Js_cover_first_disagreement_d A B l ∧
      Rd_entry_d i p E ∧ Rd_entry_d i' p' E' ∧ Rd_entry_d p p' ρ ∧
      It_payload_d p κ L F ∧ It_payload_d p' κ L' F' ∧
      It_map_d G β s j ∧ It_map_d G' β' s' j' ∧
      Smdl_d (kp_pair_l (ZF.modelsKP Z)) e H Rel0 ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) e' H' Rel0' ∧
      Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c e X H j ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω d e' Y H' j' ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω e e' H H' k ∧
      (∀ D D', Rd_entry_d D D' k ↔ M.mem D H ∧
        ∃ h f, Ep_repr_d q h f D ∧ Js_early_root_value_d ω κ L X Y π σ q' h f D') ∧
      (∀ x x' D D', Rd_entry_d x x' π → Rd_entry_d x D j → Rd_entry_d x' D' j' →
        Rd_entry_d D D' k) ∧ (Wf_rel_d H' Rel0' → Wf_rel_d H Rel0) := by
  obtain_dep ⟨l, lb, least⟩ := js_cover_first_disagreement_l Z boundOrdinal candidate
  obtain_dep ⟨p, L, F, selected⟩ := selection l lb least
  obtain_dep ⟨j, edge, active⟩ := js_downstairs_archive_active_row_l Z lower lowerStep hs lowerPred
    lowerOwner lowerRoot lowerTarget selected.operation selected.payload
  have loc := active.local_mem_l Z owner.omega owner.transitive mn selected.payload
  obtain_dep ⟨_, κN, LN, FN, _⟩ := (it_local_mem_l (kp_pair_l (ZF.modelsKP Z)) ⟨b, mn⟩).mp loc
  have tail := archiveMaps.typed u₀ v₀ ρ C U W C' V W' archiveLeg
    archiveFrom archiveTo archiveSource.1 archiveTarget.1
  have ownerImage {x y : M.Domain} (xy : Rd_entry_d x y σ) : Rd_entry_d x y ρ := by
    obtain_dep ⟨p, code, row⟩ := xy
    exact ⟨p, code, archiveOwnerRows p row⟩
  have restriction : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) σ ρ N := by
    refine ⟨map.1.1.1.1, ?_⟩
    intro x y
    constructor
    · intro xy
      exact ⟨map.1.1.input_mem_of_pairMember xy, ownerImage xy⟩
    · rintro ⟨hx, xy⟩
      obtain_dep ⟨y₀, _, xy₀⟩ := map.1.1.2.2 x hx
      have eq := tail.1.1.1.2 x y₀ y (ownerImage xy₀) xy
      exact eq ▸ xy₀
  obtain_dep ⟨L', _, length⟩ := map.1.1.2.2 L LN
  obtain_dep ⟨F', _, extender⟩ := map.1.1.2.2 F FN
  have κImage : Rd_entry_d κ κ ρ := archiveCritical.fixed κ below
  have κfixed := (restriction.2 κ κ).mpr ⟨κN, κImage⟩
  have low x (hx : M.mem x κ) : Rd_entry_d x x σ :=
    (restriction.2 x x).mpr ⟨owner.transitive κ κN x hx,
      archiveCritical.fixed x (archiveCritical.ordinal.transitive κ below x hx)⟩
  have pU := (rd_entry_transitive_l transArchive (tail.1.1.input_mem_of_pairMember movesImage)
    selected.operation).2
  obtain_dep ⟨p', _, operationImage⟩ := tail.1.1.2.2 p pU
  obtain ⟨operation', payload'⟩ :=
    (js_cover_downstairs_archive_payload_query_l Z archiveMaps archiveLeg archiveFrom archiveTo
      archiveSource archiveTarget transArchive transArchive' movesImage stageImage
      operationImage κImage ((restriction.2 L L').mp length).2
      ((restriction.2 F F').mp extender).2).mp ⟨selected.operation, selected.payload⟩
  obtain_dep ⟨j', edge', active'⟩ := js_downstairs_archive_active_row_l Z upper upperStep hs' upperPred
    upperOwner upperRoot upperTarget operation' payload'
  obtain_dep ⟨q, q', H, Rel0, H', Rel0', k, model, model', arrow, arrow', factor, read, square, wf⟩ :=
    js_cover_downstairs_original_copy_map_l Z parent parent' owner owner' mx my mn mn' root critical
      map κfixed low length extender selected.payload payload' active active'
  exact ⟨l, p, L, F, p', L', F', j, j', q, q', H, Rel0, H', Rel0', k,
    least, selected.operation, operation', operationImage, selected.payload, payload', edge, edge',
    model, model', arrow, arrow', factor, read, square, wf⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin


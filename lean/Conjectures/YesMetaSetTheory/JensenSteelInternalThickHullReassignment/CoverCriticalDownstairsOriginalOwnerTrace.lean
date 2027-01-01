import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullRankReplay.CoverCriticalDownstairsOriginalArchiveNearElementarity
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxCanonicalLimitExtension.PhalanxLimitSparseMaps

/-! # Claim 5.23 的原拥有者图 -/


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 原复制表同时登记拥有者图和档案腿。两侧初段腿在指定载体上逐点固定，
    交换律把拥有者行读为同一条档案腿在拥有者载体上的限制。 -/
theoremₛ js_cover_downstairs_original_owner_trace_l
    {ω span Qₗ Gₗ Qᵤ Gᵤ H cutSlot archiveSlot f g
      b b' N T N' T' σ C C' U V ρ : M.Domain}
    (copy : Js_cover_copy_rows_d Z ω span Qₗ Gₗ Qᵤ Gᵤ H)
    (cutInSpan : M.mem cutSlot span) (archiveInSpan : M.mem archiveSlot span)
    (ownerCopy : Rd_entry_d cutSlot σ H) (archiveCopy : Rd_entry_d archiveSlot ρ H)
    (leftModelRow : Rd_entry_d cutSlot b Qₗ) (rightModelRow : Rd_entry_d cutSlot b' Qᵤ)
    (mn : Smdl_d (kp_pair_l (ZF.modelsKP Z)) b N T) (mn' : Smdl_d (kp_pair_l (ZF.modelsKP Z)) b' N' T')
    (leftCut : It_map_d Gₗ cutSlot archiveSlot f)
    (rightCut : It_map_d Gᵤ cutSlot archiveSlot g)
    (upperMaps : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Gᵤ)
    (leftGraph : Fn0_d N U f) (rightGraph : Fn0_d N' V g)
    (leftFixed : ∀ x, M.mem x N → Rd_entry_d x x f)
    (rightFixed : ∀ y, M.mem y N' → Rd_entry_d y y g)
    (tail : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω C C' U V ρ) :
    Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b b' N N' σ ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) σ ρ N := by
  have map := copy.typed cutSlot σ b N T b' N' T' ownerCopy leftModelRow rightModelRow mn mn'
  obtain_dep ⟨g₀, edge, square⟩ :=
    copy.square cutSlot archiveSlot f cutInSpan archiveInSpan leftCut
  have sameCut := js_phalanx_sparse_map_unique_l Z upperMaps edge rightCut
  subst g₀
  have rightFn := fn0_function_l (ZF.modelsKP Z) rightGraph
  have original {x y : M.Domain} (xy : Rd_entry_d x y σ) : Rd_entry_d x y ρ := by
    have xx := leftFixed x (map.1.1.input_mem_of_pairMember xy)
    have yy := rightFixed y (map.1.1.output_mem_of_pairMember xy)
    obtain_dep ⟨z, _, xz⟩ := tail.1.1.2.2 x (leftGraph.bound_l xx).2
    have yz := square σ ρ ownerCopy archiveCopy x y x z xy xx xz
    exact rightFn.1.2 y z y yz yy ▸ xz
  refine ⟨map, ⟨map.1.1.1.1, ?_⟩⟩
  intro x y
  constructor
  · intro xy
    exact ⟨map.1.1.input_mem_of_pairMember xy, original xy⟩
  · rintro ⟨hx, xy⟩
    obtain_dep ⟨y₀, _, xy₀⟩ := map.1.1.2.2 x hx
    exact tail.1.1.1.2 x y₀ y (original xy₀) xy ▸ xy₀

/-- 在原正常后继中使用已登记的拥有者图。先读出它在原尾腿上的限制，
    再由最小分歧选出活动载荷，并沿原档案的 Σ₁ 查询复制。 -/
theoremₛ js_cover_downstairs_native_normal_copy_from_owner_trace_l
    {ω κ κ' KX KY KN KN' X R Y S N T N' T' c d b b' π σ e e'
      a α τ Q G E Applied Degree Nu Lam Drops i s β
      a' α' τ' Q' G' E' Applied' Degree' Nu' Lam' Drops' i' s' β'
      Seq Choice A B bound a₀ T₀ Q₀ G₀ Drops₀ u₀ v₀ C C' U V W W' ρ high high'
      span Qₗ Gₗ Qᵤ Gᵤ H cutSlot archiveSlot f g : M.Domain}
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
    (copy : Js_cover_copy_rows_d Z ω span Qₗ Gₗ Qᵤ Gᵤ H)
    (cutInSpan : M.mem cutSlot span) (archiveInSpan : M.mem archiveSlot span)
    (ownerCopy : Rd_entry_d cutSlot σ H) (archiveCopy : Rd_entry_d archiveSlot ρ H)
    (leftModelRow : Rd_entry_d cutSlot b Qₗ) (rightModelRow : Rd_entry_d cutSlot b' Qᵤ)
    (leftCut : It_map_d Gₗ cutSlot archiveSlot f)
    (rightCut : It_map_d Gᵤ cutSlot archiveSlot g)
    (upperMaps : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Gᵤ)
    (leftGraph : Fn0_d N U f) (rightGraph : Fn0_d N' V g)
    (leftFixed : ∀ x, M.mem x N → Rd_entry_d x x f)
    (rightFixed : ∀ y, M.mem y N' → Rd_entry_d y y g)
    (stageImage : Rd_entry_d i i' ρ) (movesImage : Rd_entry_d E E' ρ) :
    M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) σ ρ N ∧
      ∃ l p L F p' L' F' j j' q q' H₀ Rel0 H₀' Rel0' k,
        Js_cover_first_disagreement_d A B l ∧
        Rd_entry_d i p E ∧ Rd_entry_d i' p' E' ∧ Rd_entry_d p p' ρ ∧
        It_payload_d p κ L F ∧ It_payload_d p' κ L' F' ∧
        It_map_d G β s j ∧ It_map_d G' β' s' j' ∧
        Smdl_d (kp_pair_l (ZF.modelsKP Z)) e H₀ Rel0 ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) e' H₀' Rel0' ∧
        Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c e X H₀ j ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω d e' Y H₀' j' ∧
        Smap_d (kp_pair_l (ZF.modelsKP Z)) ω e e' H₀ H₀' k ∧
        (∀ D D', Rd_entry_d D D' k ↔ M.mem D H₀ ∧
          ∃ h f, Ep_repr_d q h f D ∧ Js_early_root_value_d ω κ L X Y π σ q' h f D') ∧
        (∀ x x' D D', Rd_entry_d x x' π → Rd_entry_d x D j → Rd_entry_d x' D' j' →
          Rd_entry_d D D' k) ∧ (Wf_rel_d H₀' Rel0' → Wf_rel_d H₀ Rel0) := by
  have tail := archiveMaps.typed u₀ v₀ ρ C U W C' V W' archiveLeg
    archiveFrom archiveTo archiveSource.1 archiveTarget.1
  obtain ⟨map, restrict⟩ := js_cover_downstairs_original_owner_trace_l Z
    copy cutInSpan archiveInSpan ownerCopy archiveCopy leftModelRow rightModelRow mn.1 mn'.1
    leftCut rightCut upperMaps leftGraph rightGraph leftFixed rightFixed tail
  have sub : M.MemberSubset σ ρ := by
    intro p hp
    obtain_dep ⟨x, y, pair⟩ := restrict.1 p hp
    obtain_dep ⟨q, code, hq⟩ := ((restrict.2 x y).mp ⟨p, pair, hp⟩).2
    exact kpair_unique_l M Z.1 code pair ▸ hq
  refine ⟨restrict, ?_⟩
  exact js_cover_downstairs_native_normal_copy_from_archive_leg_l Z lower upper lowerStep upperStep
    hs hs' lowerPred upperPred lowerRoot upperRoot lowerOwner upperOwner lowerTarget upperTarget
    parent parent' owner owner' mx my mn mn' root critical map boundOrdinal candidate selection
    archiveMaps archiveLeg archiveFrom archiveTo archiveSource archiveTarget transArchive transArchive'
    archiveCritical below sub stageImage movesImage

end YesMetaZFC.SetTheory.InnerModel.NoWoodin


import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroTotalCandidateGeometry.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverCriticalDownstairsOriginalCopyMap
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullStageReplay.Support.ComparisonSupport_CoverComparisonSynchronous
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaComposition
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BranchTail

/-! # Claim 5.23 的原正常活动后继

最小分歧选用原操作列的短载荷。原档案的 Σ₁ 图搬运同一载荷的
两层有序对，拥有者腿是它在原拥有者上的限制。原操作列的函数性
识别上方实际载荷；两条实际活动箭头继续用于第 119 轮的复制图。
-/


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ js_downstairs_archive_entry_l
    {U V A B C D R S ρ x x' y y' f f' : M.Domain}
    (mx : Spred_d (kp_pair_l (ZF.modelsKP Z)) C U A R) (my : Spred_d (kp_pair_l (ZF.modelsKP Z)) D V B S)
    (archive : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) C R D S ρ mx.1 my.1)
    (tx : M.TransitiveSet U) (ty : M.TransitiveSet V)
    (xx' : Rd_entry_d x x' ρ) (yy' : Rd_entry_d y y' ρ) (ff' : Rd_entry_d f f' ρ) :
    Rd_entry_d x y f ↔ Rd_entry_d x' y' f' := by
  have entry (a b r : M.Domain) : M.PairMember (kp_pair_l (ZF.modelsKP Z)) a b r ↔ Rd_entry_d a b r := by
    have codes (p : M.Domain) : (kp_pair_l (ZF.modelsKP Z)).Codes p a b ↔ KPair_d M p a b := by
      let η : Env M 3 := ⟨fun i => [p, a, b].get i, fun _ => p⟩
      exact ((kp_pair_l (ZF.modelsKP Z)).satisfies_code_iff η (.bound 0) (.bound 1) (.bound 2)).symm.trans
        (kpair_sat_l M Z.1 η (.bound 0) (.bound 1) (.bound 2))
    exact exists_congr fun p => and_congr (codes p) Iff.rfl
  let env (a b r : M.Domain) : Env M 3 :=
    ⟨Fin.cases a (Fin.cases b (fun _ => r)), fun _ => a⟩
  have image : ∀ i, M.PairMember (kp_pair_l (ZF.modelsKP Z)) ((env x y f).bound i) ((env x' y' f').bound i) ρ := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [env, Fin.cases_zero] using (entry x x' ρ).mpr xx'
    · refine Fin.cases ?_ (fun _ => ?_) j
      · simpa only [env, Fin.cases_succ, Fin.cases_zero] using (entry y y' ρ).mpr yy'
      · simpa only [env, Fin.cases_succ] using (entry f f' ρ).mpr ff'
  let t₁ : Term 3 := .bound ((0 : Fin 2).succ)
  let t₂ : Term 3 := .bound ((0 : Fin 1).succ.succ)
  let φ := rd_entry0_m (.bound 0) t₁ t₂
  have moved := spred_s1_delta_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) mx my archive tx ty (p := φ)
    (rd_entry0_delta_l ..) (rd_entry0_m_freeClosed _ _ _ rfl rfl rfl)
    (env x y f) (env x' y' f') image
  have read (a b r : M.Domain) : Formula.satisfies (env a b r) φ ↔ Rd_entry_d a b r := by
    simpa only [φ, t₁, t₂, Definitional.Project.Term.eval_bound, env, Fin.cases_zero, Fin.cases_succ] using
      rd_entry0_sat_l Z.1 (env a b r) (.bound 0) t₁ t₂
  exact (read x y f).symm.trans (moved.trans (read x' y' f'))

private theoremₛ js_downstairs_archive_pair_l
    {U V A B C D R S ρ x x' y y' p p' : M.Domain}
    (mx : Spred_d (kp_pair_l (ZF.modelsKP Z)) C U A R) (my : Spred_d (kp_pair_l (ZF.modelsKP Z)) D V B S)
    (archive : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) C R D S ρ mx.1 my.1)
    (tx : M.TransitiveSet U) (ty : M.TransitiveSet V)
    (xx' : Rd_entry_d x x' ρ) (yy' : Rd_entry_d y y' ρ) (pp' : Rd_entry_d p p' ρ) :
    KPair_d M p x y ↔ KPair_d M p' x' y' := by
  have entry (a b r : M.Domain) : M.PairMember (kp_pair_l (ZF.modelsKP Z)) a b r ↔ Rd_entry_d a b r := by
    have codes (q : M.Domain) : (kp_pair_l (ZF.modelsKP Z)).Codes q a b ↔ KPair_d M q a b := by
      let η : Env M 3 := ⟨fun i => [q, a, b].get i, fun _ => q⟩
      exact ((kp_pair_l (ZF.modelsKP Z)).satisfies_code_iff η (.bound 0) (.bound 1) (.bound 2)).symm.trans
        (kpair_sat_l M Z.1 η (.bound 0) (.bound 1) (.bound 2))
    exact exists_congr fun q => and_congr (codes q) Iff.rfl
  let env (q a b : M.Domain) : Env M 3 :=
    ⟨Fin.cases q (Fin.cases a (fun _ => b)), fun _ => q⟩
  have image : ∀ i, M.PairMember (kp_pair_l (ZF.modelsKP Z)) ((env p x y).bound i) ((env p' x' y').bound i) ρ := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [env, Fin.cases_zero] using (entry p p' ρ).mpr pp'
    · refine Fin.cases ?_ (fun _ => ?_) j
      · simpa only [env, Fin.cases_succ, Fin.cases_zero] using (entry x x' ρ).mpr xx'
      · simpa only [env, Fin.cases_succ] using (entry y y' ρ).mpr yy'
  let t₁ : Term 3 := .bound ((0 : Fin 2).succ)
  let t₂ : Term 3 := .bound ((0 : Fin 1).succ.succ)
  let φ := kpair0_m (.bound 0) t₁ t₂
  have moved := spred_s1_delta_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) mx my archive tx ty (p := φ)
    (kpair0_delta_l ..) (kpair0_m_freeClosed _ _ _ rfl rfl rfl)
    (env p x y) (env p' x' y') image
  have read (q a b : M.Domain) : Formula.satisfies (env q a b) φ ↔ KPair_d M q a b := by
    simpa only [φ, t₁, t₂, Definitional.Project.Term.eval_bound, env, Fin.cases_zero, Fin.cases_succ] using
      kpair0_sat_l Z.1 (env q a b) (.bound 0) t₁ t₂
  exact (read p x y).symm.trans (moved.trans (read p' x' y'))

/-- 已登记的非空原载荷排除 padding。后继前驱、所属者、施加源和终点
    从原树步读出，所返回的箭头是原 G 的条目。 -/
private theoremₛ js_downstairs_native_active_l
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

/-- 搬运原操作列和其同一短载荷。临界点及以下的点由原档案图固定，
    长度和测度图的像由载荷内的两层有序对确定。 -/
private theoremₛ js_downstairs_native_payload_image_l
    {ω N T b KN U V A B C D R S ρ high high' σ i i' E E' p κ L F : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω KN N T) (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) b N T)
    (loc : It_local_d (kp_pair_l (ZF.modelsKP Z)) ω N T κ L F)
    (mx : Spred_d (kp_pair_l (ZF.modelsKP Z)) C U A R) (my : Spred_d (kp_pair_l (ZF.modelsKP Z)) D V B S)
    (archive : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) C R D S ρ mx.1 my.1)
    (tx : M.TransitiveSet U) (ty : M.TransitiveSet V)
    (archiveCritical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) U ρ high high') (below : M.mem κ high)
    (restriction : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) σ ρ N)
    (stageImage : Rd_entry_d i i' ρ) (movesImage : Rd_entry_d E E' ρ)
    (operation : Rd_entry_d i p E) (payload : It_payload_d p κ L F) :
    ∃ p' L' F', Rd_entry_d i' p' E' ∧ It_payload_d p' κ L' F' ∧
      Rd_entry_d κ κ σ ∧ (∀ x, M.mem x κ → Rd_entry_d x x σ) ∧
      Rd_entry_d L L' σ ∧ Rd_entry_d F F' σ := by
  obtain_dep ⟨_, κN, LN, FN, _⟩ := (it_local_mem_l (kp_pair_l (ZF.modelsKP Z)) ⟨b, mn⟩).mp loc
  have pU := (rd_entry_transitive_l tx (archive.inject.1.input_mem_of_pairMember movesImage)
    operation).2
  obtain_dep ⟨p', _, pp'⟩ := archive.inject.1.2.2 p pU
  have operation' := (js_downstairs_archive_entry_l Z mx my archive tx ty
    stageImage pp' movesImage).mp operation
  obtain_dep ⟨r, pr, rr⟩ := payload
  have rU := (pr.mem_l M tx pU).2
  have coords := rr.mem_l M tx rU
  obtain_dep ⟨r', _, rr'⟩ := archive.inject.1.2.2 r rU
  obtain_dep ⟨L', _, ll'⟩ := archive.inject.1.2.2 L coords.1
  obtain_dep ⟨F', _, ff'⟩ := archive.inject.1.2.2 F coords.2
  have κρ : Rd_entry_d κ κ ρ := archiveCritical.fixed κ below
  have pr' := (js_downstairs_archive_pair_l Z mx my archive tx ty κρ rr' pp').mp pr
  have tag' := (js_downstairs_archive_pair_l Z mx my archive tx ty ll' ff' rr').mp rr
  have κσ := (restriction.2 κ κ).mpr ⟨κN, κρ⟩
  have low x (hx : M.mem x κ) : Rd_entry_d x x σ :=
    (restriction.2 x x).mpr ⟨owner.transitive κ κN x hx,
      archiveCritical.fixed x (archiveCritical.ordinal.transitive κ below x hx)⟩
  exact ⟨p', L', F', operation', ⟨r', pr', tag'⟩, κσ, low,
    (restriction.2 L L').mpr ⟨LN, ll'⟩, (restriction.2 F F').mpr ⟨FN, ff'⟩⟩

/-- 从原分歧登记、档案图和实际后继生产第 119 轮的全部活动输入。
    结果中的两个箭头仍是实际 G 列条目，复制图保留逐原代表的方程。 -/
theoremₛ js_cover_downstairs_native_normal_copy_step_l
    {ω κ κ' KX KY KN KN' X R Y S N T N' T' c d b b' π σ e e'
      a α τ Q G E Applied Degree Nu Lam Drops i s β
      a' α' τ' Q' G' E' Applied' Degree' Nu' Lam' Drops' i' s' β'
      Seq Choice A B bound U V Pred Pred' C C' W W' ρ high high' : M.Domain}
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
    (archiveSource : Spred_d (kp_pair_l (ZF.modelsKP Z)) C U Pred W) (archiveTarget : Spred_d (kp_pair_l (ZF.modelsKP Z)) C' V Pred' W')
    (archive : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) C W C' W' ρ archiveSource.1 archiveTarget.1)
    (transArchive : M.TransitiveSet U) (transArchive' : M.TransitiveSet V)
    (archiveCritical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) U ρ high high') (below : M.mem κ high)
    (restriction : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) σ ρ N)
    (stageImage : Rd_entry_d i i' ρ) (movesImage : Rd_entry_d E E' ρ) :
    ∃ l p L F p' L' F' j j' q q' H Rel0 H' Rel0' k,
      Js_cover_first_disagreement_d A B l ∧
      Rd_entry_d i p E ∧ Rd_entry_d i' p' E' ∧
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
  obtain_dep ⟨j, edge, active⟩ := js_downstairs_native_active_l Z lower lowerStep hs lowerPred
    lowerOwner lowerRoot lowerTarget selected.operation selected.payload
  have loc := active.local_mem_l Z owner.omega owner.transitive mn selected.payload
  obtain_dep ⟨p', L', F', operation', payload', κfixed, low, length, extender⟩ :=
    js_downstairs_native_payload_image_l Z owner mn loc archiveSource archiveTarget archive
      transArchive transArchive' archiveCritical below restriction stageImage movesImage
      selected.operation selected.payload
  obtain_dep ⟨j', edge', active'⟩ := js_downstairs_native_active_l Z upper upperStep hs' upperPred
    upperOwner upperRoot upperTarget operation' payload'
  obtain_dep ⟨q, q', H, Rel0, H', Rel0', k, model, model', arrow, arrow', factor, read, square, wf⟩ :=
    js_cover_downstairs_original_copy_map_l Z parent parent' owner owner' mx my mn mn' root critical
      map κfixed low length extender selected.payload payload' active active'
  exact ⟨l, p, L, F, p', L', F', j, j', q, q', H, Rel0, H', Rel0', k,
    least, selected.operation, operation', selected.payload, payload', edge, edge',
    model, model', arrow, arrow', factor, read, square, wf⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin


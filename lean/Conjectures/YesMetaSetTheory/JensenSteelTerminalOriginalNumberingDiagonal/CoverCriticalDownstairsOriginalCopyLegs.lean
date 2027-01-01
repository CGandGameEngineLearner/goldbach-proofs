import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullReassignment.CoverCriticalDownstairsOriginalOwnerTrace

/-! # Claim 5.23 的原扩张子像与活动后继

MSS 3.16 在上下两棵树中分别编号，并在当前拥有者图下复制所用扩张子。
原测度图的支撑坐标和一次单坐标测度分别确定长度和临界点。
-/


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

include Z in
/-- 同一原测度图的长度由其支撑值确定。一个单坐标支撑的测度包含
    自己的基底，因而同一测度的两种读法给出同一临界点。 -/
private theoremₛ js_downstairs_copy_measure_parameters_l
    {ω κ κ' L L' N F seed : M.Domain}
    (hω : M.IsOmega ω) (seedMem : M.mem seed L)
    (left : Em_source_d ω κ L N F) (right : Em_source_d ω κ' L' N F) :
    κ = κ' ∧ L = L' := by
  obtain_dep ⟨one, ⟨zero, _, successor⟩, oneMem⟩ := hω.exists_ordinalOne_mem
  have zeroMem := successor.predecessor_mem
  have lengthSub {μ ν A B : M.Domain}
      (first : Em_source_d ω μ A N F) (second : Em_source_d ω ν B N F) :
      M.MemberSubset A B := by
    intro x hx
    obtainₛ a, fn, read := ⟪one ↦ x⟫ using (kp_pair_l (ZF.modelsKP Z)) via hx
    obtain_dep ⟨U, edge⟩ := first.total one a oneMem (fn0_of_function_l (ZF.modelsKP Z) fn)
    obtain_dep ⟨_, _, _, support, _, _⟩ := second.measure a U edge
    exact (support.bound_l ((read zero x).mpr ⟨zeroMem, rfl⟩)).2
  have lengthEq := Z.1.eq_of_same_members L L' fun x =>
    ⟨lengthSub left right x, lengthSub right left x⟩
  subst L'
  obtainₛ a, fn, _ := ⟪one ↦ seed⟫ using (kp_pair_l (ZF.modelsKP Z)) via seedMem
  have support := fn0_of_function_l (ZF.modelsKP Z) fn
  obtain_dep ⟨U, edge⟩ := left.total one a oneMem support
  obtain_dep ⟨n, D, _, leftSupport, leftSpace, leftMeasure⟩ := left.measure a U edge
  obtain_dep ⟨m, D', _, rightSupport, rightSpace, rightMeasure⟩ := right.measure a U edge
  have leftArity := leftSupport.domain_eq_l Z.1 support
  have rightArity := rightSupport.domain_eq_l Z.1 support
  subst n m
  have criticalSub {μ ν A B : M.Domain} (sourceSpace : Ep_space_d μ one A)
      (targetSpace : Ep_space_d ν one B) (sub : M.MemberSubset A B) : M.MemberSubset μ ν := by
    intro x hx
    obtainₛ g, fn, read := ⟪one ↦ x⟫ using (kp_pair_l (ZF.modelsKP Z)) via hx
    have inA := (sourceSpace g).mpr (fn0_of_function_l (ZF.modelsKP Z) fn)
    have inB := (targetSpace g).mp (sub g inA)
    exact (inB.bound_l ((read zero x).mpr ⟨zeroMem, rfl⟩)).2
  have compare := criticalSub leftSpace rightSpace (rightMeasure.base.bounds D leftMeasure.base.top)
  have reverse := criticalSub rightSpace leftSpace (leftMeasure.base.bounds D' rightMeasure.base.top)
  exact ⟨Z.1.eq_of_same_members κ κ' (fun x => ⟨compare x, reverse x⟩), rfl⟩

/-- 从实际拥有者腿对原扩张子图的取值恢复整个载荷的像。上方活动行
    的原临界点和长度由其测度图读出。 -/
private theoremₛ js_downstairs_copy_payload_from_extender_l
    {ω κ upperK L L' N T N' T' b b' σ F F' p p' KN KN' : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω KN N T) (owner' : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω KN' N' T')
    (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) b N T) (mn' : Smem_d (kp_pair_l (ZF.modelsKP Z)) b' N' T')
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b b' N N' σ) (fixed : Rd_entry_d κ κ σ)
    (loc : It_local_d (kp_pair_l (ZF.modelsKP Z)) ω N T κ L F) (loc' : It_local_d (kp_pair_l (ZF.modelsKP Z)) ω N' T' upperK L' F')
    (extender : Rd_entry_d F F' σ)
    (payload : It_payload_d p κ L F) (payload' : It_payload_d p' upperK L' F') :
    κ = upperK ∧ Rd_entry_d L L' σ ∧ Rd_entry_d p p' σ := by
  obtain_dep ⟨_, κN, LN, FN, _⟩ := (it_local_mem_l (kp_pair_l (ZF.modelsKP Z)) owner.code).mp loc
  obtain_dep ⟨imageL, _, length⟩ := map.1.1.2.2 L LN
  have omega := map.omega_l (kp_pair_l (ZF.modelsKP Z)) Z owner.omega owner.transitive owner'.transitive mn mn' owner.omega_mem
  have image := loc.map_l Z owner.omega mn.1 mn'.1 map omega fixed length extender
  have seedMem : M.mem κ imageL := by
    obtain_dep ⟨_, _, _, _, short⟩ := (it_local_mem_l (kp_pair_l (ZF.modelsKP Z)) owner'.code).mp image
    simp only [ex_short_m, ex_pre_m, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff] at short
    exact short.1.2.2.2.2.1
  have imageFamily := image.measures_l Z owner'.omega (owner'.read_source_l Z) owner'.code owner'.theory
    (js_phalanx_owner_finite_powers_l Z owner' image)
  have upperFamily := loc'.measures_l Z owner'.omega (owner'.read_source_l Z) owner'.code owner'.theory
    (js_phalanx_owner_finite_powers_l Z owner' loc')
  obtain ⟨pointEq, lengthEq⟩ :=
    js_downstairs_copy_measure_parameters_l Z owner'.omega seedMem imageFamily upperFamily
  subst upperK imageL
  obtain_dep ⟨r, outer, inner⟩ := payload
  obtain_dep ⟨r', outer', inner'⟩ := payload'
  have algebra := owner.algebra_l (ZF.modelsKP Z)
  obtain_dep ⟨a, aN, ar⟩ := algebra.kpair_l LN FN
  have rN : M.mem r N := kpair_unique_l M Z.1 ar inner ▸ aN
  obtain_dep ⟨q, qN, qp⟩ := algebra.kpair_l κN rN
  have pN : M.mem p N := kpair_unique_l M Z.1 qp outer ▸ qN
  obtain_dep ⟨v, _, rv⟩ := map.1.1.2.2 r rN
  obtain_dep ⟨w, _, pw⟩ := map.1.1.2.2 p pN
  have innerImage :=
    (map.kpair_l Z owner.omega owner.transitive owner'.transitive mn mn' rv length extender).mp inner
  have rv' : Rd_entry_d r r' σ := kpair_unique_l M Z.1 innerImage inner' ▸ rv
  have outerImage :=
    (map.kpair_l Z owner.omega owner.transitive owner'.transitive mn mn' pw fixed rv').mp outer
  exact ⟨rfl, length, kpair_unique_l M Z.1 outerImage outer' ▸ pw⟩

private theoremₛ js_downstairs_copy_active_row_l
    {ω a α T Q G E Applied Degree Nu Lam Drops i s β b c e p κ L F : M.Domain}
    (rows : Js_phalanx_tables_d Z a α T Q G E Applied Degree Nu Lam Drops)
    (step : It_step_d Z ω T Q G E i s) (hs : M.mem s α) (chosenPred : It_pred_d T β s)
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

/-- 在两棵已给定原树的对应后继，最小分歧指定下方操作。上方操作列在其
    自己的节点编号下提供实际扩张子像。由拥有者原腿恢复完整载荷的像，
    并对两条实际活动箭头构造逐代表复制图。 -/
theoremₛ js_cover_downstairs_native_normal_copy_from_extender_row_l
    {ω κ κ' KX KY KN KN' X R Y S N T N' T' c d b b' π σ e e'
      a α τ Q G E Applied Degree Nu Lam Drops i s β
      a' α' τ' Q' G' E' Applied' Degree' Nu' Lam' Drops' i' s' β'
      Seq Choice A B bound C C' U V ρ high high'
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
    (tail : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω C C' U V ρ)
    (archiveCritical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) U ρ high high') (below : M.mem κ high)
    (copiedGraph : ∀ l p L F, Js_cover_first_disagreement_d A B l →
      Js_cover_indexed_move_d ω Q E Nu Seq Choice i A p κ L l F →
      ∃ p' upperK L' F', Rd_entry_d i' p' E' ∧ It_payload_d p' upperK L' F' ∧ Rd_entry_d F F' σ) :
    M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) σ ρ N ∧
      ∃ l p L F p' L' F' j j' q q' H₀ Rel0 H₀' Rel0' k,
        Js_cover_first_disagreement_d A B l ∧
        Rd_entry_d i p E ∧ Rd_entry_d i' p' E' ∧ Rd_entry_d p p' ρ ∧
        It_payload_d p κ L F ∧ It_payload_d p' κ L' F' ∧
        Rd_entry_d L L' σ ∧ Rd_entry_d F F' σ ∧
        It_map_d G β s j ∧ It_map_d G' β' s' j' ∧
        Smdl_d (kp_pair_l (ZF.modelsKP Z)) e H₀ Rel0 ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) e' H₀' Rel0' ∧
        Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c e X H₀ j ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω d e' Y H₀' j' ∧
        Smap_d (kp_pair_l (ZF.modelsKP Z)) ω e e' H₀ H₀' k ∧
        (∀ D D', Rd_entry_d D D' k ↔ M.mem D H₀ ∧
          ∃ h f, Ep_repr_d q h f D ∧ Js_early_root_value_d ω κ L X Y π σ q' h f D') ∧
        (∀ x x' D D', Rd_entry_d x x' π → Rd_entry_d x D j → Rd_entry_d x' D' j' →
          Rd_entry_d D D' k) ∧ (Wf_rel_d H₀' Rel0' → Wf_rel_d H₀ Rel0) := by
  obtain ⟨map, restrict⟩ := js_cover_downstairs_original_owner_trace_l Z
    copy cutInSpan archiveInSpan ownerCopy archiveCopy leftModelRow rightModelRow mn.1 mn'.1
    leftCut rightCut upperMaps leftGraph rightGraph leftFixed rightFixed tail
  obtain_dep ⟨l, lb, least⟩ := js_cover_first_disagreement_l Z boundOrdinal candidate
  obtain_dep ⟨p, L, F, selected⟩ := selection l lb least
  obtain_dep ⟨p', upperK, L', F', moved, payload', extender⟩ := copiedGraph l p L F least selected
  obtain_dep ⟨j, edge, active⟩ := js_downstairs_copy_active_row_l Z lower lowerStep hs lowerPred
    lowerOwner lowerRoot lowerTarget selected.operation selected.payload
  obtain_dep ⟨j', edge', active'⟩ := js_downstairs_copy_active_row_l Z upper upperStep hs' upperPred
    upperOwner upperRoot upperTarget moved payload'
  have loc := active.local_mem_l Z owner.omega owner.transitive mn selected.payload
  have loc' := active'.local_mem_l Z owner'.omega owner'.transitive mn' payload'
  obtain_dep ⟨_, κN, _, _, _⟩ := (it_local_mem_l (kp_pair_l (ZF.modelsKP Z)) owner.code).mp loc
  have fixed := (restrict.2 κ κ).mpr ⟨κN, archiveCritical.fixed κ below⟩
  have low x (hx : M.mem x κ) : Rd_entry_d x x σ :=
    (restrict.2 x x).mpr ⟨owner.transitive κ κN x hx,
      archiveCritical.fixed x (archiveCritical.ordinal.transitive κ below x hx)⟩
  obtain ⟨sameCritical, length, operationImage⟩ := js_downstairs_copy_payload_from_extender_l Z
    owner owner' mn mn' map fixed loc loc' extender selected.payload payload'
  subst upperK
  obtain_dep ⟨q, q', H₀, Rel0, H₀', Rel0', k, model, model', arrow, arrow', factor, read, square, wf⟩ :=
    js_cover_downstairs_original_copy_map_l Z parent parent' owner owner' mx my mn mn' root critical
      map fixed low length extender selected.payload payload' active active'
  exact ⟨restrict, l, p, L, F, p', L', F', j, j', q, q', H₀, Rel0, H₀', Rel0', k,
    least, selected.operation, moved, ((restrict.2 p p').mp operationImage).2, selected.payload, payload',
    length, extender, edge, edge', model, model', arrow, arrow', factor, read, square, wf⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin


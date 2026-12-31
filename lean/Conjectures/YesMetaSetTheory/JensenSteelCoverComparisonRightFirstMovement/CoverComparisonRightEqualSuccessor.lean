import Conjectures.YesMetaSetTheory.JensenSteelCoverComparisonRightFirstMovement.CoverComparisonExclusion

/-! # 由同一临界点的可定义性定位右扩张子

Jensen–Steel 5.6 的后继基数等号情形。左侧首个活动行给出终点临界点，
共同低层包含该点以下的序数。右侧终点图若固定该点，会通过厚壳搬运
可定义性。由实际首动及原交换表恢复右扩张子，供旧根排除使用。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

private theoremₛ js_cover_critical_members_in_lower_layer_l
    {ω κ K X R C : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω κ K X R)
    (trans : M.TransitiveSet C)
    (sub : ∀ n D, M.mem n ω → Ep_space_d κ n D → M.MemberSubset D C) :
    M.MemberSubset κ C := by
  obtain_dep ⟨n, ⟨o, _, succ⟩, hn⟩ := source.omega.exists_ordinalOne_mem
  obtain_dep ⟨D, _, space⟩ := source.space_l (ZFC.models_zf_l V) hn
  intro x hx
  obtainₛ a, fn, graph := ⟪n ↦ x⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) via hx
  have aC := sub n D hn space a ((space a).mpr (fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l V)) fn))
  exact (rd_entry_transitive_l trans aC ((graph o x).mpr ⟨succ.predecessor_mem, rfl⟩)).2

private theoremₛ js_cover_old_root_terminal_critical_l
    {ω a β T Q G E A K N L D r t f s i p e h c X R d Y S μ ℓ F C : M.Domain}
    (start : Js_cover_branch_start_d a β T G E r t s i p e h)
    (tree : Js_phalanx_tables_d (ZFC.models_zf_l V) a β T Q G E A K N L D)
    (maps : Js_phalanx_actual_maps_d (ZFC.models_zf_l V) ω a T Q G D)
    (step : It_step_d (ZFC.models_zf_l V) ω T Q G E i s)
    (sources : ∀ v b, Rd_entry_d v b Q → It_source_d (ZFC.models_zf_l V) ω b)
    (literal : ∀ v b, Rd_entry_d v b Q → It_mem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) b)
    (rootRow : Rd_entry_d r c Q) (root : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R)
    (tipRow : Rd_entry_d t d Q) (target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) d Y S) (ty : M.TransitiveSet Y)
    (terminal : It_map_d G r t f) (payload : It_payload_d p μ ℓ F)
    (trans : M.TransitiveSet C)
    (sub : ∀ n D, M.mem n ω → Ep_space_d μ n D → M.MemberSubset D C)
    (fixed : ∀ x, M.mem x C → Rd_entry_d x x f) :
    ∃ y, M.TransitiveSet X ∧ M.MemberSubset μ C ∧ Wd_crit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X f μ y := by
  obtain_dep ⟨k, u, a₀, b, e₀, p₀, pred, ownerRow, parentRow, stageRow, arrow, move, kind⟩ := step
  have eqPred := pred.unique_l (ZFC.models_zf_l V) tree.order start.predecessor start.node
  subst k
  have eqOperation := tree.moves.2 i p₀ p move start.operation
  have eqParent := tree.models.2 r a₀ c parentRow rootRow
  have eqArrow := js_phalanx_sparse_map_unique_l (ZFC.models_zf_l V) tree.maps arrow start.first_map
  subst p₀ a₀ e₀
  have active : It_active_d (ZFC.models_zf_l V) ω u c b e p := by
    rcases kind with ⟨empty, _, _, _⟩ | act
    · obtain_dep ⟨_, pair, _⟩ := payload
      obtain_dep ⟨q, _, _, _, read⟩ := pair
      exact (empty q ((read q).mpr (Or.inl rfl))).elim
    · exact act
  obtain_dep ⟨O, U, _, ownerModel, owner⟩ := (sources i u ownerRow).mem_l (ZFC.models_zf_l V) (literal i u ownerRow)
  obtain_dep ⟨X₀, R₀, _, rootModel, parent⟩ := (sources r c rootRow).mem_l (ZFC.models_zf_l V) (literal r c rootRow)
  obtain ⟨sameX, sameR⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) rootModel.1 root.1
  subst X₀ R₀
  obtain_dep ⟨B, P, middle, tB⟩ := literal s b stageRow
  obtain_dep ⟨loc, agree, ultra⟩ := active.read_l (ZFC.models_zf_l V) owner parent ownerModel root middle tB payload
  have ord := loc.ordinals_l (ZF.modelsKP (ZFC.models_zf_l V)) owner.transitive owner.code
  obtain_dep ⟨_, μO, _, _, pre⟩ := (it_local_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) owner.code).mp loc
  simp only [ex_short_m, ex_pre_m, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff] at pre
  have μℓ : M.mem μ ℓ := pre.1.2.2.2.2.1
  obtain_dep ⟨_, ownerμ⟩ := owner.rebase_l μO (ord.1.transitive ω pre.1.2.2.1)
    (sc_ordinal_small_l (ZFC.models_zf_l V) owner.omega owner.transitive ownerModel owner.theory μO ord.1)
  obtain_dep ⟨_, source⟩ := agree.subset_l.alphabet_l (ZFC.models_zf_l V) ownerμ parent ord.1
  have reverse : Ea_agree_d ω μ X O := fun n D A hn sp sub => (agree n D A hn sp sub).symm
  have powers := js_phalanx_owner_finite_powers_l (ZFC.models_zf_l V) owner loc
  have family := (loc.measures_l (ZFC.models_zf_l V) owner.omega (ownerμ.read_source_l (ZFC.models_zf_l V)) ownerμ.code ownerμ.theory powers).transfer_l agree
  have first := ultra.elementary_l (ZFC.models_zf_l V) root.1 middle.1
  obtain_dep ⟨v, vB, μv⟩ := first.1.1.2.2 μ source.cardinal_mem
  have crit := ultra.critical_l (ZFC.models_zf_l V) source family ownerμ reverse loc μℓ root middle μv
  have μInV : M.mem μ v :=
    Structure.IsOrdinal.mem_of_properSubset (ZFC.models_zf_l V).1 crit.ordinal crit.ordinal_image
      ⟨first.ordinal_le_l (ZFC.models_zf_l V) maps.omega source.transitive tB root middle μv crit.ordinal,
        fun eq => crit.moved ((ZFC.models_zf_l V).1.eq_of_same_members μ v eq)⟩ (KP.difference_exists_d (ZF.modelsKP (ZFC.models_zf_l V)) μ v)
  have tail := maps.typed s t h b B P d Y S start.tail_map stageRow tipRow middle.1 target.1
  obtain_dep ⟨y, _, vy⟩ := tail.1.1.2.2 v vB
  have μInY := (tail.ordinal_le_l (ZFC.models_zf_l V) maps.omega tB ty middle target vy crit.ordinal_image) μ μInV
  have μy := maps.commute r s t e h f start.first_map start.tail_map terminal μ v y μv vy
  have lower := js_cover_critical_members_in_lower_layer_l V source trans sub
  exact ⟨y, source.transitive, lower,
    ⟨crit.ordinal, crit.source, tail.ordinal_l (ZFC.models_zf_l V) maps.omega tB ty middle target vy crit.ordinal_image,
      μy, fun eq => KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) μ (eq.symm ▸ μInY), fun x hx => fixed x (lower x hx)⟩⟩

/-- 从等号分支的源可定义性、厚壳和右原交换行导出右侧实际载荷。
    两侧分歧和共同长度以下的尾图固定性继续由原比较数据提供。 -/
theoremₛ js_cover_comparison_exclude_old_root_from_definability_l
    {ω a β T Q G E A Degrees N L D r t f a' β' T' Q' G' E' A' Degrees' N' L' D' r' t' g
      c X R d Y S cut Γ C labels keys eval tuples targetKeys targetEval
      ordinalPart δ θ τ sourceAllowed targetAllowed thickSeed sourceThick targetThick : M.Domain}
    (leftTree : Js_phalanx_tables_d (ZFC.models_zf_l V) a β T Q G E A Degrees N L D)
    (rightTree : Js_phalanx_tables_d (ZFC.models_zf_l V) a' β' T' Q' G' E' A' Degrees' N' L' D')
    (leftMaps : Js_phalanx_actual_maps_d (ZFC.models_zf_l V) ω a T Q G D)
    (rightMaps : Js_phalanx_actual_maps_d (ZFC.models_zf_l V) ω a' T' Q' G' D')
    (leftSteps : ∀ i s, M.mem s β → M.mem a s → M.SuccessorOf s i → It_step_d (ZFC.models_zf_l V) ω T Q G E i s)
    (rightSteps : ∀ i s, M.mem s β' → M.mem a' s → M.SuccessorOf s i → It_step_d (ZFC.models_zf_l V) ω T' Q' G' E' i s)
    (rightLimits : ∀ s, M.mem s β' → M.mem a' s → M.IsLimitOrdinal s → It_limit_d T' Q' G' s)
    (leftSources : ∀ h v, Rd_entry_d h v Q → It_source_d (ZFC.models_zf_l V) ω v)
    (rightSources : ∀ h v, Rd_entry_d h v Q' → It_source_d (ZFC.models_zf_l V) ω v)
    (leftLiteral : ∀ h v, Rd_entry_d h v Q → It_mem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) v)
    (rightLiteral : ∀ h v, Rd_entry_d h v Q' → It_mem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) v)
    (leftRoot : M.mem r a ∨ r = a) (rightRoot : M.mem r' a' ∨ r' = a')
    (leftAfter : M.mem a t) (rightAfter : M.mem a' t')
    (leftRootRow : Rd_entry_d r c Q) (rightRootRow : Rd_entry_d r' c Q')
    (leftTargetRow : Rd_entry_d t d Q) (rightTargetRow : Rd_entry_d t' d Q')
    (rootModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R) (targetModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) d Y S) (targetTrans : M.TransitiveSet Y)
    (leftTerminal : It_map_d G r t f) (rightTerminal : It_map_d G' r' t' g)
    (leftFirst : Js_first_exchange_d T E N) (rightFirst : Js_first_exchange_d T' E' N')
    (oldExchange : M.mem r a → ∀ ν, Rd_entry_d r ν N → M.MemberSubset ν cut)
    (rightExchange : ∀ κ ν, Rd_entry_d r ν N → M.mem κ ν →
      ∃ ν', Rd_entry_d r' ν' N' ∧ M.mem κ ν')
    (sourceGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) eval keys X)
    (targetGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) targetEval targetKeys Y)
    (tupleSpace : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X tuples) (tableDomain : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) keys labels tuples)
    (leftRows : Js_hull_rows_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X Y labels eval targetEval f)
    (rightRows : Js_hull_rows_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X Y labels eval targetEval g)
    (common : ∀ y, M.mem y Γ → (∃ x, Rd_entry_d x y f) ∧ (∃ x, Rd_entry_d x y g))
    (lowerTrans : M.TransitiveSet C)
    (leftFixed : ∀ x, M.mem x C → Rd_entry_d x x f)
    (rightFixed : ∀ x, M.mem x C → Rd_entry_d x x g)
    (ordinalMap : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ordinalPart δ θ)
    (agrees : ∀ x y, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x y ordinalPart → Rd_entry_d x y f)
    (targetSpec : ∀ B, M.mem B targetThick ↔ Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Y θ τ targetAllowed B)
    (strong : Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) δ τ sourceAllowed thickSeed)
    (continuous : ∀ x y, M.mem x thickSeed → M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ x → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x y ordinalPart →
      ∀ z, M.mem z y → ∃ v w, M.mem v x ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) v w ordinalPart ∧ M.mem z w)
    (allowed : ∀ x y, M.mem x thickSeed → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x y ordinalPart → M.mem y targetAllowed)
    (sourceSeeds : ∀ B, M.mem B sourceThick → M.MemberSubset B X)
    (refineRightSeed : ∀ B, M.mem B targetThick →
      ∃ A B', M.mem A sourceThick ∧ M.MemberSubset B' B ∧ Ev_image_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) g A B')
    (definable : ∀ {s i p e h κ ℓ F}, Js_cover_branch_start_d a β T G E r t s i p e h →
      It_payload_d p κ ℓ F → M.mem κ cut → Js_weasel_def_at_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X labels eval sourceThick κ)
    (separate : ∀ {s i p e h s' i' p' e' h' κ ℓ ℓ' F F'}, M.mem r a →
      Js_cover_branch_start_d a β T G E r t s i p e h →
      Js_cover_branch_start_d a' β' T' G' E' r' t' s' i' p' e' h' →
      It_payload_d p κ ℓ F → It_payload_d p' κ ℓ' F' →
      ((ℓ = ℓ' ∧ p ≠ p') ∨ ∃ v U W, Rd_entry_d v U F ∧ Rd_entry_d v W F' ∧ U ≠ W) ∧
      ∀ η, (η = ℓ ∨ η = ℓ') → M.MemberSubset η ℓ → M.MemberSubset η ℓ' →
        ∀ x, M.mem x η → Rd_entry_d x x h ∧ Rd_entry_d x x h')
    (cover : ∀ {s i p e h κ ℓ F}, Js_cover_branch_start_d a β T G E r t s i p e h →
      It_payload_d p κ ℓ F → M.mem κ cut →
      ∀ n D, M.mem n ω → Ep_space_d κ n D → M.MemberSubset D C ∧
        ∀ A H, (∀ x, M.mem x A ↔ ∃ y, (M.mem y Γ ∨ M.mem y C) ∧ Rd_entry_d x y f) →
          Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X labels eval A H → ∃ P collapse, M.TransitiveSet P ∧ Mc_iso_d H P collapse ∧
            ∀ B, M.mem B X → M.MemberSubset B D → M.mem B P) : r = a := by
  refine js_cover_comparison_exclude_old_root_from_activity_l V leftTree rightTree leftMaps rightMaps
    leftSteps rightSteps leftSources rightSources leftLiteral rightLiteral leftRoot rightRoot
    leftAfter rightAfter leftRootRow rightRootRow leftTargetRow rightTargetRow rootModel targetModel
    targetTrans leftTerminal rightTerminal leftFirst oldExchange sourceGraph targetGraph tupleSpace tableDomain
    leftRows rightRows common lowerTrans leftFixed rightFixed ?_ cover
  intro s i p e h s' i' p' e' h' μ ℓ F ν oldRoot leftStart rightStart payload νRow μν μCut
  have leftStep := leftSteps i s leftStart.node leftStart.after_roots leftStart.successor
  obtain_dep ⟨y, tX, low, leftCritical⟩ := js_cover_old_root_terminal_critical_l V leftStart
    leftTree leftMaps leftStep leftSources leftLiteral leftRootRow rootModel leftTargetRow targetModel
    targetTrans leftTerminal payload lowerTrans (fun n D hn sp => (cover leftStart payload μCut n D hn sp).1)
    leftFixed
  have left := leftMaps.typed r t f c X R d Y S leftTerminal leftRootRow leftTargetRow rootModel.1 targetModel.1
  have right := rightMaps.typed r' t' g c X R d Y S rightTerminal rightRootRow rightTargetRow rootModel.1 targetModel.1
  have moved := js_cover_comparison_must_move_l (ZFC.models_zf_l V) leftMaps.omega tX rootModel targetModel ordinalMap left right
    agrees targetSpec strong continuous allowed sourceSeeds refineRightSeed sourceGraph targetGraph tupleSpace
    tableDomain leftRows rightRows leftCritical (definable leftStart payload μCut)
  obtain_dep ⟨z, _, μz⟩ := right.1.1.2.2 μ leftCritical.source
  have rightCritical : Wd_crit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X g μ z :=
    ⟨leftCritical.ordinal, leftCritical.source,
      right.ordinal_l (ZFC.models_zf_l V) rightMaps.omega tX targetTrans rootModel targetModel μz leftCritical.ordinal,
      μz, fun eq => moved (eq.symm ▸ μz), fun x hx => rightFixed x (low x hx)⟩
  obtain_dep ⟨ν', rightRow, μν'⟩ := rightExchange μ ν νRow μν
  obtain_dep ⟨ℓ', F', _, _, _, _, _, payload', _⟩ := rightStart.payload_at_terminal_critical_l (ZFC.models_zf_l V) rightTree
    rightMaps rightSteps rightLimits rightSources rightLiteral rightRoot rightTerminal rightRootRow rootModel
    tX rightTargetRow targetModel targetTrans rightCritical rightFirst rightRow μν'
  obtain ⟨different, fixed⟩ := separate oldRoot leftStart rightStart payload payload'
  exact ⟨ℓ', F', payload', different, fixed⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

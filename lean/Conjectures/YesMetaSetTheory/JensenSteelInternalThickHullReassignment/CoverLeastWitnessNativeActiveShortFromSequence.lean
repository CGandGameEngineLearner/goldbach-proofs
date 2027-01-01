import Conjectures.YesMetaSetTheory.JensenSteelCollapsingThickHullEqualsDef.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessLimitCoreNativeActiveTerminal

/-! # Claim 5.4 的极限序列行与原入腿上的短扩张子 -/


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking

universe u
variable {M : Structure.{u}}

section OriginalLeg

variable (Z : M.Models ZF)

private theoremₛ js_cover_active_support_cut_image_l
    {ω c d X R Y S j ν₀ ν H₀ H F₀ F : M.Domain}
    (omega : M.IsOmega ω) (trans₀ : M.TransitiveSet X) (trans : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y j) (fixed : Rd_entry_d ω ω j)
    (length : Rd_entry_d ν₀ ν j) (full : Rd_entry_d H₀ H j) (short : Rd_entry_d F₀ F j)
    (cut : Momega_support_cut_d ω ν₀ H₀ F₀) : Momega_support_cut_d ω ν H F := by
  let env (ν H F : M.Domain) : Env M 4 :=
    ⟨Fin.cases ω (Fin.cases ν (Fin.cases H (fun _ => F))), fun _ => ω⟩
  let φ := momega_support_cut_m (.bound 0 : Term 4) (.bound 1) (.bound 2) (.bound 3)
  have read (ν H F : M.Domain) : Formula.satisfies (env ν H F) φ ↔
      Momega_support_cut_d ω ν H F := momega_support_cut_sat_l Z.1 ..
  have delta : φ.IsDelta0 :=
    .conj (.atom ..) (.forallMem _ (.iff (.mem ..)
      (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
        (.conj (kpair0_delta_l ..) (.existsMem _ (fn0_delta_l ..)))))))))
  have image := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z omega trans₀ trans source target map φ
    (momega_support_cut_m_freeClosed _ _ _ _ rfl rfl rfl rfl) delta
    (env ν₀ H₀ F₀) (env ν H F) (Fin.cases fixed (Fin.cases length (Fin.cases full (fun _ => short))))
  exact (read ν H F).mp (image.mp ((read ν₀ H₀ F₀).mpr cut))

/-- 原操作列和选行列在同一旧阶段命中末行及给定短支撑的原像时，
    原活动步的局部性与正常支撑证书沿实际入腿进入末模型。
    完成图的原像由末行的两个有序对读出。 -/
theoremₛ js_least_witness_native_active_short_of_original_leg_l
    {ω c₀ α s T Q G E L predicates oldSelected i j r₀ ν₀ d X R K r l κ H ν : M.Domain}
    (tree : It_pnice_d Z ω c₀ α T Q G E L)
    (top : Rd_entry_d s d Q) (topMem : Smem_d (kp_pair_l (ZF.modelsKP Z)) d X R)
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R)
    (oldIndexed : Steel_indexed_moves_d Z ω Q E predicates oldSelected)
    (oldChoice : Rd_entry_d i r₀ oldSelected) (oldLength : Rd_entry_d i ν₀ L)
    (incoming : It_map_d G i s j)
    (rowImage : Rd_entry_d r₀ r j) (lengthImage : Rd_entry_d ν₀ ν j)
    (row : Rd_triple_d r l κ H) (strict : M.mem ν l) :
    M.IsOrdinal l ∧ ∃ F, M.mem F X ∧ Momega_support_cut_d ω ν H F ∧
      It_local_d (kp_pair_l (ZF.modelsKP Z)) ω X R κ ν F ∧ Ex_strength_d (kp_pair_l (ZF.modelsKP Z)) ω κ ν X F ∧
      Sc_inaccessible_d ω X ν := by
  obtain_dep ⟨q, point, graph, move, payload⟩ := (tree.levels i ν₀).mp oldLength
  obtain_dep ⟨l₀, original⟩ := oldIndexed.total i q point ν₀ graph move payload
  have ol₀ : M.IsOrdinal l₀ := by
    obtain_dep ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ordinal, _⟩ := original
    exact ordinal
  obtain_dep ⟨_, _, c, _, _, _, p, κ₀, ρ, F₀, _, selected, H₀,
    _, _, _, cRow, _, _, _, moved, oldPayload, active, _, picked, _, oldTag, rule⟩ :=
    original.original_step_l Z tree.tree.toIt_tree_core_d
  have sameRow := oldIndexed.row_function.2 i selected r₀ picked oldChoice
  have sameLength := tree.function.2 i ρ ν₀ ((tree.levels i ρ).mpr ⟨p, κ₀, F₀, moved, oldPayload⟩) oldLength
  subst selected ρ
  obtain_dep ⟨c', X₀, R₀, cRow', oldMem, oldTrans, strength₀, inacc₀⟩ :=
    tree.exactness i p κ₀ ν₀ F₀ moved oldPayload
  have sameOwner := tree.tree.diagram.model_function.2 i c' c cRow' cRow
  subst c'
  have omega := tree.tree.omega
  have map := tree.tree.diagram.elementary i s j c X₀ R₀ d X R
    incoming cRow top oldMem.1 topMem.1
  obtain_dep ⟨tag, inner, outer⟩ := row
  obtain_dep ⟨l₁, tag₀, _, _, outer₀, ll, tt⟩ :=
    map.kpair_preimage_l Z omega oldTrans owner.transitive oldMem topMem rowImage outer
  obtain_dep ⟨κ₁, H₁, _, _, inner₀, kk, hh⟩ :=
    map.kpair_preimage_l Z omega oldTrans owner.transitive oldMem topMem tt inner
  have preimage : Rd_triple_d r₀ l₁ κ₁ H₁ := ⟨tag₀, inner₀, outer₀⟩
  obtain ⟨sameIndex, sameCritical, sameFull⟩ := preimage.unique_l oldTag
  subst l₁ κ₁ H₁
  have strict₀ : M.mem ν₀ l₀ := (map.member_l (kp_pair_l (ZF.modelsKP Z)) Z omega oldMem topMem lengthImage ll).mpr strict
  have read₀ := (rule.resolve_left (fun h => KP.mem_irrefl_d (ZF.modelsKP Z) l₀ (h.1 ▸ strict₀))).2
  have locality₀ := active.local_mem_l Z omega oldTrans oldMem oldPayload
  obtain_dep ⟨Y₀, S₀, _, literal₀, source₀⟩ :=
    (tree.tree.sources i c cRow).mem_l Z ⟨X₀, R₀, oldMem, oldTrans⟩
  obtain ⟨sameCarrier, sameRelation⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) literal₀.1 oldMem.1
  subst Y₀ S₀
  have graph₀ := locality₀.function_l Z oldTrans (source₀.algebra_l (ZF.modelsKP Z)).pair ⟨c, oldMem⟩
  have cut₀ : Momega_support_cut_d ω ν₀ H₀ F₀ :=
    Momega_support_cut_d.of_entries_l Z.1 graph₀.1 read₀
  have owned₀ := locality₀
  obtain_dep ⟨omega₀, _, _, f₀, _⟩ := owned₀
  obtain_dep ⟨F, owned, ff⟩ := map.1.1.2.2 F₀ f₀
  have fixed := map.omega_l (kp_pair_l (ZF.modelsKP Z)) Z omega oldTrans owner.transitive oldMem topMem omega₀
  have cut := js_cover_active_support_cut_image_l Z omega oldTrans owner.transitive
    oldMem topMem map fixed lengthImage hh ff cut₀
  have locality := locality₀.map_l Z omega oldMem.1 topMem.1 map fixed kk lengthImage ff
  have strength := strength₀.map_l Z omega oldTrans owner.transitive oldMem topMem map
    owner.theory kk lengthImage ff
  have inacc := inacc₀.map_l Z omega oldTrans owner.transitive oldMem topMem map lengthImage
  exact ⟨map.ordinal_l Z omega oldTrans owner.transitive oldMem topMem ll ol₀,
    F, owned, cut, locality, strength, inacc⟩

end OriginalLeg

section Successor

variable (CM : M.Models ZFC)

/-- 原入腿上的短图成为同一完成行的实际载荷。添加正常后继后，
    原谓词行与新选行共同核对其 Jensen 索引。 -/
theoremₛ js_least_witness_active_top_actual_successor_of_original_leg_l
    {ω c₀ α s T Q G E L k d c X R Y S K K' : M.Domain}
    {predicates A r l κ H ν B η i j₀ r₀ ν₀ oldSelected : M.Domain}
    (tree : It_pnice_d (ZFC.models_zf_l CM) ω c₀ α T Q G E L)
    (succ : M.SuccessorOf α s) (limit : M.IsLimitOrdinal s)
    (top : Rd_entry_d s d Q) (parentRow : Rd_entry_d k c Q)
    (topMem : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) d X R) (parentMem : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) c Y S)
    (owner : Ic_model_d (ZFC.models_zf_l CM) ω κ K X R) (parent : Ic_model_d (ZFC.models_zf_l CM) ω κ K' Y S)
    (predicate : Rd_entry_d s A predicates)
    (owned : M.mem r A) (row : Rd_triple_d r l κ H) (strict : M.mem ν l)
    (oldIndexed : Steel_indexed_moves_d (ZFC.models_zf_l CM) ω Q E predicates oldSelected)
    (oldChoice : Rd_entry_d i r₀ oldSelected) (oldLength : Rd_entry_d i ν₀ L)
    (incoming : It_map_d G i s j₀)
    (rowImage : Rd_entry_d r₀ r j₀) (lengthImage : Rd_entry_d ν₀ ν j₀)
    (hBX : M.mem B X) (commonX : Vr_d X η B)
    (hBY : M.mem B Y) (commonY : Vr_d Y η B)
    (commonLimit : M.IsLimitOrdinal η) (hκB : M.mem κ B)
    (above : ∀ i ρ, Rd_entry_d i ρ L → M.mem ρ ν) :
    ∃ F β U Q' G' E' L' b j p selected,
      M.mem F X ∧ Momega_support_cut_d ω ν H F ∧
      It_pnice_d (ZFC.models_zf_l CM) ω c₀ β U Q' G' E' L' ∧
      It_extension_d α s k T Q G E β U Q' G' E' ∧
      It_limit_d U Q' G' s ∧ It_pred_d U k α ∧
      Rd_entry_d s d Q' ∧ Rd_entry_d k c Q' ∧ Rd_entry_d α b Q' ∧
      It_map_d G' k α j ∧ Rd_entry_d s p E' ∧ Rd_entry_d s ν L' ∧
      It_payload_d p κ ν F ∧ It_ultra_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω κ ν F c b j ∧
      It_step_d (ZFC.models_zf_l CM) ω U Q' G' E' s α ∧
      M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) selected ∧ Rd_entry_d s r selected ∧
      Steel_indexed_application_d ω Q' E' predicates selected s l := by
  obtain_dep ⟨ol, F, ownedF, cut, locality, strength, inacc⟩ :=
    js_least_witness_native_active_short_of_original_leg_l (ZFC.models_zf_l CM) tree top topMem owner.source
      oldIndexed oldChoice oldLength incoming rowImage lengthImage row strict
  have agree : Ea_agree_d ω κ Y X :=
    js_least_witness_common_rank_finite_agreement_l (ZFC.models_zf_l CM) parent.source owner.source
      hBY commonY hBX commonX commonLimit hκB
  obtain_dep ⟨b, j, p, _, _, application, _, targetSource⟩ :=
    js_least_witness_limit_native_active_application_from_models_l CM
      topMem parentMem owner parent agree locality strength inacc
  obtain_dep ⟨β, U, Q', G', E', L', next, extension, target, edge, moved, support⟩ :=
    it_pnice_apply_l (ZFC.models_zf_l CM) tree succ top parentRow topMem owner.source.transitive
      application.payload application.active targetSource strength inacc above
  have kα : M.mem k α := (tree.tree.diagram.model_domain k).mpr ⟨c, parentRow⟩
  have kNe : k ≠ α := fun h => KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l CM)) α (h ▸ kα)
  have oldPreds (i : M.Domain) : Rd_entry_d i k U ↔ Rd_entry_d i k T :=
    (extension.2.1 i k).trans
      ⟨fun h => h.elim id (fun h => (kNe h.1).elim), Or.inl⟩
  have pred : It_pred_d U k α := by
    refine ⟨kα, fun i => (extension.2.1 i α).trans ?_⟩
    refine ⟨?_, fun h => Or.inr ⟨rfl, h.imp_right (oldPreds i).mp⟩⟩
    rintro (old | ⟨_, current⟩)
    · exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l CM)) α (tree.tree.diagram.order.bound i α old).2).elim
    · exact current.imp_right (oldPreds i).mpr
  have top' := extension.2.2.1 s d top
  have parent' := extension.2.2.1 k c parentRow
  have coverage := next.tree.limits s ((extension.1 s).mpr (Or.inl succ.predecessor_mem)) limit
  have step := next.tree.steps s α extension.1.predecessor_mem succ
  obtain_dep ⟨empty, readEmpty⟩ := KP.exists_empty (ZF.modelsKP (ZFC.models_zf_l CM))
  have noEntry (i t : M.Domain) : ¬ Rd_entry_d i t empty :=
    fun ⟨q, _, hq⟩ => readEmpty q hq
  have emptyFunction : M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) empty :=
    ⟨fun q hq => (readEmpty q hq).elim, fun i t _ h _ => (noEntry i t h).elim⟩
  obtain_dep ⟨selected, selector, read⟩ :=
    it_move_push_l (ZF.modelsKP (ZFC.models_zf_l CM)) emptyFunction (noEntry s) (p := r)
  have pick : Rd_entry_d s r selected := (read s r).mpr (Or.inr ⟨rfl, rfl⟩)
  have indexedMove : Steel_indexed_application_d ω Q' E' predicates selected s l :=
    ⟨d, A, r, p, κ, ν, F, H, top', predicate, pick, owned, row, moved,
      application.payload, ol, Or.inr ⟨strict, fun _ _ => cut.entry_l⟩⟩
  exact ⟨F, β, U, Q', G', E', L', b, j, p, selected, ownedF, cut, next, extension,
    coverage, pred, top', parent', target, edge, moved, support, application.payload,
    application.ultra, step, selector, pick, indexedMove⟩

end Successor

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

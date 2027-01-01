import Conjectures.YesMetaSetTheory.JensenSteelCollapsingThickHullEqualsDef.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessLimitCoreNativeActiveTerminal

/-! # Claim 5.4 的实际极限顶索引行与主动后继 -/


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking

universe u
variable {M : Structure.{u}}

section RankCut

variable (Z : M.Models ZF)

/-- 原完成行在实际严格秩截口内时，限制到指定有限支撑得到的图也在该截口内。 -/
theoremₛ js_least_witness_actual_active_row_rank_cut_l
    {ω κ ν l H r δ C : M.Domain}
    (omega : M.IsOmega ω) (absolute : V_d (kp_pair_l (ZF.modelsKP Z)) δ C)
    (inside : M.mem r C) (row : Rd_triple_d r l κ H)
    (hνl : M.mem ν l) :
    ∃ F, M.mem ν C ∧ M.mem F C ∧ Momega_support_cut_d ω ν H F := by
  have trans := v_transitive_l (kp_pair_l (ZF.modelsKP Z)) absolute
  obtain_dep ⟨tag, inner, outer⟩ := row
  have hlC := (outer.mem_l M trans inside).1
  have hνC := trans l hlC ν hνl
  have hHC := (inner.mem_l M trans (outer.mem_l M trans inside).2).2
  obtain_dep ⟨D, space⟩ := ZF.fseq_space_exists_l (kp_pair_l (ZF.modelsKP Z)) Z omega ν
  obtainₛ F, restriction := ⟪H ↾ D⟫ using (kp_pair_l (ZF.modelsKP Z))
  have finite (a : M.Domain) : M.mem a D ↔ ∃ n, M.mem n ω ∧ Fn0_d n ν a :=
    (space a).trans (exists_congr fun n => and_congr_right fun _ =>
      ⟨fn0_of_function_l (ZF.modelsKP Z), fn0_function_l (ZF.modelsKP Z)⟩)
  have entries (a U : M.Domain) : Rd_entry_d a U F ↔
      (∃ n, M.mem n ω ∧ Fn0_d n ν a) ∧ Rd_entry_d a U H :=
    (restriction.2 a U).trans (and_congr_left fun _ => finite a)
  have cut : Momega_support_cut_d ω ν H F :=
    Momega_support_cut_d.of_entries_l Z.1 restriction.1 entries
  have hFC := v_subset_mem_l (kp_pair_l (ZF.modelsKP Z)) absolute hHC cut.1
  exact ⟨F, hνC, hFC, cut⟩

end RankCut

section Successor

variable (CM : M.Models ZFC)

/-- 从实际极限末模型的谓词行选取索引 `l` 的扩张子。所属模型的严格秩截口
    给出所属短图。共同秩段给出施加前驱与末模型的有限幂一致。新后继的真实操作、
    末模型码、原谓词行与新选行列共同验证同一 Jensen 索引。 -/
theoremₛ js_least_witness_active_top_actual_successor_l
    {ω c₀ α s T Q G E L k d c X R Y S K K' : M.Domain}
    {A predicates r l κ μ H ν δ C P a η B : M.Domain}
    (tree : It_pnice_d (ZFC.models_zf_l CM) ω c₀ α T Q G E L)
    (succ : M.SuccessorOf α s) (limit : M.IsLimitOrdinal s)
    (topRow : Rd_entry_d s d Q) (parentRow : Rd_entry_d k c Q)
    (topMem : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) d X R) (parentMem : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) c Y S)
    (owner : Ic_model_d (ZFC.models_zf_l CM) ω κ K X R)
    (parent : Ic_model_d (ZFC.models_zf_l CM) ω κ K' Y S)
    (predicate : Rd_entry_d s A predicates) (indexed : Je_seq_indexed_d A)
    (owned : M.mem r A) (row : Rd_triple_d r l κ H)
    (hνl : M.mem ν l) (hκν : M.mem κ ν) (hνμ : M.MemberSubset ν μ)
    (full : Ex_short_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω κ μ H)
    (hCX : M.mem C X) (rankX : Vr_d X δ C)
    (absolute : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) δ C) (rankLimit : M.IsLimitOrdinal δ)
    (code : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) a C P) (inside : M.mem r C)
    (hBX : M.mem B X) (commonX : Vr_d X η B)
    (hBY : M.mem B Y) (commonY : Vr_d Y η B)
    (commonLimit : M.IsLimitOrdinal η) (hκB : M.mem κ B)
    (strength : ∀ F, Momega_support_cut_d ω ν H F → Ex_strength_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω κ ν C F)
    (inaccessible : Sc_inaccessible_d ω C ν)
    (above : ∀ i η, Rd_entry_d i η L → M.mem η ν) :
    ∃ F β U Q' G' E' L' b j p selected,
      M.mem F C ∧ Momega_support_cut_d ω ν H F ∧
      It_pnice_d (ZFC.models_zf_l CM) ω c₀ β U Q' G' E' L' ∧
      It_extension_d α s k T Q G E β U Q' G' E' ∧
      It_limit_d U Q' G' s ∧ It_pred_d U k α ∧
      Rd_entry_d s d Q' ∧ Rd_entry_d k c Q' ∧ Rd_entry_d α b Q' ∧
      It_map_d G' k α j ∧ Rd_entry_d s p E' ∧ Rd_entry_d s ν L' ∧
      It_payload_d p κ ν F ∧
      It_ultra_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω κ ν F c b j ∧ It_step_d (ZFC.models_zf_l CM) ω U Q' G' E' s α ∧
      M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) selected ∧ Rd_entry_d s r selected ∧
      Steel_indexed_application_d ω Q' E' predicates selected s l := by
  have ol : M.IsOrdinal l :=
    js_least_witness_indexed_active_row_ordinal_l indexed owned row
  obtain_dep ⟨F, hνC, hFC, cut⟩ :=
    js_least_witness_actual_active_row_rank_cut_l (ZFC.models_zf_l CM) owner.source.omega
      absolute inside row hνl
  obtain_dep ⟨F₀, short₀, read₀⟩ := ex_restrict_l (ZFC.models_zf_l CM) full (ol.mem hνl) hκν hνμ
  have cut₀ : Momega_support_cut_d ω ν H F₀ :=
    Momega_support_cut_d.of_entries_l (ZFC.models_zf_l CM).1 short₀.graph.1 read₀
  have same := cut.unique_l (ZFC.models_zf_l CM).1 cut₀
  have short : Ex_short_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω κ ν F := same.symm ▸ short₀
  have localCut := short.local_l (ZFC.models_zf_l CM) absolute rankLimit hνC hFC ⟨a, code⟩
  have locality := localCut.of_rank_l (ZFC.models_zf_l CM) owner.source hCX rankX rankLimit ⟨a, code⟩
  have agree : Ea_agree_d ω κ Y X :=
    js_least_witness_common_rank_finite_agreement_l (ZFC.models_zf_l CM) parent.source owner.source
      hBY commonY hBX commonX commonLimit hκB
  have ownerStrength := (strength F cut).of_rank_l (ZFC.models_zf_l CM) owner.source.transitive
    hCX rankX rankLimit
  have ownerInaccessible := inaccessible.of_rank_l (ZFC.models_zf_l CM) owner.source.transitive
    (owner.source.algebra_l (ZF.modelsKP (ZFC.models_zf_l CM))).pair hCX rankX rankLimit
  obtain_dep ⟨b, j, p, _, _, application, _, targetSource⟩ :=
    js_least_witness_limit_native_active_application_from_models_l CM
      topMem parentMem owner parent agree locality ownerStrength ownerInaccessible
  obtain_dep ⟨β, U, Q', G', E', L', next, extension, target, edge, moved, support⟩ :=
    it_pnice_apply_l (ZFC.models_zf_l CM) tree succ topRow parentRow topMem owner.source.transitive
      application.payload application.active targetSource ownerStrength ownerInaccessible above
  have sk : M.mem k α := (tree.tree.diagram.model_domain k).mpr ⟨c, parentRow⟩
  have kNe : k ≠ α := fun h => KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l CM)) α (h ▸ sk)
  have oldPreds (i : M.Domain) : Rd_entry_d i k U ↔ Rd_entry_d i k T :=
    (extension.2.1 i k).trans
      ⟨fun h => h.elim id (fun h => (kNe h.1).elim), Or.inl⟩
  have pred : It_pred_d U k α := by
    refine ⟨sk, fun i => (extension.2.1 i α).trans ?_⟩
    refine ⟨?_, fun h => Or.inr ⟨rfl, h.imp_right (oldPreds i).mp⟩⟩
    rintro (old | ⟨_, current⟩)
    · exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l CM)) α (tree.tree.diagram.order.bound i α old).2).elim
    · exact current.imp_right (oldPreds i).mpr
  have top' := extension.2.2.1 s d topRow
  have parent' := extension.2.2.1 k c parentRow
  have coverage := next.tree.limits s
    ((extension.1 s).mpr (Or.inl succ.predecessor_mem)) limit
  have step : It_step_d (ZFC.models_zf_l CM) ω U Q' G' E' s α :=
    ⟨k, d, c, b, j, p, pred, top', parent', target, edge, moved, Or.inr application.active⟩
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
      application.payload, ol, Or.inr ⟨hνl, fun _ _ => cut.entry_l⟩⟩
  exact ⟨F, β, U, Q', G', E', L', b, j, p, selected, hFC, cut, next, extension,
    coverage, pred, top', parent', target, edge, moved, support, application.payload,
    application.ultra, step, selector, pick, indexedMove⟩

end Successor

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

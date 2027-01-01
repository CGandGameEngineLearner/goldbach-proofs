import Conjectures.YesMetaSetTheory.JensenSteelStackInComparisonLast.StackComparisonLast
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullReassignment.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackComparisonProjectumBound

/-! # 第一投影候选的并栈进入比较末模型

候选高度逐一严格小于末模型计算的 Ω⁺。沿原候选的载体并取得整个栈的高度界，
保留末模型的实际被动截取和候选遗漏集。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 无最高候选且各候选的第一投影为 Ω 时，比较末模型的内部后继基数为原并栈
    提供共同上界。并栈是末模型的一个严格被动初段，保留每个原候选的截取与编号。 -/
theoremₛ js_stack_union_in_comparison_successor_l
    {ω Ω len T Q J lastCode lastRel N n θ G B C F S lam : M.Domain}
    (diagram : It_diagram_d (kp_pair_l (ZF.modelsKP Z)) ω len T Q J)
    (lastRow : Rd_entry_d Ω lastCode Q) (lastTag : KPair_d M lastCode N lastRel)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω Ω F N S)
    (next : Js_internal_cardinal_successor_d Z N Ω lam)
    (on : M.IsOrdinal n) (lastLevel : Ja_value_d G n N) (lastHeight : Ra_height_d θ N)
    (acceptable : Ra_acceptable_d (ZF.modelsKP Z) G n) (indexed : Je_seq_indexed_d G)
    (seed : ∃ r X η P A, M.mem r C ∧ Rd_quad_d r X η P A)
    (ordinal : ∀ {r X η P A}, M.mem r C → Rd_quad_d r X η P A → M.IsOrdinal η)
    (layers : ∀ {r X η P A}, M.mem r C → Rd_quad_d r X η P A →
      Ra_level_d P X ∧ Ra_height_d η X)
    (higher : ∀ {r X η P A}, M.mem r C → Rd_quad_d r X η P A →
      ∃ s Y ζ P' A', M.mem s C ∧ Rd_quad_d s Y ζ P' A' ∧ M.mem η ζ)
    (reflected : ∀ {r X η P A}, M.mem r C → Rd_quad_d r X η P A →
      Js_stack_candidate_reflection_d Z ω Ω Q θ G B X η P A)
    (candidateProjectum : ∀ {r X η P A}, M.mem r C → Rd_quad_d r X η P A →
      ∃ L c R, Ra_cut_d P X L ∧ Spred_d (kp_pair_l (ZF.modelsKP Z)) c X L R ∧ Ra_pr1_d (ZF.modelsKP Z) ω c X Ω) :
    ∃ E U b δ, M.IsLimitOrdinal b ∧ M.IsLimitOrdinal δ ∧
      Ja_value_d E b U ∧ Ja_value_d G b U ∧ Ra_height_d δ U ∧ Je_seq_passive_cut_d G δ E ∧
      (∀ x, M.mem x U ↔ ∃ r X η P A, M.mem r C ∧ Rd_quad_d r X η P A ∧ M.mem x X) ∧
      M.MemberSubset δ lam ∧ M.mem U N ∧ M.mem δ θ ∧
      ∀ {r X η P A}, M.mem r C → Rd_quad_d r X η P A →
        M.mem X U ∧ M.mem η δ ∧ M.mem η lam ∧
        Je_seq_passive_cut_d G η P ∧ Js_stack_top_rows_d G η A ∧
        ∃ L c R D f, Ra_cut_d G X L ∧ Spred_d (kp_pair_l (ZF.modelsKP Z)) c X L R ∧
          Ra_s1_subset_d (kp_pair_l (ZF.modelsKP Z)) ω c X Ω D ∧ ¬ M.mem D X ∧ M.mem D N ∧ M.mem f N ∧
          M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f X Ω := by
  obtain_dep ⟨E, U, b, δ, lb, ld, stack, gStack, height, cut, members, _, relation, aligned, intoLast⟩ :=
    js_stack_union_in_comparison_last_l Z source.omega diagram lastRow lastTag
      on lastLevel lastHeight indexed seed ordinal layers higher reflected
  have bounded {r X η P A : M.Domain} (hr : M.mem r C) (row : Rd_quad_d r X η P A) :
      M.mem η lam ∧ ∃ L c R D f, Ra_cut_d G X L ∧ Spred_d (kp_pair_l (ZF.modelsKP Z)) c X L R ∧
        Ra_s1_subset_d (kp_pair_l (ZF.modelsKP Z)) ω c X Ω D ∧ ¬ M.mem D X ∧ M.mem D N ∧ M.mem f N ∧
        M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f X Ω := by
    obtain ⟨layer, candidateHeight⟩ := layers hr row
    obtain_dep ⟨L, c, R, pTrace, pred, projectum⟩ := candidateProjectum hr row
    have tr : M.TransitiveSet X := by
      obtain_dep ⟨a, oa, lev⟩ := layer
      exact ja_value_trans_l (ZF.models_kpi_l Z) lev
    obtain_dep ⟨ρ, actualProjectum, low⟩ := ra_pr1_exists_l Z source.omega pred tr
    have covered : M.MemberSubset Ω X := (Ra_pr1_d.unique_l (ZF.modelsKP Z) actualProjectum projectum) ▸ low
    obtain_dep ⟨D, missing, query⟩ := projectum.2.1
    obtain ⟨_, _, xN, _, passive, _⟩ := aligned hr row
    obtain_dep ⟨bound, gTrace, dN, f, fN, injective⟩ :=
      js_stack_candidate_first_omission_bound_l Z source next on lastLevel acceptable indexed
        xN (ordinal hr row) layer candidateHeight passive pTrace pred covered query missing
    exact ⟨bound, L, c, R, D, f, gTrace, pred, query, missing, dN, fN, injective⟩
  obtain_dep ⟨oLam, _, lamN, _, _⟩ := js_phalanx_internal_successor_numbering_l Z source next
  have lamθ := (lastHeight lam).mpr ⟨lamN, oLam⟩
  have below {r X η P A : M.Domain} (hr : M.mem r C) (row : Rd_quad_d r X η P A) :
      M.MemberSubset η lam := oLam.transitive η (bounded hr row).1
  have limitBound : M.MemberSubset δ lam := by
    intro i iδ
    obtain ⟨iU, oi⟩ := (height i).mp iδ
    obtain_dep ⟨r, X, η, P, A, hr, row, iX⟩ := (members i).mp iU
    exact below hr row i (((layers hr row).2 i).mpr ⟨iX, oi⟩)
  have uN := intoLast lam lamθ below
  have δθ : M.mem δ θ := by
    rcases relation with eq | proper
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) N (eq.1 ▸ uN)).elim
    · exact proper.2
  refine ⟨E, U, b, δ, lb, ld, stack, gStack, height, cut, members, limitBound, uN, δθ, ?_⟩
  intro r X η P A hr row
  obtain ⟨xU, ηδ, _, _, passive, top⟩ := aligned hr row
  obtain ⟨bound, witnesses⟩ := bounded hr row
  exact ⟨xU, ηδ, bound, passive, top, witnesses⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

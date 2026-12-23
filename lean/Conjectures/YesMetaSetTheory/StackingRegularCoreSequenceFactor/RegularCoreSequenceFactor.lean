import Conjectures.YesMetaSetTheory.StackingCollapseSequenceCut.CollapseSequenceCut
import Conjectures.YesMetaSetTheory.StackingRegularStackRowTrace.RegularStackRowTrace
import Conjectures.YesMetaSetTheory.StackingFirstCutpointPredicateFactor.ShortFactorPredicate

/-! # 正则弱覆盖在原扩张子谓词上的短因子

同一个原坍塌的鼠行给出全栈的谓词截迹。它们的载体位于原限制图的值域，
因而经原交换式给出短因子的成员共尾性。认证长度改变时继续使用原序列的
临界点限制。 -/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)

/-- 由 3.4 的原鼠行确定源栈的实际扩张子谓词，保留 2.12 所选的短扩张子、
    主图和因子。认证使用临界点截断序列，同一短因子在目标栈谓词上为 Σ₁ 初等。 -/
theoremₛ stacking_regular_core_sequence_factor_l
    {ω θ P T k κ γ lam A E B E' p t R S F D U E₀ a b η sourceRows familyRows : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (wκ : M.mem ω κ) (κlim : M.IsLimitOrdinal κ)
    (lim : M.IsLimitOrdinal θ) (γθ : M.mem γ θ) (hT : H_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) θ T)
    (trP : M.TransitiveSet P) (src : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) p P R) (dst : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) t T S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω p t P T k)
    (κγ : Rd_entry_d κ γ k) (fixed : ∀ ν, M.mem ν κ → Rd_entry_d ν ν k)
    (stackEdge : Rd_entry_d A B k) (eEdge : Rd_entry_d E E' k)
    (smallE : ∃ Q, M.TransitiveSet Q ∧ M.mem E' Q ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) Q γ)
    (closed : ∀ f, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) f ω P → M.mem f P)
    (largeTarget : ∃ W μ, M.IsPowerSetOf W γ ∧ M.mem μ θ ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) W μ)
    (cert : Stacking_collapse_cert_2_2_d (ZFC.models_zf_l C) ω κ γ lam A E F)
    (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) F D U)
    (domain : ∀ x, M.mem x D ↔ M.mem x A ∧ M.MemberSubset x κ)
    (rows : ∀ x z, Rd_entry_d x z F ↔ M.mem x A ∧ M.MemberSubset x κ ∧
      ∃ y, Rd_entry_d x y k ∧ ∀ s, M.mem s z ↔ M.mem s y ∧ M.mem s lam)
    (oa : M.IsOrdinal a) (levA : Ja_value_d E a A) (heightA : Ra_height_d lam A)
    (ob : M.IsOrdinal b) (levB : Ja_value_d E₀ b B) (targetTrace : Ra_cut_d E₀ B E')
    (ηκ : M.mem η κ)
    (family : M.IsSequenceOfLength (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) familyRows η) (familyEdge : Rd_entry_d sourceRows familyRows k)
    (proper : ∀ i W, Rd_entry_d i W familyRows → ∃ l, M.mem l b ∧ Ja_value_d E₀ l W)
    (cover : ∀ y, M.mem y B → ∃ i W, Rd_entry_d i W familyRows ∧ M.mem y W)
    (rowTrace : ∀ i U W, Rd_entry_d i U sourceRows → Rd_entry_d i W familyRows → Rd_entry_d U W k →
      ∃ P Q, Rd_entry_d P Q k ∧ Ra_cut_d E₀ U P ∧ Ra_cut_d E₀ W Q) :
    ∃ Eκ Eγ Full W j α H, Ra_cut_d E₀ A E ∧ Ja_value_d E' b B ∧
      Je_seq_passive_cut_d E κ Eκ ∧ Je_seq_passive_cut_d E' γ Eγ ∧ Rd_entry_d Eκ Eγ k ∧
      Stacking_collapse_cert_2_2_d (ZFC.models_zf_l C) ω κ γ lam A Eκ F ∧
      M.IsPowerSetOf W γ ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) Full D W ∧
      M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) Full k D ∧ Je_fragment_d lam Full F ∧
      Stacking_collapse_cert_2_2_d (ZFC.models_zf_l C) ω κ γ γ A E Full ∧
      Stacking_collapse_cert_2_2_d (ZFC.models_zf_l C) ω κ γ γ A Eκ Full ∧
      Stacking_stack_map_d (ZF.modelsKP (ZFC.models_zf_l C)) κ γ A B j ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) j k A ∧ M.IsOrdinal α ∧ M.mem κ α ∧
      Je_fragment_d α Full H ∧ Stacking_collapse_cert_2_2_d (ZFC.models_zf_l C) ω κ γ α A E H ∧
      Stacking_collapse_cert_2_2_d (ZFC.models_zf_l C) ω κ γ α A Eκ H ∧
      (∀ ξ, M.mem ξ α → Je_cutpoint_d A κ γ j ξ → ∃ D', M.mem D' B ∧ Je_fragment_d ξ H D') ∧
      ((α = γ ∧ H = Full) ∨ Je_cutpoint_d A κ γ j α ∧ ¬ M.mem H B ∧
        ∃ G V L q e, Dj_real_d (ZF.modelsKP (ZFC.models_zf_l C)) κ A γ α B j A G V L ∧ Dj_principal_d κ α A G V L q ∧
          M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) q A V ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) e V B ∧ It_comp_d q e j ∧
          (∀ {n : Nat} {φ : Formula 1 n}, φ.IsDelta0 → φ.FreeClosed → ∀ ρ σ : Env M n,
            (∀ i, Rd_entry_d (ρ.bound i) (σ.bound i) q) → (Formula.satisfies ρ φ ↔ Formula.satisfies σ φ)) ∧
          (∀ {n : Nat} {φ : Formula 1 n}, φ.IsDelta0 → φ.FreeClosed → ∀ ρ σ : Env M n,
            (∀ i, Rd_entry_d (ρ.bound i) (σ.bound i) e) → (Formula.satisfies ρ φ ↔ Formula.satisfies σ φ)) ∧
          Rd_entry_d κ α q ∧ (∀ ξ, M.mem ξ κ → Rd_entry_d ξ ξ q) ∧
          Rd_entry_d α γ e ∧ (∀ ξ, M.mem ξ α → Rd_entry_d ξ ξ e) ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) H q D ∧
          (∀ {c₀ R₀}, M.IsLimitOrdinal a → (sx : Spred_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) c₀ A E R₀) →
            ∃ Eₛ d₀ S₀ bₛ θₛ h E₁ d₁ S₁,
              ∃ sy : Spred_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) d₀ V Eₛ S₀, ∃ target : Spred_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) d₁ B E₁ S₁,
              Dj_ext_predicate_d α G V L j E Eₛ ∧ M.IsLimitOrdinal bₛ ∧ Ja_value_d Eₛ bₛ V ∧
              Ra_cofinal_d V q ∧ Spred_s1map_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) c₀ R₀ d₀ S₀ q sx.1 sy.1 ∧
              Ra_height_d θₛ V ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) h q lam ∧ M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) h lam θₛ ∧
              (∀ y, M.mem y V → ∃ i l U W, M.mem i a ∧ M.mem l bₛ ∧ Ja_value_d E i U ∧
                Ja_value_d Eₛ l W ∧ Rd_entry_d i l q ∧ Rd_entry_d U W q ∧ M.mem y W) ∧
              Ra_cut_d E' B E₁ ∧ Spred_s0map_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) d₀ S₀ d₁ S₁ e sy.1 target.1 ∧
              E₁ = E' ∧ Ra_cofinal_d B e ∧ Spred_s1map_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) d₀ S₀ d₁ S₁ e sy.1 target.1)) := by
  let Kpi := ZF.models_kpi_l (ZFC.models_zf_l C)
  have trT := ZF.h_transitive_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hT
  have ordγ := cert.2.1.isCardinal.1
  have κγMem := cert.2.2.2.2.1
  have wγ := ordγ.transitive κ κγMem ω wκ
  have rowFixed (i : M.Domain) (iη : M.mem i η) := fixed i ((ordγ.mem κγMem).transitive η ηκ i iη)
  obtain ⟨sourceTrace, rowEnclosure⟩ := stacking_regular_stack_trace_from_rows_l (ZFC.models_zf_l C) hw trP trT src dst
    map stackEdge eEdge targetTrace levB family familyEdge rowFixed proper cover rowTrace
  have agree (x : M.Domain) (xA : M.mem x A) :=
    ((ra_cut_iff_l.mp sourceTrace) x).trans (and_iff_right xA)
  have targetLevel := ja_value_trace_l Kpi ob levB targetTrace
  obtain_dep ⟨Eκ, Eγ, sourceCut, targetCut, cutEdge⟩ := stacking_collapse_sequence_cut_l (ZFC.models_zf_l C) hw trP lim hT
    src dst map κγ eEdge
  have measured := stacking_collapse_cert_sequence_cut_l C hw wγ cert sourceCut
  obtain_dep ⟨Full, W, j, α, H, power, full, restrictFull, fragment, fullCert, stackMap, restrictJ,
    oα, above, selected, shortCert, earlier, split⟩ := stacking_regular_first_cutpoint_predicate_factor_l C wf hw
      wκ κlim lim γθ hT trP src dst map κγ fixed stackEdge eEdge smallE closed largeTarget cert
      graph domain rows oa levA heightA ob levB agree
  have fullMeasured := stacking_collapse_cert_sequence_cut_l C hw wγ fullCert sourceCut
  have shortMeasured := stacking_collapse_cert_sequence_cut_l C hw wγ shortCert sourceCut
  refine ⟨Eκ, Eγ, Full, W, j, α, H, sourceTrace, targetLevel, sourceCut, targetCut, cutEdge, measured,
    power, full, restrictFull, fragment, fullCert, fullMeasured, stackMap, restrictJ, oα, above,
    selected, shortCert, shortMeasured, earlier, ?_⟩
  rcases split with atFull | ⟨cut, missing, G, V, Q, q, e, real, main, qInj, eInj, comp,
    qDelta, eDelta, qMove, qFixed, eMove, eFixed, restrictH, layer⟩
  · exact .inl atFull
  · refine .inr ⟨cut, missing, G, V, Q, q, e, real, main, qInj, eInj, comp,
      qDelta, eDelta, qMove, qFixed, eMove, eFixed, restrictH, ?_⟩
    have eCofinal : Ra_cofinal_d B e := by
      intro y yB
      obtain_dep ⟨U, W, uA, _, uw, yW⟩ := rowEnclosure y yB
      have jEdge := (restrictJ.2 U W).mpr ⟨uA, uw⟩
      obtain_dep ⟨x, _, xW⟩ := (comp.2 U W).mp jEdge
      exact ⟨x, W, xW, yW⟩
    intro c₀ R₀ aLim sx
    obtain_dep ⟨Eₛ, d₀, S₀, bₛ, θₛ, h, E₁, d₁, S₁, sy, target, marked, limV, levV, cof,
      qMap, height, restr, seq, prefixes, trace, eMap⟩ := layer aLim sx
    have same : E₁ = E' := (ZFC.models_zf_l C).1.eq_of_same_members E₁ E' fun x =>
      ⟨fun hx => (trace.1 x hx).2, fun hx => trace.2 x (targetTrace.1 x hx).1 hx⟩
    have levTarget : Ja_value_d E₁ b B := same.symm ▸ targetLevel
    have fin := eMap.fin_map_l (ZF.modelsKP (ZFC.models_zf_l C)) sy target (ja_value_trans_l Kpi levV) (ja_value_trans_l Kpi levTarget)
    have eSigma := fin.sigma1_l (ZFC.models_zf_l C) ⟨bₛ, limV.1, levV⟩ ⟨b, ob, levTarget⟩ eCofinal sy target
    exact ⟨Eₛ, d₀, S₀, bₛ, θₛ, h, E₁, d₁, S₁, sy, target, marked, limV, levV, cof, qMap,
      height, restr, seq, prefixes, trace, eMap, same, eCofinal, eSigma⟩

end YesMetaZFC.SetTheory.InnerModel.Stacking

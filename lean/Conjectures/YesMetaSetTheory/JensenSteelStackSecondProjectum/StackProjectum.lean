import Conjectures.YesMetaSetTheory.JensenSteelStackSigma1Reflection.StackProjection
import Conjectures.YesMetaSetTheory.PredicateFirstCoreSharedSecondReduct.PredicateSecondReduct
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaComposition
import Conjectures.YesMetaSetTheory.SharpMomegaActiveHullRunExists.PredicateWitnessCuts

/-! # Jensen–Steel 4.9(a) 的内部遗漏集与投影界

在实际约化的可顺从谓词结构中，统一的 Σ₁ 真值式读取原内部查询。
原参数被同一个壳捕获时，沿原坍塌在共同层中恢复该子集。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 原约化的内部有限公式和参数列由统一真值式读取。若其四个查询参数都在原壳中，
    且原坍塌把壳识别为共同层的真初段，则原来定义的同一个序数子集属于共同层。 -/
theoremₛ js_stack_native_sigma1_mem_l
    {ω E w W b B H F A t U Q c R d T δ S u a i s n G r : M.Domain}
    (hw : M.IsOmega ω) (ow : M.IsOrdinal w) (hW : Ja_value_d E w W)
    (bw : M.mem b w) (hB : Ja_value_d E b B) (iso : Mc_iso_d H B F)
    (ot : M.IsOrdinal t) (hU : Ja_value_d A t U)
    (dst : Spred_d (kp_pair_l (ZF.modelsKP Z)) c U Q R) (amen : Ra_closed_d Q U)
    (sub : Ssub_d (kp_pair_l (ZF.modelsKP Z)) c d U R H T) (elem : Spred_s1sub_d (kp_pair_l (ZF.modelsKP Z)) sub)
    (agree : ∀ y, M.mem y B → ((∃ x, M.mem x Q ∧ Rd_entry_d x y F) ↔ M.mem y E))
    (oδ : M.IsOrdinal δ) (δH : M.mem δ H) (covered : M.MemberSubset δ H)
    (uH : M.mem u H) (aH : M.mem a H) (iH : M.mem i H) (sH : M.mem s H)
    (program : Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a n G r) (iw : M.mem i ω)
    (read : ∀ x, M.mem x S ↔ M.mem x δ ∧ Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c U u a i s x) :
    M.mem S W := by
  let N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) dst.1.2.1
  let η : Env N 4 :=
    ⟨Fin.cases ⟨u, sub.subset u uH⟩
      (Fin.cases ⟨a, sub.subset a aH⟩ (Fin.cases ⟨i, sub.subset i iH⟩ (fun _ => ⟨s, sub.subset s sH⟩))),
      fun _ => ⟨u, sub.subset u uH⟩⟩
  have inside : ∀ j, M.mem (η.bound j).val H :=
    Fin.cases uH (Fin.cases aH (Fin.cases iH (fun _ => sH)))
  have reads x (hx : M.mem x δ) :
      Formula.satisfies (η.push ⟨x, sub.subset x (covered x hx)⟩) pr_swt_m ↔
        Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c U u a i s x :=
    pr_swt_read_of_cuts_l Z hw ot hU dst (fun C cU _ D cut => amen.2 C cU D cut)
      (η.push ⟨x, sub.subset x (covered x hx)⟩) program iw
  have native x : M.mem x S ↔ ∃ hx : M.mem x δ,
      Formula.satisfies (η.push ⟨x, sub.subset x (covered x hx)⟩) pr_swt_m := by
    refine (read x).trans ⟨?_, ?_⟩
    · rintro ⟨hx, val⟩
      exact ⟨hx, (reads x hx).mpr val⟩
    · rintro ⟨hx, val⟩
      exact ⟨hx, (reads x hx).mp val⟩
  have tu := ja_value_trans_l (ZF.models_kpi_l Z) hU
  obtain_dep ⟨C, D, F', j, tc, collapse, emb, _, inverse, trace⟩ :=
    spred_s1sub_collapse_l Z hw tu dst sub elem
  obtain ⟨carrierEq, graphEq⟩ :=
    mc_map_unique_l (ZF.models_kpi_l Z) collapse.toMc_map_d iso.toMc_map_d tc (ja_value_trans_l (ZF.models_kpi_l Z) hB)
  subst C
  subst F'
  have same y (hy : M.mem y B) : M.mem y D ↔ M.mem y E := (trace y).trans (agree y hy)
  have level := ja_value_congr_l (ZF.models_kpi_l Z) (ow.mem bw) hB (fun y hy => (same y hy).symm)
  obtain_dep ⟨e, L, c', R', src, dst', map⟩ := emb
  obtain ⟨codeEq, relationEq⟩ := spred_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 dst' dst
  subst c'
  subst R'
  exact js_stack_bounded_sigma1_mem_l Z ow hW bw level same iso inverse src dst map sub.subset
    oδ δH covered pr_swt_sigma1_l pr_swt_closed_l η inside native

/-- 实际第一约化的载体高度为 Ω。若在 Ω 以下对其实际遗漏见证可取原文所需的
    共同初段坍塌，则第二投影仍是 Ω。保留由同一个遗漏见证产生的第二主码与约化。 -/
theoremₛ js_stack_second_reduct_at_stack_height_l
    {ω A α c C Ω p t U Q d R E w W : M.Domain}
    (hw : M.IsOmega ω) (oΩ : M.IsOrdinal Ω)
    (first : Ra_r1_d (ZF.modelsKP Z) ω A α c C Ω p t U Q d R) (amen : Ra_closed_d Q U)
    (ow : M.IsOrdinal w) (hW : Ja_value_d E w W) (inside : M.MemberSubset W U)
    (capture : ∀ {δ S a n G r b s u i : M.Domain}, Ra_pr1_d (ZF.modelsKP Z) ω d U δ →
      M.mem δ Ω → ¬ M.mem S U →
      Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a n G r → M.mem b ω → M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s b U →
      M.mem u U → M.mem i ω →
      (∀ x, M.mem x S ↔ M.mem x δ ∧ Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω d U u a i s x) →
      ∃ H code T B F q, M.mem q w ∧ Ja_value_d E q B ∧ Mc_iso_d H B F ∧
        ∃ sub : Ssub_d (kp_pair_l (ZF.modelsKP Z)) d code U R H T, Spred_s1sub_d (kp_pair_l (ZF.modelsKP Z)) sub ∧
          (∀ y, M.mem y B → ((∃ x, M.mem x Q ∧ Rd_entry_d x y F) ↔ M.mem y E)) ∧
          M.mem δ H ∧ M.MemberSubset δ H ∧ M.mem u H ∧ M.mem a H ∧ M.mem i H ∧ M.mem s H) :
    ∃ u γ V P e T D, Ra_pr1_d (ZF.modelsKP Z) ω d U Ω ∧ Ra_r1_d (ZF.modelsKP Z) ω A t d U Ω u γ V P e T ∧
      ¬ M.mem P U ∧ Ra_s1_p_subset_d (ZF.modelsKP Z) ω d U Ω u D ∧ ¬ M.mem D U := by
  obtain_dep ⟨σ, u, γ, V, P, e, T, D, hσ, upper, second, missingCode, packed, absent⟩ :=
    first.second_reduct_of_amenable_l Z hw amen
  have equal : σ = Ω := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) hσ.1 oΩ with eq | lt | gt
    · exact eq
    · exfalso
      obtain_dep ⟨uU, a, n, G, r, i, iw, z, zw, zero, program, read⟩ := packed
      have empty := Structure.IsSequenceOfLength.empty (kp_pair_l (ZF.modelsKP Z)) zero
      have assign : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) z z U :=
        ⟨empty.2.1, empty.2.2, fun j hj => (zero j hj).elim⟩
      obtain_dep ⟨H, code, L, B, F, q, qw, lev, iso, sub, elem, agree, σH, covered, uH, aH, iH, zH⟩ :=
        capture hσ lt absent program zw assign uU iw read
      have restored := js_stack_native_sigma1_mem_l Z hw ow hW qw lev iso first.index.1 first.level
        first.model amen sub elem agree hσ.1 σH covered uH aH iH zH program iw read
      exact absent (inside D restored)
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) Ω (upper Ω gt)).elim
  subst σ
  exact ⟨u, γ, V, P, e, T, D, hσ, second, missingCode, packed, absent⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

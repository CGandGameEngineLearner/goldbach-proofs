import Conjectures.YesMetaSetTheory.JensenSteelStackSecondProjectum.StackProjectum
import Conjectures.YesMetaSetTheory.JensenSteelStackStationaryReductHulls.PredicateSecondOrdinalParameter
import Conjectures.YesMetaSetTheory.SharpMomegaActiveHullRunExists.PredicateWitnessHull
import YesMetaZFC.SetTheory.Card.SmallBound
import YesMetaZFC.SetTheory.Ideal.Club

/-! # 原第一主码的规范壳与第二投影

用第一主码的实际真值和 Jensen 载体的良序选取最小见证。所选壳由同一序数
的全部元素生成。若其坍塌是共同模型的带谓词初段，便能恢复第二投影的实际
最小序数参数所定义的遗漏集。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin
open Definitional.Project Internal Ideal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 实际带主码见证表在序数种子上的最小内部闭包。良序来自被动载体，公式
的真值来自原第一主码结构。-/
noncomputable def Js_stack_reduct_hull_d (ω d U L z η H : M.Domain) : Prop :=
  ∃ C T S D G,
    (∀ a, M.mem a C ↔ ∃ n F r, Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a n F r) ∧
    M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) T C ω ∧ Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω U S ∧
    M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G D U ∧
    (∀ p x, Rd_entry_d p x G ↔ Ra_s1_select_d (kp_pair_l (ZF.modelsKP Z)) ω d U z L T S p x) ∧
    Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω U T G η H

private theoremₛ js_stack_reduct_hull_collapse_l
    {ω d U Q R L z η : M.Domain}
    (hw : M.IsOmega ω) (model : Spred_d (kp_pair_l (ZF.modelsKP Z)) d U Q R) (trans : M.TransitiveSet U)
    (cl : Rd_closed_d U) (order : M.IsSetCodedWellOrder (kp_pair_l (ZF.modelsKP Z)) L U)
    (seed : M.MemberSubset η U) (zη : M.mem z η) :
    ∃ H B P f, Js_stack_reduct_hull_d Z ω d U L z η H ∧
      M.MemberSubset η H ∧ Rd_closed_d H ∧ Mc_iso_d H B f ∧
      (∀ y, M.mem y P ↔ ∃ x, M.mem x Q ∧ Rd_entry_d x y f) ∧
      ∃ e S, ∃ sub : Ssub_d (kp_pair_l (ZF.modelsKP Z)) d e U R H S, Spred_s1sub_d (kp_pair_l (ZF.modelsKP Z)) sub := by
  obtain_dep ⟨C, T, S, D, G, codes, labels, _, args, graph, table⟩ :=
    ra_s1_witness_table_l Z (c := d) (u := z) hw order
  obtain_dep ⟨_, _, H, _, _, _, _, _, hull⟩ := ZF.fc_hull_chain_l (kp_pair_l (ZF.modelsKP Z)) Z hw (T := T) graph seed
  have zH := hull.1 z zη
  have closed : Ssk_closed_d (kp_pair_l (ZF.modelsKP Z)) ω d U z C H := by
    intro a i n s aC iw nw fn ex
    obtain_dep ⟨t, ht⟩ := (kp_pair_l (ZF.modelsKP Z)).total a i
    obtain_dep ⟨p, hp⟩ := (kp_pair_l (ZF.modelsKP Z)).total t s
    have tT := (labels t).mpr ⟨a, aC, i, iw, ht⟩
    have sS := (args s).mpr ⟨n, nw, fn.mono_target_l (kp_pair_l (ZF.modelsKP Z)) hull.2.1⟩
    obtainₛ X, marks := ⟪x ∈ U | Ssk_wit_d(ω, d, U, z, a, i, s, x)⟫ using (kp_pair_l (ZF.modelsKP Z))
    obtain_dep ⟨x, hx, least⟩ := order.least X (fun y hy => ((marks y).mp hy).1)
      (ex.imp fun y hy => (marks y).mpr hy)
    obtain ⟨xU, yes⟩ := (marks x).mp hx
    have low y (yU : M.mem y U) (yx : Rd_entry_d y x L) :
        ¬ Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω d U z a i s y := by
      intro hy
      rcases (least y ((marks y).mpr ⟨yU, hy⟩)).imp_left (Z.1.eq_of_same_members x y) with eq | xy
      · exact order.linear.2.1.1 y yU (eq ▸ yx)
      · exact order.linear.2.1.1 y yU (order.linear.2.1.2 y yU x xU y yU yx xy)
    have row := (table p x).mpr ⟨xU, t, tT, s, sS, a, i, hp, ht, yes, low⟩
    exact ⟨x, hull.2.2.1 x ⟨n, s, t, p, nw, fn, tT, hp, row⟩, yes⟩
  obtain_dep ⟨B, P, f, _, rud, _, iso, _, _, _, trace⟩ :=
    spred_s1_witness_collapse_l Z hw trans model cl hull.2.1 zH codes closed
  obtain_dep ⟨e, R', sub⟩ := smdl_substructure_l (kp_pair_l (ZF.modelsKP Z)) Z model.1 hull.2.1 ⟨z, zH⟩
  have elem : Spred_s1sub_d (kp_pair_l (ZF.modelsKP Z)) sub := by
    apply spred_s1sub_of_witness_l (ZF.modelsKP Z) model sub
    intro m p hp cp ρ inside ex
    obtain_dep ⟨a, n, F, r, i, b, s, ha, iw, bw, fn, read⟩ :=
      pr_s1_query_l Z hw model trans hull.2.1 zH hp cp ρ inside
    obtain ⟨y, hy⟩ := ex
    obtain_dep ⟨x, hx, yes⟩ := closed a i b s ((codes a).mpr ⟨n, F, r, ha⟩) iw bw fn
      ⟨y.val, y.property, (read y).mpr hy⟩
    exact ⟨⟨x, hull.2.1 x hx⟩, hx, (read ⟨x, hull.2.1 x hx⟩).mp yes⟩
  exact ⟨H, B, P, f, ⟨C, T, S, D, G, codes, labels, args, graph, table, hull⟩,
    hull.1, rud, iso, trace, e, R', sub, elem⟩

private theoremₛ js_stack_reduct_hull_tail_l (Z : M.Models ZF)
    {Ω S a b c : M.Domain} (limit : M.IsLimitOrdinal Ω) (stationary : Oc_stationary_d Ω S)
    (aΩ : M.mem a Ω) (bΩ : M.mem b Ω) (cΩ : M.mem c Ω) :
    ∃ η, M.mem η S ∧ M.mem η Ω ∧ M.mem a η ∧ M.mem b η ∧ M.mem c η := by
  have larger {p q : M.Domain} (pΩ : M.mem p Ω) (qΩ : M.mem q Ω) :
      ∃ v, M.mem v Ω ∧ (p = v ∨ M.mem p v) ∧ (q = v ∨ M.mem q v) := by
    rcases limit.1.compare_eq_l Z.1 pΩ qΩ with eq | lt | gt
    · exact ⟨q, qΩ, Or.inl eq, Or.inl rfl⟩
    · exact ⟨q, qΩ, Or.inr lt, Or.inl rfl⟩
    · exact ⟨p, pΩ, Or.inl rfl, Or.inr gt⟩
  obtain_dep ⟨v, vΩ, av, bv⟩ := larger aΩ bΩ
  obtain_dep ⟨w, wΩ, vw, cw⟩ := larger vΩ cΩ
  obtain_dep ⟨T, club, tail⟩ := oc_tail_club_l (ZF.modelsKP Z) limit wΩ
  obtain_dep ⟨η, ηS, ηT⟩ := stationary.2 T club
  obtain ⟨ηΩ, wη⟩ := (tail η).mp ηT
  have trans := (limit.1.mem ηΩ).transitive
  have below {x y : M.Domain} (xy : x = y ∨ M.mem x y) (yη : M.mem y η) :
      M.mem x η := xy.elim (fun eq => eq.symm ▸ yη) (trans y yη x)
  have vη := below vw wη
  exact ⟨η, ηS, ηΩ, below av vη, below bv vη, below cw wη⟩

/-- 在具有纯 Jensen 载体的第一主码约化上，若平稳多的规范壳坍塌为共同
模型的带谓词真初段，则最小第二遗漏点等于栈的截口。壳由原见证表和一个序数
实际生成。参数、公式码、取值槽和空赋值的捕获均由这个壳给出。-/
theoremₛ js_stack_second_reduct_of_stationary_hulls_l
    {ω A α c C Ω p t U Q d R z β L E w W S : M.Domain}
    (hw : M.IsOmega ω) (wΩ : M.mem ω Ω) (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP Z)) Ω)
    (first : Ra_r1_d (ZF.modelsKP Z) ω A α c C Ω p t U Q d R) (amen : Ra_closed_d Q U)
    (zero : Num_d 0 z) (pureLevel : Ja_value_d z t U)
    (oβ : M.IsOrdinal β) (order : Ra_order_value_d A β U L)
    (ow : M.IsOrdinal w) (base : Ja_value_d E w W) (inside : M.MemberSubset W U)
    (stationary : Oc_stationary_d Ω S)
    (good : ∀ η H B P f, M.mem η S → Js_stack_reduct_hull_d Z ω d U L z η H →
      Mc_iso_d H B f → (∀ y, M.mem y P ↔ ∃ x, M.mem x Q ∧ Rd_entry_d x y f) →
      ∃ q, M.mem q w ∧ Ja_value_d E q B ∧ Ra_cut_d E B P) :
    ∃ u γ V P e T D, Ra_p1_d (ZF.modelsKP Z) ω d U Ω u ∧ Ra_r1_d (ZF.modelsKP Z) ω A t d U Ω u γ V P e T ∧
      ¬ M.mem P U ∧ Ra_s1_p_subset_d (ZF.modelsKP Z) ω d U Ω u D ∧ ¬ M.mem D U := by
  obtain_dep ⟨σ, u, γ, V, P, e, T, D, minimal, bound, low, second, out, packed, absent⟩ :=
    first.second_minimal_reduct_of_pure_l Z hw amen zero pureLevel
  have oΩ := regular.isCardinal.1
  have eq : σ = Ω := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) minimal.1.1 oΩ with eq | lt | gt
    · exact eq
    · exfalso
      obtain_dep ⟨finite, _, _, _, _⟩ := minimal.2.1
      obtain_dep ⟨b, bΩ, support⟩ := (ZF.small_subset_bounded_l (kp_pair_l (ZF.modelsKP Z)) Z regular low wΩ
        (ZF.finite_countable_l (kp_pair_l (ZF.modelsKP Z)) Z hw finite)).exists_bound
      obtain_dep ⟨η, ηS, ηΩ, ση, ωη, bη⟩ :=
        js_stack_reduct_hull_tail_l Z regular.isLimitOrdinal stationary lt wΩ bΩ
      have ηU : M.MemberSubset η U := fun x hx =>
        ((first.height x).mp (oΩ.transitive η ηΩ x hx)).1
      have zη := (oΩ.mem ηΩ).transitive ω ωη z (num_mem_l Z.1 hw zero)
      obtain_dep ⟨H, B, P', f, hull, seed, rud, iso, trace, e', R', sub, elem⟩ :=
        js_stack_reduct_hull_collapse_l Z hw first.model (ja_value_trans_l (ZF.models_kpi_l Z) first.level) amen.1
          (ra_order_coherence_l (ZF.models_kpi_l Z) oβ order).2.1 ηU zη
      obtain_dep ⟨q, qw, lev, cut⟩ := good η H B P' f ηS hull iso trace
      have agree y (yB : M.mem y B) :
          (∃ x, M.mem x Q ∧ Rd_entry_d x y f) ↔ M.mem y E :=
        (trace y).symm.trans (((ra_cut_iff_l.mp cut) y).trans (and_iff_right yB))
      have natH : M.MemberSubset ω H := fun x hx => seed x ((oΩ.mem ηΩ).transitive ω ωη x hx)
      have σH := seed σ ση
      have σLow : M.MemberSubset σ H := fun x hx => seed x ((oΩ.mem ηΩ).transitive σ ση x hx)
      have zH := seed z zη
      have uH := rd_finite_mem_l Z hw rud zH finite (fun x hx =>
        seed x ((support x hx).elim (fun eq => eq.symm ▸ bη) ((oΩ.mem ηΩ).transitive b bη x)))
      obtain_dep ⟨_, a, n, G, r, i, iw, v, _, ev, program, read⟩ := packed
      have zv := num_unique_l Z.1 zero ev
      subst v
      have restored := js_stack_native_sigma1_mem_l Z hw ow base qw lev iso first.index.1 first.level
        first.model amen sub elem agree minimal.1.1 σH σLow uH
        (rd_sformula_mem_l Z hw rud natH program.1) (natH i iw) zH program iw read
      exact absent (inside D restored)
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) Ω (bound Ω gt)).elim
  subst σ
  exact ⟨u, γ, V, P, e, T, D, minimal, second, out, packed, absent⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

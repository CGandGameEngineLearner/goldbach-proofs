import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullReassignment.Support.SetTheory_InnerModel_FineStructure_PredicateCoreHeight
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateAcceptability
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHeight

/-! # 第一投影的缺失子集在相对 Jensen 后继层中出现 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

/-- 原层上由内部 Σ₁ 公式给出的序数子集，在紧邻的 Jensen 后继层中出现。
投影界可以恰为原层的序数高度。 -/
theoremₛ Ra_s1_subset_d.mem_successor_l (Z : M.Models ZF) {ω A T α β c C R ρ D Y}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (ob : M.IsOrdinal β)
    (hC : Ja_value_d A α C) (hY : Ja_value_d A β Y) (succ : M.SuccessorOf β α)
    (hT : Ra_cut_d A C T) (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C T R)
    (oρ : M.IsOrdinal ρ) (sub : M.MemberSubset ρ C)
    (query : Ra_s1_subset_d (kp_pair_l (ZF.modelsKP Z)) ω c C ρ D) :
    M.mem ρ Y ∧ M.mem D Y := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l k
  have trC := ja_value_trans_l K hC
  have step := ja_step_spec_l K (ja_successor_l K oa succ hC hY)
  have cY := step.2.2
  have tY := step.1.2 C cY T hT
  have same x (hx : M.mem x C) : M.mem x A ↔ M.mem x T :=
    ⟨fun ha => hT.2 x hx ha, fun ht => (hT.1 x ht).2⟩
  obtain_dep ⟨δ, dY, ords⟩ := ja_ordinal_part_l Z ob hY cY
  have od := KP.ordinal_of_transitive_l k (A := δ)
    (fun x hx y hy => (ords y).mpr ⟨trC x ((ords x).mp hx).1 y hy, ((ords x).mp hx).2.mem hy⟩)
    (fun x hx => ((ords x).mp hx).2)
  have ρY : M.mem ρ Y := by
    rcases KP.ordinal_trichotomy_l k oρ od with eq | lt | gt
    · exact eq.symm ▸ dY
    · exact ja_value_trans_l K hY δ dY ρ lt
    · exact (KP.mem_irrefl_d k δ ((ords δ).mpr ⟨sub δ gt, od⟩)).elim
  obtain_dep ⟨a, n, F, r, b, s, u, i, ha, bw, fn, uC, iw, spec⟩ := query
  have aC := ja_sformula_mem_l Z hw oa hC uC ha.1
  have sC := rd_finite_seq_mem_l Z hw (ja_value_closed_l K oa hC).1 uC bw fn
  obtain_dep ⟨w, hw', nat⟩ := KPi.exists_omega_l K
  have iC := ja_natural_mem_l Z hC uC ((nat i).mp ((hw'.eq_l Z.1 hw).symm ▸ iw))
  let η : Env (smdl_structure_l I (R := R) hs.1.2.1) 4 :=
    ⟨fun j => [⟨u, uC⟩, ⟨a, aC⟩, ⟨i, iC⟩, ⟨s, sC⟩].get j, fun _ => ⟨u, uC⟩⟩
  let ψ : UnarySchema 4 := { code := closedₛ[pr_swt_closed_l] pr_swt_m }
  have sat (x : {y // M.mem y C}) : ψ.denote η x ↔ Ssk_wit_d I ω c C u a i s x.val := by
    refine (UnarySchema.denote_iff ψ η x).trans ?_
    simp only [ψ, Definitional.ClosedFormula.erase_of_open]
    exact pr_swt_read_l Z hw oa hC hs same (η.push x) ha iw
  obtain_dep ⟨V, vY, values⟩ := ja_predicate_definable_l Z ob hY cY tY hs ψ η
  let φ : Delta0UnarySchema 1 :=
    { code := closedₛ .mem .newest (.bound 1), delta0 := deltaₛ .mem .. }
  let σ : Env M 1 := ⟨fun _ => ρ, fun _ => ρ⟩
  obtain_dep ⟨E, eY, cut⟩ := ja_separation_l Z ob hY vY φ σ (fun _ => ρY)
  have marked x : M.mem x E ↔ M.mem x V ∧ M.mem x ρ :=
    (cut x).trans (and_congr_right fun _ => by
      simp only [φ, σ, schema_read, Formula.satisfies_mem_iff]
      rfl)
  have eq : E = D := by
    apply Z.1.eq_of_same_members
    intro x
    refine (marked x).trans (Iff.trans ?_ (spec x).symm)
    constructor
    · rintro ⟨xV, xρ⟩
      obtain_dep ⟨hx, h⟩ := (values x).mp xV
      exact ⟨xρ, (sat ⟨x, hx⟩).mp h⟩
    · rintro ⟨xρ, h⟩
      have hx := sub x xρ
      exact ⟨(values x).mpr ⟨hx, (sat ⟨x, hx⟩).mpr h⟩, xρ⟩
  exact ⟨ρY, eq ▸ eY⟩

/-- 若给定的 Σ₁ 子集在原层中缺失且该步可接受，后继层除了含有同一个子集，
还含有从原层到界序数的实际单射。 -/
theoremₛ Ra_s1_subset_d.acceptable_successor_l (Z : M.Models ZF) {ω A T α β c C R ρ D Y}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (ob : M.IsOrdinal β)
    (hC : Ja_value_d A α C) (hY : Ja_value_d A β Y) (succ : M.SuccessorOf β α)
    (hT : Ra_cut_d A C T) (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C T R)
    (oρ : M.IsOrdinal ρ) (sub : M.MemberSubset ρ C)
    (query : Ra_s1_subset_d (kp_pair_l (ZF.modelsKP Z)) ω c C ρ D)
    (missing : ¬ M.mem D C) (acc : Ra_accept_step_d (ZF.modelsKP Z) C Y) :
    M.mem D Y ∧ ∃ f, M.mem f Y ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f C ρ := by
  obtain_dep ⟨ρY, dY⟩ := query.mem_successor_l Z hw oa ob hC hY succ hT hs oρ sub
  have bounded : M.MemberSubset D ρ := by
    obtain_dep ⟨a, n, F, r, b, s, u, i, ha, bw, fn, uC, iw, spec⟩ := query
    exact fun x hx => ((spec x).mp hx).1
  exact ⟨dY, acc ρ ρY oρ ⟨D, dY, missing, bounded⟩⟩

end YesMetaZFC.SetTheory.InnerModel

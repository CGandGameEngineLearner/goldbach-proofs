import Conjectures.YesMetaSetTheory.SharpMomegaActiveHullRunExists.PredicateWitnessCuts
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFirstNameAtoms
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateStandardParameter
import YesMetaZFC.Model.SetTheory.Internal.FiniteRecordBounded

/-! # 可顺从谓词结构中的单参数 Σ₁ 查询

把原生内部查询的默认值、原公式、更新槽和任意内部有限赋值包装成一个
载体元素。统一的有界证书先解包，再用实际谓词截面核验原查询。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

private def pr_packed_query_slots_m (j : Fin 4) : Term 10 := .bound ⟨4 + j.val, by omega⟩

private noncomputable def pr_packed_query_body_m : Formula 1 10 :=
  .conj (pr_base_m (rt_tuple0_m pr_packed_query_slots_m (.bound 9)))
    (pr_swc_m (.bound 8) (.bound 3) (.bound 2) (.bound 1) .newest
      (.bound 4) (.bound 5) (.bound 6) (.bound 7))

private noncomputable def pr_packed_query_m : Formula 1 2 := rt_exists_m 8 pr_packed_query_body_m

private theoremₛ pr_packed_query_closed_l : pr_packed_query_m.FreeClosed :=
  (rt_exists_closed_l _).mpr
    ⟨pr_base_closed_l _ (rt_tuple0_closed_l _ _ (fun _ => rfl) rfl),
      pr_swc_m_freeClosed _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩

private theoremₛ pr_packed_query_sigma1_l : Pr_sigma1_d pr_packed_query_m :=
  (Pr_sigma1_d.bounded (.conj (.pure (rt_tuple0_delta_l ..)) (pr_swc_delta_l ..))).rt_exists_l (n := 8)

private theoremₛ pr_packed_query_read_l (Z : M.Models ZF) {ω A β B Q d R n F r : M.Domain}
    (hw : M.IsOmega ω) (ob : M.IsOrdinal β) (lev : Ja_value_d A β B)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) d B Q R) (amen : Ra_closed_d Q B)
    (args : Fin 4 → {x // M.mem x B}) (p x : {x // M.mem x B})
    (pack : Rt_tuple_d (fun j => (args j).val) p.val)
    (ha : Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω (args 1).val n F r)
    (iw : M.mem (args 2).val ω) :
    Formula.satisfies (⟨Fin.cases x (fun _ => p), fun _ => p⟩ :
      Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) hs.1.2.1) 2) pr_packed_query_m ↔
      Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω d B (args 0).val (args 1).val (args 2).val (args 3).val x.val := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let N := smdl_structure_l I (R := R) hs.1.2.1
  let tr := ja_value_trans_l (ZF.models_kpi_l Z) lev
  let η : Env N 2 := ⟨Fin.cases x (fun _ => p), fun _ => p⟩
  let slot (j : Fin 4) : Fin 8 := ⟨4 + j.val, by omega⟩
  let σ (v : Fin 8 → N.Domain) := rt_push_d η 8 v
  have coord (v : Fin 8 → N.Domain) (j : Fin 4) :
      (pr_packed_query_slots_m j).eval (σ v) = v (slot j) :=
    rt_push_new_l η v (slot j)
  have row (v : Fin 8 → N.Domain) :
      Formula.satisfies (σ v) pr_packed_query_body_m ↔
        Rt_tuple_d (fun j => (v (slot j)).val) p.val ∧
        Ra_cut_d Q (v 3).val (v 2).val ∧
        Ra_swc_d k x.val (v 3).val (v 2).val (v 1).val (v 0).val
          (v 4).val (v 5).val (v 6).val (v 7).val := by
    simp only [pr_packed_query_body_m, Formula.satisfies_conj_iff,
      pr_base_sat_l I k hs tr _ _ (rt_tuple0_delta_l ..), rt_tuple0_sat_l Z.1,
      pr_swc_sat_l k hs tr, pr_eval_l, coord] <;> rfl
  have truth := ja_s1_witness_cert_of_cuts_l Z hw ob lev hs (fun T tB _ D cut => amen.2 T tB D cut)
    ha (args 1).property (args 0).property iw x.property (s := (args 3).val)
  change Formula.satisfies η (rt_exists_m 8 pr_packed_query_body_m) ↔ _
  rw [rt_exists_sat_l]
  constructor
  · rintro ⟨v, h⟩
    obtain ⟨tuple, cut, cert⟩ := (row v).mp h
    have coordinates := rt_tuple_inj_l tuple pack
    have eu : (v 4).val = (args 0).val := congrFun coordinates 0
    have ea : (v 5).val = (args 1).val := congrFun coordinates 1
    have ei : (v 6).val = (args 2).val := congrFun coordinates 2
    have es : (v 7).val = (args 3).val := congrFun coordinates 3
    rw [eu, ea, ei, es] at cert
    exact truth.mpr ⟨v 3, v 2, v 1, v 0, cut, cert⟩
  · intro h
    obtain ⟨U, D, S, W, cut, cert⟩ := truth.mp h
    let v : Fin 8 → N.Domain := fun j => [W, S, D, U, args 0, args 1, args 2, args 3].get j
    have coordinates : (fun j => (v (slot j)).val) = (fun j => (args j).val) :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0)))))
    exact ⟨v, (row v).mpr ⟨coordinates.symm ▸ pack, cut, cert⟩⟩

/-- 任意原生 Σ₁ 序数子集在同一可顺从谓词结构中只需一个集合参数。
    统一公式覆盖任意内部有限赋值，包括非标准长度的赋值。 -/
theoremₛ Ra_s1_subset_d.pack_parameter_l (Z : M.Models ZF) {ω A β B Q d R ξ W : M.Domain}
    (hw : M.IsOmega ω) (ob : M.IsOrdinal β) (lev : Ja_value_d A β B)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) d B Q R) (amen : Ra_closed_d Q B)
    (sub : M.MemberSubset ξ B)
    (h : Ra_s1_subset_d (kp_pair_l (ZF.modelsKP Z)) ω d B ξ W) :
    ∃ P, Ra_s1_p_subset_d (ZF.modelsKP Z) ω d B ξ P W := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l k
  let N := smdl_structure_l I (R := R) hs.1.2.1
  let tr := ja_value_trans_l K lev
  obtain_dep ⟨a, n, F, r, b, s, u, i, ha, bw, fn, uB, iw, spec⟩ := h
  have sB := rd_finite_seq_mem_l Z hw amen.1 uB bw fn
  have aB := ja_sformula_mem_l Z hw ob lev uB ha.1
  obtain_dep ⟨w, hw', nat⟩ := KPi.exists_omega_l K
  have iB := ja_natural_mem_l Z lev uB ((nat i).mp ((hw'.eq_l Z.1 hw).symm ▸ iw))
  let args : Fin 4 → N.Domain := fun j => [⟨u,uB⟩, ⟨a,aB⟩, ⟨i,iB⟩, ⟨s,sB⟩].get j
  obtain_dep ⟨P, pB, pack⟩ := rt_tuple_closed_l k amen.1 (fun j => (args j).val) (fun j => (args j).property)
  obtain_dep ⟨a', n', F', r', v, tag, num, compile⟩ := pr_s1_code_l I Z hw pr_packed_query_sigma1_l pr_packed_query_closed_l
  obtain_dep ⟨e, he, ew⟩ := hw.1.1
  have zero : Num_d 0 e := he
  have eq := num_unique_l Z.1 (num 0) zero
  have ne : v 1 ≠ e := fun h => (by decide : (1 : Nat) ≠ 0)
    (num_injective_l k (num 1) (h.symm ▸ zero))
  have empty := Structure.IsSequenceOfLength.empty I he
  have emptyFn : M.IsSetFunctionFromTo I e e B := ⟨empty.2.1, empty.2.2, fun j hj => (he j hj).elim⟩
  obtain_dep ⟨f, fill, total⟩ := senv_fill_exists_l I Z emptyFn pB (ω := ω)
  have pRow := (fill.2 (v 1) P).mpr ⟨num_mem_l Z.1 hw (num 1), .inr ⟨he (v 1), rfl⟩⟩
  have truth x (hx : M.mem x ξ) : Ssk_wit_d I ω d B P a' e e x ↔ Ssk_wit_d I ω d B u a i s x := by
    obtain_dep ⟨g, upd, gg⟩ := senv_update_exists_l I Z total ew (sub x hx)
    let y : N.Domain := ⟨x, sub x hx⟩
    let p : N.Domain := ⟨P, pB⟩
    let ρ : Env N 2 := ⟨Fin.cases y (fun _ => p), fun _ => p⟩
    have xRow : M.PairMember I (v 0) x g := eq.symm ▸ (upd.2 e x).mpr (.inl ⟨rfl, rfl⟩)
    have qRow := (upd.2 (v 1) P).mpr (.inr ⟨ne, pRow⟩)
    have entries : ∀ j, M.PairMember I (v j) (ρ.bound j).val g :=
      Fin.cases xRow (Fin.cases qRow (fun j => j.elim0))
    exact (ssk_wit_decode_l I Z.1 ew emptyFn fill upd).trans
      ((compile.sat_l I Z tag.1 hs tr gg ρ entries).trans
        (pr_packed_query_read_l Z hw ob lev hs amen args p y pack ha iw))
  exact ⟨P, pB, a', n', F', r', e, ew, e, ew, he, tag,
    fun x => (spec x).trans (and_congr_right fun hx => (truth x hx).symm)⟩

end YesMetaZFC.SetTheory.InnerModel

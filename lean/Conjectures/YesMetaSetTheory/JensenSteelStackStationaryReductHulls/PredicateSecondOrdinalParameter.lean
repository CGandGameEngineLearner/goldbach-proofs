import Conjectures.YesMetaSetTheory.PredicateFirstCoreSharedSecondReduct.PredicateSecondReduct

/-! # 第一主码结构中的最小第二序数参数

有限序数名用空谓词恢复原查询记录，查询证书仍用实际第一主码。
当第一约化的载体同时是纯 Jensen 层时，这给出第二投影点上
遗漏的序数子集的最小有限序数参数，并在该参数处形成实际第二主码。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

private def pr_second_query_slots_m (j : Fin 4) : Term 14 :=
  .bound ⟨4 + j.val, by omega⟩

private noncomputable def pr_second_query_name_m : Formula 1 14 :=
  .conj (num0_m 0 (.bound 11))
    (.conj (ra_si_name_m (.bound 11) (.bound 9) (.bound 10) (.bound 13) (.bound 8))
      (rt_tuple0_m pr_second_query_slots_m (.bound 8)))

private noncomputable def pr_second_query_body_m : Formula 1 14 :=
  .conj (pr_base_m pr_second_query_name_m)
    (pr_swc_m (.bound 12) (.bound 3) (.bound 2) (.bound 1) .newest
      (.bound 4) (.bound 5) (.bound 6) (.bound 7))

private noncomputable def pr_second_query_m : Formula 1 2 :=
  rt_exists_m 12 pr_second_query_body_m

private theoremₛ pr_second_query_name_delta_l : pr_second_query_name_m.IsDelta0 :=
  .conj (num0_delta_l 0 _) (.conj (ra_si_name_delta_l ..) (rt_tuple0_delta_l ..))

private theoremₛ pr_second_query_closed_l : pr_second_query_m.FreeClosed :=
  (rt_exists_closed_l _).mpr
    ⟨pr_base_closed_l _ ⟨num0_closed_l 0 _ rfl,
      ra_si_name_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl,
      rt_tuple0_closed_l _ _ (fun _ => rfl) rfl⟩,
      pr_swc_m_freeClosed _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩

private theoremₛ pr_second_query_sigma1_l : Pr_sigma1_d pr_second_query_m :=
  (Pr_sigma1_d.bounded (.conj (.pure pr_second_query_name_delta_l)
    (pr_swc_delta_l ..))).rt_exists_l (n := 12)

private theoremₛ pr_second_query_read_l (Z : M.Models ZF)
    {ω A β B Q d R n F r E z T V : M.Domain}
    (hw : M.IsOmega ω) (ob : M.IsOrdinal β) (lev : Ja_value_d A β B)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) d B Q R) (amen : Ra_closed_d Q B)
    (args : Fin 4 → {x // M.mem x B}) (p x : {x // M.mem x B})
    (he : Num_d 0 E) (eB : M.mem E B)
    (zB : M.mem z B) (tB : M.mem T B) (vB : M.mem V B)
    (name : Ra_si_name_d E T V p.val z) (pack : Rt_tuple_d (fun j => (args j).val) z)
    (ha : Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω (args 1).val n F r)
    (iw : M.mem (args 2).val ω) :
    Formula.satisfies (⟨Fin.cases x (fun _ => p), fun _ => p⟩ :
      Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) hs.1.2.1) 2) pr_second_query_m ↔
      Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω d B (args 0).val (args 1).val (args 2).val (args 3).val x.val := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let N := smdl_structure_l I (R := R) hs.1.2.1
  let tr := ja_value_trans_l (ZF.models_kpi_l Z) lev
  let η : Env N 2 := ⟨Fin.cases x (fun _ => p), fun _ => p⟩
  let slot (j : Fin 4) : Fin 12 := ⟨4 + j.val, by omega⟩
  let τ (v : Fin 12 → N.Domain) := rt_push_d η 12 v
  have coord (v : Fin 12 → N.Domain) (j : Fin 4) :
      (pr_second_query_slots_m j).eval (τ v) = v (slot j) :=
    rt_push_new_l η v (slot j)
  have row (v : Fin 12 → N.Domain) :
      Formula.satisfies (τ v) pr_second_query_body_m ↔
        (Num_d 0 (v 11).val ∧ Ra_si_name_d (v 11).val (v 9).val (v 10).val p.val (v 8).val ∧
          Rt_tuple_d (fun j => (v (slot j)).val) (v 8).val) ∧
        Ra_cut_d Q (v 3).val (v 2).val ∧
        Ra_swc_d k x.val (v 3).val (v 2).val (v 1).val (v 0).val
          (v 4).val (v 5).val (v 6).val (v 7).val := by
    rw [pr_second_query_body_m, Formula.satisfies_conj_iff,
      pr_base_sat_l I k hs tr _ _ pr_second_query_name_delta_l, pr_swc_sat_l k hs tr]
    simp only [pr_second_query_name_m, Formula.satisfies_conj_iff, num0_sat_l Z.1,
      ra_si_name_sat_l k, rt_tuple0_sat_l Z.1, pr_eval_l, coord] <;> rfl
  have truth := ja_s1_witness_cert_of_cuts_l Z hw ob lev hs (fun U uB _ D cut => amen.2 U uB D cut)
    ha (args 1).property (args 0).property iw x.property (s := (args 3).val)
  change Formula.satisfies η (rt_exists_m 12 pr_second_query_body_m) ↔ _
  rw [rt_exists_sat_l]
  constructor
  · rintro ⟨v, h⟩
    obtain ⟨⟨empty, desc, record⟩, cut, cert⟩ := (row v).mp h
    have eqE : (v 11).val = E := num_unique_l Z.1 empty he
    have eqZ : (v 8).val = z := ra_si_name_unique_l Z hw (eqE ▸ desc) name
    have coordinates := rt_tuple_inj_l (eqZ ▸ record) pack
    have eu : (v 4).val = (args 0).val := congrFun coordinates 0
    have ea : (v 5).val = (args 1).val := congrFun coordinates 1
    have ei : (v 6).val = (args 2).val := congrFun coordinates 2
    have es : (v 7).val = (args 3).val := congrFun coordinates 3
    rw [eu, ea, ei, es] at cert
    exact truth.mpr ⟨v 3, v 2, v 1, v 0, cut, cert⟩
  · intro h
    obtain ⟨U, D, S, W, cut, cert⟩ := truth.mp h
    let v : Fin 12 → N.Domain := fun j =>
      [W, S, D, U, args 0, args 1, args 2, args 3, ⟨z,zB⟩, ⟨T,tB⟩, ⟨V,vB⟩, ⟨E,eB⟩].get j
    have coordinates : (fun j => (v (slot j)).val) = (fun j => (args j).val) :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0)))))
    exact ⟨v, (row v).mpr ⟨⟨he, name, coordinates.symm ▸ pack⟩, cut, cert⟩⟩

/-- 在具有纯 Jensen 载体的可顺从主码结构上，保持原序数子集，
把原内部公式、默认值、查询槽和赋值统一换成一个有限序数集。 -/
theoremₛ Ra_s1_subset_d.ordinal_parameter_of_pure_l (Z : M.Models ZF) {ω A β B Q d R ξ W E : M.Domain}
    (hw : M.IsOmega ω) (ob : M.IsOrdinal β) (lev : Ja_value_d A β B)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) d B Q R) (amen : Ra_closed_d Q B)
    (he : Num_d 0 E) (pureLevel : Ja_value_d E β B)
    (sub : M.MemberSubset ξ B)
    (h : Ra_s1_subset_d (kp_pair_l (ZF.modelsKP Z)) ω d B ξ W) :
    ∃ p, Finite_d (kp_pair_l (ZF.modelsKP Z)) ω p ∧ (∀ b, M.mem b p → M.IsOrdinal b) ∧
      Ra_s1_p_subset_d (ZF.modelsKP Z) ω d B ξ p W := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l k
  let N := smdl_structure_l I (R := R) hs.1.2.1
  let tr := ja_value_trans_l K lev
  obtain_dep ⟨a, n, F, r, b, s, u, i, ha, bw, fn, uB, iw, spec⟩ := h
  have sB := rd_finite_seq_mem_l Z hw amen.1 uB bw fn
  have aB := ja_sformula_mem_l Z hw ob lev uB ha.1
  obtain_dep ⟨w, hw', nat⟩ := KPi.exists_omega_l K
  have nB t (tw : M.mem t ω) := ja_natural_mem_l Z lev uB ((nat t).mp ((hw'.eq_l Z.1 hw).symm ▸ tw))
  have eω := num_mem_l Z.1 hw he
  let args : Fin 4 → N.Domain := fun j => [⟨u,uB⟩, ⟨a,aB⟩, ⟨i,nB i iw⟩, ⟨s,sB⟩].get j
  obtain_dep ⟨z, zB, pack⟩ := rt_tuple_closed_l k amen.1 (fun j => (args j).val) (fun j => (args j).property)
  obtain_dep ⟨p, pB, fin, ord, T, tB, V, vB, name⟩ := ra_si_name_cover_l Z hw ob pureLevel zB
  obtain_dep ⟨a', n', F', r', v, tag, num, compile⟩ := pr_s1_code_l I Z hw pr_second_query_sigma1_l pr_second_query_closed_l
  have eq := num_unique_l Z.1 (num 0) he
  have ne : v 1 ≠ E := fun h => (by decide : (1 : Nat) ≠ 0)
    (num_injective_l k (num 1) (h.symm ▸ he))
  have empty := Structure.IsSequenceOfLength.empty I he
  have emptyFn : M.IsSetFunctionFromTo I E E B := ⟨empty.2.1, empty.2.2, fun j hj => (he j hj).elim⟩
  obtain_dep ⟨f, fill, total⟩ := senv_fill_exists_l I Z emptyFn pB (ω := ω)
  have pRow := (fill.2 (v 1) p).mpr ⟨num_mem_l Z.1 hw (num 1), .inr ⟨he (v 1), rfl⟩⟩
  have truth x (hx : M.mem x ξ) : Ssk_wit_d I ω d B p a' E E x ↔ Ssk_wit_d I ω d B u a i s x := by
    obtain_dep ⟨g, upd, gg⟩ := senv_update_exists_l I Z total eω (sub x hx)
    let y : N.Domain := ⟨x, sub x hx⟩
    let q : N.Domain := ⟨p, pB⟩
    let η : Env N 2 := ⟨Fin.cases y (fun _ => q), fun _ => q⟩
    have xRow : M.PairMember I (v 0) x g := eq.symm ▸ (upd.2 E x).mpr (.inl ⟨rfl, rfl⟩)
    have qRow := (upd.2 (v 1) p).mpr (.inr ⟨ne, pRow⟩)
    have entries : ∀ j, M.PairMember I (v j) (η.bound j).val g :=
      Fin.cases xRow (Fin.cases qRow (fun j => j.elim0))
    exact (ssk_wit_decode_l I Z.1 eω emptyFn fill upd).trans
      ((compile.sat_l I Z tag.1 hs tr gg η entries).trans
        (pr_second_query_read_l Z hw ob lev hs amen args q y he (nB E eω) zB tB vB name pack ha iw))
  exact ⟨p, fin, ord, pB, a', n', F', r', E, eω, E, eω, he, tag,
    fun x => (spec x).trans (and_congr_right fun hx => (truth x hx).symm)⟩

/-- 在实际第一约化上取第二遗漏点的最小有限序数参数，并用它形成第二约化。 -/
theoremₛ Ra_r1_d.second_minimal_reduct_of_pure_l (Z : M.Models ZF)
    {ω A α c C ρ p β B Q d R E : M.Domain}
    (hw : M.IsOmega ω) (first : Ra_r1_d (ZF.modelsKP Z) ω A α c C ρ p β B Q d R)
    (amen : Ra_closed_d Q B) (he : Num_d 0 E) (pureLevel : Ja_value_d E β B) :
    let k := ZF.modelsKP Z
    ∃ σ u γ V P e S W, Ra_p1_d k ω d B σ u ∧ M.MemberSubset σ ρ ∧ M.MemberSubset u ρ ∧
      Ra_r1_d k ω A β d B σ u γ V P e S ∧ ¬ M.mem P B ∧
      Ra_s1_p_subset_d k ω d B σ u W ∧ ¬ M.mem W B := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let tr := ja_value_trans_l (ZF.models_kpi_l Z) first.level
  obtain_dep ⟨σ, projectum, low⟩ := ra_pr1_exists_l Z hw first.model tr
  have bound : M.MemberSubset σ ρ := fun x hx => (first.height x).mpr ⟨low x hx, projectum.1.mem hx⟩
  obtain_dep ⟨W₀, absent₀, omitted⟩ := projectum.2.1
  obtain_dep ⟨u₀, fin, ord, defined⟩ := omitted.ordinal_parameter_of_pure_l Z hw first.index.1 first.level
    first.model amen he pureLevel low
  obtainₛ S₀, read := ⟪u ∈ B | Ra_p1_candidate_d(ω, d, B, σ, u)⟫
  have candidate u : M.mem u S₀ ↔ Ra_p1_candidate_d k ω d B σ u :=
    (read u).trans ⟨And.right, fun h => ⟨h.2.2.elim (fun _ q => q.2.1), h⟩⟩
  have start := (candidate u₀).mpr ⟨fin, ord, W₀, absent₀, defined⟩
  have domain u (hu : M.mem u S₀) : Finite_d I ω u ∧ M.MemberSubset u ρ := by
    obtain_dep ⟨finite, ord, W, _, value⟩ := (candidate u).mp hu
    exact ⟨finite, fun x hx => (first.height x).mpr ⟨tr u value.1 x hx, ord x hx⟩⟩
  have oρ := ZF.ordinalMultiplication_isOrdinal Z I (hw.isOrdinal k) first.index.1 first.index.2.2
  obtain_dep ⟨u, uS, least⟩ := op_least_l Z I hw oρ ⟨u₀, start⟩ domain
  have minimum : Ra_p1_d k ω d B σ u :=
    ⟨projectum, (candidate u).mp uS, fun v hv => least v ((candidate v).mpr hv)⟩
  obtain_dep ⟨_, _, W, missing, definable⟩ := minimum.2.1
  obtain_dep ⟨γ, V, P, e, S, second, out⟩ := minimum.reduct_l Z hw first.index.1 first.level low
  exact ⟨σ, u, γ, V, P, e, S, W, minimum, bound, (domain u uS).2, second, out, definable, missing⟩

private theoremₛ v_omega_sub_rud_closed_l (Z : M.Models ZF) {ω V B e : M.Domain}
    (hw : M.IsOmega ω) (rank : V_d (kp_pair_l (ZF.modelsKP Z)) ω V)
    (cl : Rd_closed_d B) (eB : M.mem e B) : M.MemberSubset V B := by
  let I := kp_pair_l (ZF.modelsKP Z)
  let η : Env M 2 := ⟨Fin.cases V (fun _ => B), fun _ => B⟩
  let φ : UnarySchema 2 := {code := closedₛ .imp (.mem .newest (.bound 1)) (.mem .newest (.bound 2))}
  have read x : φ.denote η x ↔ (M.mem x V → M.mem x B) := by
    simp only [φ, schema_read, Formula.satisfies_imp_iff, Formula.satisfies_mem_iff]
    rfl
  intro x hx
  apply (read x).mp (ZF.mem_ind_l M Z I φ η ?_ x) hx
  intro y ih
  apply (read y).mpr
  intro yV
  exact rd_finite_mem_l Z hw cl eB (ZF.v_omega_member_finite_l Z hw rank yV)
    (fun t ty => (read t).mp (ih t ty) (v_transitive_l I rank y yV t ty))

/-- 第一投影为 ω 时，原谓词层与同指标纯 Jensen 层都有同一个遗传有限载体。
因此实际第一主码无需额外可顺从性假设即可取得最小第二序数参数。 -/
theoremₛ Ra_r1_d.second_minimal_reduct_at_omega_l (Z : M.Models ZF)
    {ω A α c C p β B Q d R : M.Domain}
    (hw : M.IsOmega ω) (first : Ra_r1_d (ZF.modelsKP Z) ω A α c C ω p β B Q d R) :
    let k := ZF.modelsKP Z
    ∃ σ u γ V P e S W, Ra_p1_d k ω d B σ u ∧ M.MemberSubset σ ω ∧ M.MemberSubset u ω ∧
      Ra_r1_d k ω A β d B σ u γ V P e S ∧ ¬ M.mem P B ∧
      Ra_s1_p_subset_d k ω d B σ u W ∧ ¬ M.mem W B := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l k
  have ob := first.index.1
  have mul := first.index.2.2
  obtain_dep ⟨E, he, eω⟩ := hw.1.1
  obtain_dep ⟨U, rank⟩ := ZF.v_exists_l I Z (hw.isOrdinal k)
  obtain_dep ⟨B₀, pureLevel⟩ := ja_value_exists_l K E β
  have b := ja_rank_bound_l Z hw ob mul first.level rank
  have b₀ := ja_rank_bound_l Z hw ob mul pureLevel rank
  have back := v_omega_sub_rud_closed_l Z hw rank (ja_value_closed_l K ob first.level).1 (b.2 E eω)
  have back₀ := v_omega_sub_rud_closed_l Z hw rank (ja_value_closed_l K ob pureLevel).1 (b₀.2 E eω)
  have eq := Z.1.eq_of_same_members B₀ B fun x =>
    ⟨fun hx => back x (b₀.1 x hx), fun hx => back₀ x (b.1 x hx)⟩
  exact first.second_minimal_reduct_of_pure_l Z hw (ja_omega_predicate_amenable_l Z hw ob first.level mul)
    he (eq ▸ pureLevel)

end YesMetaZFC.SetTheory.InnerModel

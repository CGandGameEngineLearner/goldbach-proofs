import Conjectures.YesMetaSetTheory.JensenSteelFiniteTerminalComparison.ThickHullGapInternalProgramJoin
import Conjectures.YesMetaSetTheory.JensenSteelFiniteTerminalComparison.ThickHullGapCanonicalSelectionProgram
import Conjectures.YesMetaSetTheory.JensenSteelTerminalOriginalNumberingDiagonal.ThickHullGapInternalBoundedWitnessTransfer
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullReassignment.ThickHullGapInternalReassignmentTable


/-! # 4.31 共同程序中的原标签规范选行 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}}

section Syntax

variable {𝒞 : OrderedPairConvention} (J : 𝒞.Interpretation M)

set_predicate_rule js_shared_entry := Formula.satisfies_orderedPairMem_iff
set_predicate_rule js_shared_pair := OrderedPairConvention.Interpretation.satisfies_code_iff
set_predicate_rule js_shared_eq := Formula.satisfies_extensionalEq_iff_eq

private set_predicate Js_gap_shared_conj_prefix_d / js_gap_shared_conj_prefix_m
    (ω X R E indices tests n F start b m G r) in M using J :=
  ⟪sfm_sat_l(ω, m, G) ∧ Formula.satisfies_isRestriction_iff(F, G, n) ∧ r ∈ m ∧
    ∀ f ∈ E, (ssat_sat_l(X, R, E, G, m, r, f) ↔
      ssat_sat_l(X, R, E, F, n, start, f) ∧
        ∀ p ∈ b, p ∈ indices → js_shared_entry(p, f, tests))⟫

private set_predicate Js_gap_shared_same_value_d / js_gap_shared_same_value_m
    (links j f) in M using J :=
  ⟪∃ k x, js_shared_entry(j, k, links) ∧
    js_shared_entry(j, x, f) ∧ js_shared_entry(k, x, f)⟫

/-- 原程序根由共同程序的实际行单射给出，见证槽由同一成员记录给出。 -/
private set_predicate Js_gap_shared_copy_root_d / js_gap_shared_copy_root_m
    (members p data j v) in M using J :=
  ⟪∃ saved coordinate map label route a i H r,
    js_shared_entry(p, saved, members) ∧ js_shared_pair(saved, coordinate, map) ∧
    js_shared_pair(data, label, route) ∧ js_shared_pair(label, a, i) ∧
    js_shared_pair(a, H, r) ∧ js_shared_entry(i, j, coordinate) ∧ js_shared_entry(r, v, map)⟫

private set_predicate Js_gap_shared_witness_d / js_gap_shared_witness_m
    (X R E n F v j f x) in M using J :=
  ⟪∃ h, senv_update_sat_l(f, j, x, h) ∧ ssat_sat_l(X, R, E, F, n, v, h)⟫

private set_predicate Js_gap_shared_minimum_d / js_gap_shared_minimum_m
    (X R E n F v j f x point L) in M using J :=
  ⟪(Js_gap_shared_witness_d(X, R, E, n, F, v, j, f, x) ∧
      ¬ ∃ z ∈ X, js_shared_entry(z, x, L) ∧ Js_gap_shared_witness_d(X, R, E, n, F, v, j, f, z)) ∨
    ((¬ ∃ z ∈ X, Js_gap_shared_witness_d(X, R, E, n, F, v, j, f, z)) ∧ js_shared_eq(x, point))⟫

private set_predicate Js_gap_shared_guard_test_d / js_gap_shared_guard_test_m
    (X R E n F records members pointSlot L p f) in M using J :=
  ⟪∃ data j v x point, js_shared_entry(p, data, records) ∧
    Js_gap_shared_copy_root_d(members, p, data, j, v) ∧
    js_shared_entry(p, x, f) ∧ js_shared_entry(pointSlot, point, f) ∧
    Js_gap_shared_minimum_d(X, R, E, n, F, v, j, f, x, point, L)⟫

/-- 一条专用列的原坐标沿同一应用记录读回公共实参槽或共同基点槽。 -/
set_predicate Js_gap_shared_slot_source_d / js_gap_shared_slot_source_m
    (records members pointSlot j k) in M using J :=
  ⟪∃ p data label route saved coordinate map i,
    js_shared_entry(p, data, records) ∧ js_shared_pair(data, label, route) ∧
    js_shared_entry(p, saved, members) ∧ js_shared_pair(saved, coordinate, map) ∧
    js_shared_entry(i, j, coordinate) ∧
    (js_shared_entry(i, k, route) ∨ ((¬ ∃ q, js_shared_entry(i, q, route)) ∧ js_shared_eq(k, pointSlot)))⟫

end Syntax

variable (V : M.Models ZFC)

include V in
private theoremₛ js_gap_shared_nat_upper_l {ω u v : M.Domain}
    (hω : M.IsOmega ω) (uω : M.mem u ω) (vω : M.mem v ω) :
    ∃ w, M.mem w ω ∧ M.mem u w ∧ M.mem v w := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l V)) (hω.members_areOrdinals (ZF.modelsKP (ZFC.models_zf_l V)) u uω)
      (hω.members_areOrdinals (ZF.modelsKP (ZFC.models_zf_l V)) v vω) with same | uv | vu
  · subst v
    obtain_dep ⟨w, succ, wω⟩ := hω.1.2 u uω
    exact ⟨w, wω, succ.predecessor_mem, succ.predecessor_mem⟩
  · obtain_dep ⟨w, succ, wω⟩ := hω.1.2 v vω
    exact ⟨w, wω, (succ u).mpr (Or.inl uv), succ.predecessor_mem⟩
  · obtain_dep ⟨w, succ, wω⟩ := hω.1.2 u uω
    exact ⟨w, wω, succ.predecessor_mem, (succ v).mpr (Or.inl vu)⟩

/-- 地模型的测试边只用于程序构造的归纳规格。对象公式逐个追加实际指令。 -/
private theoremₛ js_gap_shared_append_conjunction_l
    {ω X R E indices width tests n F start : M.Domain}
    (hω : M.IsOmega ω) (widthω : M.mem width ω) (below : M.MemberSubset indices width)
    (base : Sfm_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω n F) (startIn : M.mem start n)
    (append : ∀ p, M.mem p indices → ∀ m G, Sfm_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω m G → M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) F G n →
      ∃ l H k, Sbuild_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω m G l H k ∧ ∀ f, M.mem f E →
        (Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E H l k f ↔ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p f tests)) :
    ∃ m G r, Sbuild_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω n F m G r ∧ ∀ f, M.mem f E →
      (Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E G m r f ↔
        Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E F n start f ∧ ∀ p, M.mem p indices → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p f tests) := by
  classical
  have all : ∀ b, M.mem b ω →
      ∃ m G r, Js_gap_shared_conj_prefix_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X R E indices tests n F start b m G r := by
    apply hω.induction
    · obtainₛ good, read := ⟪b ∈ ω | ∃ m G r,
        Js_gap_shared_conj_prefix_d(ω, X, R, E, indices, tests, n, F, start, b, m, G, r)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
      exact ⟨good, read⟩
    · intro zero empty
      have self : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) F F n :=
        ⟨base.2.1.2.1.1, fun i d =>
          ⟨fun id => ⟨(base.2.1.2.2 i).mpr ⟨d, id⟩, id⟩, And.right⟩⟩
      exact ⟨n, F, start, base, self, startIn, fun f _ =>
        ⟨fun h => ⟨h, fun p hp => (empty p hp).elim⟩, And.left⟩⟩
    · intro b bω ih next successor
      obtain_dep ⟨m, G, r, program, cut, rIn, read⟩ := ih
      have old : Sbuild_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω n F m G r :=
        ⟨program, cut, sfm_prefix_subset_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) base program cut, rIn⟩
      by_cases active : M.mem b indices
      · obtain_dep ⟨l, H, k, test, readTest⟩ := append b active m G program cut
        obtain_dep ⟨q, P, s, both, readBoth⟩ :=
          sfm_and_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω test.program (test.span r rIn) test.root
        refine ⟨q, P, s, both.program, (old.comp (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (test.comp (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) both)).cut, both.root, fun f fE => ?_⟩
        refine (readBoth X R E f fE).trans ((and_congr
          ((test.sat_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) program rIn X R E f).symm.trans (read f fE)) (readTest f fE)).trans ?_)
        constructor
        · rintro ⟨⟨startTruth, earlier⟩, last⟩
          refine ⟨startTruth, fun p pp hp => ?_⟩
          rcases (successor p).mp pp with h | same
          · exact earlier p h hp
          · exact ((ZFC.models_zf_l V).1.eq_of_same_members p b same).symm ▸ last
        · rintro ⟨startTruth, truth⟩
          exact ⟨⟨startTruth, fun p hp => truth p ((successor p).mpr (Or.inl hp))⟩,
            truth b successor.predecessor_mem active⟩
      · refine ⟨m, G, r, program, cut, rIn, fun f fE => (read f fE).trans (and_congr_right fun _ => ?_)⟩
        constructor
        · intro earlier p pp hp
          rcases (successor p).mp pp with h | same
          · exact earlier p h hp
          · exact (active (((ZFC.models_zf_l V).1.eq_of_same_members p b same) ▸ hp)).elim
        · exact fun truth p hp => truth p ((successor p).mpr (Or.inl hp))
  obtain_dep ⟨m, G, r, program, cut, root, read⟩ := all width widthω
  exact ⟨m, G, r, ⟨program, cut, sfm_prefix_subset_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) base program cut, root⟩, fun f fE =>
    (read f fE).trans (and_congr_right fun _ =>
      ⟨fun h p hp => h p (below p hp) hp, fun h p _ hp => h p hp⟩)⟩

/-- 编译实际位置链接表。相等式在每条表边上读取同一份赋值。 -/
theoremₛ js_gap_shared_append_equalities_l
    {ω X R E indices width links n F r : M.Domain}
    (hω : M.IsOmega ω) (widthω : M.mem width ω) (below : M.MemberSubset indices width)
    (space : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) E ω X) (linksFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) links indices ω)
    (program : Sfm_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω n F) (root : M.mem r n) :
    ∃ m G k, Sbuild_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω n F m G k ∧ ∀ f, M.mem f E →
      (Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E G m k f ↔ Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E F n r f ∧
        ∀ j q, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) j q links →
          ∀ x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) j x f ↔ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) q x f) := by
  obtainₛ pool, product := ⟪indices × E⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  obtainₛ tests, readTests := ⟪t ∈ pool | ∃ j f,
    js_shared_pair(t, j, f) ∧ Js_gap_shared_same_value_d(links, j, f)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  have test {j f : M.Domain} (hj : M.mem j indices) (hf : M.mem f E) :
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) j f tests ↔ Js_gap_shared_same_value_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) links j f := by
    constructor
    · rintro ⟨t, code, ht⟩
      obtain_dep ⟨_, j', f', pair, truth⟩ := (readTests t).mp ht
      obtain ⟨rfl, rfl⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).injective code pair
      exact truth
    · intro truth
      obtain_dep ⟨t, code⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).total j f
      exact ⟨t, code, (readTests t).mpr ⟨(product t).mpr ⟨j, hj, f, hf, code⟩, j, f, code, truth⟩⟩
  have rows {j q f : M.Domain} (jq : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) j q links) (hf : M.mem f E) :
      Js_gap_shared_same_value_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) links j f ↔
        ∀ x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) j x f ↔ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) q x f := by
    have fn := (space f).mp hf
    have jω := hω.transitive (ZF.modelsKP (ZFC.models_zf_l V)) width widthω j (below j (linksFn.input_mem_of_pairMember jq))
    constructor
    · rintro ⟨k, y, jk, jy, ky⟩ x
      have same := linksFn.1.2 j k q jk jq
      have qy := same ▸ ky
      exact ⟨fun jx => (fn.1.2 j y x jy jx) ▸ qy, fun qx => (fn.1.2 q y x qy qx) ▸ jy⟩
    · intro same
      obtain_dep ⟨y, _, jy⟩ := fn.2.2 j jω
      exact ⟨q, y, jq, jy, (same y).mp jy⟩
  obtain_dep ⟨m, G, k, built, read⟩ := js_gap_shared_append_conjunction_l V
    (X := X) (R := R) hω widthω below (tests := tests) program root (by
      intro j hj l H current _
      obtain_dep ⟨q, qω, jq⟩ := linksFn.2.2 j hj
      have jω := hω.transitive (ZF.modelsKP (ZFC.models_zf_l V)) width widthω j (below j hj)
      obtain_dep ⟨u, P, eq, readEq⟩ := sfm_eq_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω current jω qω
      refine ⟨u, P, l, eq, fun f fE => ?_⟩
      obtain_dep ⟨x, _, jx⟩ := ((space f).mp fE).2.2 j jω
      obtain_dep ⟨y, _, qy⟩ := ((space f).mp fE).2.2 q qω
      refine (readEq X R E f x y space fE jx qy).trans (Iff.trans ?_ (test hj fE).symm)
      exact ⟨fun h => ⟨q, x, jq, jx, h.symm ▸ qy⟩,
        fun h => ((space f).mp fE).1.2 q x y (((rows jq fE).mp h x).mp jx) qy⟩)
  refine ⟨m, G, k, built, fun f fE => (read f fE).trans (and_congr_right fun _ => ?_)⟩
  exact ⟨fun h j q jq => (rows jq fE).mp ((test (linksFn.input_mem_of_pairMember jq) fE).mp
      (h j (linksFn.input_mem_of_pairMember jq))),
    fun h j hj => by
      obtain_dep ⟨q, _, jq⟩ := linksFn.2.2 j hj
      exact (test hj fE).mpr ((rows jq fE).mpr (h j q jq))⟩

private theoremₛ js_gap_shared_column_l
    {ω width records n F members p data saved coordinate map : M.Domain}
    (joined : Js_gap_join_members_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω width records width n F members)
    (pd : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p data records) (ps : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p saved members)
    (savedCode : (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).Codes saved coordinate map) :
    Js_gap_join_column_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω width p coordinate := by
  obtain_dep ⟨_, _, _, _, _, _, _, _, _, _, coordinate', _, _, _, _, _, pair, column, _, _, _⟩ :=
    joined.2 p data saved pd ps
  exact ((kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).injective pair savedCode).1 ▸ column

/-- 每个界内专用位置在真实链接表中有唯一来源。 -/
theoremₛ js_gap_shared_argument_links_l
    {ω slots width pointSlot b records applications alphabet routeSpace T n F members : M.Domain}
    (pointω : M.mem pointSlot ω) (slotsω : M.MemberSubset slots ω)
    (recordsFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) records applications alphabet)
    (product : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) alphabet T routeSpace)
    (routes : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω slots routeSpace)
    (joined : Js_gap_join_members_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω width records width n F members) :
    ∃ indices links, M.MemberSubset indices b ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) links indices ω ∧
      ∀ j q, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) j q links ↔ M.mem j b ∧
        Js_gap_shared_slot_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) records members pointSlot j q := by
  classical
  have routeFunction {p data label route : M.Domain} (pd : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p data records)
      (code : (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).Codes data label route) : ∃ arity, M.mem arity ω ∧
        M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) route arity slots := by
    obtain_dep ⟨_, _, other, inSpace, pair⟩ := (product data).mp (recordsFn.output_mem_of_pairMember pd)
    exact ((kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).injective pair code).2 ▸ (routes other).mp inSpace
  obtainₛ indices, readIndices := ⟪j ∈ b | ∃ q, Js_gap_shared_slot_source_d(records, members, pointSlot, j, q)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  obtainₛ links, fn, read := ⟪j ∈ indices ↦ q ∈ ω | Js_gap_shared_slot_source_d(records, members, pointSlot, j, q)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  case unique =>
    intro j _ q q' left right
    obtain_dep ⟨p, data, label, route, saved, coordinate, map, i, pd, code, ps, pair, ij, h⟩ := left
    obtain_dep ⟨p', data', label', route', saved', coordinate', map', i', pd', code', ps', pair', ij', h'⟩ := right
    have column := js_gap_shared_column_l V joined pd ps pair
    have same := column.disjoint_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) (js_gap_shared_column_l V joined pd' ps' pair') ij ij'
    subst p'
    have sameData := recordsFn.1.2 p data data' pd pd'
    subst data'
    have sameRoute := ((kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).injective code code').2
    subst route'
    have sameSaved := joined.1.2.1.2 p saved saved' ps ps'
    subst saved'
    have sameColumn := ((kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).injective pair pair').1
    subst coordinate'
    have sameInput := column.1.2 i i' j ij ij'
    subst i'
    obtain_dep ⟨_, _, routeFn⟩ := routeFunction pd code
    rcases h with iq | ⟨none, same⟩ <;> rcases h' with iq' | ⟨none', same'⟩
    · exact routeFn.1.2 i q q' iq iq'
    · exact (none' ⟨q, iq⟩).elim
    · exact (none ⟨q', iq'⟩).elim
    · exact same.trans same'.symm
  case bound =>
    intro j q _ source
    obtain_dep ⟨_, _, _, _, _, _, _, _, pd, code, _, _, _, h⟩ := source
    obtain_dep ⟨_, _, routeFn⟩ := routeFunction pd code
    exact h.elim (fun iq => slotsω q (routeFn.output_mem_of_pairMember iq))
      (fun h => h.2.symm ▸ pointω)
  exact ⟨indices, links, fun j hj => ((readIndices j).mp hj).1, fn, fun j q =>
    (read j q).trans ⟨fun h => ⟨((readIndices j).mp h.1).1, h.2⟩,
      fun h => ⟨(readIndices j).mpr ⟨h.1, q, h.2⟩, h.2⟩⟩⟩

private theoremₛ js_gap_shared_copy_root_read_l
    {ω width records n F members p data : M.Domain}
    (hω : M.IsOmega ω) (widthω : M.mem width ω)
    (joined : Js_gap_join_members_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω width records width n F members)
    (pWidth : M.mem p width) (pd : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p data records) :
    ∃ j v, Js_gap_shared_copy_root_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) members p data j v ∧ M.mem j ω ∧
      ¬ M.mem j width ∧ M.mem v n ∧
      ∀ j' v', Js_gap_shared_copy_root_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) members p data j' v' → j' = j ∧ v' = v := by
  obtain_dep ⟨saved, ps, row⟩ := joined.lookup_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) pWidth pd
  obtain_dep ⟨label, route, a, i, len, H, r, a', G, j, coordinate, map, v, dataCode, labelCode,
    original, renamed, savedCode, column, ij, rows, copy, rv, hv, _⟩ := row.root_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V)
  refine ⟨j, v, ⟨saved, coordinate, map, label, route, a, i, H, r, ps, savedCode, dataCode,
    labelCode, original.1, ij, rv⟩, column.1.1.output_mem_of_pairMember ij, ?_, hv, ?_⟩
  · exact column.outside_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω widthω (hω.transitive (ZF.modelsKP (ZFC.models_zf_l V)) width widthω p pWidth) ij
  · rintro j' v' ⟨saved', coordinate', map', label', route', a₁, i', H', r', ps', savedCode',
      dataCode', labelCode', formulaCode', ij', rv'⟩
    have saveEq := joined.1.2.1.2 p saved saved' ps ps'
    subst saved'
    obtain ⟨sameColumn, sameMap⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).injective savedCode savedCode'
    subst coordinate'
    subst map'
    have sameLabel := ((kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).injective dataCode dataCode').1
    subst label'
    obtain ⟨sameFormula, sameWitness⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).injective labelCode labelCode'
    subst a₁
    subst i'
    have sameRoot := ((kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).injective original.1 formulaCode').2
    subst r'
    exact ⟨column.1.1.1.2 i j' j ij' ij, copy.2.1.1.1.2 r v' v rv' rv⟩

/-- 在同一个程序里，为实际应用表逐行追加 Jensen 择小与无见证分支。 -/
private theoremₛ js_gap_shared_append_canonical_guards_l
    {ω source X R A α γ L E width applications alphabet records members n F
      pointSlot m G start : M.Domain}
    (hω : M.IsOmega ω) (model : Spred_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X A R)
    (oa : M.IsOrdinal α) (level : Ja_value_d A α X)
    (og : M.IsOrdinal γ) (order : Ra_order_value_d A γ X L)
    (space : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) E ω X) (widthω : M.mem width ω)
    (below : M.MemberSubset applications width) (pointω : M.mem pointSlot ω)
    (recordsFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) records applications alphabet)
    (joined : Js_gap_join_members_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω width records width n F members)
    (raw : Sfm_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω n F) (base : Sbuild_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω n F m G start) :
    ∃ l H k, Sbuild_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω n F l H k ∧ ∀ f, M.mem f E →
      (Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E H l k f ↔ Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E G m start f ∧
        ∀ p, M.mem p applications → Js_gap_shared_guard_test_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E n F records members pointSlot L p f) := by
  obtainₛ pool, product := ⟪applications × E⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  obtainₛ tests, readTests := ⟪t ∈ pool | ∃ p f, js_shared_pair(t, p, f) ∧
    Js_gap_shared_guard_test_d(X, R, E, n, F, records, members, pointSlot, L, p, f)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  have test {p f : M.Domain} (hp : M.mem p applications) (hf : M.mem f E) :
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p f tests ↔ Js_gap_shared_guard_test_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E n F records members pointSlot L p f := by
    constructor
    · rintro ⟨t, code, ht⟩
      obtain_dep ⟨_, p', f', pair, truth⟩ := (readTests t).mp ht
      obtain ⟨rfl, rfl⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).injective code pair
      exact truth
    · intro truth
      obtain_dep ⟨t, code⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).total p f
      exact ⟨t, code, (readTests t).mpr ⟨(product t).mpr ⟨p, hp, f, hf, code⟩, p, f, code, truth⟩⟩
  obtain_dep ⟨l, H, k, built, read⟩ := js_gap_shared_append_conjunction_l V
    (X := X) (R := R) (E := E) hω widthω below (tests := tests) base.program base.root (by
      intro p hp u P program cut
      have pWidth := below p hp
      have pω := hω.transitive (ZF.modelsKP (ZFC.models_zf_l V)) width widthω p pWidth
      obtain_dep ⟨data, _, pd⟩ := recordsFn.2.2 p hp
      obtain_dep ⟨j, v, entry, jω, outside, hv, unique⟩ :=
        js_gap_shared_copy_root_read_l V hω widthω joined pWidth pd
      have current : Sbuild_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω m G u P start :=
        ⟨program, cut, sfm_prefix_subset_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) base.program program cut,
          sfm_prefix_subset_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) base.program program cut start base.root⟩
      have programPrefix := base.comp (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) current
      have different : p ≠ j := fun eq => outside (eq ▸ pWidth)
      obtain_dep ⟨cap, capω, jCap, pCap⟩ := js_gap_shared_nat_upper_l V hω jω pω
      obtain_dep ⟨s, Q, q, guard, readGuard⟩ := js_gap_append_jensen_ordered_choice_l (ZFC.models_zf_l V)
        hω model oa level og order space program (programPrefix.span v hv) capω jCap pCap pointω different
      obtain_dep ⟨rawCode, rawPair⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).total P v
      have rawForm : Sformula_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω rawCode u P v := ⟨rawPair, program, programPrefix.span v hv⟩
      refine ⟨s, Q, q, guard, fun f fE => ?_⟩
      have fn := (space f).mp fE
      obtain_dep ⟨x, _, px⟩ := fn.2.2 p pω
      obtain_dep ⟨point, _, pointRow⟩ := fn.2.2 pointSlot pointω
      have same (z : M.Domain) :
          Js_gap_rename_witness_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source rawCode j f z ↔
            Js_gap_shared_witness_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E n F v j f z :=
        exists_congr fun a => and_congr Iff.rfl
          ((satisfies_decode_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V).1 model.1 rawForm space).trans
            (programPrefix.sat_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) raw hv X R E a).symm)
      have minimum : Js_gap_renamed_ordered_witness_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point L rawCode j f x ↔
          Js_gap_shared_minimum_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E n F v j f x point L :=
        or_congr (and_congr (same x) (not_congr (exists_congr fun z =>
          and_congr_right fun _ => and_congr Iff.rfl (same z))))
          (and_congr (not_congr (exists_congr fun z => and_congr_right fun _ => same z)) Iff.rfl)
      refine ((readGuard rawCode rawPair f x point fE px pointRow).trans minimum).trans
        (Iff.trans ?_ (test hp fE).symm)
      constructor
      · exact fun truth => ⟨data, j, v, x, point, pd, entry, px, pointRow, truth⟩
      · rintro ⟨other, j', v', y, point', pd', entry', py, pointRow', truth⟩
        have dataEq := recordsFn.1.2 p data other pd pd'
        subst other
        obtain ⟨sameJ, sameV⟩ := unique j' v' entry'
        have sameOutput := fn.1.2 p x y px py
        have samePoint := fn.1.2 pointSlot point point' pointRow pointRow'
        rw [sameJ, sameV, ← sameOutput, ← samePoint] at truth
        exact truth)
  exact ⟨l, H, k, base.comp (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) built, fun f fE => (read f fE).trans
    (and_congr_right fun _ => ⟨fun h p hp => (test hp fE).mp (h p hp),
      fun h p hp => (test hp fE).mpr (h p hp)⟩)⟩

private theoremₛ js_gap_shared_destination_l
    {ω slots width pointSlot j q records members applications alphabet T routeSpace : M.Domain}
    (slot : Js_gap_shared_slot_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) records members pointSlot j q)
    (recordsFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) records applications alphabet)
    (product : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) alphabet T routeSpace)
    (routes : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω slots routeSpace)
    (slotsBelow : M.MemberSubset slots width) :
    M.mem q width ∨ q = pointSlot := by
  obtain_dep ⟨p, data, label, route, _, _, _, i, pd, code, _, _, _, h⟩ := slot
  rcases h with iq | ⟨_, eq⟩
  · obtain_dep ⟨_, _, other, otherSpace, pair⟩ := (product data).mp (recordsFn.output_mem_of_pairMember pd)
    have eq := ((kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).injective code pair).2
    subst other
    obtain_dep ⟨_, _, routeFn⟩ := (routes route).mp otherSpace
    exact Or.inl (slotsBelow q (routeFn.output_mem_of_pairMember iq))
  · exact Or.inr eq

/-- 地模型中的链接表读到实际共同赋值的一条边，包括补齐的位置。 -/
private theoremₛ js_gap_shared_link_value_l
    {ω X E slots width point pointSlot j q base g records members envs
      applications alphabet T routeSpace n F : M.Domain}
    (slotsω : M.MemberSubset slots ω) (pointRow : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) pointSlot point base)
    (slot : Js_gap_shared_slot_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) records members pointSlot j q)
    (space : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) E ω X) (baseFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) base ω X)
    (recordsFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) records applications alphabet)
    (product : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) alphabet T routeSpace)
    (routes : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω slots routeSpace)
    (joined : Js_gap_join_members_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω width records width n F members)
    (envsFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) envs applications E)
    (inputs : ∀ p f, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p f envs → Js_gap_join_inputs_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω point base records p f)
    (agree : ∀ p saved coordinate map f, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p saved members → (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).Codes saved coordinate map →
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p f envs → Js_gap_rename_agree_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) coordinate f g) :
    ∀ x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) j x g ↔ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) q x base := by
  obtain_dep ⟨p, data, label, route, saved, coordinate, map, i, pd, code, ps, pair, ij, src⟩ := slot
  obtain_dep ⟨_, _, other, otherSpace, otherCode⟩ := (product data).mp (recordsFn.output_mem_of_pairMember pd)
  have same := ((kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).injective code otherCode).2
  subst other
  obtain_dep ⟨arity, arityω, routeFn⟩ := (routes route).mp otherSpace
  obtain_dep ⟨f, _, pfᵣ⟩ := envsFn.2.2 p (recordsFn.input_mem_of_pairMember pd)
  obtain_dep ⟨args, argsFn, rows, fill⟩ :=
    (inputs p f pfᵣ).read_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) recordsFn pd code routeFn slotsω baseFn
  have column := js_gap_shared_column_l V joined pd ps pair
  have iω := column.1.1.input_mem_of_pairMember ij
  intro x
  refine ((agree p saved coordinate map f ps pair pfᵣ i j x ij).symm.trans (fill.2 i x)).trans ?_
  rcases src with iq | ⟨none, eq⟩
  · have iArity := routeFn.input_mem_of_pairMember iq
    constructor
    · rintro ⟨_, ⟨_, ix⟩ | ⟨outside, _⟩⟩
      · obtain_dep ⟨q', iq', q'x⟩ := (rows.2 i x).mp ix
        exact (routeFn.1.2 i q' q iq' iq) ▸ q'x
      · exact (outside iArity).elim
    · exact fun qx => ⟨iω, Or.inl ⟨iArity, (rows.2 i x).mpr ⟨q, iq, qx⟩⟩⟩
  · subst q
    have outside : ¬ M.mem i arity := fun hi =>
      let ⟨q, _, iq⟩ := routeFn.2.2 i hi
      none ⟨q, iq⟩
    constructor
    · rintro ⟨_, ⟨inside, _⟩ | ⟨_, rfl⟩⟩
      · exact (outside inside).elim
      · exact pointRow
    · exact fun px => ⟨iω, Or.inr ⟨outside, baseFn.1.2 pointSlot x point px pointRow⟩⟩

/-- 满足实参链接后，反射赋值和重建的公共赋值在整个原程序支撑上相同。 -/
private theoremₛ js_gap_shared_agree_l
    {ω X E slots width point pointSlot b base g records members envs
      applications alphabet T routeSpace n F links : M.Domain}
    (slotsω : M.MemberSubset slots ω) (pointRow : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) pointSlot point base)
    (space : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) E ω X) (baseFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) base ω X)
    (recordsFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) records applications alphabet)
    (product : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) alphabet T routeSpace)
    (routes : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω slots routeSpace)
    (joined : Js_gap_join_members_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω width records width n F members)
    (envsFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) envs applications E)
    (inputs : ∀ p f, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p f envs → Js_gap_join_inputs_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω point base records p f)
    (agree : ∀ p saved coordinate map f, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p saved members → (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).Codes saved coordinate map →
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p f envs → Js_gap_rename_agree_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) coordinate f g)
    (shared : ∀ j x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) j x g ↔ M.mem j ω ∧ Js_gap_join_env_value_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) members envs base j x)
    (linkRead : ∀ j q, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) j q links ↔ M.mem j b ∧
      Js_gap_shared_slot_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) records members pointSlot j q)
    (linksHold : ∀ j q, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) j q links → ∀ x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) j x base ↔ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) q x base) :
    Senv_agree_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) b base g := by
  classical
  intro j x jb
  by_cases used : ∃ q, Js_gap_shared_slot_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) records members pointSlot j q
  · obtain_dep ⟨q, source⟩ := used
    have edge := (linkRead j q).mpr ⟨jb, source⟩
    exact (linksHold j q edge x).trans
      (js_gap_shared_link_value_l V slotsω pointRow source space baseFn recordsFn product routes
        joined envsFn inputs agree x).symm
  · have absent : ¬ ∃ y, Js_gap_join_column_value_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) members envs j y := by
      rintro ⟨y, p, saved, coordinate, map, f, i, ps, pair, pf, ij, _⟩
      obtain_dep ⟨data, inAlphabet, pd⟩ := recordsFn.2.2 p (envsFn.input_mem_of_pairMember pf)
      obtain_dep ⟨label, _, route, _, code⟩ := (product data).mp inAlphabet
      by_cases hasArgument : ∃ q, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i q route
      · obtain_dep ⟨q, iq⟩ := hasArgument
        exact used ⟨q, p, data, label, route, saved, coordinate, map, i, pd, code, ps, pair, ij, Or.inl iq⟩
      · exact used ⟨pointSlot, p, data, label, route, saved, coordinate, map, i,
          pd, code, ps, pair, ij, Or.inr ⟨hasArgument, rfl⟩⟩
    exact ⟨fun jx => (shared j x).mpr ⟨baseFn.input_mem_of_pairMember jx, Or.inr ⟨absent, jx⟩⟩,
      fun jx => ((shared j x).mp jx).2.elim (fun h => (absent ⟨x, h⟩).elim) And.right⟩

/-- 共同根在支撑上一致时，每个候选仍在同一个专用见证槽中检验。 -/
private theoremₛ js_gap_shared_witness_agree_l
    {ω X R E n F b v j f g x : M.Domain}
    (program : Sfm_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω n F) (support : Sbound_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) F b) (hv : M.mem v n)
    (space : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) E ω X) (fE : M.mem f E) (gE : M.mem g E)
    (jω : M.mem j ω) (xX : M.mem x X) (agree : Senv_agree_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) b f g) :
    Js_gap_shared_witness_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E n F v j f x ↔ Js_gap_shared_witness_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E n F v j g x := by
  have transfer {f g : M.Domain} (hf : M.mem f E) (hg : M.mem g E) (same : Senv_agree_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) b f g) :
      Js_gap_shared_witness_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E n F v j f x → Js_gap_shared_witness_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E n F v j g x := by
    rintro ⟨a, update, truth⟩
    obtain_dep ⟨h, update', hFn⟩ := senv_update_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) ((space g).mp hg) jω xX
    have aE := (space a).mpr (update.function_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ((space f).mp hf) jω xX)
    exact ⟨h, update', (ssat_agree_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) program support space hv aE ((space h).mpr hFn)
      (same.update_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) update update')).mp truth⟩
  exact ⟨transfer fE gE agree, transfer gE fE (agree.symm_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))))⟩

/-- 在同一原应用处形成实际实参。编译守卫在完整共同赋值或其支撑等价赋值上精确读回原 K。 -/
private theoremₛ js_gap_shared_guard_key_l
    {ω source X R point L C S T D K E width slots records applications alphabet routeSpace
      n F members b pointSlot base g envs p data label route x : M.Domain}
    (hω : M.IsOmega ω) (model : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (table : Js_gap_ordered_skolem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point L C S T D K)
    (well : M.IsSetCodedWellOrder (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) L X)
    (widthω : M.mem width ω) (slotsω : M.MemberSubset slots ω)
    (space : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) E ω X) (baseE : M.mem base E) (gE : M.mem g E)
    (pointRow : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) pointSlot point base) (px : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p x base)
    (program : Sfm_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω n F) (support : Sbound_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) F b) (same : Senv_agree_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) b base g)
    (recordsFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) records applications alphabet)
    (product : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) alphabet T routeSpace)
    (routes : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω slots routeSpace)
    (joined : Js_gap_join_members_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω width records width n F members)
    (envsFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) envs applications E)
    (inputs : ∀ p f, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p f envs → Js_gap_join_inputs_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω point base records p f)
    (agree : ∀ p saved coordinate map f, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p saved members → (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).Codes saved coordinate map →
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p f envs → Js_gap_rename_agree_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) coordinate f g)
    (pWidth : M.mem p width) (pd : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p data records) (code : (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).Codes data label route) :
    ∃ arity args, M.mem arity ω ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) args arity X ∧
      Js_gap_internal_argument_slots_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) base route args ∧
      (Js_gap_shared_guard_test_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E n F records members pointSlot L p base ↔
        Js_gap_internal_reassignment_key_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K label args x) := by
  have fn := (space base).mp baseE
  have xX := fn.output_mem_of_pairMember px
  obtain_dep ⟨otherLabel, labelT, otherRoute, inSpace, otherCode⟩ :=
    (product data).mp (recordsFn.output_mem_of_pairMember pd)
  obtain ⟨sameLabel, sameRoute⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).injective code otherCode
  subst otherLabel
  subst otherRoute
  obtain_dep ⟨arity, arityω, routeFn⟩ := (routes route).mp inSpace
  obtain_dep ⟨f, _, pf⟩ := envsFn.2.2 p (recordsFn.input_mem_of_pairMember pd)
  obtain_dep ⟨args, argsFn, argsRows, fill⟩ :=
    (inputs p f pf).read_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) recordsFn pd code routeFn slotsω fn
  obtain_dep ⟨saved, ps, compiled⟩ := joined.lookup_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) pWidth pd
  obtain_dep ⟨tag, route', a, i, m, B, r, a', H, j, coord, map, v, dataCode, labelCode,
    original, renamed, savedCode, column, ij, rows, copy, rv, vIn, _⟩ := compiled.root_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V)
  obtain ⟨sameTag, sameRoute⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).injective code dataCode
  subst tag
  subst route'
  have rootEntry : Js_gap_shared_copy_root_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) members p data j v :=
    ⟨saved, coord, map, label, route, a, i, B, r, ps, savedCode, code, labelCode, original.1, ij, rv⟩
  have jω := column.1.1.output_mem_of_pairMember ij
  have witness (z : M.Domain) (hz : M.mem z X) :
      Js_gap_shared_witness_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E n F v j base z ↔ Ssk_wit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point a i args z :=
    (js_gap_shared_witness_agree_l V program support vIn space baseE gE jω hz same).trans
      (js_gap_join_updated_root_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) model original renamed rows copy rv column.1 ij arityω argsFn
        table.skolem.point fill space gE (agree p saved coord map f ps savedCode pf) hz).symm
  have minimum : Js_gap_shared_minimum_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E n F v j base x point L ↔
      Js_gap_ordered_witness_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point L a i args x :=
    or_congr (and_congr (witness x xX) (not_congr (exists_congr fun z =>
      and_congr_right fun hz => and_congr Iff.rfl (witness z hz))))
      (and_congr (not_congr (exists_congr fun z => and_congr_right fun hz => witness z hz)) Iff.rfl)
  have guard : Js_gap_shared_guard_test_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E n F records members pointSlot L p base ↔
      Js_gap_shared_minimum_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E n F v j base x point L := by
    constructor
    · rintro ⟨data', j', v', y, point', pd', rootEntry', py, pointRow', truth⟩
      have eq := recordsFn.1.2 p data data' pd pd'
      subst data'
      obtain_dep ⟨j₀, v₀, _, _, _, _, unique⟩ := js_gap_shared_copy_root_read_l V hω widthω joined pWidth pd
      obtain ⟨jj₀, vv₀⟩ := unique j v rootEntry
      obtain ⟨jj'₀, vv'₀⟩ := unique j' v' rootEntry'
      have sameJ := jj'₀.trans jj₀.symm
      have sameV := vv'₀.trans vv₀.symm
      have sameY := fn.1.2 p x y px py
      have samePoint := fn.1.2 pointSlot point point' pointRow pointRow'
      rw [sameJ, sameV, ← sameY, ← samePoint] at truth
      exact truth
    · exact fun truth => ⟨data, j, v, x, point, pd, rootEntry, px, pointRow, truth⟩
  refine ⟨arity, args, arityω, argsFn, argsRows, (guard.trans minimum).trans ?_⟩
  constructor
  · intro choice
    obtain_dep ⟨key, keyCode⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).total label args
    exact ⟨key, keyCode, (table.row_iff_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) well labelT arityω argsFn xX labelCode keyCode).mpr choice⟩
  · rintro ⟨key, keyCode, row⟩
    exact table.value_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) labelCode keyCode row

private theoremₛ js_gap_shared_read_composition_l
    {numbering base original route args assignment : M.Domain}
    (originalRoute : Js_gap_internal_argument_slots_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) numbering original route)
    (actualRoute : Js_gap_internal_argument_slots_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) base route args)
    (assignmentRows : ∀ x y, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x y assignment ↔
      ∃ p, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x p numbering ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p y base) :
    Js_gap_internal_reassignment_arguments_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) assignment original args := by
  intro i y
  refine (actualRoute.2 i y).trans ?_
  constructor
  · rintro ⟨p, ip, py⟩
    obtain_dep ⟨x, ix, xp⟩ := (originalRoute.2 i p).mp ip
    exact ⟨x, ix, (assignmentRows x y).mpr ⟨p, xp, py⟩⟩
  · rintro ⟨x, ix, xy⟩
    obtain_dep ⟨p, xp, py⟩ := (assignmentRows x y).mp xy
    exact ⟨p, (originalRoute.2 i p).mpr ⟨x, ix, xp⟩, py⟩

private theoremₛ js_gap_shared_initial_choice_l
    {ω source X point T D K seed hull trace value nodes active ranks rows
      width slots leaves applications numbering listing stages root base p data label route args : M.Domain}
    (certificate : Js_gap_internal_finite_dependency_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
      ω source X point T D K seed hull trace value nodes active ranks rows)
    (layout : Js_gap_internal_dependency_layout_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω seed value nodes active ranks
      width slots leaves applications numbering listing stages root)
    (entry : Js_gap_internal_numbered_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) listing rows numbering p data)
    (code : (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).Codes data label route) (actualRoute : Js_gap_internal_argument_slots_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) base route args)
    (originalValues : ∀ x j, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x j numbering → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) j x base)
    (fn : M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) base) (argsFn : M.IsSetRelation (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) args) {y : M.Domain}
    (py : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p y base) :
    Js_gap_internal_reassignment_key_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K label args y := by
  obtain_dep ⟨x, oldKey, tag, original, route', px, xKey, oldCode, dataCode, originalRoute⟩ := entry
  obtain ⟨sameTag, sameRoute⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).injective code dataCode
  subst tag
  subst route'
  have sameValue := fn.2 p x y (originalValues x p ((layout.inverse p x).mp px)) py
  subst y
  obtain_dep ⟨_, _, _, _, original', label', _, _, _, _, oldFn, _, labelCode, output, descent⟩ :=
    (certificate.row x oldKey xKey).1
  have sameOriginal := ((kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).injective oldCode labelCode).2
  subst original'
  have exactArgs (i z : M.Domain) : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i z args ↔ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i z original := by
    refine (actualRoute.2 i z).trans ⟨?_, ?_⟩
    · rintro ⟨k, ik, kz⟩
      obtain_dep ⟨w, iw, wk⟩ := (originalRoute.2 i k).mp ik
      exact (fn.2 k w z (originalValues w k wk) kz) ▸ iw
    · intro iz
      obtain_dep ⟨h, _, zh⟩ := layout.numbering.1.1.2.2 z (by
        obtain_dep ⟨j, _, zj⟩ := descent i z iz
        exact certificate.rankFunction.input_mem_of_pairMember zj)
      exact ⟨h, (originalRoute.2 i h).mpr ⟨z, iz, zh⟩, originalValues z h zh⟩
  have sameArgs := argsFn.eq_of_pairMember_iff (ZFC.models_zf_l V).1 oldFn.1.1 exactArgs
  subst args
  exact ⟨oldKey, oldCode, output⟩

private theoremₛ js_gap_shared_patch_initial_l
    {ω X E point pointSlot lo hi lower upper slots width
      n F records applications alphabet T routeSpace members b base : M.Domain}
    (hω : M.IsOmega ω) (widthω : M.mem width ω) (bω : M.mem b ω)
    (slotsBelow : M.MemberSubset slots width) (pointOutside : ¬ M.mem pointSlot b)
    (loOutside : ¬ M.mem lo b) (hiOutside : ¬ M.mem hi b)
    (pointRow : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) pointSlot point base) (loRow : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) lo lower base)
    (hiRow : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hi upper base)
    (baseFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) base ω X) (space : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) E ω X)
    (recordsFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) records applications alphabet)
    (product : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) alphabet T routeSpace) (routes : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω slots routeSpace)
    (joined : Js_gap_join_members_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω width records width n F members)
    (widthB : M.mem width b) :
    ∃ g, M.mem g E ∧ Senv_tail_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω b base g ∧
      (∀ p x, M.mem p width → (M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p x g ↔ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p x base)) ∧
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) pointSlot point g ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) lo lower g ∧
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hi upper g ∧
      ∀ j q, M.mem j b → Js_gap_shared_slot_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) records members pointSlot j q →
        ∀ x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) j x g ↔ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) q x g := by
  have slotsω : M.MemberSubset slots ω := fun p hp =>
    hω.transitive (ZF.modelsKP (ZFC.models_zf_l V)) width widthω p (slotsBelow p hp)
  obtain_dep ⟨envs, envsFn, envRows⟩ := js_gap_join_inputs_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) space baseFn
    (baseFn.output_mem_of_pairMember pointRow) slotsω recordsFn product routes
  obtain_dep ⟨joinedEnv, joinedE, low, agree, _⟩ := js_gap_join_shared_env_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V)
    hω widthω widthω joined recordsFn space baseFn envsFn
  obtain_dep ⟨g, gFn, head, tail⟩ := senv_patch_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) baseFn ((space joinedEnv).mp joinedE)
    (hω.transitive (ZF.modelsKP (ZFC.models_zf_l V)) b bω)
  have lowG (p x : M.Domain) (hp : M.mem p width) :
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p x g ↔ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p x base :=
    (head p x ((hω.members_areOrdinals (ZF.modelsKP (ZFC.models_zf_l V)) b bω).transitive width widthB p hp)).symm.trans (low p x hp)
  have tailRow {p x : M.Domain} (px : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p x base) (outside : ¬ M.mem p b) :
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p x g := (tail p (baseFn.input_mem_of_pairMember px) outside x).mp px
  refine ⟨g, (space g).mpr gFn, tail, lowG, tailRow pointRow pointOutside, tailRow loRow loOutside,
    tailRow hiRow hiOutside, ?_⟩
  intro j q jb src x
  have readQ : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) q x base ↔ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) q x g := by
    rcases js_gap_shared_destination_l V src recordsFn product routes slotsBelow with lowQ | sameQ
    · exact (lowG q x lowQ).symm
    · rw [sameQ]
      exact tail pointSlot (baseFn.input_mem_of_pairMember pointRow) pointOutside x
  exact (head j x jb).symm.trans
    ((js_gap_shared_link_value_l V slotsω pointRow src space baseFn recordsFn product routes joined
      envsFn (fun p f pf => ((envRows p f).mp pf).2) agree x).trans readQ)

section SeedSyntax

variable {𝒞 : OrderedPairConvention} (J : 𝒞.Interpretation M)

private set_predicate Js_gap_shared_fixed_value_d / js_gap_shared_fixed_value_m
    (leaves listing fixed fixedSlots j x) in M using J :=
  ⟪∃ p ∈ leaves, x ∈ fixed ∧ js_shared_entry(p, x, listing) ∧ js_shared_entry(p, j, fixedSlots)⟫

private set_predicate Js_gap_shared_seed_test_d / js_gap_shared_seed_test_m
    (listing fixed fixedSlots lo p f) in M using J :=
  ⟪∃ x y, js_shared_entry(p, x, listing) ∧ js_shared_entry(p, y, f) ∧
    ((x ∈ fixed ∧ ∃ q, js_shared_entry(p, q, fixedSlots) ∧ js_shared_entry(q, y, f)) ∨
     (x ∉ fixed ∧ ∃ z, js_shared_entry(lo, z, f) ∧ y ∈ z))⟫

end SeedSyntax

/-- 给原厚种子分配互异的固定尾部参数，低插槽仍取原依赖图的节点。 -/
private theoremₛ js_gap_shared_seed_parameters_l
    {ω X nodes slots leaves width listing fixed lower upper point b : M.Domain}
    (hω : M.IsOmega ω) (bω : M.mem b ω) (widthB : M.mem width b)
    (slotsBelow : M.MemberSubset slots width) (listingFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) listing slots nodes)
    (nodesX : M.MemberSubset nodes X) (pointX : M.mem point X)
    (loX : M.mem lower X) (hiX : M.mem upper X) :
    ∃ lo hi fixedSlots base, M.mem lo ω ∧ M.mem hi ω ∧ ¬ M.mem lo b ∧ ¬ M.mem hi b ∧
      M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) fixedSlots ω ω ∧
      (∀ p q, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p q fixedSlots → ¬ M.mem q b) ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) base ω X ∧
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) b point base ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) lo lower base ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hi upper base ∧
      (∀ p x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p x listing → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p x base) ∧
      (∀ p q x, M.mem p leaves → M.mem x fixed → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p x listing →
        M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p q fixedSlots → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) q x base) ∧
      ∀ j x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) j x base → ¬ M.mem j b →
        x = point ∨ x = lower ∨ x = upper ∨ M.mem x fixed := by
  obtain_dep ⟨lo, succ, loω⟩ := hω.1.2 b bω
  obtain_dep ⟨hi, succ', hiω⟩ := hω.1.2 lo loω
  obtain_dep ⟨tag, succ'', tagω⟩ := hω.1.2 hi hiω
  have bHi := (succ' b).mpr (Or.inl succ.predecessor_mem)
  have bTag := (succ'' b).mpr (Or.inl bHi)
  have loTag := (succ'' lo).mpr (Or.inl succ'.predecessor_mem)
  have hiTag := succ''.predecessor_mem
  have noBack {x y : M.Domain} (yω : M.mem y ω) (xy : M.mem x y) : ¬ M.mem y x :=
    fun yx => KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) y ((hω.members_areOrdinals (ZF.modelsKP (ZFC.models_zf_l V)) y yω).transitive x xy y yx)
  have noEq {x y : M.Domain} (xy : M.mem x y) : x ≠ y :=
    fun eq => KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) y (eq ▸ xy)
  have loOutside := noBack loω succ.predecessor_mem
  have hiOutside := noBack hiω bHi
  obtain_dep ⟨fixedSlots, fixedMove, fixedRead⟩ := js_gap_internal_label_coordinate_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω tagω
  have outsideTag {p q : M.Domain} (pq : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p q fixedSlots) : ¬ M.mem q tag :=
    js_gap_internal_label_coordinate_above_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω tagω ((fixedRead p q).mp pq).1 ((fixedRead p q).mp pq).2
  have outside {p q : M.Domain} (pq : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p q fixedSlots) : ¬ M.mem q b :=
    fun qb => outsideTag pq ((hω.members_areOrdinals (ZF.modelsKP (ZFC.models_zf_l V)) tag tagω).transitive b bTag q qb)
  classical
  obtainₛ preserve, preserveFn, preserveRead := ⟪q ∈ ω ↦ x ∈ X |
    Js_gap_shared_fixed_value_d(leaves, listing, fixed, fixedSlots, q, x) ∨
    ((¬ ∃ y, Js_gap_shared_fixed_value_d(leaves, listing, fixed, fixedSlots, q, y)) ∧ x = point)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  case total =>
    intro q _
    by_cases hit : ∃ x, Js_gap_shared_fixed_value_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) leaves listing fixed fixedSlots q x
    · exact hit.imp (fun _ hx => Or.inl hx)
    · exact ⟨point, Or.inr ⟨hit, rfl⟩⟩
  case unique =>
    intro q _ x y hx hy
    rcases hx with hx | ⟨none, rfl⟩
    · rcases hy with hy | ⟨none, _⟩
      · obtain_dep ⟨p, _, _, px, pq⟩ := hx
        obtain_dep ⟨p', _, _, p'y, p'q⟩ := hy
        have same := fixedMove.2 p p' q pq p'q
        exact listingFn.1.2 p x y px (same.symm ▸ p'y)
      · exact (none ⟨x, hx⟩).elim
    · rcases hy with hy | ⟨_, rfl⟩
      · exact (none ⟨y, hy⟩).elim
      · rfl
  case bound =>
    intro q x _ hx
    rcases hx with ⟨p, _, _, px, _⟩ | ⟨_, rfl⟩
    · exact nodesX x (listingFn.output_mem_of_pairMember px)
    · exact pointX
  obtain_dep ⟨f₁, upd₁, fn₁⟩ := senv_update_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) preserveFn loω loX
  obtain_dep ⟨f₂, upd₂, fn₂⟩ := senv_update_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) fn₁ hiω hiX
  obtain_dep ⟨core, fill, coreFn⟩ :=
    senv_fill_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) (ω := ω) (listingFn.mono_target_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) nodesX) pointX
  obtain_dep ⟨base, baseFn, head, tail⟩ := senv_patch_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) fn₂ coreFn (hω.transitive (ZF.modelsKP (ZFC.models_zf_l V)) b bω)
  have pointValue : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) b point preserve := by
    refine (preserveRead b point).mpr ⟨bω, Or.inr ⟨?_, rfl⟩⟩
    rintro ⟨x, p, _, _, _, pb⟩
    exact outsideTag pb bTag
  have tailRow {p x : M.Domain} (px : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p x f₂) (notB : ¬ M.mem p b) :
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p x base := (tail p (fn₂.input_mem_of_pairMember px) notB x).mp px
  have preserveRow {p x : M.Domain} (px : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p x preserve) (pLo : p ≠ lo) (pHi : p ≠ hi) :
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p x f₂ :=
    (upd₂.2 p x).mpr (Or.inr ⟨pHi, (upd₁.2 p x).mpr (Or.inr ⟨pLo, px⟩)⟩)
  refine ⟨lo, hi, fixedSlots, base, loω, hiω, loOutside, hiOutside, fixedMove,
    (fun p q pq => outside pq), baseFn, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact tailRow (preserveRow pointValue (noEq succ.predecessor_mem) (noEq bHi)) (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) b)
  · exact tailRow ((upd₂.2 lo lower).mpr
      (Or.inr ⟨noEq succ'.predecessor_mem, (upd₁.2 lo lower).mpr (Or.inl ⟨rfl, rfl⟩)⟩)) loOutside
  · exact tailRow ((upd₂.2 hi upper).mpr (Or.inl ⟨rfl, rfl⟩)) hiOutside
  · intro p x px
    have pSlots := listingFn.input_mem_of_pairMember px
    have pb := (hω.members_areOrdinals (ZF.modelsKP (ZFC.models_zf_l V)) b bω).transitive width widthB p (slotsBelow p pSlots)
    exact (head p x pb).mp ((fill.2 p x).mpr
      ⟨hω.transitive (ZF.modelsKP (ZFC.models_zf_l V)) b bω p pb, Or.inl ⟨pSlots, px⟩⟩)
  · intro p q x hp hx px pq
    apply tailRow _ (outside pq)
    exact preserveRow ((preserveRead q x).mpr ⟨fixedMove.1.output_mem_of_pairMember pq,
      Or.inl ⟨p, hp, hx, px, pq⟩⟩)
      (fun eq => outsideTag pq (eq.symm ▸ loTag)) (fun eq => outsideTag pq (eq.symm ▸ hiTag))
  · intro j x jx notB
    have inTail := (tail j (baseFn.input_mem_of_pairMember jx) notB x).mpr jx
    rcases (upd₂.2 j x).mp inTail with ⟨_, eq⟩ | ⟨_, prev⟩
    · exact Or.inr (Or.inr (Or.inl eq))
    rcases (upd₁.2 j x).mp prev with ⟨_, eq⟩ | ⟨_, prev⟩
    · exact Or.inr (Or.inl eq)
    rcases ((preserveRead j x).mp prev).2 with ⟨_, _, hx, _, _⟩ | ⟨_, eq⟩
    · exact Or.inr (Or.inr (Or.inr hx))
    · exact Or.inl eq

private theoremₛ js_gap_shared_append_seed_guards_l
    {ω source X R A E width slots nodes leaves listing fixed fixedSlots lo n F r : M.Domain}
    (hω : M.IsOmega ω) (model : Spred_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X A R)
    (space : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) E ω X) (widthω : M.mem width ω)
    (leavesIn : M.MemberSubset leaves slots) (slotsBelow : M.MemberSubset slots width)
    (listingFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) listing slots nodes)
    (move : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) fixedSlots ω ω) (loω : M.mem lo ω)
    (base : Sfm_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω n F) (root : M.mem r n) :
    ∃ m G k, Sbuild_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω n F m G k ∧ ∀ f, M.mem f E →
      (Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E G m k f ↔ Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E F n r f ∧
        ∀ p, M.mem p leaves → Js_gap_shared_seed_test_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) listing fixed fixedSlots lo p f) := by
  classical
  obtainₛ pool, product := ⟪leaves × E⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  obtainₛ tests, readTests := ⟪t ∈ pool | ∃ p f, js_shared_pair(t, p, f) ∧
    Js_gap_shared_seed_test_d(listing, fixed, fixedSlots, lo, p, f)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  have test {p f : M.Domain} (pLeaves : M.mem p leaves) (hf : M.mem f E) :
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p f tests ↔ Js_gap_shared_seed_test_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) listing fixed fixedSlots lo p f := by
    constructor
    · rintro ⟨t, code, ht⟩
      obtain_dep ⟨_, p', f', pair, truth⟩ := (readTests t).mp ht
      obtain ⟨rfl, rfl⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).injective code pair
      exact truth
    · intro truth
      obtain_dep ⟨t, code⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).total p f
      exact ⟨t, code, (readTests t).mpr ⟨(product t).mpr ⟨p, pLeaves, f, hf, code⟩, p, f, code, truth⟩⟩
  have below : M.MemberSubset leaves width := fun p h => slotsBelow p (leavesIn p h)
  obtain_dep ⟨m, G, k, built, read⟩ := js_gap_shared_append_conjunction_l V
    (X := X) (R := R) hω widthω below (tests := tests) base root (by
      intro p pLeaves u P program _
      have pω := hω.transitive (ZF.modelsKP (ZFC.models_zf_l V)) width widthω p (below p pLeaves)
      obtain_dep ⟨x, _, px⟩ := listingFn.2.2 p (leavesIn p pLeaves)
      by_cases xFixed : M.mem x fixed
      · obtain_dep ⟨q, qω, pq⟩ := move.1.2.2 p pω
        obtain_dep ⟨l, H, eq, readEq⟩ := sfm_eq_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω program pω qω
        refine ⟨l, H, u, eq, fun f fE => ?_⟩
        have fn := (space f).mp fE
        obtain_dep ⟨y, _, py⟩ := fn.2.2 p pω
        obtain_dep ⟨z, _, qz⟩ := fn.2.2 q qω
        refine (readEq X R E f y z space fE py qz).trans (Iff.trans ?_ (test pLeaves fE).symm)
        constructor
        · intro h
          exact ⟨x, y, px, py, Or.inl ⟨xFixed, q, pq, h.symm ▸ qz⟩⟩
        · rintro ⟨x', y', px', py', h⟩
          have xx := listingFn.1.2 p x x' px px'
          have yy := fn.1.2 p y y' py py'
          subst x'
          subst y'
          rcases h with ⟨_, q', pq', q'y⟩ | ⟨outside, _⟩
          · exact fn.1.2 q y z ((move.1.1.2 p q' q pq' pq) ▸ q'y) qz
          · exact (outside xFixed).elim
      · obtain_dep ⟨cap, capω, pCap, loCap⟩ := js_gap_shared_nat_upper_l V hω pω loω
        let φ : Formula 1 2 := pr_mem_m (.bound 0) (.bound 1)
        let vars : Fin 2 → M.Domain := Fin.cases p (fun _ => lo)
        have varCap : ∀ i, M.mem (vars i) cap := Fin.cases pCap (fun _ => loCap)
        obtain_dep ⟨l, H, s, membership, compute⟩ :=
          sfm_template_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω program φ (pr_mem_closed_l _ _ rfl rfl) vars capω varCap
        refine ⟨l, H, s, membership, fun f fE => ?_⟩
        have fn := (space f).mp fE
        obtain_dep ⟨y, yX, py⟩ := fn.2.2 p pω
        obtain_dep ⟨z, zX, lz⟩ := fn.2.2 lo loω
        let U := smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R) model.1.2.1
        let y₀ : U.Domain := ⟨y, yX⟩
        let z₀ : U.Domain := ⟨z, zX⟩
        let ρ : Env U 2 := ⟨Fin.cases y₀ (fun _ => z₀), fun _ => y₀⟩
        have envRows : ∀ i, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (vars i) (ρ.bound i).val f := Fin.cases py (fun _ => lz)
        have readMem : Formula.satisfies ρ φ ↔ M.mem y z :=
          pr_mem_sat_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZF.modelsKP (ZFC.models_zf_l V)) model ρ (.bound 0) (.bound 1)
        refine ((compute X R model.1.2.1 E space f fE ρ envRows).trans readMem).trans
          (Iff.trans ?_ (test pLeaves fE).symm)
        constructor
        · exact fun yz => ⟨x, y, px, py, Or.inr ⟨xFixed, z, lz, yz⟩⟩
        · rintro ⟨x', y', px', py', h⟩
          have xx := listingFn.1.2 p x x' px px'
          have yy := fn.1.2 p y y' py py'
          subst x'
          subst y'
          rcases h with ⟨inside, _⟩ | ⟨_, z', lz', yz'⟩
          · exact (xFixed inside).elim
          · exact (fn.1.2 lo z' z lz' lz) ▸ yz')
  exact ⟨m, G, k, built, fun f fE => (read f fE).trans (and_congr_right fun _ =>
    ⟨fun h p hp => (test hp fE).mp (h p hp), fun h p hp => (test hp fE).mpr (h p hp)⟩)⟩

/-- 一条实际原结构公式同时检查专用列、所有规范应用、种子及 Mitchell 界。 -/
private theoremₛ js_gap_shared_bounded_body_l
    {ω source X R A α γ L E width slots nodes leaves applications alphabet records members
      listing fixed fixedSlots pointSlot lo rootSlot hi n F b indices links : M.Domain}
    (hω : M.IsOmega ω) (model : Spred_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X A R)
    (oa : M.IsOrdinal α) (level : Ja_value_d A α X)
    (og : M.IsOrdinal γ) (order : Ra_order_value_d A γ X L)
    (space : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) E ω X) (widthω : M.mem width ω)
    (bω : M.mem b ω) (pointω : M.mem pointSlot ω)
    (loω : M.mem lo ω) (rootω : M.mem rootSlot ω) (hiω : M.mem hi ω)
    (leavesIn : M.MemberSubset leaves slots) (slotsBelow : M.MemberSubset slots width)
    (appsBelow : M.MemberSubset applications width)
    (listingFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) listing slots nodes)
    (fixedMove : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) fixedSlots ω ω)
    (recordsFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) records applications alphabet)
    (joined : Js_gap_join_members_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω width records width n F members)
    (indicesB : M.MemberSubset indices b) (linksFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) links indices ω)
    (raw : Sfm_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω n F) :
    ∃ m G k, Sbuild_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω n F m G k ∧
      ∀ f point lower root upper, M.mem f E → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) pointSlot point f →
        M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) lo lower f → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) rootSlot root f → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hi upper f →
        (Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E G m k f ↔
          (∀ j q, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) j q links → ∀ x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) j x f ↔ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) q x f) ∧
          (∀ p, M.mem p applications → Js_gap_shared_guard_test_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E n F records members pointSlot L p f) ∧
          (∀ p, M.mem p leaves → Js_gap_shared_seed_test_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) listing fixed fixedSlots lo p f) ∧
          M.mem lower root ∧ M.mem root upper) := by
  obtain_dep ⟨n₁, F₁, start, readStart⟩ := sfm_eq_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω raw pointω pointω
  obtain_dep ⟨n₂, F₂, r₂, linkBuild, readLinks⟩ :=
    js_gap_shared_append_equalities_l V (R := R) hω bω indicesB space linksFn start.program start.root
  obtain_dep ⟨n₃, F₃, r₃, guard, readGuard⟩ :=
    js_gap_shared_append_canonical_guards_l V hω model oa level og order space widthω appsBelow pointω
      recordsFn joined raw (start.comp (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) linkBuild)
  obtain_dep ⟨n₄, F₄, r₄, seeds, readSeeds⟩ :=
    js_gap_shared_append_seed_guards_l V (fixed := fixed) hω model space widthω leavesIn
      slotsBelow listingFn fixedMove loω guard.program guard.root
  obtain_dep ⟨aux, auxω, loAux, hiAux⟩ := js_gap_shared_nat_upper_l V hω loω hiω
  obtain_dep ⟨cap, capω, auxCap, rootCap⟩ := js_gap_shared_nat_upper_l V hω auxω rootω
  have lift := (hω.members_areOrdinals (ZF.modelsKP (ZFC.models_zf_l V)) cap capω).transitive aux auxCap
  obtain_dep ⟨m, G, k, bounds, readBounds⟩ :=
    js_gap_append_predicate_bounds_l (ZFC.models_zf_l V) hω model space seeds.program seeds.root
      capω (lift lo loAux) rootCap (lift hi hiAux)
  refine ⟨m, G, k, (guard.comp (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) seeds).comp (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) bounds,
    fun f point lower root upper fE pointRow loRow rootRow hiRow => ?_⟩
  rw [readBounds f lower root upper fE loRow rootRow hiRow, readSeeds f fE, readGuard f fE, readLinks f fE]
  have trivialRoot := (readStart X R E f point point space fE pointRow pointRow).mpr rfl
  simp only [trivialRoot, true_and, and_assoc]

/-- 由实参等式重建完整的共同赋值，再在各应用位置读回实际规范行。 -/
private theoremₛ js_gap_shared_read_all_l
    {ω source X R point L C S T D K E width slots records applications alphabet routeSpace
      n F members b links pointSlot f : M.Domain}
    (hω : M.IsOmega ω) (model : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (table : Js_gap_ordered_skolem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point L C S T D K)
    (well : M.IsSetCodedWellOrder (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) L X)
    (space : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) E ω X) (fE : M.mem f E)
    (widthω : M.mem width ω) (slotsBelow : M.MemberSubset slots width)
    (appsBelow : M.MemberSubset applications width) (pointRow : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) pointSlot point f)
    (program : Sfm_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω n F) (support : Sbound_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) F b)
    (recordsFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) records applications alphabet)
    (product : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) alphabet T routeSpace) (routes : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω slots routeSpace)
    (joined : Js_gap_join_members_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω width records width n F members)
    (linkRead : ∀ j q, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) j q links ↔ M.mem j b ∧
      Js_gap_shared_slot_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) records members pointSlot j q)
    (linksHold : ∀ j q, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) j q links → ∀ x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) j x f ↔ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) q x f) :
    ∀ p data label route y, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p data records → (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).Codes data label route →
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p y f → ∃ arity args, M.mem arity ω ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) args arity X ∧
        Js_gap_internal_argument_slots_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) f route args ∧
        (Js_gap_shared_guard_test_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E n F records members pointSlot L p f ↔
          Js_gap_internal_reassignment_key_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K label args y) := by
  have fn := (space f).mp fE
  have slotsω : M.MemberSubset slots ω := fun p hp => hω.transitive (ZF.modelsKP (ZFC.models_zf_l V)) width widthω p (slotsBelow p hp)
  obtain_dep ⟨envs, envsFn, envRows⟩ := js_gap_join_inputs_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) space fn table.skolem.point slotsω
    recordsFn product routes
  have inputs p a (pa : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p a envs) := ((envRows p a).mp pa).2
  obtain_dep ⟨g, gE, _, agree, shared⟩ := js_gap_join_shared_env_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω widthω widthω joined
    recordsFn space fn envsFn
  have same := js_gap_shared_agree_l V slotsω pointRow space fn recordsFn product routes joined
    envsFn inputs agree shared linkRead linksHold
  intro p data label route y pd code py
  exact js_gap_shared_guard_key_l V hω model table well widthω slotsω space fE gE pointRow py
    program support same recordsFn product routes joined envsFn inputs agree
    (appsBelow p (recordsFn.input_mem_of_pairMember pd)) pd code

/-- 共用赋值读回原节点赋值图和实参档案，交给原依赖图验证器。 -/
private theoremₛ js_gap_shared_checked_assignment_l
    {ω source X point C S T D K seed hull trace value nodes active ranks rows
      width slots leaves applications numbering listing stages rootSlot
      records alphabet f N root : M.Domain}
    (hω : M.IsOmega ω)
    (certificate : Js_gap_internal_finite_dependency_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
      ω source X point T D K seed hull trace value nodes active ranks rows)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C S T D K)
    (layout : Js_gap_internal_dependency_layout_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω seed value nodes active ranks
      width slots leaves applications numbering listing stages rootSlot)
    (fFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) f ω N) (sub : M.MemberSubset N X)
    (rootRow : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) rootSlot root f)
    (recordsFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) records applications alphabet)
    (readRecords : ∀ p data, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p data records ↔
      M.mem p applications ∧ Js_gap_internal_numbered_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) listing rows numbering p data)
    (read : ∀ p data label route y, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p data records → (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).Codes data label route →
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p y f → ∃ arity args, M.mem arity ω ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) args arity X ∧
        Js_gap_internal_argument_slots_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) f route args ∧
        Js_gap_internal_reassignment_key_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K label args y) :
    ∃ assignment arguments, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) assignment nodes N ∧
      (∀ x y, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x y assignment ↔
        ∃ p, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x p numbering ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p y f) ∧
      Js_gap_internal_reassignment_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C T K nodes active trace ranks rows
        S assignment arguments value root := by
  obtain_dep ⟨assignment, assignmentFn, assignmentRows, rootRead⟩ := layout.evaluate_l V hω fFn
  have fn := assignmentFn.mono_target_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) sub
  obtainₛ seedNodes, seedRead := ⟪x ∈ nodes | x ∈ seed⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  obtainₛ seedValues, cut := ⟪assignment ↾ seedNodes⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  have assigned : Js_gap_internal_reassignment_table_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K seed rows seedValues nodes assignment := by
    refine ⟨fn, fun x y xy => ?_⟩
    have xNodes := fn.input_mem_of_pairMember xy
    by_cases xSeed : M.mem x seed
    · exact Or.inl ⟨xSeed, (cut.2 x y).mpr ⟨(seedRead x).mpr ⟨xNodes, xSeed⟩, xy⟩⟩
    have xActive := (certificate.activeSpec x).mpr ⟨xNodes, xSeed⟩
    obtain_dep ⟨p, xp, py⟩ := (assignmentRows x y).mp xy
    have pApps := (layout.applications p).mpr
      ⟨layout.numbering.1.1.output_mem_of_pairMember xp, x, (layout.inverse p x).mpr xp, xActive⟩
    obtain_dep ⟨data, _, pd⟩ := recordsFn.2.2 p pApps
    obtain_dep ⟨x', oldKey, label, original, route, px', x'Key, oldCode, code, originalRoute⟩ :=
      ((readRecords p data).mp pd).2
    have xx := layout.listing.1.1.1.2 p x x' ((layout.inverse p x).mpr xp) px'
    subst x'
    obtain_dep ⟨arity, args, arityω, argsFn, actualRoute, key, keyCode, output⟩ :=
      read p data label route y pd code py
    have coordinates := js_gap_shared_read_composition_l V originalRoute actualRoute assignmentRows
    obtain_dep ⟨_, _, _, _, other, tag, _, _, _, _, _, tagT, tagCode, _, descent⟩ :=
      (certificate.row x oldKey x'Key).1
    obtain ⟨sameLabel, sameArgs⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).injective tagCode oldCode
    subst tag
    subst other
    have originalDom i : M.mem i arity ↔ ∃ z, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i z original := by
      constructor
      · intro ia
        obtain_dep ⟨t, _, it⟩ := argsFn.2.2 i ia
        obtain_dep ⟨z, iz, _⟩ := (coordinates i t).mp it
        exact ⟨z, iz⟩
      · rintro ⟨z, iz⟩
        obtain_dep ⟨j, _, zj⟩ := descent i z iz
        obtain_dep ⟨t, _, zt⟩ := fn.2.2 z (certificate.rankFunction.input_mem_of_pairMember zj)
        exact argsFn.input_mem_of_pairMember ((coordinates i t).mpr ⟨z, iz, zt⟩)
    exact Or.inr ⟨xSeed, oldKey, label, original, arity, args, key, x'Key, oldCode, arityω, tagT,
      ⟨originalDom, argsFn, fun i t it => (coordinates i t).mp it⟩, keyCode, output⟩
  obtain_dep ⟨arguments, argumentsFn, rowRead⟩ := certificate.reassignment_argument_archive_l V skolem assigned
  exact ⟨assignment, arguments, assignmentFn, assignmentRows,
    js_gap_internal_reassignment_of_graphs_l V certificate skolem fn argumentsFn ((rootRead root).mpr rootRow) rowRead⟩

/-- 同一旧壳反射全部原依赖行。输出的实参档案和根都由一张旧壳赋值读得。 -/
theoremₛ Js_gap_internal_finite_dependency_d.reflect_shared_canonical_l
    {ω source X R A α γ point L C S T D K seed hull trace value nodes active ranks rows
      oldSeed N fixed lower upper : M.Domain}
    (certificate : Js_gap_internal_finite_dependency_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
      ω source X point T D K seed hull trace value nodes active ranks rows)
    (hω : M.IsOmega ω) (model : Spred_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X A R)
    (oa : M.IsOrdinal α) (level : Ja_value_d A α X)
    (og : M.IsOrdinal γ) (order : Ra_order_value_d A γ X L)
    (table : Js_gap_ordered_skolem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point L C S T D K)
    (sourceHull : M.MemberSubset hull X) (oldHull : Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K oldSeed N)
    (fixedN : M.MemberSubset fixed N) (lowerN : M.mem lower N) (upperN : M.mem upper N)
    (lowerValue : M.mem lower value) (valueUpper : M.mem value upper)
    (initialSeeds : ∀ x, M.mem x nodes → M.mem x seed → ¬ M.mem x fixed → M.mem x lower) :
    ∃ assignment arguments root, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) assignment nodes N ∧
      Js_gap_internal_bounded_reassignment_body_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C T K nodes active
        trace ranks rows S seed fixed assignment arguments value root lower upper := by
  obtain_dep ⟨width, slots, leaves, applications, numbering, listing, stages, rootSlot, layout⟩ :=
    certificate.layout_l V
  obtain_dep ⟨zero, empty, zeroω⟩ := hω.1.1
  have emptyProgram : Sfm_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω zero zero :=
    ⟨zeroω, Structure.IsSequenceOfLength.empty (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) empty, fun _ _ ⟨p, _, hp⟩ => (empty p hp).elim⟩
  obtain_dep ⟨records, routeSpace, alphabet, n, F, members, routes, product, recordsFn, recordsRead,
    raw, _, joined, _⟩ := certificate.join_programs_l V hω table.skolem layout emptyProgram
  obtain_dep ⟨cap, capω, bounded⟩ := sbound_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω raw
  obtain_dep ⟨b, bω, capB, widthB⟩ := js_gap_shared_nat_upper_l V hω capω layout.widthMem
  have bOrd := hω.members_areOrdinals (ZF.modelsKP (ZFC.models_zf_l V)) b bω
  have support : Sbound_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) F b := fun r i j row =>
    let ⟨iCap, jCap⟩ := bounded r i j row
    ⟨bOrd.transitive cap capB i iCap, bOrd.transitive cap capB j jCap⟩
  have leafSlots : M.MemberSubset leaves slots := fun p hp => ((layout.leaves p).mp hp).1
  have appSlots : M.MemberSubset applications width := fun p hp =>
    layout.slotsBelow p ((layout.applications p).mp hp).1
  have slotsω : M.MemberSubset slots ω := fun p hp =>
    hω.transitive (ZF.modelsKP (ZFC.models_zf_l V)) width layout.widthMem p (layout.slotsBelow p hp)
  have rootIn := layout.numbering.1.1.output_mem_of_pairMember layout.rootRow
  have rootω := slotsω rootSlot rootIn
  have nodesX : M.MemberSubset nodes X := fun x hx => sourceHull x (certificate.subsetHull x hx)
  have subN := oldHull.2.1
  have pointOld := table.skolem.point_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω model.1 oldHull.2.2.1
  have well := (ra_order_coherence_l (ZF.models_kpi_l (ZFC.models_zf_l V)) og order).2.1
  obtain_dep ⟨lo, hi, fixedSlots, base, loω, hiω, loOutside, hiOutside, fixedMove, fixedOutside,
    baseFn, basePoint, baseLo, baseHi, baseOriginal, baseFixed, tailValue⟩ :=
    js_gap_shared_seed_parameters_l V hω bω widthB layout.slotsBelow layout.listing.1.1 nodesX
      table.skolem.point (subN lower lowerN) (subN upper upperN) (leaves := leaves) (fixed := fixed)
  obtainₛ E, space := ⟪ω ⟶ X⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  obtain_dep ⟨f, fE, fTail, fLow, fPoint, fLo, fHi, fLinks⟩ :=
    js_gap_shared_patch_initial_l V hω layout.widthMem bω layout.slotsBelow
      (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) b) loOutside hiOutside basePoint baseLo baseHi baseFn space recordsFn
      product routes joined widthB
  have fFn := (space f).mp fE
  have original (x p : M.Domain) (xp : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x p numbering) : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p x f :=
    (fLow p x (layout.slotsBelow p (layout.numbering.1.1.output_mem_of_pairMember xp))).mpr
      (baseOriginal p x ((layout.inverse p x).mpr xp))
  have fRoot := original value rootSlot layout.rootRow
  have tailFixed {p q x : M.Domain} (pLeaves : M.mem p leaves) (xFixed : M.mem x fixed)
      (px : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p x listing) (pq : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p q fixedSlots) :
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) q x f :=
    (fTail q (fixedMove.1.output_mem_of_pairMember pq) (fixedOutside p q pq) x).mp
      (baseFixed p q x pLeaves xFixed px pq)
  obtain_dep ⟨indices, links, indicesB, linksFn, linkRead⟩ :=
    js_gap_shared_argument_links_l V (b := b) bω slotsω recordsFn product routes joined
  obtain_dep ⟨m, G, k, body, readBody⟩ :=
    js_gap_shared_bounded_body_l V (fixed := fixed) hω model oa level og order space layout.widthMem
      bω bω loω rootω hiω leafSlots layout.slotsBelow appSlots layout.listing.1.1 fixedMove
      recordsFn joined indicesB linksFn raw
  have fLinkRead j q (jq : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) j q links) :=
    fLinks j q ((linkRead j q).mp jq).1 ((linkRead j q).mp jq).2
  have readInitial := js_gap_shared_read_all_l V hω model.1 table well space fE layout.widthMem
    layout.slotsBelow appSlots fPoint raw support recordsFn product routes joined linkRead fLinkRead
  have fGuards (p : M.Domain) (hp : M.mem p applications) :
      Js_gap_shared_guard_test_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E n F records members b L p f := by
    obtain_dep ⟨data, _, pd⟩ := recordsFn.2.2 p hp
    obtain_dep ⟨x, oldKey, tag, oldArgs, route, px, xKey, oldCode, code, originalRoute⟩ :=
      ((recordsRead p data).mp pd).2
    have entry : Js_gap_internal_numbered_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) listing rows numbering p data :=
      ⟨x, oldKey, tag, oldArgs, route, px, xKey, oldCode, code, originalRoute⟩
    have py := original x p ((layout.inverse p x).mp px)
    obtain_dep ⟨_, args, _, argsFn, actualRoute, read⟩ := readInitial p data tag route x pd code py
    exact read.mpr (js_gap_shared_initial_choice_l V certificate layout entry code actualRoute
      original fFn.1 argsFn.1.1 py)
  have fSeeds (p : M.Domain) (hp : M.mem p leaves) :
      Js_gap_shared_seed_test_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) listing fixed fixedSlots lo p f := by
    obtain_dep ⟨pSlots, x, px, xSeed⟩ := (layout.leaves p).mp hp
    have py := original x p ((layout.inverse p x).mp px)
    refine ⟨x, x, px, py, ?_⟩
    rcases Classical.em (M.mem x fixed) with xFixed | outside
    · obtain_dep ⟨q, _, pq⟩ := fixedMove.1.2.2 p (slotsω p pSlots)
      exact Or.inl ⟨xFixed, q, pq, tailFixed hp xFixed px pq⟩
    · exact Or.inr ⟨outside, lower, fLo,
        initialSeeds x (layout.listing.1.1.output_mem_of_pairMember px) xSeed outside⟩
  have initial := (readBody f point lower value upper fE fPoint fLo fRoot fHi).mpr
    ⟨fLinkRead, fGuards, fSeeds, lowerValue, valueUpper⟩
  have tailOld (i x : M.Domain) (ix : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i x f) (outside : ¬ M.mem i b) :
      M.mem x N := by
    have ixBase := (fTail i (fFn.input_mem_of_pairMember ix) outside x).mpr ix
    rcases tailValue i x ixBase outside with same | same | same | xFixed
    · exact same.symm ▸ pointOld
    · exact same.symm ▸ lowerN
    · exact same.symm ▸ upperN
    · exact fixedN x xFixed
  obtain_dep ⟨g, gFn, tail, truth⟩ := js_thick_gap_internal_prefix_witness_l V hω model.1 table.skolem
    subN oldHull.2.2.1 space fE body.program body.root bω tailOld initial
  have gE := (space g).mpr (gFn.mono_target_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) subN)
  have gPoint := (tail b bω (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) b) point).mp fPoint
  have gLo := (tail lo loω loOutside lower).mp fLo
  have gHi := (tail hi hiω hiOutside upper).mp fHi
  obtain_dep ⟨root, _, gRoot⟩ := gFn.2.2 rootSlot rootω
  obtain ⟨linksHold, guards, seeds, below, above⟩ :=
    (readBody g point lower root upper gE gPoint gLo gRoot gHi).mp truth
  have readAll := js_gap_shared_read_all_l V hω model.1 table well space gE layout.widthMem
    layout.slotsBelow appSlots gPoint raw support recordsFn product routes joined linkRead linksHold
  obtain_dep ⟨assignment, arguments, assignmentFn, assignmentRows, checked⟩ :=
    js_gap_shared_checked_assignment_l V hω certificate table.skolem layout gFn subN gRoot
      recordsFn recordsRead (by
        intro p data label route y pd code py
        obtain_dep ⟨arity, args, arityω, argsFn, routeRead, read⟩ := readAll p data label route y pd code py
        exact ⟨arity, args, arityω, argsFn, routeRead, read.mp (guards p (recordsFn.input_mem_of_pairMember pd))⟩)
  refine ⟨assignment, arguments, root, assignmentFn, checked, below, above, ?_⟩
  intro x xSeed y xy
  obtain_dep ⟨p, xp, py⟩ := (assignmentRows x y).mp xy
  have px := (layout.inverse p x).mpr xp
  have pLeaves := (layout.leaves p).mpr ⟨layout.numbering.1.1.output_mem_of_pairMember xp, x, px, xSeed⟩
  obtain_dep ⟨x', y', px', py', seedTruth⟩ := seeds p pLeaves
  have xx := layout.listing.1.1.1.2 p x x' px px'
  have yy := gFn.1.2 p y y' py py'
  subst x'
  subst y'
  rcases seedTruth with ⟨xFixed, q, pq, qy⟩ | ⟨outside, z, lz, yz⟩
  · have qx := (tail q (fixedMove.1.output_mem_of_pairMember pq) (fixedOutside p q pq) x).mp
      (tailFixed pLeaves xFixed px pq)
    exact Or.inl ⟨xFixed, gFn.1.2 q y x qy qx⟩
  · exact Or.inr ⟨outside, (gFn.1.2 lo z lower lz gLo) ▸ yz⟩

/-- 原历史、原有限依赖和原规范选表共同给出 Mitchell 闭点矛盾。 -/
theoremₛ js_thick_gap_closure_point_contradiction_of_shared_canonical_l
    {ω Ω δ τ X allowed T D K Q gaps length seedFamily hullFamily gapFamily G H B U zero b₀
      source R A α γ L point C S ν ν₁ thick seed hull : M.Domain}
    (history : Js_thick_gap_history_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q gaps length
      seedFamily hullFamily gapFamily G H B)
    (hω : M.IsOmega ω) (hΩ : M.IsOrdinal Ω) (hν : M.IsLimitOrdinal ν)
    (hν₁ : M.SuccessorOf ν₁ ν) (ν₁Length : M.mem ν₁ length)
    (δX : M.MemberSubset δ X)
    (thickSpec : ∀ A, M.mem A U ↔ Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X δ τ allowed A)
    (defSpec : ∀ x, M.mem x Q ↔ Js_thick_def_member_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K U x)
    (zeroEmpty : ∀ x, ¬ M.mem x zero) (zeroRow : Rd_entry_d zero b₀ B)
    (defBelowZeroGap : ∀ x, M.mem x Ω → M.mem x Q → M.mem x b₀)
    (closed : ∀ ξ b, M.mem ξ ν → Rd_entry_d ξ b B → M.mem b ν)
    (decreasing : ∀ ξ η Aξ Aη, M.mem ξ η →
      Rd_entry_d ξ Aξ G → Rd_entry_d η Aη G → M.MemberSubset Aη Aξ)
    (model : Spred_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X A R)
    (oa : M.IsOrdinal α) (level : Ja_value_d A α X)
    (og : M.IsOrdinal γ) (order : Ra_order_value_d A γ X L)
    (table : Js_gap_ordered_skolem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point L C S T D K)
    (hThick : Rd_entry_d ν₁ thick G)
    (seedUnion : ∀ x, M.mem x seed ↔ M.mem x ν ∨ M.mem x thick)
    (hullRel : Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K seed hull) (νHull : M.mem ν hull) : False := by
  obtain_dep ⟨_, trace, nodes, active, ranks, rows, _, certificate⟩ :=
    js_gap_internal_finite_dependency_of_hull_l V hω table.skolem hullRel νHull
  obtainₛ low, readLow := ⟪x ∈ nodes | x ∈ seed ∧ x ∉ thick⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  have lowNodes : M.MemberSubset low nodes := fun x hx => ((readLow x).mp hx).1
  have lowν : M.MemberSubset low ν := by
    intro x hx
    obtain ⟨_, xSeed, xOutside⟩ := (readLow x).mp hx
    exact ((seedUnion x).mp xSeed).resolve_right xOutside
  have νUnion : M.IsUnionOf ν ν := fun x =>
    ⟨hν.2.2 x, fun ⟨y, yν, xy⟩ => hν.1.transitive y yν x xy⟩
  obtain_dep ⟨c, cν, lowC⟩ := ZF.finite_union_bound_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω hν.1 νUnion hν.2.1
    (ZF.finite_subset_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) certificate.finite lowNodes) lowν
  have νLength := history.lengthOrdinal.transitive ν₁ ν₁Length ν hν₁.predecessor_mem
  obtain_dep ⟨ξ, lower, ξν, lowerRow, cLower, _⟩ :=
    js_thick_gap_first_crossing_l V history hΩ hν νLength cν
  have lowerν := closed ξ lower ξν lowerRow
  have ξLength := history.lengthOrdinal.transitive ν νLength ξ ξν
  obtain_dep ⟨Aξ, _, hAξ⟩ := history.seeds.2.1 ξ ξLength
  obtain_dep ⟨Jξ, _, hJξ⟩ := history.hulls.2.1 ξ ξLength
  obtain_dep ⟨J, _, hJ⟩ := history.hulls.2.1 ν₁ ν₁Length
  obtain_dep ⟨upper, _, upperRow⟩ := history.gaps.2.1 ν₁ ν₁Length
  obtain_dep ⟨bν, _, bνRow⟩ := history.gaps.2.1 ν νLength
  have bνUpper := history.increasing ν ν₁ bν upper hν₁.predecessor_mem bνRow upperRow
  have upperGap := history.firstGaps ν₁ J upper hJ upperRow
  have νUpper : M.mem ν upper := by
    rcases js_thick_gap_index_le_gap_l V history hΩ ν bν bνRow with same | less
    · exact same.symm ▸ bνUpper
    · exact (hΩ.mem upperGap.1).transitive bν bνUpper ν less
  have oldHull := history.oldHulls ξ Aξ Jξ hAξ hJξ
  have nextHull := history.oldHulls ν₁ thick J hThick hJ
  have ξν₁ := (hν₁ ξ).mpr (Or.inl ξν)
  have seedOld : M.MemberSubset thick Jξ := fun x hx =>
    oldHull.1 x (decreasing ξ ν₁ Aξ thick ξν₁ hAξ hThick x hx)
  have nextOld := nextHull.2.2.2 Jξ seedOld oldHull.2.2.1
  have lowerOld := (history.firstGaps ξ Jξ lower hJξ lowerRow).2.1
  have upperOld := nextOld upper upperGap.2.1
  have initialSeeds (x : M.Domain) (xNodes : M.mem x nodes)
      (xSeed : M.mem x seed) (outside : ¬ M.mem x thick) : M.mem x lower :=
    (hν.1.mem lowerν).transitive c cLower x (lowC x ((readLow x).mpr ⟨xNodes, xSeed, outside⟩))
  obtain_dep ⟨assignment, arguments, root, oldValues, checked⟩ :=
    certificate.reflect_shared_canonical_l V hω model oa level og order table hullRel.2.1 oldHull
      seedOld lowerOld upperOld lowerν νUpper initialSeeds
  exact js_thick_gap_closure_point_contradiction_of_internal_reassignment_l V history hΩ δX
    thickSpec defSpec zeroEmpty zeroRow defBelowZeroGap hThick hJξ hJ lowerRow upperRow
    certificate table.skolem checked (fun _ _ _ _ xy => oldValues.output_mem_of_pairMember xy)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

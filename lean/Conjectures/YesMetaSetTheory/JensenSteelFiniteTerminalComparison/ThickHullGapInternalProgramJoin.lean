import Conjectures.YesMetaSetTheory.JensenSteelTerminalOriginalNumberingDiagonal.ThickHullGapInternalDependencyCode
import Conjectures.YesMetaSetTheory.JensenSteelTerminalOriginalNumberingDiagonal.ThickHullGapInternalSkolemLabelCode


/-! # 4.31 原依赖图的内部程序装配

每次复制保留变量坐标，沿实际行图改写子式引用。先按模型内自然数复制完整
程序，再按原应用位置装入共同程序。满足关系逐行读取原程序和实际赋值图。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate_rule js_join_entry := Formula.satisfies_orderedPairMem_iff
set_predicate_rule js_join_pair := OrderedPairConvention.Interpretation.satisfies_code_iff

/-- 原子行保留指令。或非和存在指令改写各自的行引用。 -/
set_predicate Js_gap_copy_row_d / js_gap_copy_row_m (map G c v) in M using I :=
  ⟪(∃ i j, (Sop_d[0] (c, i, j) ∨ Sop_d[1] (c, i, j)) ∧ js_join_entry(v, c, G)) ∨
    (∃ i j p q d, Sop_d[2] (c, i, j) ∧ js_join_entry(i, p, map) ∧
      js_join_entry(j, q, map) ∧ js_join_entry(v, d, G) ∧ Sop_d[2] (d, p, q)) ∨
    (∃ i j q d, Sop_d[3] (c, i, j) ∧ js_join_entry(j, q, map) ∧
      js_join_entry(v, d, G) ∧ Sop_d[3] (d, i, q))⟫

/-- 实际单射把每条已复制原行送到共同程序的一条合法行。 -/
set_predicate Js_gap_copy_program_d / js_gap_copy_program_m (ω F k m G map) in M using I :=
  ⟪sfm_sat_l(ω, m, G) ∧ Formula.satisfies_isInjectionFromTo_iff(map, k, m) ∧
    (∀ i c v, js_join_entry(i, c, F) → js_join_entry(i, v, map) →
      Js_gap_copy_row_d(map, G, c, v)) ∧
    ∀ i j u v, js_join_entry(i, u, map) → js_join_entry(j, v, map) → i ∈ j → u ∈ v⟫

private set_predicate Js_gap_copy_prefix_d / js_gap_copy_prefix_m
    (ω F k n B m G map) in M using I :=
  ⟪Js_gap_copy_program_d(ω, F, k, m, G, map) ∧
    Formula.satisfies_isRestriction_iff(B, G, n) ∧
    ∀ i v, js_join_entry(i, v, map) → v ∉ n⟫

private theoremₛ js_gap_copy_row_mono_l {map more G H c v : M.Domain}
    (row : Js_gap_copy_row_d I map G c v)
    (mapIn : ∀ i j, M.PairMember I i j map → M.PairMember I i j more)
    (programIn : ∀ i d, M.PairMember I i d G → M.PairMember I i d H) :
    Js_gap_copy_row_d I more H c v := by
  rcases row with ⟨i, j, op, vc⟩ | ⟨i, j, p, q, d, op, ip, jq, vd, newOp⟩ |
    ⟨i, j, q, d, op, jq, vd, newOp⟩
  · exact Or.inl ⟨i, j, op, programIn v c vc⟩
  · exact Or.inr (Or.inl ⟨i, j, p, q, d, op, mapIn i p ip, mapIn j q jq, programIn v d vd, newOp⟩)
  · exact Or.inr (Or.inr ⟨i, j, q, d, op, mapIn j q jq, programIn v d vd, newOp⟩)

theoremₛ Js_gap_copy_program_d.extend_l {ω F k m G map l H : M.Domain}
    (copy : Js_gap_copy_program_d I ω F k m G map) (program : Sfm_d I ω l H)
    (cut : M.IsRestrictionOf I G H m) :
    Js_gap_copy_program_d I ω F k l H map := by
  have span := sfm_prefix_subset_l I copy.1 program cut
  exact ⟨program, ⟨copy.2.1.1.mono_target_l I span, copy.2.1.2⟩,
    (fun i c v ic iv => js_gap_copy_row_mono_l I (copy.2.2.1 i c v ic iv)
      (fun _ _ h => h) (fun j d jd => ((cut.2 j d).mp jd).2)), copy.2.2.2⟩

private theoremₛ js_gap_program_cut_self_l {ω n F : M.Domain}
    (program : Sfm_d I ω n F) : M.IsRestrictionOf I F F n :=
  ⟨program.2.1.2.1.1, fun i d =>
    ⟨fun id => ⟨(program.2.1.2.2 i).mpr ⟨d, id⟩, id⟩, And.right⟩⟩

private theoremₛ js_gap_program_cut_comp_l {n B m G H : M.Domain}
    (first : M.IsRestrictionOf I B G n) (second : M.IsRestrictionOf I G H m)
    (span : M.MemberSubset n m) : M.IsRestrictionOf I B H n := by
  refine ⟨first.1, fun i d => (first.2 i d).trans ?_⟩
  exact and_congr_right fun hi =>
    ⟨fun edge => ((second.2 i d).mp edge).2, fun edge => (second.2 i d).mpr ⟨span i hi, edge⟩⟩

private theoremₛ js_gap_copy_instruction_l (Z : M.Models ZF) {ω k c m G map : M.Domain}
    (hω : M.IsOmega ω) (program : Sfm_d I ω m G)
    (mapFn : M.IsSetFunctionFromTo I map k m) (legal : Sfm_node_d I ω k c) :
    ∃ l H, Sbuild_d I ω m G l H m ∧ Js_gap_copy_row_d I map H c m := by
  rcases legal with ⟨i, j, op, hi, hj⟩ | ⟨i, j, op, hi, hj⟩ |
    ⟨i, j, op, hi, hj⟩ | ⟨i, j, op, hi, hj⟩
  · obtain_dep ⟨l, H, extend, row⟩ :=
      sfm_node_build_l I Z hω program (Or.inl ⟨i, j, op, hi, hj⟩)
    exact ⟨l, H, extend, Or.inl ⟨i, j, Or.inl op, row⟩⟩
  · obtain_dep ⟨l, H, extend, row⟩ :=
      sfm_node_build_l I Z hω program (Or.inr (Or.inl ⟨i, j, op, hi, hj⟩))
    exact ⟨l, H, extend, Or.inl ⟨i, j, Or.inr op, row⟩⟩
  · obtain_dep ⟨p, hp, ip⟩ := mapFn.2.2 i hi
    obtain_dep ⟨q, hq, jq⟩ := mapFn.2.2 j hj
    obtain_dep ⟨d, newOp⟩ := sop_exists_l I (ZF.modelsKP Z) 2 p q
    obtain_dep ⟨l, H, extend, row⟩ :=
      sfm_node_build_l I Z hω program (Or.inr (Or.inr (Or.inl ⟨p, q, newOp, hp, hq⟩)))
    exact ⟨l, H, extend, Or.inr (Or.inl ⟨i, j, p, q, d, op, ip, jq, row, newOp⟩)⟩
  · obtain_dep ⟨q, hq, jq⟩ := mapFn.2.2 j hj
    obtain_dep ⟨d, newOp⟩ := sop_exists_l I (ZF.modelsKP Z) 3 i q
    obtain_dep ⟨l, H, extend, row⟩ :=
      sfm_node_build_l I Z hω program (Or.inr (Or.inr (Or.inr ⟨i, q, newOp, hi, hq⟩)))
    exact ⟨l, H, extend, Or.inr (Or.inr ⟨i, j, q, d, op, jq, row, newOp⟩)⟩

private theoremₛ js_gap_copy_step_l (Z : M.Models ZF)
    {ω F k next n B m G map l H : M.Domain}
    (hω : M.IsOmega ω) (nextω : M.mem next ω) (successor : M.SuccessorOf next k)
    (base : Sfm_d I ω n B) (old : Js_gap_copy_prefix_d I ω F k n B m G map)
    (step : Sbuild_d I ω m G l H m)
    (newRow : ∀ c, M.PairMember I k c F → Js_gap_copy_row_d I map H c m) :
    ∃ more, Js_gap_copy_prefix_d I ω F next n B l H more := by
  have K := ZF.modelsKP Z
  have nextOrd := hω.members_areOrdinals K next nextω
  have kOrd := nextOrd.mem successor.predecessor_mem
  have oldMap := old.1.2.1
  have seq : M.IsSequenceOfLength I map k :=
    ⟨kOrd, oldMap.1.1, oldMap.1.2.1⟩
  obtain_dep ⟨more, moreSeq, rows⟩ := seq.exists_append K I nextOrd successor (value := m)
  have into i v (iv : M.PairMember I i v map) := (rows i v).mpr (Or.inl iv)
  have moreFn : M.IsSetFunctionFromTo I more next l := by
    refine ⟨moreSeq.2.1, moreSeq.2.2, fun i hi => ?_⟩
    rcases (successor i).mp hi with earlier | last
    · obtain_dep ⟨v, hv, iv⟩ := oldMap.1.2.2 i earlier
      exact ⟨v, step.span v hv, into i v iv⟩
    · have eq := Z.1.eq_of_same_members i k last
      exact ⟨m, step.root, (rows i m).mpr (Or.inr ⟨eq, rfl⟩)⟩
  have moreInject : M.IsSetInjective I more := by
    intro i j v iv jv
    rcases (rows i v).mp iv with iv | ⟨ik, vm⟩
    · rcases (rows j v).mp jv with jv | ⟨_, vm⟩
      · exact oldMap.2 i j v iv jv
      · have hv := oldMap.1.output_mem_of_pairMember iv
        rw [vm] at hv
        exact (KP.mem_irrefl_d K m hv).elim
    · rcases (rows j v).mp jv with jv | ⟨jk, _⟩
      · have hv := oldMap.1.output_mem_of_pairMember jv
        rw [vm] at hv
        exact (KP.mem_irrefl_d K m hv).elim
      · exact ik.trans jk.symm
  have baseSpan := sfm_prefix_subset_l I base old.1.1 old.2.1
  refine ⟨more, ⟨step.program, ⟨moreFn, moreInject⟩, ?_, ?_⟩,
    js_gap_program_cut_comp_l I old.2.1 step.cut baseSpan, ?_⟩
  · intro i c v ic iv
    rcases (rows i v).mp iv with iv | ⟨ik, vm⟩
    · exact js_gap_copy_row_mono_l I (old.1.2.2.1 i c v ic iv) into
        (fun j d jd => ((step.cut.2 j d).mp jd).2)
    · rw [vm]
      exact js_gap_copy_row_mono_l I (newRow c (ik ▸ ic)) into (fun _ _ h => h)
  · intro i j u v iu jv ij
    rcases (rows i u).mp iu with iu | ⟨ik, _⟩
    · rcases (rows j v).mp jv with jv | ⟨_, vm⟩
      · exact old.1.2.2.2 i j u v iu jv ij
      · rw [vm]
        exact oldMap.1.output_mem_of_pairMember iu
    · have kj : M.mem k j := ik ▸ ij
      rcases (rows j v).mp jv with jv | ⟨jk, _⟩
      · exact (KP.mem_irrefl_d K k
          (kOrd.transitive j (oldMap.1.input_mem_of_pairMember jv) k kj)).elim
      · rw [jk] at kj
        exact (KP.mem_irrefl_d K k kj).elim
  · intro i v iv vn
    rcases (rows i v).mp iv with iv | ⟨_, vm⟩
    · exact old.2.2 i v iv vn
    · rw [vm] at vn
      exact KP.mem_irrefl_d K m (baseSpan m vn)

/-- 任意内部有限程序实际复制到已有程序后，每条原行都有新位置。 -/
theoremₛ js_gap_copy_program_l (Z : M.Models ZF) {ω N B n F : M.Domain}
    (hω : M.IsOmega ω) (base : Sfm_d I ω N B) (original : Sfm_d I ω n F) :
    ∃ m G map, Js_gap_copy_program_d I ω F n m G map ∧
      M.IsRestrictionOf I B G N ∧ ∀ i v, M.PairMember I i v map → ¬ M.mem v N := by
  have copy : ∀ k, M.mem k ω → M.MemberSubset k n →
      ∃ m G map, Js_gap_copy_prefix_d I ω F k N B m G map := by
    apply hω.induction
    · obtainₛ good, read := ⟪k ∈ ω | k ⊆ n → ∃ m G map,
        Js_gap_copy_prefix_d(ω, F, k, N, B, m, G, map)⟫ using I
      exact ⟨good, read⟩
    · intro e empty _
      have seq := Structure.IsSequenceOfLength.empty I empty
      have noRow i v (iv : M.PairMember I i v e) := empty i ((seq.2.2 i).mpr ⟨v, iv⟩)
      refine ⟨N, B, e, ⟨base, ⟨⟨seq.2.1, seq.2.2, fun i hi => (empty i hi).elim⟩,
        fun i _ v iv _ => (noRow i v iv).elim⟩,
        (fun i _ v _ iv => (noRow i v iv).elim), fun i _ u _ iu _ _ => (noRow i u iu).elim⟩,
        js_gap_program_cut_self_l I base, fun i v iv => (noRow i v iv).elim⟩
    · intro k kω ih next successor nextSub
      have last := nextSub k successor.predecessor_mem
      obtain_dep ⟨m, G, map, old⟩ :=
        ih (fun i hi => nextSub i ((successor i).mpr (Or.inl hi)))
      obtain_dep ⟨c, kc⟩ := (original.2.1.2.2 k).mp last
      obtain_dep ⟨l, H, step, row⟩ :=
        js_gap_copy_instruction_l I Z hω old.1.1 old.1.2.1.1 (original.2.2 k c kc)
      obtain_dep ⟨next', succ', next'ω⟩ := hω.1.2 k kω
      have nextω : M.mem next ω := succ'.eq Z.1 successor ▸ next'ω
      have same d (kd : M.PairMember I k d F) : Js_gap_copy_row_d I map H d m :=
        original.2.1.2.1.2 k c d kc kd ▸ row
      obtain_dep ⟨more, copied⟩ := js_gap_copy_step_l I Z hω nextω successor base old step same
      exact ⟨l, H, more, copied⟩
  obtain_dep ⟨m, G, map, done⟩ := copy n original.1 (fun _ h => h)
  exact ⟨m, G, map, done.1, done.2⟩

private set_predicate Js_gap_copied_truth_d / js_gap_copied_truth_m
    (X R E F n G m map k) in M using I :=
  ⟪∀ v, js_join_entry(k, v, map) → ∀ f ∈ E,
    (ssat_sat_l(X, R, E, F, n, k, f) ↔ ssat_sat_l(X, R, E, G, m, v, f))⟫

/-- 行图上的每一条边都保持任意完整赋值下的内部满足关系。 -/
theoremₛ Js_gap_copy_program_d.sat_l (Z : M.Models ZF)
    {ω n F m G map r v X R E f : M.Domain}
    (original : Sfm_d I ω n F) (copy : Js_gap_copy_program_d I ω F n m G map)
    (space : M.IsFunctionSpace I E ω X) (edge : M.PairMember I r v map) (hf : M.mem f E) :
    Ssat_d I X R E F n r f ↔ Ssat_d I X R E G m v f := by
  have K := ZF.modelsKP Z
  obtain_dep ⟨P, evalP⟩ := seval_exists_l I Z X R E F original.2.1.1
  obtain_dep ⟨Q, evalQ⟩ := seval_exists_l I Z X R E G copy.1.2.1.1
  let ρ : Env M 8 := (((((((⟨fun _ => X, fun _ => X⟩ : Env M 1).push R).push E).push F).push n).push G).push m).push map
  let φ : UnarySchema 8 := {
    code := closedₛ js_gap_copied_truth_m (𝒞 := 𝒞)
      (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have sat k : φ.denote ρ k ↔ Js_gap_copied_truth_d I X R E F n G m map k := by
    simp only [φ, schema_eval, js_gap_copied_truth_sat_l I Z.1] <;> rfl
  have hr := copy.2.1.1.input_mem_of_pairMember edge
  apply (sat r).mp (sfm_induction_l I Z original φ ρ ?_ hr) v edge f hf
  intro k hk ih
  apply (sat k).mpr
  intro v kv f hf
  obtain_dep ⟨c, kc⟩ := (original.2.1.2.2 k).mp hk
  have legal := original.2.2 k c kc
  rcases copy.2.2.1 k c v kc kv with ⟨i, j, op, vc⟩ |
    ⟨i, j, p, q, d, op, ip, jq, vd, newOp⟩ | ⟨i, j, q, d, op, jq, vd, newOp⟩
  · have env := (space f).mp hf
    rcases op with op | op
    · have refs := legal.refs_l I K op
      obtain_dep ⟨x, _, ix⟩ := env.2.2 i refs.1
      obtain_dep ⟨y, _, jy⟩ := env.2.2 j refs.2
      exact (ssat_rel_l I Z original evalP kc op space hf ix jy).trans
        (ssat_rel_l I Z copy.1 evalQ vc op space hf ix jy).symm
    · have refs := legal.refs_l I K op
      obtain_dep ⟨x, _, ix⟩ := env.2.2 i refs.1
      obtain_dep ⟨y, _, jy⟩ := env.2.2 j refs.2
      exact (ssat_eq_l I Z original evalP kc op space hf ix jy).trans
        (ssat_eq_l I Z copy.1 evalQ vc op space hf ix jy).symm
  · have refs := legal.refs_l I K op
    exact (ssat_nor_l I Z original evalP kc op hf).trans
      ((not_congr (or_congr ((sat i).mp (ih i refs.1) p ip f hf)
        ((sat j).mp (ih j refs.2) q jq f hf))).trans
          (ssat_nor_l I Z copy.1 evalQ vd newOp hf).symm)
  · have refs := legal.refs_l I K op
    refine (ssat_exists_l I Z original evalP kc op hf).trans
      (Iff.trans ?_ (ssat_exists_l I Z copy.1 evalQ vd newOp hf).symm)
    exact exists_congr fun x => exists_congr fun f' => and_congr_right fun hx =>
      and_congr_right fun update => (sat j).mp (ih j refs.2) q jq f'
        ((space f').mpr (update.function_l I ((space f).mp hf) refs.1 hx))

/-! ## 原应用位置到共同程序 -/

/-- 列号取自公共区间界与原应用位置。该列的变量图记录每条实际坐标边。 -/
set_predicate Js_gap_join_column_d / js_gap_join_column_m (ω common p coordinate) in M using I :=
  ⟪Formula.satisfies_isInjectionFromTo_iff(coordinate, ω, ω) ∧
    ∃ tag ∈ ω, Oc_pair_d(common, p, tag) ∧
      (∀ i j, js_join_entry(i, j, coordinate) ↔ i ∈ ω ∧ Oc_pair_d(tag, i, j))⟫

theoremₛ Js_gap_join_column_d.outside_l (Z : M.Models ZF)
    {ω common p coordinate i j : M.Domain}
    (hω : M.IsOmega ω) (commonω : M.mem common ω) (pω : M.mem p ω)
    (column : Js_gap_join_column_d I ω common p coordinate)
    (ij : M.PairMember I i j coordinate) : ¬ M.mem j common := by
  obtain_dep ⟨tag, tagω, tagCode, read⟩ := column.2
  have code := (read i j).mp ij
  intro low
  exact js_gap_internal_label_coordinate_above_l I Z hω tagω code.1 code.2
    (oc_pair_left_bound_l I Z hω commonω pω tagCode j low)

theoremₛ Js_gap_join_column_d.disjoint_l (Z : M.Models ZF)
    {ω common p q coordinate another i k j : M.Domain}
    (left : Js_gap_join_column_d I ω common p coordinate)
    (right : Js_gap_join_column_d I ω common q another)
    (ij : M.PairMember I i j coordinate) (kj : M.PairMember I k j another) : p = q := by
  obtain_dep ⟨tag, _, tagCode, read⟩ := left.2
  obtain_dep ⟨otherTag, _, otherCode, otherRead⟩ := right.2
  have sameTag := (oc_pair_injective_l I Z ((read i j).mp ij).2 ((otherRead k j).mp kj).2).1
  exact (oc_pair_injective_l I Z tagCode (sameTag.symm ▸ otherCode)).2

/-- 同一实际应用记录保留原路由、原码与原见证坐标，以及重命名后的程序和行单射。 -/
set_predicate Js_gap_join_label_d / js_gap_join_label_m
    (ω common p data m G saved) in M using I :=
  ⟪∃ label route a i n F r a' H j coordinate map,
    js_join_pair(data, label, route) ∧ js_join_pair(label, a, i) ∧
    sformula_sat_l(ω, a, n, F, r) ∧ sformula_sat_l(ω, a', n, H, r) ∧
    js_join_pair(saved, coordinate, map) ∧ Js_gap_join_column_d(ω, common, p, coordinate) ∧
    js_join_entry(i, j, coordinate) ∧
    (∀ k d, js_join_entry(k, d, H) ↔ k ∈ n ∧ Js_gap_rename_row_d(ω, coordinate, F, k, d)) ∧
    Js_gap_copy_program_d(ω, H, n, m, G, map)⟫

private theoremₛ js_gap_join_label_extend_l {ω common p data m G saved l H : M.Domain}
    (old : Js_gap_join_label_d I ω common p data m G saved)
    (program : Sfm_d I ω l H) (cut : M.IsRestrictionOf I G H m) :
    Js_gap_join_label_d I ω common p data l H saved := by
  obtain_dep ⟨label, route, a, i, n, F, r, a', renamed, j, coordinate, map, dataCode,
    labelCode, original, form, savedCode, column, witness, rows, copy⟩ := old
  exact ⟨label, route, a, i, n, F, r, a', renamed, j, coordinate, map, dataCode, labelCode,
    original, form, savedCode, column, witness, rows, copy.extend_l I program cut⟩

private theoremₛ js_gap_join_label_exists_l (Z : M.Models ZF)
    {ω common p data label route source X point C S T D K m G : M.Domain}
    (hω : M.IsOmega ω) (commonω : M.mem common ω) (pω : M.mem p ω)
    (skolem : Ssk_d I ω source X point C S T D K) (labelT : M.mem label T)
    (dataCode : I.Codes data label route) (base : Sfm_d I ω m G) :
    ∃ l H saved, Sfm_d I ω l H ∧ M.IsRestrictionOf I G H m ∧
      Js_gap_join_label_d I ω common p data l H saved := by
  obtain_dep ⟨tag, coordinate, tagω, tagCode, move, read, _⟩ :=
    js_gap_internal_label_coordinate_of_slot_l I Z hω commonω pω
  obtain_dep ⟨a, i, n, F, r, a', renamed, j, _, labelCode, _, _, witness, original, form, rows⟩ :=
    js_gap_rename_skolem_label_l I Z hω skolem labelT move.1
  obtain_dep ⟨l, H, map, copied, cut, _⟩ := js_gap_copy_program_l I Z hω base form.2.1
  obtain_dep ⟨saved, savedCode⟩ := I.total coordinate map
  exact ⟨l, H, saved, copied.1, cut, label, route, a, i, n, F, r, a', renamed, j, coordinate, map,
    dataCode, labelCode, original, form, savedCode, ⟨move, tag, tagω, tagCode, read⟩,
    witness, rows, copied⟩

/-- 原标签原根与共同程序的新根按同一变量单射读到等价的内部满足关系。 -/
theoremₛ Js_gap_join_label_d.root_l (Z : M.Models ZF)
    {ω common p data m G saved : M.Domain}
    (row : Js_gap_join_label_d I ω common p data m G saved) :
    ∃ label route a i n F r a' H j coordinate map v,
      I.Codes data label route ∧ I.Codes label a i ∧
      Sformula_d I ω a n F r ∧ Sformula_d I ω a' n H r ∧
      I.Codes saved coordinate map ∧ Js_gap_join_column_d I ω common p coordinate ∧
      M.PairMember I i j coordinate ∧
      (∀ k d, M.PairMember I k d H ↔ M.mem k n ∧ Js_gap_rename_row_d I ω coordinate F k d) ∧
      Js_gap_copy_program_d I ω H n m G map ∧ M.PairMember I r v map ∧ M.mem v m ∧
      ∀ X R E f g, M.IsFunctionSpace I E ω X → M.mem f E → M.mem g E →
        Js_gap_rename_agree_d I coordinate f g →
        (Ssat_d I X R E F n r f ↔ Ssat_d I X R E G m v g) := by
  obtain_dep ⟨label, route, a, i, n, F, r, a', H, j, coordinate, map, dataCode,
    labelCode, original, renamed, savedCode, column, witness, rows, copy⟩ := row
  obtain_dep ⟨v, hv, rv⟩ := copy.2.1.1.2.2 r original.2.2
  refine ⟨label, route, a, i, n, F, r, a', H, j, coordinate, map, v, dataCode, labelCode, original,
    renamed, savedCode, column, witness, rows, copy, rv, hv, ?_⟩
  intro X R E f g space hf hg agree
  exact (js_gap_rename_program_sat_l I Z original.2.1 renamed.2.1 rows column.1
    space original.2.2 hf hg agree).trans (copy.sat_l I Z renamed.2.1 space rv hg)

/-- 稀疏原应用位置保留自身编号。序列的其它位置可容纳任意值。 -/
set_predicate Js_gap_join_members_d / js_gap_join_members_m
    (ω common records b m G members) in M using I :=
  ⟪Formula.satisfies_isSequenceOfLength_iff(members, b) ∧
    ∀ p data saved, js_join_entry(p, data, records) → js_join_entry(p, saved, members) →
      Js_gap_join_label_d(ω, common, p, data, m, G, saved)⟫

private set_predicate Js_gap_join_prefix_d / js_gap_join_prefix_m
    (ω common records b n B m G members) in M using I :=
  ⟪sfm_sat_l(ω, m, G) ∧ Formula.satisfies_isRestriction_iff(B, G, n) ∧
    Js_gap_join_members_d(ω, common, records, b, m, G, members)⟫

private theoremₛ js_gap_join_store_l (Z : M.Models ZF)
    {ω common records k next n B m G members l H saved : M.Domain}
    (nextOrd : M.IsOrdinal next) (successor : M.SuccessorOf next k)
    (base : Sfm_d I ω n B) (old : Js_gap_join_prefix_d I ω common records k n B m G members)
    (program : Sfm_d I ω l H) (cut : M.IsRestrictionOf I G H m)
    (entry : ∀ data, M.PairMember I k data records → Js_gap_join_label_d I ω common k data l H saved) :
    ∃ more, Js_gap_join_prefix_d I ω common records next n B l H more := by
  obtain_dep ⟨more, seq, read⟩ :=
    old.2.2.1.exists_append (ZF.modelsKP Z) I nextOrd successor (value := saved)
  have span := sfm_prefix_subset_l I base old.1 old.2.1
  refine ⟨more, program, js_gap_program_cut_comp_l I old.2.1 cut span, seq, ?_⟩
  intro p data value pd pv
  rcases (read p value).mp pv with oldRow | ⟨rfl, rfl⟩
  · exact js_gap_join_label_extend_l I (old.2.2.2 p data value pd oldRow) program cut
  · exact entry data pd

/-- 沿原应用插槽实际读取并重命名每张原程序表，再复制到同一程序。 -/
theoremₛ js_gap_join_programs_l (Z : M.Models ZF)
    {ω common width applications records alphabet source X point C S T D K n B : M.Domain}
    (hω : M.IsOmega ω) (commonω : M.mem common ω) (widthω : M.mem width ω)
    (recordsFn : M.IsSetFunctionFromTo I records applications alphabet)
    (decode : ∀ data, M.mem data alphabet → ∃ label route, M.mem label T ∧ I.Codes data label route)
    (skolem : Ssk_d I ω source X point C S T D K) (base : Sfm_d I ω n B) :
    ∃ m G members, Sfm_d I ω m G ∧ M.IsRestrictionOf I B G n ∧
      Js_gap_join_members_d I ω common records width m G members := by
  classical
  have all : ∀ k, M.mem k ω → M.MemberSubset k width →
      ∃ m G members, Js_gap_join_prefix_d I ω common records k n B m G members := by
    apply hω.induction
    · obtainₛ good, read := ⟪k ∈ ω | k ⊆ width → ∃ m G members,
        Js_gap_join_prefix_d(ω, common, records, k, n, B, m, G, members)⟫ using I
      exact ⟨good, read⟩
    · intro e empty _
      have seq := Structure.IsSequenceOfLength.empty I empty
      exact ⟨n, B, e, base, js_gap_program_cut_self_l I base, seq, fun p _ saved _ ps =>
        (empty p ((seq.2.2 p).mpr ⟨saved, ps⟩)).elim⟩
    · intro k kω ih next successor nextSub
      obtain_dep ⟨m, G, members, old⟩ :=
        ih (fun i hi => nextSub i ((successor i).mpr (Or.inl hi)))
      obtain_dep ⟨next', succ', next'ω⟩ := hω.1.2 k kω
      have nextω : M.mem next ω := succ'.eq Z.1 successor ▸ next'ω
      have nextOrd := hω.members_areOrdinals (ZF.modelsKP Z) next nextω
      by_cases active : M.mem k applications
      · obtain_dep ⟨data, inAlphabet, kd⟩ := recordsFn.2.2 k active
        obtain_dep ⟨label, route, labelT, code⟩ := decode data inAlphabet
        obtain_dep ⟨l, H, saved, program, cut, row⟩ :=
          js_gap_join_label_exists_l I Z hω commonω kω skolem labelT code old.1
        have entry d (kd' : M.PairMember I k d records) : Js_gap_join_label_d I ω common k d l H saved :=
          recordsFn.1.2 k data d kd kd' ▸ row
        obtain_dep ⟨more, done⟩ :=
          js_gap_join_store_l I Z nextOrd successor base old program cut entry
        exact ⟨l, H, more, done⟩
      · have entry d (kd : M.PairMember I k d records) : Js_gap_join_label_d I ω common k d m G k :=
          (active (recordsFn.input_mem_of_pairMember kd)).elim
        obtain_dep ⟨more, done⟩ := js_gap_join_store_l I Z nextOrd successor base old old.1
          (js_gap_program_cut_self_l I old.1) entry
        exact ⟨m, G, more, done⟩
  obtain_dep ⟨m, G, members, done⟩ := all width widthω (fun _ h => h)
  exact ⟨m, G, members, done.1, done.2⟩

/-- 从已装配的原应用位置取实际行图。 -/
theoremₛ Js_gap_join_members_d.lookup_l {ω common records width m G members p data : M.Domain}
    (joined : Js_gap_join_members_d I ω common records width m G members)
    (pWidth : M.mem p width) (entry : M.PairMember I p data records) :
    ∃ saved, M.PairMember I p saved members ∧ Js_gap_join_label_d I ω common p data m G saved := by
  obtain_dep ⟨saved, ps⟩ := (joined.1.2.2 p).mp pWidth
  exact ⟨saved, ps, joined.2 p data saved entry ps⟩

section Dependency

variable (V : M.Models ZFC)

/-- 原依赖图的实际编号和原实参路由直接进入共同程序的构造。 -/
theoremₛ Js_gap_internal_finite_dependency_d.join_programs_l
    {ω source X point C S T D K seed hull trace value nodes active ranks rows
      width slots leaves applications numbering listing stages root n B : M.Domain}
    (hω : M.IsOmega ω)
    (certificate : Js_gap_internal_finite_dependency_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
      ω source X point T D K seed hull trace value nodes active ranks rows)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C S T D K)
    (layout : Js_gap_internal_dependency_layout_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω seed value nodes active ranks
      width slots leaves applications numbering listing stages root)
    (base : Sfm_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω n B) :
    ∃ records routeSpace alphabet m G members,
      Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω slots routeSpace ∧ M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) alphabet T routeSpace ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) records applications alphabet ∧
      (∀ p data, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p data records ↔
        M.mem p applications ∧ Js_gap_internal_numbered_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) listing rows numbering p data) ∧
      Sfm_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω m G ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) B G n ∧
      Js_gap_join_members_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω width records width m G members ∧
      ∀ p data, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p data records →
        ∃ saved, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p saved members ∧ Js_gap_join_label_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω width p data m G saved := by
  obtain_dep ⟨records, routeSpace, alphabet, space, product, recordsFn, read⟩ :=
    certificate.numbered_rows_l V hω layout
  have decode data (hd : M.mem data alphabet) :
      ∃ label route, M.mem label T ∧ ((kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))).Codes data label route := by
    obtain_dep ⟨label, hlabel, route, _, code⟩ := (product data).mp hd
    exact ⟨label, route, hlabel, code⟩
  obtain_dep ⟨m, G, members, program, cut, joined⟩ :=
    js_gap_join_programs_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω layout.widthMem layout.widthMem recordsFn decode skolem base
  refine ⟨records, routeSpace, alphabet, m, G, members, space, product, recordsFn, read,
    program, cut, joined, fun p data pd => ?_⟩
  have pWidth := layout.slotsBelow p ((layout.applications p).mp (recordsFn.input_mem_of_pairMember pd)).1
  exact joined.lookup_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) pWidth pd

end Dependency

/-! ## 用共同低插槽构造各列的赋值 -/

/-- 原实参由低插槽给值，其余原位置用同一基点填充。 -/
set_predicate Js_gap_join_inputs_d / js_gap_join_inputs_m
    (ω point base records p f) in M using I :=
  ⟪∃ data label route arity args,
    js_join_entry(p, data, records) ∧ js_join_pair(data, label, route) ∧
    Formula.satisfies_isDomain_iff(arity, route) ∧
    Js_gap_internal_argument_slots_d(base, route, args) ∧ senv_fill_sat_l(ω, point, arity, args, f)⟫

private theoremₛ js_gap_join_args_l (Z : M.Models ZF)
    {ω base route arity slots X : M.Domain}
    (routeFn : M.IsSetFunctionFromTo I route arity slots) (slotsω : M.MemberSubset slots ω)
    (baseFn : M.IsSetFunctionFromTo I base ω X) :
    ∃ args, M.IsSetFunctionFromTo I args arity X ∧ Js_gap_internal_argument_slots_d I base route args := by
  obtain_dep ⟨args, argsFn, read⟩ :=
    ZF.exists_compositionFunction Z I (routeFn.mono_target_l I slotsω) baseFn
  exact ⟨args, argsFn, argsFn.1.1, fun i x => (read i x).trans
    ⟨And.right, fun ⟨q, iq, qx⟩ => ⟨routeFn.input_mem_of_pairMember iq, q, iq, qx⟩⟩⟩

theoremₛ Js_gap_join_inputs_d.read_l (Z : M.Models ZF)
    {ω point base records p f data label route arity slots X applications alphabet : M.Domain}
    (input : Js_gap_join_inputs_d I ω point base records p f)
    (recordsFn : M.IsSetFunctionFromTo I records applications alphabet)
    (pd : M.PairMember I p data records) (code : I.Codes data label route)
    (routeFn : M.IsSetFunctionFromTo I route arity slots) (slotsω : M.MemberSubset slots ω)
    (baseFn : M.IsSetFunctionFromTo I base ω X) :
    ∃ args, M.IsSetFunctionFromTo I args arity X ∧
      Js_gap_internal_argument_slots_d I base route args ∧ Senv_fill_d I ω point arity args f := by
  obtain_dep ⟨d, _, r, n, args, pd', code', dom, rows, fill⟩ := input
  have dd := recordsFn.1.2 p data d pd pd'
  subst d
  have rr := (I.injective code code').2
  subst r
  have nn := dom.eq Z.1 routeFn.2.1
  subst n
  obtain_dep ⟨actual, actualFn, actualRows⟩ := js_gap_join_args_l I Z routeFn slotsω baseFn
  have aa := rows.1.eq_of_pairMember_iff Z.1 actualRows.1
    (fun i x => (rows.2 i x).trans (actualRows.2 i x).symm)
  subst actual
  exact ⟨args, actualFn, rows, fill⟩

/-- 同一低插槽的值可沿所有原路由读取，包括同一条路由中的重复实参。 -/
theoremₛ js_gap_join_inputs_l (Z : M.Models ZF)
    {ω point base records applications alphabet T routeSpace slots X E : M.Domain}
    (space : M.IsFunctionSpace I E ω X) (baseFn : M.IsSetFunctionFromTo I base ω X)
    (pointX : M.mem point X) (slotsω : M.MemberSubset slots ω)
    (recordsFn : M.IsSetFunctionFromTo I records applications alphabet)
    (product : M.IsCartesianProduct I alphabet T routeSpace)
    (routes : Fseq_space_d I ω slots routeSpace) :
    ∃ envs, M.IsSetFunctionFromTo I envs applications E ∧
      ∀ p f, M.PairMember I p f envs ↔ M.mem p applications ∧ Js_gap_join_inputs_d I ω point base records p f := by
  have existsEnv p (active : M.mem p applications) :
      ∃ f, M.mem f E ∧ Js_gap_join_inputs_d I ω point base records p f := by
    obtain_dep ⟨data, inAlphabet, pd⟩ := recordsFn.2.2 p active
    obtain_dep ⟨label, _, route, inSpace, code⟩ := (product data).mp inAlphabet
    obtain_dep ⟨arity, _, routeFn⟩ := (routes route).mp inSpace
    obtain_dep ⟨args, argsFn, input⟩ := js_gap_join_args_l I Z routeFn slotsω baseFn
    obtain_dep ⟨f, fill, fn⟩ := senv_fill_exists_l I Z (ω := ω) argsFn pointX
    exact ⟨f, (space f).mpr fn, data, label, route, arity, args, pd, code, routeFn.2.1, input, fill⟩
  have unique p f g (hf : Js_gap_join_inputs_d I ω point base records p f)
      (hg : Js_gap_join_inputs_d I ω point base records p g) : f = g := by
    obtain_dep ⟨d, label, route, arity, args, pd, dc, dom, input, fill⟩ := hf
    obtain_dep ⟨d', label', route', arity', args', pd', dc', dom', input', fill'⟩ := hg
    have dd := recordsFn.1.2 p d d' pd pd'
    subst d'
    have rr := (I.injective dc dc').2
    subst route'
    have nn := dom.eq Z.1 dom'
    subst arity'
    have aa := input.1.eq_of_pairMember_iff Z.1 input'.1
      (fun i x => (input.2 i x).trans (input'.2 i x).symm)
    subst args'
    exact senv_fill_unique_l I Z.1 fill fill'
  obtainₛ envs, fn, read := ⟪p ∈ applications ↦ f ∈ E | Js_gap_join_inputs_d(ω, point, base, records, p, f)⟫ using I
  case bound =>
    intro p f hp hf
    obtain_dep ⟨g, hg, readG⟩ := existsEnv p hp
    exact unique p g f readG hf ▸ hg
  exact ⟨envs, fn, read⟩

set_predicate Js_gap_join_column_value_d / js_gap_join_column_value_m
    (members envs j x) in M using I :=
  ⟪∃ p saved coordinate map f i,
    js_join_entry(p, saved, members) ∧ js_join_pair(saved, coordinate, map) ∧
    js_join_entry(p, f, envs) ∧ js_join_entry(i, j, coordinate) ∧ js_join_entry(i, x, f)⟫

set_predicate Js_gap_join_env_value_d / js_gap_join_env_value_m
    (members envs base j x) in M using I :=
  ⟪Js_gap_join_column_value_d(members, envs, j, x) ∨
    ((¬ ∃ y, Js_gap_join_column_value_d(members, envs, j, y)) ∧ js_join_entry(j, x, base))⟫

private theoremₛ js_gap_join_stored_column_l
    {ω common records width m G members p data saved coordinate map : M.Domain}
    (joined : Js_gap_join_members_d I ω common records width m G members)
    (pd : M.PairMember I p data records) (ps : M.PairMember I p saved members)
    (code : I.Codes saved coordinate map) : Js_gap_join_column_d I ω common p coordinate := by
  obtain_dep ⟨_, _, _, _, _, _, _, _, _, _, another, _, _, _, _, _, other, column, _, _, _⟩ :=
    joined.2 p data saved pd ps
  have same := (I.injective other code).1
  exact same ▸ column

/-- 实际共同赋值同时保留共享低插槽并逐列匹配所有原赋值。 -/
theoremₛ js_gap_join_shared_env_l (Z : M.Models ZF)
    {ω common records width m G members base envs applications alphabet X E : M.Domain}
    (hω : M.IsOmega ω) (commonω : M.mem common ω) (widthω : M.mem width ω)
    (joined : Js_gap_join_members_d I ω common records width m G members)
    (recordsFn : M.IsSetFunctionFromTo I records applications alphabet)
    (space : M.IsFunctionSpace I E ω X) (baseFn : M.IsSetFunctionFromTo I base ω X)
    (envsFn : M.IsSetFunctionFromTo I envs applications E) :
    ∃ g, M.mem g E ∧
      (∀ j x, M.mem j common → (M.PairMember I j x g ↔ M.PairMember I j x base)) ∧
      (∀ p saved coordinate map f, M.PairMember I p saved members → I.Codes saved coordinate map →
        M.PairMember I p f envs → Js_gap_rename_agree_d I coordinate f g) ∧
      ∀ j x, M.PairMember I j x g ↔ M.mem j ω ∧ Js_gap_join_env_value_d I members envs base j x := by
  classical
  have column {p saved coordinate map f : M.Domain} (ps : M.PairMember I p saved members)
      (code : I.Codes saved coordinate map) (pf : M.PairMember I p f envs) :
      Js_gap_join_column_d I ω common p coordinate := by
    obtain_dep ⟨data, _, pd⟩ := recordsFn.2.2 p (envsFn.input_mem_of_pairMember pf)
    exact js_gap_join_stored_column_l I joined pd ps code
  have unique j x y (left : Js_gap_join_column_value_d I members envs j x)
      (right : Js_gap_join_column_value_d I members envs j y) : x = y := by
    obtain_dep ⟨p, saved, coordinate, map, f, i, ps, code, pf, ij, ix⟩ := left
    obtain_dep ⟨p', saved', coordinate', map', f', i', ps', code', pf', ij', iy⟩ := right
    have col := column ps code pf
    have pp := col.disjoint_l I Z (column ps' code' pf') ij ij'
    subst p'
    have ss := joined.1.2.1.2 p saved saved' ps ps'
    subst saved'
    have cc := (I.injective code code').1
    subst coordinate'
    have ii := col.1.2 i i' j ij ij'
    subst i'
    have ff := envsFn.1.2 p f f' pf pf'
    subst f'
    exact ((space f).mp (envsFn.output_mem_of_pairMember pf)).1.2 i x y ix iy
  have valueBound j x (hot : Js_gap_join_column_value_d I members envs j x) : M.mem x X := by
    obtain_dep ⟨_, _, _, _, f, _, _, _, pf, _, ix⟩ := hot
    exact ((space f).mp (envsFn.output_mem_of_pairMember pf)).output_mem_of_pairMember ix
  obtainₛ g, fn, read := ⟪j ∈ ω ↦ x ∈ X | Js_gap_join_env_value_d(members, envs, base, j, x)⟫ using I
  case total =>
    intro j jω
    by_cases active : ∃ x, Js_gap_join_column_value_d I members envs j x
    · exact active.imp fun _ hx => Or.inl hx
    · obtain_dep ⟨x, _, jx⟩ := baseFn.2.2 j jω
      exact ⟨x, Or.inr ⟨active, jx⟩⟩
  case unique =>
    intro j _ x y hx hy
    rcases hx with hx | ⟨nx, hx⟩ <;> rcases hy with hy | ⟨ny, hy⟩
    · exact unique j x y hx hy
    · exact (ny ⟨x, hx⟩).elim
    · exact (nx ⟨y, hy⟩).elim
    · exact baseFn.1.2 j x y hx hy
  case bound =>
    intro j x _ hx
    exact hx.elim (valueBound j x) (fun h => baseFn.output_mem_of_pairMember h.2)
  refine ⟨g, (space g).mpr fn, ?_, ?_, read⟩
  · intro j x low
    have absent : ¬ ∃ y, Js_gap_join_column_value_d I members envs j y := by
      rintro ⟨y, p, saved, coordinate, map, f, i, ps, code, pf, ij, _⟩
      have pWidth := (joined.1.2.2 p).mpr ⟨saved, ps⟩
      have pω := hω.transitive (ZF.modelsKP Z) width widthω p pWidth
      exact (column ps code pf).outside_l I Z hω commonω pω ij low
    have jω := hω.transitive (ZF.modelsKP Z) common commonω j low
    exact (read j x).trans ⟨fun h => h.2.elim (fun hx => (absent ⟨x, hx⟩).elim) And.right,
      fun jx => ⟨jω, Or.inr ⟨absent, jx⟩⟩⟩
  · intro p saved coordinate map f ps code pf i j x ij
    have col := column ps code pf
    have fFn := (space f).mp (envsFn.output_mem_of_pairMember pf)
    have put y (iy : M.PairMember I i y f) : M.PairMember I j y g :=
      (read j y).mpr ⟨col.1.1.output_mem_of_pairMember ij,
        Or.inl ⟨p, saved, coordinate, map, f, i, ps, code, pf, ij, iy⟩⟩
    refine ⟨put x, fun jx => ?_⟩
    obtain_dep ⟨y, _, iy⟩ := fFn.2.2 i (col.1.1.input_mem_of_pairMember ij)
    exact fn.1.2 j y x (put y iy) jx ▸ iy

/-- 在专用高坐标更新见证后，共同程序的对应行读回原标签的见证。 -/
theoremₛ js_gap_join_updated_root_l (Z : M.Models ZF)
    {ω source X R E point a a' n F H r coordinate map m G v i j arity args f g x : M.Domain}
    (model : Smdl_d I source X R)
    (original : Sformula_d I ω a n F r) (renamed : Sformula_d I ω a' n H r)
    (rows : ∀ k d, M.PairMember I k d H ↔ M.mem k n ∧ Js_gap_rename_row_d I ω coordinate F k d)
    (copy : Js_gap_copy_program_d I ω H n m G map) (rv : M.PairMember I r v map)
    (move : M.IsSetInjectionFromTo I coordinate ω ω) (ij : M.PairMember I i j coordinate)
    (arityω : M.mem arity ω) (argsFn : M.IsSetFunctionFromTo I args arity X) (pointX : M.mem point X)
    (fill : Senv_fill_d I ω point arity args f) (space : M.IsFunctionSpace I E ω X)
    (gE : M.mem g E) (agree : Js_gap_rename_agree_d I coordinate f g) (xX : M.mem x X) :
    Ssk_wit_d I ω source X point a i args x ↔
      ∃ g', Senv_update_d I g j x g' ∧ Ssat_d I X R E G m v g' := by
  have gFn := (space g).mp gE
  refine (js_gap_rename_skolem_witness_l I Z model original renamed rows move ij
    arityω argsFn pointX fill gFn agree xX).trans ?_
  exact exists_congr fun g' => and_congr_right fun update =>
    (satisfies_decode_l I Z.1 model renamed space).trans
      (copy.sat_l I Z renamed.2.1 space rv
        ((space g').mpr (update.function_l I gFn (move.1.output_mem_of_pairMember ij) xX)))

/-- 从成员表与赋值表读取同一原应用的实参和见证，见证真值直接取自共同程序。 -/
theoremₛ Js_gap_join_members_d.read_application_l (Z : M.Models ZF)
    {ω common records width m G members base point source X R E p data f g envs
      applications alphabet T routeSpace slots : M.Domain}
    (model : Smdl_d I source X R) (space : M.IsFunctionSpace I E ω X) (gE : M.mem g E)
    (pointX : M.mem point X) (baseFn : M.IsSetFunctionFromTo I base ω X)
    (slotsω : M.MemberSubset slots ω) (recordsFn : M.IsSetFunctionFromTo I records applications alphabet)
    (product : M.IsCartesianProduct I alphabet T routeSpace) (routes : Fseq_space_d I ω slots routeSpace)
    (joined : Js_gap_join_members_d I ω common records width m G members)
    (inputs : ∀ p f, M.PairMember I p f envs → Js_gap_join_inputs_d I ω point base records p f)
    (agree : ∀ p saved coordinate map f, M.PairMember I p saved members → I.Codes saved coordinate map →
      M.PairMember I p f envs → Js_gap_rename_agree_d I coordinate f g)
    (pWidth : M.mem p width) (pd : M.PairMember I p data records) (pf : M.PairMember I p f envs) :
    ∃ label route arity args a i j v,
      I.Codes data label route ∧ I.Codes label a i ∧
      M.IsSetFunctionFromTo I route arity slots ∧ M.IsSetFunctionFromTo I args arity X ∧
      Js_gap_internal_argument_slots_d I base route args ∧ M.mem j ω ∧ M.mem v m ∧
      ∀ x, M.mem x X → (Ssk_wit_d I ω source X point a i args x ↔
        ∃ g', Senv_update_d I g j x g' ∧ Ssat_d I X R E G m v g') := by
  obtain_dep ⟨saved, ps, compiled⟩ := joined.lookup_l I pWidth pd
  obtain_dep ⟨label, route, a, i, _, _, r, _, _, j, coordinate, map, v, code, labelCode,
    original, renamed, savedCode, column, ij, rows, copy, rv, hv, _⟩ := compiled.root_l I Z
  obtain_dep ⟨otherLabel, _, otherRoute, inSpace, otherCode⟩ :=
    (product data).mp (recordsFn.output_mem_of_pairMember pd)
  have rr := (I.injective code otherCode).2
  subst otherRoute
  obtain_dep ⟨arity, arityω, routeFn⟩ := (routes route).mp inSpace
  obtain_dep ⟨args, argsFn, routeValues, fill⟩ :=
    (inputs p f pf).read_l I Z recordsFn pd code routeFn slotsω baseFn
  exact ⟨label, route, arity, args, a, i, j, v, code, labelCode, routeFn, argsFn, routeValues,
    column.1.1.output_mem_of_pairMember ij, hv, fun x hx =>
      js_gap_join_updated_root_l I Z model original renamed rows copy rv column.1 ij arityω
        argsFn pointX fill space gE (agree p saved coordinate map f ps savedCode pf) hx⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

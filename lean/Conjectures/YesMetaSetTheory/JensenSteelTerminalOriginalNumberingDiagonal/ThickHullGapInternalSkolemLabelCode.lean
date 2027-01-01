import YesMetaZFC.Model.SetTheory.Reflection.RankSkolem


/-! # 4.31 原 Skolem 标签的内部坐标重命名

沿模型内的坐标单射改写变量。程序的长度、行号和子公式引用保持原值。
满足关系的比较使用模型内部的强归纳，包含非标准长度的公式码。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate_rule gap_rename_entry := Formula.satisfies_orderedPairMem_iff
set_predicate_rule gap_rename_pair := OrderedPairConvention.Interpretation.satisfies_code_iff
set_predicate_rule gap_rename_num := num_sat_l
set_predicate_rule gap_rename_eq := Formula.satisfies_extensionalEq_iff_eq

private set_predicate Js_gap_rename_operands_d / js_gap_rename_operands_m
    (coordinate tag i j p q) in M using I :=
  ⟪((gap_rename_num[0] (tag) ∨ gap_rename_num[1] (tag)) ∧
      gap_rename_entry(i, p, coordinate) ∧ gap_rename_entry(j, q, coordinate)) ∨
    (gap_rename_num[2] (tag) ∧ gap_rename_eq(p, i) ∧ gap_rename_eq(q, j)) ∨
    (gap_rename_num[3] (tag) ∧ gap_rename_entry(i, p, coordinate) ∧ gap_rename_eq(q, j))⟫

set_predicate Js_gap_rename_instruction_d / js_gap_rename_instruction_m
    (coordinate original renamed) in M using I :=
  ⟪∃ a tag b i j p q,
    gap_rename_pair(original, tag, a) ∧ gap_rename_pair(a, i, j) ∧
    gap_rename_pair(renamed, tag, b) ∧ gap_rename_pair(b, p, q) ∧
    Js_gap_rename_operands_d(coordinate, tag, i, j, p, q)⟫

/-- 新行有合法指令，且它的变量位置由同一原行及坐标图决定。 -/
set_predicate Js_gap_rename_row_d / js_gap_rename_row_m
    (ω coordinate F r d) in M using I :=
  ⟪Sfm_node_d(ω, r, d) ∧
    ∃ c, gap_rename_entry(r, c, F) ∧ Js_gap_rename_instruction_d(coordinate, c, d)⟫

/-- 在实际坐标图的每条边上，两份赋值读到同一对象。 -/
set_predicate Js_gap_rename_agree_d / js_gap_rename_agree_m (coordinate f g) in M using I :=
  ⟪∀ i j x, gap_rename_entry(i, j, coordinate) →
    (gap_rename_entry(i, x, f) ↔ gap_rename_entry(j, x, g))⟫

private set_predicate Js_gap_rename_satisfaction_d / js_gap_rename_satisfaction_m
    (X R E F G n coordinate r) in M using I :=
  ⟪∀ f ∈ E, ∀ g ∈ E, Js_gap_rename_agree_d(coordinate, f, g) →
    (ssat_sat_l(X, R, E, F, n, r, f) ↔ ssat_sat_l(X, R, E, G, n, r, g))⟫

set_predicate Js_gap_rename_witness_d / js_gap_rename_witness_m
    (ω source a j g x) in M using I :=
  ⟪∃ g', senv_update_sat_l(g, j, x, g') ∧ satisfies_sat_l(ω, source, a, g')⟫

/-- 原图选值的两支，在重命名后的见证坐标上读取。 -/
set_predicate Js_gap_rename_choice_d / js_gap_rename_choice_m
    (ω source X point a j g x) in M using I :=
  ⟪Js_gap_rename_witness_d(ω, source, a, j, g, x) ∨
    ((¬ ∃ z ∈ X, Js_gap_rename_witness_d(ω, source, a, j, g, z)) ∧ gap_rename_eq(x, point))⟫

private noncomputable def Js_gap_renamed_operands_d
    (k : Nat) (coordinate i j p q : M.Domain) : Prop :=
  match k with
  | 0 | 1 => M.PairMember I i p coordinate ∧ M.PairMember I j q coordinate
  | 2 => p = i ∧ q = j
  | _ => M.PairMember I i p coordinate ∧ q = j

private theoremₛ js_gap_rename_operands_read_l (hKP : M.Models KP)
    {k : Nat} {coordinate tag i j p q : M.Domain}
    (num : Num_d k tag) (moved : Js_gap_rename_operands_d I coordinate tag i j p q) :
    Js_gap_renamed_operands_d I k coordinate i j p q := by
  rcases moved with ⟨atomic, hp, hq⟩ | ⟨hn, hp, hq⟩ | ⟨hn, hp, hq⟩
  · rcases atomic with hn | hn
    · have hk := num_injective_l hKP num hn
      subst k
      exact ⟨hp, hq⟩
    · have hk := num_injective_l hKP num hn
      subst k
      exact ⟨hp, hq⟩
  · have hk := num_injective_l hKP num hn
    subst k
    exact ⟨hp, hq⟩
  · have hk := num_injective_l hKP num hn
    subst k
    exact ⟨hp, hq⟩

private theoremₛ js_gap_rename_instruction_read_l (hKP : M.Models KP)
    {k : Nat} {coordinate c d i j : M.Domain}
    (hs : Sop_d I k c i j) (moved : Js_gap_rename_instruction_d I coordinate c d) :
    ∃ p q, Sop_d I k d p q ∧ Js_gap_renamed_operands_d I k coordinate i j p q := by
  obtain_dep ⟨a, tag, num, ha, hc⟩ := hs
  obtain_dep ⟨a', tag', b, i', j', p, q, hc', ha', hd, hb, h⟩ := moved
  obtain ⟨sameTag, sameArgs⟩ := I.injective hc hc'
  subst tag'
  subst a'
  obtain ⟨sameI, sameJ⟩ := I.injective ha ha'
  subst i'
  subst j'
  exact ⟨p, q, ⟨b, tag, num, hb, hd⟩, js_gap_rename_operands_read_l I hKP num h⟩

private theoremₛ js_gap_rename_instruction_build_l
    {k : Nat} {coordinate c i j p q : M.Domain}
    (hc : Sop_d I k c i j)
    (move : ∀ tag, Num_d k tag → Js_gap_rename_operands_d I coordinate tag i j p q) :
    ∃ d, Sop_d I k d p q ∧ Js_gap_rename_instruction_d I coordinate c d := by
  obtain_dep ⟨a, tag, num, ha, hc⟩ := hc
  obtain_dep ⟨b, hb⟩ := I.total p q
  obtain_dep ⟨d, hd⟩ := I.total tag b
  exact ⟨d, ⟨b, tag, num, hb, hd⟩, a, tag, b, i, j, p, q, hc, ha, hd, hb, move tag num⟩

private theoremₛ js_gap_rename_instruction_unique_l (hKP : M.Models KP)
    {k : Nat} {coordinate c d e i j : M.Domain} (f : M.IsSetFunction I coordinate)
    (original : Sop_d I k c i j) (hd : Js_gap_rename_instruction_d I coordinate c d)
    (he : Js_gap_rename_instruction_d I coordinate c e) : d = e := by
  obtain_dep ⟨p, q, pd, moveD⟩ := js_gap_rename_instruction_read_l I hKP original hd
  obtain_dep ⟨p', q', pe, moveE⟩ := js_gap_rename_instruction_read_l I hKP original he
  have atom (h : M.PairMember I i p coordinate ∧ M.PairMember I j q coordinate)
      (g : M.PairMember I i p' coordinate ∧ M.PairMember I j q' coordinate) :
      p = p' ∧ q = q' := ⟨f.2 i p p' h.1 g.1, f.2 j q q' h.2 g.2⟩
  have hargs : p = p' ∧ q = q' := by
    rcases k with _ | (_ | (_ | _))
    · exact atom moveD moveE
    · exact atom moveD moveE
    · exact ⟨moveD.1.trans moveE.1.symm, moveD.2.trans moveE.2.symm⟩
    · exact ⟨f.2 i p p' moveD.1 moveE.1, moveD.2.trans moveE.2.symm⟩
  obtain ⟨sameP, sameQ⟩ := hargs
  subst p'
  subst q'
  obtain_dep ⟨a, t, ht, ha, hd⟩ := pd
  obtain_dep ⟨b, v, hv, hb, he⟩ := pe
  have ab := I.unique ha hb
  have tv := num_unique_l hKP.1 ht hv
  subst b
  subst v
  exact I.unique hd he

private theoremₛ js_gap_rename_instruction_exists_l
    {ω coordinate r c : M.Domain} (move : M.IsSetFunctionFromTo I coordinate ω ω)
    (legal : Sfm_node_d I ω r c) :
    ∃ d, Sfm_node_d I ω r d ∧ Js_gap_rename_instruction_d I coordinate c d := by
  rcases legal with ⟨i, j, hs, hi, hj⟩ | ⟨i, j, hs, hi, hj⟩ |
    ⟨i, j, hs, hi, hj⟩ | ⟨i, j, hs, hi, hj⟩
  · obtain_dep ⟨p, hp, ip⟩ := move.2.2 i hi
    obtain_dep ⟨q, hq, jq⟩ := move.2.2 j hj
    obtain_dep ⟨d, hd, new⟩ := js_gap_rename_instruction_build_l I
      (coordinate := coordinate) (p := p) (q := q) hs
      (fun _ ho => Or.inl ⟨Or.inl ho, ip, jq⟩)
    exact ⟨d, Or.inl ⟨p, q, hd, hp, hq⟩, new⟩
  · obtain_dep ⟨p, hp, ip⟩ := move.2.2 i hi
    obtain_dep ⟨q, hq, jq⟩ := move.2.2 j hj
    obtain_dep ⟨d, hd, new⟩ := js_gap_rename_instruction_build_l I
      (coordinate := coordinate) (p := p) (q := q) hs
      (fun _ ho => Or.inl ⟨Or.inr ho, ip, jq⟩)
    exact ⟨d, Or.inr (Or.inl ⟨p, q, hd, hp, hq⟩), new⟩
  · obtain_dep ⟨d, hd, new⟩ := js_gap_rename_instruction_build_l I
      (coordinate := coordinate) (p := i) (q := j) hs (fun _ ho => Or.inr (Or.inl ⟨ho, rfl, rfl⟩))
    exact ⟨d, Or.inr (Or.inr (Or.inl ⟨i, j, hd, hi, hj⟩)), new⟩
  · obtain_dep ⟨p, hp, ip⟩ := move.2.2 i hi
    obtain_dep ⟨d, hd, new⟩ := js_gap_rename_instruction_build_l I
      (coordinate := coordinate) (p := p) (q := j) hs (fun _ ho => Or.inr (Or.inr ⟨ho, ip, rfl⟩))
    exact ⟨d, Or.inr (Or.inr (Or.inr ⟨p, j, hd, hp, hj⟩)), new⟩

/-- 将重命名后的各条指令收集成定义域恰为原长度的实际函数图。 -/
theoremₛ js_gap_rename_program_exists_l (hZF : M.Models ZF)
    {ω n F coordinate : M.Domain} (hω : M.IsOmega ω) (hF : Sfm_d I ω n F)
    (move : M.IsSetFunctionFromTo I coordinate ω ω) :
    ∃ G, Sfm_d I ω n G ∧ ∀ r d, M.PairMember I r d G ↔
      M.mem r n ∧ Js_gap_rename_row_d I ω coordinate F r d := by
  have hKP := ZF.modelsKP hZF
  obtain_dep ⟨P, hP⟩ := ZF.exists_cartesianProduct hZF I ω ω
  obtain_dep ⟨Q, hQ⟩ := ZF.exists_cartesianProduct hZF I ω P
  obtainₛ G, graph, read := ⟪r ∈ n ↦ d ∈ Q | Js_gap_rename_row_d(ω, coordinate, F, r, d)⟫ using I
  case total =>
    intro r hr
    obtain_dep ⟨c, hc⟩ := (hF.2.1.2.2 r).mp hr
    obtain_dep ⟨d, legal, translated⟩ := js_gap_rename_instruction_exists_l I move (hF.2.2 r c hc)
    exact ⟨d, legal, c, hc, translated⟩
  case unique =>
    rintro r _ d e ⟨_, c, hc, hd⟩ ⟨_, c', hc', he⟩
    have same := hF.2.1.2.1.2 r c c' hc hc'
    subst c'
    rcases hF.2.2 r c hc with ⟨i, j, hs, _, _⟩ | ⟨i, j, hs, _, _⟩ |
      ⟨i, j, hs, _, _⟩ | ⟨i, j, hs, _, _⟩ <;>
      exact js_gap_rename_instruction_unique_l I hKP move.1 hs hd he
  case bound =>
    intro r d hr hd
    exact sfm_node_kp_l I hKP hω hP hQ (hω.transitive hKP n hF.1 r hr) hd.1
  exact ⟨G, ⟨hF.1, ⟨hF.2.1.1, graph.1, graph.2.1⟩,
    fun r d rd => ((read r d).mp rd).2.1⟩, read⟩

/-- 对应坐标上同时更新同一见证后，所有坐标图边仍读到同一对象。 -/
theoremₛ Js_gap_rename_agree_d.update_l
    {ω coordinate i j x f g f' g' : M.Domain}
    (move : M.IsSetInjectionFromTo I coordinate ω ω) (ij : M.PairMember I i j coordinate)
    (agree : Js_gap_rename_agree_d I coordinate f g)
    (left : Senv_update_d I f i x f') (right : Senv_update_d I g j x g') :
    Js_gap_rename_agree_d I coordinate f' g' := by
  intro a b y ab
  have same : a = i ↔ b = j := ⟨fun eq => move.1.1.2 i b j (eq ▸ ab) ij,
    fun eq => move.2 a i j (eq ▸ ab) ij⟩
  exact (left.2 a y).trans ((or_congr (and_congr same Iff.rfl)
    (and_congr (not_congr same) (agree a b y ab))).trans (right.2 b y).symm)

/-- 在对应赋值上，两张实际程序表的每一行有相同真值。 -/
theoremₛ js_gap_rename_program_sat_l (hZF : M.Models ZF)
    {ω X R E F G n r coordinate f g : M.Domain}
    (hF : Sfm_d I ω n F) (hG : Sfm_d I ω n G)
    (rows : ∀ k d, M.PairMember I k d G ↔ M.mem k n ∧ Js_gap_rename_row_d I ω coordinate F k d)
    (move : M.IsSetInjectionFromTo I coordinate ω ω)
    (hE : M.IsFunctionSpace I E ω X) (hr : M.mem r n)
    (hf : M.mem f E) (hg : M.mem g E) (agree : Js_gap_rename_agree_d I coordinate f g) :
    Ssat_d I X R E F n r f ↔ Ssat_d I X R E G n r g := by
  have hKP := ZF.modelsKP hZF
  obtain_dep ⟨H, hH⟩ := seval_exists_l I hZF X R E F hF.2.1.1
  obtain_dep ⟨J, hJ⟩ := seval_exists_l I hZF X R E G hG.2.1.1
  let ρ : Env M 7 := ((((((⟨fun _ => X, fun _ => X⟩ : Env M 1).push R).push E).push F).push G).push n).push coordinate
  let φ : UnarySchema 7 := {
    code := closedₛ js_gap_rename_satisfaction_m (𝒞 := 𝒞)
      (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have sat (k : M.Domain) : φ.denote ρ k ↔ ∀ a, M.mem a E → ∀ b, M.mem b E →
      Js_gap_rename_agree_d I coordinate a b →
        (Ssat_d I X R E F n k a ↔ Ssat_d I X R E G n k b) := by
    simp only [φ, schema_eval, js_gap_rename_satisfaction_sat_l I hZF.1] <;> rfl
  apply (sat r).mp (sfm_induction_l I hZF hF φ ρ ?_ hr) f hf g hg agree
  intro k hk ih
  apply (sat k).mpr
  intro f hf g hg agree
  obtain_dep ⟨c, hc⟩ := (hF.2.1.2.2 k).mp hk
  obtain_dep ⟨d, hd⟩ := (hG.2.1.2.2 k).mp hk
  obtain_dep ⟨c', hc', moved⟩ := ((rows k d).mp hd).2.2
  have same := hF.2.1.2.1.2 k c c' hc hc'
  subst c'
  rcases hF.2.2 k c hc with ⟨i, j, hs, hi, hj⟩ | ⟨i, j, hs, hi, hj⟩ |
    ⟨i, j, hs, hi, hj⟩ | ⟨i, j, hs, hi, hj⟩
  · obtain_dep ⟨p, q, ht, ip, jq⟩ := js_gap_rename_instruction_read_l I hKP hs moved
    obtain_dep ⟨x, _, ix⟩ := ((hE f).mp hf).2.2 i hi
    obtain_dep ⟨y, _, jy⟩ := ((hE f).mp hf).2.2 j hj
    exact (ssat_rel_l I hZF hF hH hc hs hE hf ix jy).trans
      (ssat_rel_l I hZF hG hJ hd ht hE hg ((agree i p x ip).mp ix) ((agree j q y jq).mp jy)).symm
  · obtain_dep ⟨p, q, ht, ip, jq⟩ := js_gap_rename_instruction_read_l I hKP hs moved
    obtain_dep ⟨x, _, ix⟩ := ((hE f).mp hf).2.2 i hi
    obtain_dep ⟨y, _, jy⟩ := ((hE f).mp hf).2.2 j hj
    exact (ssat_eq_l I hZF hF hH hc hs hE hf ix jy).trans
      (ssat_eq_l I hZF hG hJ hd ht hE hg ((agree i p x ip).mp ix) ((agree j q y jq).mp jy)).symm
  · obtain_dep ⟨p, q, ht, sameP, sameQ⟩ := js_gap_rename_instruction_read_l I hKP hs moved
    change p = i at sameP
    change q = j at sameQ
    subst p
    subst q
    rw [ssat_nor_l I hZF hF hH hc hs hf, ssat_nor_l I hZF hG hJ hd ht hg]
    exact not_congr (or_congr ((sat i).mp (ih i hi) f hf g hg agree)
      ((sat j).mp (ih j hj) f hf g hg agree))
  · obtain_dep ⟨p, q, ht, ip, sameQ⟩ := js_gap_rename_instruction_read_l I hKP hs moved
    change q = j at sameQ
    subst q
    have hp := move.1.output_mem_of_pairMember ip
    rw [ssat_exists_l I hZF hF hH hc hs hf, ssat_exists_l I hZF hG hJ hd ht hg]
    constructor
    · rintro ⟨x, f', hx, updateF, truth⟩
      obtain_dep ⟨g', updateG, graphG⟩ := senv_update_exists_l I hZF ((hE g).mp hg) hp hx
      have graphF := updateF.function_l I ((hE f).mp hf) hi hx
      have agree' := Js_gap_rename_agree_d.update_l I move ip agree updateF updateG
      exact ⟨x, g', hx, updateG,
        ((sat j).mp (ih j hj) f' ((hE f').mpr graphF) g' ((hE g').mpr graphG) agree').mp truth⟩
    · rintro ⟨x, g', hx, updateG, truth⟩
      obtain_dep ⟨f', updateF, graphF⟩ := senv_update_exists_l I hZF ((hE f).mp hf) hi hx
      have graphG := updateG.function_l I ((hE g).mp hg) hp hx
      have agree' := Js_gap_rename_agree_d.update_l I move ip agree updateF updateG
      exact ⟨x, f', hx, updateF,
        ((sat j).mp (ih j hj) f' ((hE f').mpr graphF) g' ((hE g').mpr graphG) agree').mpr truth⟩

/-- 原根坐标直接与新程序配对，得到可用于内部满足关系的新公式码。 -/
theoremₛ js_gap_rename_formula_exists_l (hZF : M.Models ZF)
    {ω a n F r coordinate : M.Domain} (hω : M.IsOmega ω) (original : Sformula_d I ω a n F r)
    (move : M.IsSetFunctionFromTo I coordinate ω ω) :
    ∃ a' G, Sformula_d I ω a' n G r ∧ ∀ k d, M.PairMember I k d G ↔
      M.mem k n ∧ Js_gap_rename_row_d I ω coordinate F k d := by
  obtain_dep ⟨G, hG, rows⟩ := js_gap_rename_program_exists_l I hZF hω original.2.1 move
  obtain_dep ⟨a', code⟩ := I.total G r
  exact ⟨a', G, ⟨code, hG, original.2.2⟩, rows⟩

/-- 新根码的统一满足关系精确对应原码在原赋值处的满足关系。 -/
theoremₛ js_gap_rename_formula_sat_l (hZF : M.Models ZF)
    {ω source X R a a' n F G r coordinate f g : M.Domain}
    (model : Smdl_d I source X R)
    (original : Sformula_d I ω a n F r) (renamed : Sformula_d I ω a' n G r)
    (rows : ∀ k d, M.PairMember I k d G ↔ M.mem k n ∧ Js_gap_rename_row_d I ω coordinate F k d)
    (move : M.IsSetInjectionFromTo I coordinate ω ω)
    (hf : M.IsSetFunctionFromTo I f ω X) (hg : M.IsSetFunctionFromTo I g ω X)
    (agree : Js_gap_rename_agree_d I coordinate f g) :
    Satisfies_d I ω source a f ↔ Satisfies_d I ω source a' g := by
  obtain_dep ⟨E, hE⟩ := ZF.exists_functionSpace hZF I ω X
  exact (satisfies_decode_l I hZF.1 model original hE).trans
    ((js_gap_rename_program_sat_l I hZF original.2.1 renamed.2.1 rows move hE original.2.2
      ((hE f).mpr hf) ((hE g).mpr hg) agree).trans (satisfies_decode_l I hZF.1 model renamed hE).symm)

/-- 从原标签读取原程序及见证坐标，然后构造同一个内部标签空间中的重命名标签。 -/
theoremₛ js_gap_rename_skolem_label_l (hZF : M.Models ZF)
    {ω source X point C S T D K label coordinate : M.Domain}
    (hω : M.IsOmega ω) (skolem : Ssk_d I ω source X point C S T D K)
    (labelIn : M.mem label T) (move : M.IsSetFunctionFromTo I coordinate ω ω) :
    ∃ a i n F r a' G j label', I.Codes label a i ∧ I.Codes label' a' j ∧ M.mem label' T ∧
      M.PairMember I i j coordinate ∧ Sformula_d I ω a n F r ∧ Sformula_d I ω a' n G r ∧
      ∀ k d, M.PairMember I k d G ↔ M.mem k n ∧ Js_gap_rename_row_d I ω coordinate F k d := by
  obtain_dep ⟨a, ha, i, hi, code⟩ := (skolem.labels label).mp labelIn
  obtain_dep ⟨n, F, r, original⟩ := (skolem.codes a).mp ha
  obtain_dep ⟨a', G, renamed, rows⟩ := js_gap_rename_formula_exists_l I hZF hω original move
  obtain_dep ⟨j, hj, ij⟩ := move.2.2 i hi
  obtain_dep ⟨label', code'⟩ := I.total a' j
  exact ⟨a, i, n, F, r, a', G, j, label', code, code',
    (skolem.labels label').mpr ⟨a', (skolem.codes a').mpr ⟨n, G, r, renamed⟩, j, hj, code'⟩,
    ij, original, renamed, rows⟩

/-- 在可共享的长赋值中沿新坐标更新，读回原有限实参的 Skolem 见证。 -/
theoremₛ js_gap_rename_skolem_witness_l (hZF : M.Models ZF)
    {ω source X R point a a' n F G r coordinate i j arity args f g x : M.Domain}
    (model : Smdl_d I source X R)
    (original : Sformula_d I ω a n F r) (renamed : Sformula_d I ω a' n G r)
    (rows : ∀ k d, M.PairMember I k d G ↔ M.mem k n ∧ Js_gap_rename_row_d I ω coordinate F k d)
    (move : M.IsSetInjectionFromTo I coordinate ω ω) (ij : M.PairMember I i j coordinate)
    (arityω : M.mem arity ω) (argsFn : M.IsSetFunctionFromTo I args arity X) (pointX : M.mem point X)
    (fill : Senv_fill_d I ω point arity args f) (gFn : M.IsSetFunctionFromTo I g ω X)
    (agree : Js_gap_rename_agree_d I coordinate f g) (hx : M.mem x X) :
    Ssk_wit_d I ω source X point a i args x ↔ Js_gap_rename_witness_d I ω source a' j g x := by
  obtain_dep ⟨f', updateF, f'Fn⟩ := senv_update_exists_l I hZF (fill.function_l I argsFn pointX)
    (move.1.input_mem_of_pairMember ij) hx
  obtain_dep ⟨g', updateG, g'Fn⟩ := senv_update_exists_l I hZF gFn
    (move.1.output_mem_of_pairMember ij) hx
  have truth := js_gap_rename_formula_sat_l I hZF model original renamed rows move
    f'Fn g'Fn (Js_gap_rename_agree_d.update_l I move ij agree updateF updateG)
  refine (ssk_wit_decode_l I hZF.1 arityω argsFn fill updateF).trans (truth.trans ⟨?_, ?_⟩)
  · exact fun h => ⟨g', updateG, h⟩
  · rintro ⟨h, updateH, sat⟩
    exact senv_update_unique_l I hZF.1 updateH updateG ▸ sat

/-- 原选择图的一条实际边在重命名后的见证坐标上满足同一选择分支。 -/
theoremₛ js_gap_rename_skolem_key_sound_l (hZF : M.Models ZF)
    {ω source X R point C S T D K label key a a' n F G r coordinate i j arity args f g x : M.Domain}
    (model : Smdl_d I source X R) (skolem : Ssk_d I ω source X point C S T D K)
    (original : Sformula_d I ω a n F r) (renamed : Sformula_d I ω a' n G r)
    (rows : ∀ k d, M.PairMember I k d G ↔ M.mem k n ∧ Js_gap_rename_row_d I ω coordinate F k d)
    (move : M.IsSetInjectionFromTo I coordinate ω ω) (ij : M.PairMember I i j coordinate)
    (arityω : M.mem arity ω) (argsFn : M.IsSetFunctionFromTo I args arity X)
    (fill : Senv_fill_d I ω point arity args f) (gFn : M.IsSetFunctionFromTo I g ω X)
    (agree : Js_gap_rename_agree_d I coordinate f g)
    (labelCode : I.Codes label a i) (keyCode : I.Codes key label args)
    (selected : M.PairMember I key x K) : Js_gap_rename_choice_d I ω source X point a' j g x := by
  have witness {y : M.Domain} (hy : M.mem y X) := js_gap_rename_skolem_witness_l I hZF
    model original renamed rows move ij arityω argsFn skolem.point fill gFn agree hy
  rcases skolem.value_l I labelCode keyCode selected with hs | ⟨none, base⟩
  · exact Or.inl ((witness (skolem.graph.output_mem_of_pairMember selected)).mp hs)
  · exact Or.inr ⟨fun ⟨y, hy, hit⟩ => none ⟨y, hy, (witness hy).mpr hit⟩, base⟩

/-- 当该标签的见证唯一时，重命名后的选择条件精确读回原图边。 -/
theoremₛ js_gap_rename_skolem_key_iff_l (hZF : M.Models ZF)
    {ω source X R point C S T D K label key a a' n F G r coordinate i j arity args f g x : M.Domain}
    (model : Smdl_d I source X R) (skolem : Ssk_d I ω source X point C S T D K)
    (original : Sformula_d I ω a n F r) (renamed : Sformula_d I ω a' n G r)
    (rows : ∀ k d, M.PairMember I k d G ↔ M.mem k n ∧ Js_gap_rename_row_d I ω coordinate F k d)
    (move : M.IsSetInjectionFromTo I coordinate ω ω) (ij : M.PairMember I i j coordinate)
    (arityω : M.mem arity ω) (argsFn : M.IsSetFunctionFromTo I args arity X)
    (fill : Senv_fill_d I ω point arity args f) (gFn : M.IsSetFunctionFromTo I g ω X)
    (agree : Js_gap_rename_agree_d I coordinate f g)
    (labelCode : I.Codes label a i) (keyCode : I.Codes key label args) (hx : M.mem x X)
    (unique : ∀ y z, M.mem y X → M.mem z X →
      Js_gap_rename_witness_d I ω source a' j g y → Js_gap_rename_witness_d I ω source a' j g z → y = z) :
    M.PairMember I key x K ↔ Js_gap_rename_choice_d I ω source X point a' j g x := by
  have inC := (skolem.codes a).mpr ⟨n, F, r, original⟩
  have inT := (skolem.labels label).mpr ⟨a, inC, i, move.1.input_mem_of_pairMember ij, labelCode⟩
  have inS := (skolem.params args).mpr ⟨arity, arityω, argsFn⟩
  have inD := (skolem.domain key).mpr ⟨label, inT, args, inS, keyCode⟩
  have read {y : M.Domain} (selected : M.PairMember I key y K) :=
    js_gap_rename_skolem_key_sound_l I hZF model skolem original renamed rows move ij
      arityω argsFn fill gFn agree labelCode keyCode selected
  refine ⟨read, fun replay => ?_⟩
  obtain_dep ⟨y, hy, selected⟩ := skolem.graph.2.2 key inD
  have chosen := read selected
  have same : x = y := by
    rcases replay with hit | ⟨none, base⟩ <;> rcases chosen with hit' | ⟨none', base'⟩
    · exact unique x y hx hy hit hit'
    · exact (none' ⟨x, hx, hit⟩).elim
    · exact (none ⟨y, hy, hit'⟩).elim
    · exact base.trans base'.symm
  exact same.symm ▸ selected

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

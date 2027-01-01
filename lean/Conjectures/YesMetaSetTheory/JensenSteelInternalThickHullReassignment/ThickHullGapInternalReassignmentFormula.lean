import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullRankReplay.ThickHullGapInternalDependencyRankClosure
import YesMetaZFC.SetTheory.Card.FiniteOrdinal


/-! # 4.31 内部有限依赖图的重赋值公式

赋值图和替换实参表都是原模型的集合。替换实参使用原行的定义域，
并沿原坐标对赋值图求值。原标签在原选择图上的查询保留内部见证和回基点两支。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

section Syntax

variable {𝒞 : OrderedPairConvention} (Jp : 𝒞.Interpretation M)

/-- 每个新实参由同一坐标处的原结点在赋值图中求值。 -/
set_predicate Js_gap_internal_reassignment_arguments_d /
    js_gap_internal_reassignment_arguments_m (assignment original actual) in M using Jp :=
  ⟪∀ i y, Formula.satisfies_orderedPairMem_iff(i, y, actual) ↔
    ∃ x, Formula.satisfies_orderedPairMem_iff(i, x, original) ∧
      Formula.satisfies_orderedPairMem_iff(x, y, assignment)⟫

/-- 以指定元数读取内部满足关系。没有见证时，输出必须等于原基点。 -/
set_predicate Js_gap_internal_reassignment_label_d /
    js_gap_internal_reassignment_label_m (ω source X point C label arity args y) in M using Jp :=
  ⟪∃ a i, a ∈ C ∧ i ∈ ω ∧ OrderedPairConvention.Interpretation.satisfies_code_iff(label, a, i) ∧
    ((∃ f g, senv_fill_sat_l(ω, point, arity, args, f) ∧
      senv_update_sat_l(f, i, y, g) ∧ satisfies_sat_l(ω, source, a, g)) ∨
    (¬ (∃ z, z ∈ X ∧ ssk_wit_sat_l(ω, source, X, point, a, i, args, z)) ∧
      Formula.satisfies_extensionalEq_iff_eq(y, point)))⟫

/-- 同一个原标签在替换后的实参上查询原 K。 -/
set_predicate Js_gap_internal_reassignment_key_d /
    js_gap_internal_reassignment_key_m (K label args y) in M using Jp :=
  ⟪∃ key, OrderedPairConvention.Interpretation.satisfies_code_iff(key, label, args) ∧
    Formula.satisfies_orderedPairMem_iff(key, y, K)⟫

/-- 从原键和原秩行读取同一标签、元数和逐坐标依赖。 -/
set_predicate Js_gap_internal_reassignment_row_d /
    js_gap_internal_reassignment_row_m
    (ω source X point C T K trace ranks assignment x oldKey actual y) in M using Jp :=
  ⟪∃ stage prev P arity original label,
    Formula.satisfies_orderedPairMem_iff(x, stage, ranks) ∧
    Formula.satisfies_isSuccessor_iff(stage, prev) ∧
    Formula.satisfies_orderedPairMem_iff(prev, P, trace) ∧ arity ∈ ω ∧
    Formula.satisfies_isFunctionFromTo_iff(original, arity, P) ∧ label ∈ T ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(oldKey, label, original) ∧
    Formula.satisfies_orderedPairMem_iff(oldKey, x, K) ∧
    (∀ i z, Formula.satisfies_orderedPairMem_iff(i, z, original) →
      ∃ j ∈ stage, Formula.satisfies_orderedPairMem_iff(z, j, ranks)) ∧
    Formula.satisfies_isFunctionFromTo_iff(actual, arity, X) ∧
    Js_gap_internal_reassignment_arguments_d(assignment, original, actual) ∧
    Js_gap_internal_reassignment_key_d(K, label, actual, y) ∧
    Js_gap_internal_reassignment_label_d(ω, source, X, point, C, label, arity, actual, y)⟫

/-- 一条公式读整张表。语法固定，结点数、秩和元数均是模型内参数。 -/
set_predicate Js_gap_internal_reassignment_d / js_gap_internal_reassignment_m
    (ω source X point C T K nodes active trace ranks rows argumentSpace
      assignment arguments value root) in M using Jp :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(assignment, nodes, X) ∧
    Formula.satisfies_isFunctionFromTo_iff(arguments, active, argumentSpace) ∧
    Formula.satisfies_orderedPairMem_iff(value, root, assignment) ∧
    ∀ x ∈ active, ∃ oldKey actual y,
      Formula.satisfies_orderedPairMem_iff(x, oldKey, rows) ∧
      Formula.satisfies_orderedPairMem_iff(x, actual, arguments) ∧
      Formula.satisfies_orderedPairMem_iff(x, y, assignment) ∧
      Js_gap_internal_reassignment_row_d(
        ω, source, X, point, C, T, K, trace, ranks, assignment, x, oldKey, actual, y)⟫

/-- Mitchell 界内的赋值。厚种子保持原值，其余种子取得低于旧遗漏点的值。 -/
set_predicate Js_gap_internal_bounded_reassignment_body_d /
    js_gap_internal_bounded_reassignment_body_m
    (ω source X point C T K nodes active trace ranks rows argumentSpace seed fixed
      assignment arguments value root lower upper) in M using Jp :=
  ⟪Js_gap_internal_reassignment_d(
      ω, source, X, point, C, T, K, nodes, active, trace, ranks, rows, argumentSpace,
      assignment, arguments, value, root) ∧ lower ∈ root ∧ root ∈ upper ∧
    ∀ x ∈ seed, ∀ y, Formula.satisfies_orderedPairMem_iff(x, y, assignment) →
      ((x ∈ fixed ∧ Formula.satisfies_extensionalEq_iff_eq(y, x)) ∨
        (x ∉ fixed ∧ y ∈ lower))⟫

/-- 在地模型内量化整张赋值图和实参表。 -/
set_predicate Js_gap_internal_bounded_reassignment_d /
    js_gap_internal_bounded_reassignment_m
    (ω source X point C T K nodes active trace ranks rows argumentSpace seed fixed
      value lower upper) in M using Jp :=
  ⟪∃ assignment arguments root,
    Js_gap_internal_bounded_reassignment_body_d(
      ω, source, X, point, C, T, K, nodes, active, trace, ranks, rows, argumentSpace,
      seed, fixed, assignment, arguments, value, root, lower, upper)⟫

end Syntax

/-- 界限为两个外层变元，其余参数用固定的十六个位置读取。 -/
noncomputable def js_gap_internal_bounded_reassignment_s : BinarySchema 16 := {
  code := closedₛ (js_gap_internal_bounded_reassignment_m (𝒞 := kpair_convention_l)
    (.bound 17) (.bound 16) (.bound 15) (.bound 14) (.bound 13) (.bound 12)
    (.bound 11) (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6)
    (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest) }

/-- 实际模式在地模型中的满足关系读回原图的有界赋值。 -/
theoremₛ js_gap_internal_bounded_reassignment_s_denote_l
    (ρ : Env M 16) (lower upper : M.Domain) :
    js_gap_internal_bounded_reassignment_s.denote ρ lower upper ↔
      Js_gap_internal_bounded_reassignment_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
        (ρ.bound 15) (ρ.bound 14) (ρ.bound 13) (ρ.bound 12) (ρ.bound 11) (ρ.bound 10)
        (ρ.bound 9) (ρ.bound 8) (ρ.bound 7) (ρ.bound 6) (ρ.bound 5) (ρ.bound 4)
        (ρ.bound 3) (ρ.bound 2) (ρ.bound 1) (ρ.bound 0) lower upper := by
  simp only [js_gap_internal_bounded_reassignment_s, schema_read,
    js_gap_internal_bounded_reassignment_sat_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V).1, Definitional.Term.eval_newest] <;> rfl

/-- 在已指定的实际元数上，标签的两支与原选择标签的语义精确等价。 -/
theoremₛ js_gap_internal_reassignment_label_read_l
    {ω source X point C label arity args y : M.Domain}
    (arityω : M.mem arity ω) (argsFunction : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) args arity X) :
    Js_gap_internal_reassignment_label_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C label arity args y ↔
      Js_gap_internal_label_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C y args label := by
  constructor
  · rintro ⟨a, i, aC, iω, code, witness | fallback⟩
    · obtain_dep ⟨f, g, fill, update, sat⟩ := witness
      exact ⟨a, i, aC, iω, code, Or.inl ⟨arity, f, g, arityω, argsFunction, fill, update, sat⟩⟩
    · exact ⟨a, i, aC, iω, code, Or.inr fallback⟩
  · rintro ⟨a, i, aC, iω, code, witness | fallback⟩
    · obtain_dep ⟨n, f, g, _, nFunction, fill, update, sat⟩ := witness
      have same := nFunction.2.1.eq (ZFC.models_zf_l V).1 argsFunction.2.1
      subst n
      exact ⟨a, i, aC, iω, code, Or.inl ⟨f, g, fill, update, sat⟩⟩
    · exact ⟨a, i, aC, iω, code, Or.inr fallback⟩

/-- 真实选择图的一条边给出指定元数上的见证或回基点读法。 -/
theoremₛ js_gap_internal_reassignment_label_of_key_l
    {ω source X point C S T D K label arity args y : M.Domain}
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C S T D K)
    (arityω : M.mem arity ω) (argsFunction : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) args arity X)
    (labelT : M.mem label T) (selected : Js_gap_internal_reassignment_key_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K label args y) :
    Js_gap_internal_reassignment_label_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C label arity args y := by
  obtain_dep ⟨key, keyCode, output⟩ := selected
  obtain_dep ⟨a, aC, i, iω, labelCode⟩ := (skolem.labels label).mp labelT
  exact (js_gap_internal_reassignment_label_read_l V arityω argsFunction).mpr
    ⟨a, i, aC, iω, labelCode, skolem.value_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) labelCode keyCode output⟩

private theoremₛ js_gap_internal_reassignment_arguments_function_l
    {ω source X point C S T D K nodes assignment P arity original actual label y : M.Domain}
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C S T D K)
    (assignmentFunction : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) assignment nodes X)
    (originalFunction : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) original arity P)
    (originalNodes : ∀ i z, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i z original → M.mem z nodes)
    (coordinates : Js_gap_internal_reassignment_arguments_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) assignment original actual)
    (selected : Js_gap_internal_reassignment_key_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K label actual y) :
    M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) actual arity X := by
  obtain_dep ⟨key, keyCode, keyOutput⟩ := selected
  obtain_dep ⟨otherLabel, _, otherArgs, otherArgsS, otherCode⟩ :=
    (skolem.domain key).mp (skolem.graph.input_mem_of_pairMember keyOutput)
  have sameArgs := ((kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).injective keyCode otherCode).2
  subst otherArgs
  obtain_dep ⟨n, _, actualFunction⟩ := (skolem.params actual).mp otherArgsS
  have sameDomain : n = arity := (ZFC.models_zf_l V).1.eq_of_same_members n arity (fun i => by
    constructor
    · intro inN
      obtain_dep ⟨w, _, iw⟩ := actualFunction.2.2 i inN
      obtain_dep ⟨z, iz, _⟩ := (coordinates i w).mp iw
      exact originalFunction.input_mem_of_pairMember iz
    · intro inArity
      obtain_dep ⟨z, _, iz⟩ := originalFunction.2.2 i inArity
      obtain_dep ⟨w, _, zw⟩ := assignmentFunction.2.2 z (originalNodes i z iz)
      exact actualFunction.input_mem_of_pairMember ((coordinates i w).mpr ⟨z, iz, zw⟩))
  exact sameDomain ▸ actualFunction

/-- 实际赋值图和实参表的边给出整个对象语言检查的真读法。 -/
theoremₛ js_gap_internal_reassignment_of_graphs_l
    {ω source X point C S T D K seed hull trace value nodes active ranks rows
      argumentSpace assignment arguments root : M.Domain}
    (certificate : Js_gap_internal_finite_dependency_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
      ω source X point T D K seed hull trace value nodes active ranks rows)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C S T D K)
    (assignmentFunction : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) assignment nodes X)
    (argumentsFunction : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) arguments active argumentSpace)
    (rootRow : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) value root assignment)
    (rowRead : ∀ x oldKey actual y original label,
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x oldKey rows → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x actual arguments →
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x y assignment → (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).Codes oldKey label original →
      Js_gap_internal_reassignment_arguments_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) assignment original actual ∧
        Js_gap_internal_reassignment_key_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K label actual y) :
    Js_gap_internal_reassignment_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C T K nodes active trace ranks rows
      argumentSpace assignment arguments value root := by
  refine ⟨assignmentFunction, argumentsFunction, rootRow, ?_⟩
  intro x xActive
  have xNodes := ((certificate.activeSpec x).mp xActive).1
  obtain_dep ⟨oldKey, _, oldEntry⟩ := certificate.rowFunction.2.2 x xActive
  obtain_dep ⟨actual, _, actualEntry⟩ := argumentsFunction.2.2 x xActive
  obtain_dep ⟨y, _, yEntry⟩ := assignmentFunction.2.2 x xNodes
  obtain_dep ⟨stage, prev, P, arity, original, label, stageRank, succ, prevRow,
    arityω, originalFunction, labelT, oldCode, oldOutput, descent⟩ :=
    (certificate.row x oldKey oldEntry).1
  obtain ⟨coordinates, selected⟩ := rowRead x oldKey actual y original label
    oldEntry actualEntry yEntry oldCode
  have originalNodes (i z : M.Domain) (iz : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i z original) : M.mem z nodes := by
    obtain_dep ⟨j, _, zRank⟩ := descent i z iz
    exact certificate.rankFunction.input_mem_of_pairMember zRank
  have actualFunction := js_gap_internal_reassignment_arguments_function_l V skolem
    assignmentFunction originalFunction originalNodes coordinates selected
  have labelRead := js_gap_internal_reassignment_label_of_key_l V skolem
    arityω actualFunction labelT selected
  exact ⟨oldKey, actual, y, oldEntry, actualEntry, yEntry, stage, prev, P, arity, original,
    label, stageRank, succ, prevRow, arityω, originalFunction, labelT, oldCode, oldOutput,
    descent, actualFunction, coordinates, selected, labelRead⟩

/-- 原赋值下用内部有限低种子集选取旧遗漏点，并验证地模型中的有界公式。 -/
theoremₛ js_thick_gap_bounded_internal_reassignment_from_original_graphs_l
    {ω Ω δ τ X allowed T D K Q g length seedFamily hullFamily gapFamily G H B
      source point C S ν ν₁ A J seed hull trace nodes active ranks rows
      argumentSpace assignment arguments : M.Domain}
    (history : Js_thick_gap_history_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g length
      seedFamily hullFamily gapFamily G H B)
    (hω : M.IsOmega ω) (hΩ : M.IsOrdinal Ω) (hν : M.IsLimitOrdinal ν)
    (hν₁ : M.SuccessorOf ν₁ ν) (hJ : Rd_entry_d ν₁ J H)
    (closed : ∀ ξ b, M.mem ξ ν → Rd_entry_d ξ b B → M.mem b ν)
    (certificate : Js_gap_internal_finite_dependency_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
      ω source X point T D K seed hull trace ν nodes active ranks rows)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C S T D K)
    (seedUnion : ∀ x, M.mem x seed ↔ M.mem x ν ∨ M.mem x A)
    (assignmentFunction : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) assignment nodes X)
    (argumentsFunction : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) arguments active argumentSpace)
    (identity : ∀ x y, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x y assignment ↔ M.mem x nodes ∧ y = x)
    (rowRead : ∀ x oldKey actual y original label,
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x oldKey rows → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x actual arguments →
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x y assignment → (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).Codes oldKey label original →
      Js_gap_internal_reassignment_arguments_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) assignment original actual ∧
        Js_gap_internal_reassignment_key_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K label actual y) :
    ∃ ξ lower upper Jξ, M.mem ξ ν ∧ M.mem lower ν ∧
      Rd_entry_d ξ lower B ∧ Rd_entry_d ν₁ upper B ∧ Rd_entry_d ξ Jξ H ∧
      Js_gap_internal_bounded_reassignment_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C T K nodes active
        trace ranks rows argumentSpace seed A ν lower upper := by
  obtainₛ low, readLow := ⟪x ∈ nodes | x ∈ seed ∧ x ∉ A⟫
  have lowNodes : M.MemberSubset low nodes := fun x hx => ((readLow x).mp hx).1
  have lowν : M.MemberSubset low ν := by
    intro x hx
    obtain ⟨_, xSeed, xNotA⟩ := (readLow x).mp hx
    exact ((seedUnion x).mp xSeed).resolve_right xNotA
  have νUnion : M.IsUnionOf ν ν := fun x =>
    ⟨hν.2.2 x, fun ⟨y, yν, xy⟩ => hν.1.transitive y yν x xy⟩
  obtain_dep ⟨c, cν, lowc⟩ := ZF.finite_union_bound_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω hν.1 νUnion hν.2.1
    (ZF.finite_subset_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) certificate.finite lowNodes) lowν
  have ν₁Length := (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) history.hulls).input_mem_of_pairMember hJ
  have νLength := history.lengthOrdinal.transitive ν₁ ν₁Length ν hν₁.predecessor_mem
  obtain_dep ⟨ξ, lower, ξν, lowerRow, cLower, _⟩ :=
    js_thick_gap_first_crossing_l V history hΩ hν νLength cν
  have lowerν := closed ξ lower ξν lowerRow
  have ξLength := history.lengthOrdinal.transitive ν νLength ξ ξν
  obtain_dep ⟨Jξ, _, hJξ⟩ := history.hulls.2.1 ξ ξLength
  obtain_dep ⟨upper, _, upperRow⟩ := history.gaps.2.1 ν₁ ν₁Length
  obtain_dep ⟨bν, _, bνRow⟩ := history.gaps.2.1 ν νLength
  have bνUpper := history.increasing ν ν₁ bν upper hν₁.predecessor_mem bνRow upperRow
  have νUpper : M.mem ν upper := by
    rcases js_thick_gap_index_le_gap_l V history hΩ ν bν bνRow with same | less
    · exact same.symm ▸ bνUpper
    · have upperΩ := (history.firstGaps ν₁ J upper hJ upperRow).1
      exact (hΩ.mem upperΩ).transitive bν bνUpper ν less
  have initial := js_gap_internal_reassignment_of_graphs_l V certificate skolem
    assignmentFunction argumentsFunction ((identity ν ν).mpr ⟨certificate.root, rfl⟩) rowRead
  refine ⟨ξ, lower, upper, Jξ, ξν, lowerν, lowerRow, upperRow, hJξ,
    assignment, arguments, ν, initial, lowerν, νUpper, ?_⟩
  intro x xSeed y xy
  obtain ⟨xNodes, same⟩ := (identity x y).mp xy
  rcases Classical.em (M.mem x A) with xA | xNotA
  · exact Or.inl ⟨xA, same⟩
  · have xLow := (readLow x).mpr ⟨xNodes, xSeed, xNotA⟩
    have xLower := (hν.1.mem lowerν).transitive c cLower x (lowc x xLow)
    exact Or.inr ⟨xNotA, same.symm ▸ xLower⟩

/-- 原秩归纳把已核对的替换值送入包含新种子值的原 K 闭壳。 -/
theoremₛ Js_gap_internal_finite_dependency_d.reassignment_image_mem_closed_l
    {ω source X point C S T D K seed hull trace value nodes active ranks rows
      argumentSpace assignment arguments root J : M.Domain}
    (certificate : Js_gap_internal_finite_dependency_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
      ω source X point T D K seed hull trace value nodes active ranks rows)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C S T D K)
    (checked : Js_gap_internal_reassignment_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C T K nodes active trace ranks rows
      argumentSpace assignment arguments value root)
    (closed : Fc_closed_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω T K J)
    (seedValues : ∀ x y, M.mem x seed → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x y assignment → M.mem y J) :
    ∀ x y, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x y assignment → M.mem y J := by
  have assignmentFunction := checked.1
  obtainₛ good, readGood := ⟪x ∈ nodes | ∃ y ∈ J,
    Formula.satisfies_orderedPairMem_iff(x, y, assignment)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  have allGood : M.MemberSubset nodes good := by
    intro omitted omittedNode
    apply Classical.byContradiction
    intro omittedOutside
    obtain_dep ⟨stage, x, xRank, xOutside, earlier, origin⟩ :=
      Js_gap_internal_finite_dependency_d.first_missing_rank_l V
        certificate skolem omittedNode omittedOutside
    have xNodes := certificate.rankFunction.input_mem_of_pairMember xRank
    apply xOutside
    rcases origin with xSeed | ⟨_, _, _, _, _, _, row, _⟩
    · obtain_dep ⟨y, _, xy⟩ := assignmentFunction.2.2 x xNodes
      exact (readGood x).mpr ⟨xNodes, y, seedValues x y xSeed xy, xy⟩
    · have xActive := certificate.rowFunction.input_mem_of_pairMember row.rowEntry
      obtain_dep ⟨_, actual, y, _, _, xy, checkedRow⟩ := checked.2.2.2 x xActive
      obtain_dep ⟨stage', _, _, n, _, tag, xRank', _, _, nω, _, tagT,
        _, _, descent, actualFunction, coordinates, selected, _⟩ := checkedRow
      have sameStage := certificate.rankFunction.1.2 x stage' stage xRank' xRank
      subst stage'
      have argsInJ : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) actual n J := by
        refine ⟨actualFunction.1, actualFunction.2.1, ?_⟩
        intro i inArity
        obtain_dep ⟨w, _, iw⟩ := actualFunction.2.2 i inArity
        obtain_dep ⟨z, iz, zw⟩ := (coordinates i w).mp iw
        obtain_dep ⟨j, beforeStage, zRank⟩ := descent i z iz
        obtain_dep ⟨_, v, vJ, zv⟩ := (readGood z).mp (earlier j beforeStage z zRank)
        exact ⟨w, (assignmentFunction.1.2 z v w zv zw) ▸ vJ, iw⟩
      obtain_dep ⟨newKey, newCode, newOutput⟩ := selected
      have yJ := closed y ⟨n, actual, tag, newKey, nω, argsInJ, tagT, newCode, newOutput⟩
      exact (readGood x).mpr ⟨xNodes, y, yJ, xy⟩
  intro x y xy
  have xGood := allGood x (assignmentFunction.input_mem_of_pairMember xy)
  obtain_dep ⟨_, z, zJ, xz⟩ := (readGood x).mp xGood
  exact (assignmentFunction.1.2 x z y xz xy) ▸ zJ

/-- 闭壳中的重放根读法，适用于模型自己的任意有限元数。 -/
theoremₛ Js_gap_internal_finite_dependency_d.reassignment_root_mem_closed_l
    {ω source X point C S T D K seed hull trace value nodes active ranks rows
      argumentSpace assignment arguments root J : M.Domain}
    (certificate : Js_gap_internal_finite_dependency_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
      ω source X point T D K seed hull trace value nodes active ranks rows)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C S T D K)
    (checked : Js_gap_internal_reassignment_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C T K nodes active trace ranks rows
      argumentSpace assignment arguments value root)
    (closed : Fc_closed_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω T K J)
    (seedValues : ∀ x y, M.mem x seed → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x y assignment → M.mem y J) :
    M.mem root J :=
  Js_gap_internal_finite_dependency_d.reassignment_image_mem_closed_l V
    certificate skolem checked closed seedValues value root checked.2.2.1

/-- 旧壳中的低种子见证经过原 Def 进入下一壳，再沿原秩推出根值矛盾。 -/
theoremₛ js_thick_gap_closure_point_contradiction_of_internal_reassignment_l
    {ω Ω δ τ X allowed T D K Q g length seedFamily hullFamily gapFamily
      G H B U zero b₀ source point C S ξ ν ν₁ A Jξ J seed hull trace nodes active ranks rows
      argumentSpace assignment arguments lower upper root : M.Domain}
    (history : Js_thick_gap_history_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g length
      seedFamily hullFamily gapFamily G H B)
    (hΩ : M.IsOrdinal Ω) (δX : M.MemberSubset δ X)
    (thickSpec : ∀ A, M.mem A U ↔ Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X δ τ allowed A)
    (defSpec : ∀ x, M.mem x Q ↔ Js_thick_def_member_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K U x)
    (zeroEmpty : ∀ x, ¬ M.mem x zero) (zeroRow : Rd_entry_d zero b₀ B)
    (defBelowZeroGap : ∀ x, M.mem x Ω → M.mem x Q → M.mem x b₀)
    (hA : Rd_entry_d ν₁ A G) (hJξ : Rd_entry_d ξ Jξ H) (hJ : Rd_entry_d ν₁ J H)
    (lowerRow : Rd_entry_d ξ lower B) (upperRow : Rd_entry_d ν₁ upper B)
    (certificate : Js_gap_internal_finite_dependency_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
      ω source X point T D K seed hull trace ν nodes active ranks rows)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C S T D K)
    (witness : Js_gap_internal_bounded_reassignment_body_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
      ω source X point C T K nodes active trace ranks rows argumentSpace seed A
        assignment arguments ν root lower upper)
    (lowInOld : ∀ x y, M.mem x seed → ¬ M.mem x A →
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x y assignment → M.mem y Jξ) :
    False := by
  obtain ⟨checked, lowerRoot, rootUpper, seedRead⟩ := witness
  have nextHull := history.oldHulls ν₁ A J hA hJ
  have seedNext (x y : M.Domain) (xSeed : M.mem x seed)
      (xy : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x y assignment) : M.mem y J := by
    rcases seedRead x xSeed y xy with ⟨xA, same⟩ | ⟨xNotA, yLower⟩
    · exact same.symm ▸ nextHull.1 x xA
    · have yQ := js_gap_old_hull_below_mem_def_l V hΩ history hJξ lowerRow
        (lowInOld x y xSeed xNotA xy) yLower
      exact js_gap_def_mem_history_hull_l V δX thickSpec defSpec history hA hJ yQ
  have rootJ := Js_gap_internal_finite_dependency_d.reassignment_root_mem_closed_l V
    certificate skolem checked nextHull.2.2.1 seedNext
  have rootQ := js_gap_old_hull_below_mem_def_l V hΩ history hJ upperRow rootJ rootUpper
  have upperΩ := (history.firstGaps ν₁ J upper hJ upperRow).1
  have rootb₀ := defBelowZeroGap root (hΩ.transitive upper upperΩ root rootUpper) rootQ
  have lowerOrd := hΩ.mem (history.firstGaps ξ Jξ lower hJξ lowerRow).1
  have ξLength : M.mem ξ length := (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) history.gaps).input_mem_of_pairMember lowerRow
  have rootLower : M.mem root lower := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l V)) (Structure.IsOrdinal.of_no_members zeroEmpty)
        (history.lengthOrdinal.mem ξLength) with same | less | greater
    · have sameGap := (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) history.gaps).1.2 ξ b₀ lower (same ▸ zeroRow) lowerRow
      exact sameGap ▸ rootb₀
    · exact lowerOrd.transitive b₀ (history.increasing zero ξ b₀ lower less zeroRow lowerRow)
        root rootb₀
    · exact (zeroEmpty ξ greater).elim
  exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) lower (lowerOrd.transitive root rootLower lower lowerRoot)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

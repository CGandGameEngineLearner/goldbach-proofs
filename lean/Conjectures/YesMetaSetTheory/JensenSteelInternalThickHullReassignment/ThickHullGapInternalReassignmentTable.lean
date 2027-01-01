import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullStageReplay.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullGapInternalDependencyLabelReplay
import YesMetaZFC.SetTheory.Card.FiniteOrdinal


/-! # 4.31 依赖图改变种子后的内部赋值表

按原秩图扩张赋值前缀。应用行的内部实参图是原实参图与前缀的函数复合，
以原标签查询原选择图。原节点集的内部有限性给出足以完成赋值的内部阶段。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

section Syntax

variable {𝒞 : OrderedPairConvention} (Jp : 𝒞.Interpretation M)

/-- 替代实参用原定义域的每个坐标，经赋值表读取新的值。 -/
set_predicate Js_gap_internal_reassigned_arguments_d / js_gap_internal_reassigned_arguments_m
    (X arity original table actual) in M using Jp :=
  ⟪(∀ i, i ∈ arity ↔ ∃ z, Formula.satisfies_orderedPairMem_iff(i, z, original)) ∧
    Formula.satisfies_isFunctionFromTo_iff(actual, arity, X) ∧
    ∀ i y, Formula.satisfies_orderedPairMem_iff(i, y, actual) →
      ∃ z, Formula.satisfies_orderedPairMem_iff(i, z, original) ∧
        Formula.satisfies_orderedPairMem_iff(z, y, table)⟫

set_predicate Js_gap_internal_reassignment_application_d / js_gap_internal_reassignment_application_m
    (ω X T K rows table x y) in M using Jp :=
  ⟪∃ oldKey label original arity actual key,
    Formula.satisfies_orderedPairMem_iff(x, oldKey, rows) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(oldKey, label, original) ∧
    arity ∈ ω ∧ label ∈ T ∧
    Js_gap_internal_reassigned_arguments_d(X, arity, original, table, actual) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(key, label, actual) ∧
    Formula.satisfies_orderedPairMem_iff(key, y, K)⟫

set_predicate Js_gap_internal_reassignment_value_d / js_gap_internal_reassignment_value_m
    (ω X T K seed rows seedValues table x y) in M using Jp :=
  ⟪(x ∈ seed ∧ Formula.satisfies_orderedPairMem_iff(x, y, seedValues)) ∨
    (x ∉ seed ∧ Js_gap_internal_reassignment_application_d(ω, X, T, K, rows, table, x, y))⟫

set_predicate Js_gap_internal_reassignment_table_d / js_gap_internal_reassignment_table_m
    (ω X T K seed rows seedValues domain table) in M using Jp :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(table, domain, X) ∧
    ∀ x y, Formula.satisfies_orderedPairMem_iff(x, y, table) →
      Js_gap_internal_reassignment_value_d(ω, X, T, K, seed, rows, seedValues, table, x, y)⟫

set_predicate Js_gap_internal_reassignment_prefix_d / js_gap_internal_reassignment_prefix_m
    (ω X T K seed ranks rows seedValues stage domain table) in M using Jp :=
  ⟪(∀ x, x ∈ domain ↔ ∃ i ∈ stage, Formula.satisfies_orderedPairMem_iff(x, i, ranks)) ∧
    Js_gap_internal_reassignment_table_d(ω, X, T, K, seed, rows, seedValues, domain, table)⟫

private set_predicate Js_gap_internal_reassignment_argument_entry_d / js_gap_internal_reassignment_argument_entry_m
    (ω X rows table x actual) in M using Jp :=
  ⟪∃ oldKey label original arity,
    Formula.satisfies_orderedPairMem_iff(x, oldKey, rows) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(oldKey, label, original) ∧
    arity ∈ ω ∧ Js_gap_internal_reassigned_arguments_d(X, arity, original, table, actual)⟫

end Syntax

/-- 以前缀为第二函数，收集任意内部元数上的实际实参图。 -/
theoremₛ js_gap_internal_reassigned_arguments_l
    {X arity P original domain table : M.Domain}
    (oldFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) original arity P)
    (tableFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) table domain X)
    (intoDomain : ∀ i z, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i z original → M.mem z domain) :
    ∃ actual, Js_gap_internal_reassigned_arguments_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X arity original table actual := by
  have oldIntoDomain : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) original arity domain :=
    ⟨oldFn.1, oldFn.2.1, fun i hi => by
      obtain_dep ⟨z, _, iz⟩ := oldFn.2.2 i hi
      exact ⟨z, intoDomain i z iz, iz⟩⟩
  obtain_dep ⟨actual, actualFn, readActual⟩ :=
    ZF.exists_compositionFunction (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) oldIntoDomain tableFn
  exact ⟨actual, oldFn.2.1, actualFn, fun i y iy => ((readActual i y).mp iy).2⟩

/-- 实际实参图包含复合的每一个坐标值。 -/
theoremₛ Js_gap_internal_reassigned_arguments_d.entries_l
    {X arity original table actual : M.Domain}
    (read : Js_gap_internal_reassigned_arguments_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X arity original table actual)
    (oldFn : M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) original) (tableFn : M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) table) :
    ∀ i y, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i y actual ↔
      ∃ z, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i z original ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) z y table := by
  intro i y
  refine ⟨read.2.2 i y, ?_⟩
  rintro ⟨z, iz, zy⟩
  obtain_dep ⟨v, _, iv⟩ := read.2.1.2.2 i ((read.1 i).mpr ⟨z, iz⟩)
  obtain_dep ⟨w, iw, wv⟩ := read.2.2 i v iv
  have same := oldFn.2 i z w iz iw
  subst w
  have same := tableFn.2 z y v zy wv
  exact same.symm ▸ iv

private theoremₛ js_gap_internal_reassigned_arguments_unique_l
    {X arity arity' original table actual actual' : M.Domain}
    (args : Js_gap_internal_reassigned_arguments_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X arity original table actual)
    (args' : Js_gap_internal_reassigned_arguments_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X arity' original table actual')
    (originalFn : M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) original) (tableFn : M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) table) :
    actual = actual' :=
  Structure.IsSetRelation.eq_of_pairMember_iff (ZFC.models_zf_l V).1 args.2.1.1.1 args'.2.1.1.1
    (fun i v => (Js_gap_internal_reassigned_arguments_d.entries_l V args originalFn tableFn i v).trans
      (Js_gap_internal_reassigned_arguments_d.entries_l V args' originalFn tableFn i v).symm)

/-- 原节点的实际实参沿秩下降进入前缀，替代实参再查询原选择图。 -/
theoremₛ js_gap_internal_reassigned_at_stage_l
    {ω source X point C S T D K trace ranks rows x oldKey stage previous previousSet
      arity original label domain table : M.Domain}
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C S T D K)
    (row : Js_gap_internal_label_certificate_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C T K trace ranks rows
      x oldKey stage previous previousSet arity original label)
    (tableFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) table domain X)
    (earlier : ∀ j, M.mem j stage → ∀ z, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) z j ranks → M.mem z domain) :
    ∃ y actual key, M.mem y X ∧
      Js_gap_internal_reassigned_arguments_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X arity original table actual ∧
      (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).Codes key label actual ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) key y K ∧
      Js_gap_internal_label_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C y actual label := by
  obtain_dep ⟨actual, readActual⟩ := js_gap_internal_reassigned_arguments_l V
    row.argsFunction tableFn (fun i z iz => by
      obtain_dep ⟨j, before, rank⟩ := row.descent i z iz
      exact earlier j before z rank)
  obtain_dep ⟨key, keyCode⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).total label actual
  have actualS := (skolem.params actual).mpr ⟨arity, row.arityMem, readActual.2.1⟩
  have keyD := (skolem.domain key).mpr ⟨label, row.labelMem, actual, actualS, keyCode⟩
  obtain_dep ⟨y, yX, output⟩ := skolem.graph.2.2 key keyD
  obtain_dep ⟨a, aC, i, iω, labelCode⟩ := (skolem.labels label).mp row.labelMem
  exact ⟨y, actual, key, yX, readActual, keyCode, output,
    a, i, aC, iω, labelCode, skolem.value_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) labelCode keyCode output⟩

private theoremₛ js_gap_internal_reassignment_value_unique_l
    {ω X T K seed rows seedValues table active D nodes x y z : M.Domain}
    (rowsFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) rows active D)
    (ranked : ∀ x key, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x key rows →
      ∃ label original, (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).Codes key label original ∧ M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) original)
    (seedFn : M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) seedValues)
    (tableFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) table nodes X)
    (graphFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K D X)
    (hy : Js_gap_internal_reassignment_value_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K seed rows seedValues table x y)
    (hz : Js_gap_internal_reassignment_value_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K seed rows seedValues table x z) :
    y = z := by
  rcases hy with ⟨xSeed, xy⟩ | ⟨xNotSeed, hy⟩
  · rcases hz with ⟨_, xz⟩ | ⟨xNotSeed, _⟩
    · exact seedFn.2 x y z xy xz
    · exact (xNotSeed xSeed).elim
  rcases hz with ⟨xSeed, _⟩ | ⟨_, hz⟩
  · exact (xNotSeed xSeed).elim
  obtain_dep ⟨oldKey, label, original, arity, actual, key,
    oldRow, oldCode, _, _, args, keyCode, output⟩ := hy
  obtain_dep ⟨oldKey', label', original', arity', actual', key',
    oldRow', oldCode', _, _, args', keyCode', output'⟩ := hz
  have sameKey := rowsFn.1.2 x oldKey oldKey' oldRow oldRow'
  subst oldKey'
  obtain ⟨sameLabel, sameOriginal⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).injective oldCode oldCode'
  subst label'
  subst original'
  obtain_dep ⟨_, actualOriginal, originalCode, originalFn⟩ := ranked x oldKey oldRow
  have same := ((kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).injective oldCode originalCode).2
  subst actualOriginal
  have actualEq := js_gap_internal_reassigned_arguments_unique_l V args args' originalFn tableFn.1
  subst actual'
  have keyEq := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).unique keyCode keyCode'
  subst key'
  exact graphFn.1.2 key y z output output'

private theoremₛ js_gap_internal_reassignment_value_extend_l
    {ω X T K seed rows seedValues table nextTable x y : M.Domain}
    (extend : ∀ z v, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) z v table → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) z v nextTable)
    (old : Js_gap_internal_reassignment_value_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K seed rows seedValues table x y) :
    Js_gap_internal_reassignment_value_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K seed rows seedValues nextTable x y := by
  rcases old with seedRow | ⟨xNotSeed, old⟩
  · exact Or.inl seedRow
  obtain_dep ⟨oldKey, label, original, arity, actual, key,
    oldRow, oldCode, arityω, labelT, args, keyCode, output⟩ := old
  refine Or.inr ⟨xNotSeed, oldKey, label, original, arity, actual, key,
    oldRow, oldCode, arityω, labelT, ⟨args.1, args.2.1, ?_⟩, keyCode, output⟩
  intro i v iv
  obtain_dep ⟨z, iz, zv⟩ := args.2.2 i v iv
  exact ⟨z, iz, extend z v zv⟩

/-- 已赋值的精确秩前缀可以扩张到它的后继阶段。 -/
theoremₛ Js_gap_internal_finite_dependency_d.reassignment_prefix_step_l
    {ω source X point C S T D K seed hull trace value nodes active ranks rows leaves seedValues
      stage nextStage domain table : M.Domain}
    (certificate : Js_gap_internal_finite_dependency_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
      ω source X point T D K seed hull trace value nodes active ranks rows)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C S T D K)
    (seedFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) seedValues leaves X)
    (leafSpec : ∀ x, M.mem x leaves ↔ M.mem x nodes ∧ M.mem x seed)
    (succ : M.SuccessorOf nextStage stage)
    (prefixAssignment : Js_gap_internal_reassignment_prefix_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
      ω X T K seed ranks rows seedValues stage domain table) :
    ∃ nextDomain nextTable, Js_gap_internal_reassignment_prefix_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
      ω X T K seed ranks rows seedValues nextStage nextDomain nextTable ∧
    ∀ x y, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x y table → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x y nextTable := by
  classical
  obtainₛ nextDomain, readDomain := ⟪x ∈ nodes |
    ∃ i ∈ nextStage, Formula.satisfies_orderedPairMem_iff(x, i, ranks)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  have nextSpec (x : M.Domain) : M.mem x nextDomain ↔
      ∃ i, M.mem i nextStage ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x i ranks :=
    (readDomain x).trans ⟨And.right, fun ⟨i, before, xi⟩ =>
      ⟨certificate.rankFunction.input_mem_of_pairMember xi, i, before, xi⟩⟩
  obtainₛ nextTable, nextFn, readNext := ⟪x ∈ nextDomain ↦ y ∈ X |
    Js_gap_internal_reassignment_value_d(ω, X, T, K, seed, rows, seedValues, table, x, y)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  case total =>
    intro x hx
    obtain_dep ⟨i, iNext, xi⟩ := (nextSpec x).mp hx
    rcases (succ i).mp iNext with earlier | equal
    · have xDomain := (prefixAssignment.1 x).mpr ⟨i, earlier, xi⟩
      obtain_dep ⟨y, _, xy⟩ := prefixAssignment.2.1.2.2 x xDomain
      exact ⟨y, prefixAssignment.2.2 x y xy⟩
    have same : i = stage := (ZFC.models_zf_l V).1.eq_of_same_members i stage equal
    subst i
    have xNodes := certificate.rankFunction.input_mem_of_pairMember xi
    by_cases xSeed : M.mem x seed
    · obtain_dep ⟨y, _, xy⟩ := seedFn.2.2 x ((leafSpec x).mpr ⟨xNodes, xSeed⟩)
      exact ⟨y, Or.inl ⟨xSeed, xy⟩⟩
    obtain_dep ⟨oldKey, _, oldRow⟩ := certificate.rowFunction.2.2 x
      ((certificate.activeSpec x).mpr ⟨xNodes, xSeed⟩)
    obtain_dep ⟨rowStage, previous, previousSet, arity, original, label, row⟩ :=
      js_gap_internal_label_certificate_l V certificate skolem oldRow
    have same := certificate.rankFunction.1.2 x rowStage stage row.stageRank xi
    subst rowStage
    obtain_dep ⟨y, actual, key, _, args, keyCode, output, _⟩ :=
      js_gap_internal_reassigned_at_stage_l V skolem row prefixAssignment.2.1
        (fun j before z zj => (prefixAssignment.1 z).mpr ⟨j, before, zj⟩)
    exact ⟨y, Or.inr ⟨xSeed, oldKey, label, original, arity, actual, key,
      oldRow, row.labelCode, row.arityMem, row.labelMem, args, keyCode, output⟩⟩
  case unique =>
    intro x _ y z hy hz
    refine js_gap_internal_reassignment_value_unique_l V certificate.rowFunction ?_
      seedFn.1 prefixAssignment.2.1 skolem.graph hy hz
    intro a oldKey oldRow
    obtain_dep ⟨_, _, _, _, original, label, _, _, _, _, argsFn, _, code, _, _⟩ :=
      (certificate.row a oldKey oldRow).1
    exact ⟨label, original, code, argsFn.1⟩
  case bound =>
    intro x y _ hy
    rcases hy with ⟨_, xy⟩ | ⟨_, app⟩
    · exact seedFn.output_mem_of_pairMember xy
    · obtain_dep ⟨_, _, _, _, _, _, _, _, _, _, _, _, output⟩ := app
      exact skolem.graph.output_mem_of_pairMember output
  have extend (x y : M.Domain) (xy : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x y table) :
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x y nextTable := by
    obtain_dep ⟨i, before, rank⟩ :=
      (prefixAssignment.1 x).mp (prefixAssignment.2.1.input_mem_of_pairMember xy)
    exact (readNext x y).mpr
      ⟨(nextSpec x).mpr ⟨i, (succ i).mpr (Or.inl before), rank⟩, prefixAssignment.2.2 x y xy⟩
  refine ⟨nextDomain, nextTable, ⟨nextSpec, nextFn, ?_⟩, extend⟩
  intro x y xy
  exact js_gap_internal_reassignment_value_extend_l V extend ((readNext x y).mp xy).2

/-- 为原依赖图的全部节点收集实际赋值，应用保留原标签并改用替代实参。 -/
theoremₛ Js_gap_internal_finite_dependency_d.reassignment_table_l
    {ω source X point C S T D K seed hull trace value nodes active ranks rows leaves seedValues : M.Domain}
    (certificate : Js_gap_internal_finite_dependency_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
      ω source X point T D K seed hull trace value nodes active ranks rows)
    (hω : M.IsOmega ω)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C S T D K)
    (seedFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) seedValues leaves X)
    (leafSpec : ∀ x, M.mem x leaves ↔ M.mem x nodes ∧ M.mem x seed) :
    ∃ table, Js_gap_internal_reassignment_table_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K seed rows seedValues nodes table := by
  have prefixes : ∀ i, M.mem i ω → ∃ domain table,
      Js_gap_internal_reassignment_prefix_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K seed ranks rows seedValues i domain table := by
    apply hω.induction (fun i => ∃ domain table,
      Js_gap_internal_reassignment_prefix_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K seed ranks rows seedValues i domain table)
    · obtainₛ good, readGood := ⟪i ∈ ω | ∃ domain table,
        Js_gap_internal_reassignment_prefix_d(ω, X, T, K, seed, ranks, rows,
          seedValues, i, domain, table)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
      exact ⟨good, readGood⟩
    · intro zero empty
      have fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) zero zero X :=
        ⟨(Structure.IsSequenceOfLength.empty (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) empty).2.1,
          (Structure.IsSequenceOfLength.empty (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) empty).2.2, fun i hi => (empty i hi).elim⟩
      exact ⟨zero, zero, fun x => iff_of_false (empty x)
        (fun ⟨i, before, _⟩ => empty i before), fn,
        fun x _ xy => (empty x (fn.input_mem_of_pairMember xy)).elim⟩
    · intro stage _ ih next succ
      obtain_dep ⟨domain, table, prefixAssignment⟩ := ih
      obtain_dep ⟨nextDomain, nextTable, nextPrefix, _⟩ :=
        Js_gap_internal_finite_dependency_d.reassignment_prefix_step_l V certificate skolem
          seedFn leafSpec succ prefixAssignment
      exact ⟨nextDomain, nextTable, nextPrefix⟩
  obtainₛ range, readRange := ⟪ranₛ(ranks)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) via certificate.rankFunction
  have rangeFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ranks nodes range :=
    ⟨certificate.rankFunction.1, certificate.rankFunction.2.1, fun x hx => by
      obtain_dep ⟨i, _, xi⟩ := certificate.rankFunction.2.2 x hx
      exact ⟨i, (readRange i).mpr ⟨x, xi⟩, xi⟩⟩
  have finiteRange : Finite_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω range :=
    ZF.finite_image_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω certificate.finite rangeFn (fun i hi => by
      obtain_dep ⟨x, xi⟩ := (readRange i).mp hi
      exact ⟨x, certificate.rankFunction.input_mem_of_pairMember xi, xi⟩)
  obtain_dep ⟨bound, boundω, rangeBound⟩ := ZF.finite_nat_bound_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω finiteRange
    (fun i hi => by
      obtain_dep ⟨x, xi⟩ := (readRange i).mp hi
      exact certificate.rankFunction.output_mem_of_pairMember xi)
  obtain_dep ⟨domain, table, prefixAssignment⟩ := prefixes bound boundω
  have same : domain = nodes := (ZFC.models_zf_l V).1.eq_of_same_members domain nodes (fun x => by
    constructor
    · intro hx
      obtain_dep ⟨i, _, xi⟩ := (prefixAssignment.1 x).mp hx
      exact certificate.rankFunction.input_mem_of_pairMember xi
    · intro hx
      obtain_dep ⟨i, _, xi⟩ := certificate.rankFunction.2.2 x hx
      exact (prefixAssignment.1 x).mpr ⟨i, rangeBound i ((readRange i).mpr ⟨x, xi⟩), xi⟩)
  exact ⟨table, same ▸ prefixAssignment.2⟩

/-- 原种子仍取原值时，原依赖图本身给出初始整表和逐节点恒等读法。 -/
theoremₛ Js_gap_internal_finite_dependency_d.original_assignment_table_l
    {ω source X point T D K seed hull trace value nodes active ranks rows : M.Domain}
    (certificate : Js_gap_internal_finite_dependency_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
      ω source X point T D K seed hull trace value nodes active ranks rows)
    (hullX : M.MemberSubset hull X) :
    ∃ seedValues table,
      Js_gap_internal_reassignment_table_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K seed rows seedValues nodes table ∧
      ∀ x y, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x y table ↔ M.mem x nodes ∧ y = x := by
  have nodesX : M.MemberSubset nodes X := fun x hx => hullX x (certificate.subsetHull x hx)
  obtainₛ table, tableFn, readTable := ⟪x ∈ nodes ↦ y ∈ X | y = x⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  case bound =>
    exact fun x _ hx hy => hy.symm ▸ nodesX x hx
  obtainₛ leaves, readLeaves := ⟪x ∈ nodes | x ∈ seed⟫
  obtainₛ seedValues, restrictSeeds := ⟪table ↾ leaves⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  refine ⟨seedValues, table, ⟨tableFn, ?_⟩, readTable⟩
  intro x y xy
  obtain ⟨xNodes, same⟩ := (readTable x y).mp xy
  subst y
  rcases Classical.em (M.mem x seed) with xSeed | xNotSeed
  · exact Or.inl ⟨xSeed, (restrictSeeds.2 x x).mpr ⟨(readLeaves x).mpr ⟨xNodes, xSeed⟩, xy⟩⟩
  obtain_dep ⟨oldKey, _, oldRow⟩ := certificate.rowFunction.2.2 x
    ((certificate.activeSpec x).mpr ⟨xNodes, xNotSeed⟩)
  obtain_dep ⟨_, _, _, arity, original, label, _, _, _, arityω, oldFn, labelT, code, output, descent⟩ :=
    (certificate.row x oldKey oldRow).1
  have nodeOfArg (i z : M.Domain) (iz : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i z original) : M.mem z nodes := by
    obtain_dep ⟨j, _, zj⟩ := descent i z iz
    exact certificate.rankFunction.input_mem_of_pairMember zj
  have originalX : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) original arity X :=
    ⟨oldFn.1, oldFn.2.1, fun i hi => by
      obtain_dep ⟨z, _, iz⟩ := oldFn.2.2 i hi
      exact ⟨z, nodesX z (nodeOfArg i z iz), iz⟩⟩
  refine Or.inr ⟨xNotSeed, oldKey, label, original, arity, original, oldKey,
    oldRow, code, arityω, labelT, ⟨oldFn.2.1, originalX, ?_⟩, code, output⟩
  intro i z iz
  exact ⟨z, iz, (readTable z z).mpr ⟨nodeOfArg i z iz, rfl⟩⟩

/-- 收集所有应用节点的实际实参图，并在原标签处读出整表的选择图行。 -/
theoremₛ Js_gap_internal_finite_dependency_d.reassignment_argument_archive_l
    {ω source X point C S T D K seed hull trace value nodes active ranks rows seedValues table : M.Domain}
    (certificate : Js_gap_internal_finite_dependency_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
      ω source X point T D K seed hull trace value nodes active ranks rows)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C S T D K)
    (assigned : Js_gap_internal_reassignment_table_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K seed rows seedValues nodes table) :
    ∃ archive, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) archive active S ∧
      ∀ x oldKey actual y original label,
        M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x oldKey rows → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x actual archive →
        M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x y table → (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).Codes oldKey label original →
        (∀ i v, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i v actual ↔
          ∃ z, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i z original ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) z v table) ∧
        ∃ key, (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).Codes key label actual ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) key y K := by
  have appRow (x y : M.Domain) (activeX : M.mem x active) (xy : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x y table) :
      Js_gap_internal_reassignment_application_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K rows table x y :=
    ((assigned.2 x y xy).resolve_left (fun h => ((certificate.activeSpec x).mp activeX).2 h.1)).2
  obtainₛ archive, archiveFn, readArchive := ⟪x ∈ active ↦ actual ∈ S |
    Js_gap_internal_reassignment_argument_entry_d(ω, X, rows, table, x, actual)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  case total =>
    intro x activeX
    obtain_dep ⟨y, _, xy⟩ := assigned.1.2.2 x ((certificate.activeSpec x).mp activeX).1
    obtain_dep ⟨oldKey, label, original, arity, actual, _, oldRow, oldCode, arityω, _, args, _, _⟩ :=
      appRow x y activeX xy
    exact ⟨actual, oldKey, label, original, arity, oldRow, oldCode, arityω, args⟩
  case unique =>
    intro x _ actual actual' h h'
    obtain_dep ⟨oldKey, label, original, arity, oldRow, oldCode, _, args⟩ := h
    obtain_dep ⟨oldKey', label', original', arity', oldRow', oldCode', _, args'⟩ := h'
    have sameKey := certificate.rowFunction.1.2 x oldKey oldKey' oldRow oldRow'
    subst oldKey'
    have sameOriginal := ((kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).injective oldCode oldCode').2
    subst original'
    obtain_dep ⟨_, _, _, _, oldArgs, _, _, _, _, _, oldFn, _, code, _, _⟩ :=
      (certificate.row x oldKey oldRow).1
    have sameArgs := ((kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).injective oldCode code).2
    subst oldArgs
    exact js_gap_internal_reassigned_arguments_unique_l V args args' oldFn.1 assigned.1.1
  case bound =>
    intro x actual _ h
    obtain_dep ⟨_, _, _, arity, _, _, arityω, args⟩ := h
    exact (skolem.params actual).mpr ⟨arity, arityω, args.2.1⟩
  refine ⟨archive, archiveFn, ?_⟩
  intro x oldKey actual y original label oldRow xActual xy oldCode
  have activeX := certificate.rowFunction.input_mem_of_pairMember oldRow
  obtain_dep ⟨chosenKey, chosenLabel, chosenOriginal, chosenArity, chosenActual, key,
    chosenRow, chosenCode, chosenArityω, _, args, keyCode, output⟩ := appRow x y activeX xy
  have xChosen := (readArchive x chosenActual).mpr
    ⟨activeX, chosenKey, chosenLabel, chosenOriginal, chosenArity,
      chosenRow, chosenCode, chosenArityω, args⟩
  have sameActual := archiveFn.1.2 x chosenActual actual xChosen xActual
  subst chosenActual
  have sameKey := certificate.rowFunction.1.2 x chosenKey oldKey chosenRow oldRow
  subst chosenKey
  obtain ⟨sameLabel, sameOriginal⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).injective chosenCode oldCode
  subst chosenLabel
  subst chosenOriginal
  obtain_dep ⟨_, _, _, _, oldArgs, _, _, _, _, _, oldFn, _, code, _, _⟩ :=
    (certificate.row x oldKey oldRow).1
  have sameArgs := ((kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).injective oldCode code).2
  subst oldArgs
  exact ⟨Js_gap_internal_reassigned_arguments_d.entries_l V args oldFn.1 assigned.1.1,
    key, keyCode, output⟩

/-- 在原厚种子坐标写入原值，在其余低种子坐标写入实际替换图的值。 -/
theoremₛ js_gap_internal_seed_replacements_l
    {X nodes seed ν A low lowValues : M.Domain}
    (seedUnion : ∀ x, M.mem x seed ↔ M.mem x ν ∨ M.mem x A)
    (lowCover : ∀ x, M.mem x nodes → M.mem x ν → ¬ M.mem x A → M.mem x low)
    (lowFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) lowValues low X)
    (AX : M.MemberSubset A X) :
    ∃ leaves seedValues, (∀ x, M.mem x leaves ↔ M.mem x nodes ∧ M.mem x seed) ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) seedValues leaves X ∧
      ∀ x y, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x y seedValues ↔
        M.mem x leaves ∧ ((M.mem x A ∧ y = x) ∨
          (¬ M.mem x A ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x y lowValues)) := by
  classical
  obtainₛ leaves, readLeaves := ⟪x ∈ nodes | x ∈ seed⟫
  obtainₛ values, fn, readValues := ⟪x ∈ leaves ↦ y ∈ X |
    (x ∈ A ∧ y = x) ∨ (x ∉ A ∧ Formula.satisfies_orderedPairMem_iff(x, y, lowValues))⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  case total =>
    intro x hx
    by_cases xA : M.mem x A
    · exact ⟨x, Or.inl ⟨xA, rfl⟩⟩
    obtain ⟨xNodes, xSeed⟩ := (readLeaves x).mp hx
    have xν := ((seedUnion x).mp xSeed).resolve_right xA
    obtain_dep ⟨y, _, xy⟩ := lowFn.2.2 x (lowCover x xNodes xν xA)
    exact ⟨y, Or.inr ⟨xA, xy⟩⟩
  case unique =>
    intro x _ y z hy hz
    rcases hy with ⟨xA, rfl⟩ | ⟨xNotA, xy⟩
    · rcases hz with ⟨_, rfl⟩ | ⟨xNotA, _⟩
      · rfl
      · exact (xNotA xA).elim
    · rcases hz with ⟨xA, _⟩ | ⟨_, xz⟩
      · exact (xNotA xA).elim
      · exact lowFn.1.2 x y z xy xz
  case bound =>
    intro x y _ hy
    rcases hy with ⟨xA, same⟩ | ⟨_, xy⟩
    · exact same.symm ▸ AX x xA
    · exact lowFn.output_mem_of_pairMember xy
  exact ⟨leaves, values, readLeaves, fn, readValues⟩

/-- 种子替换值进入闭壳后，整表的每个值都进入同一闭壳。 -/
theoremₛ Js_gap_internal_finite_dependency_d.reassignment_table_mem_closed_l
    {ω source X point T D K seed hull trace value nodes active ranks rows seedValues table J : M.Domain}
    (certificate : Js_gap_internal_finite_dependency_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
      ω source X point T D K seed hull trace value nodes active ranks rows)
    (assigned : Js_gap_internal_reassignment_table_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K seed rows seedValues nodes table)
    (closed : Fc_closed_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω T K J)
    (seedIn : ∀ x y, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x y seedValues → M.mem y J) :
    ∀ x y, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x y table → M.mem y J := by
  intro x y xy
  apply Classical.byContradiction
  intro yOutside
  obtain_dep ⟨i, iω, xi⟩ := certificate.rankFunction.2.2 x (assigned.1.input_mem_of_pairMember xy)
  obtainₛ bad, readBad := ⟪j ∈ ω | ∃ a b,
    Formula.satisfies_orderedPairMem_iff(a, j, ranks) ∧
    Formula.satisfies_orderedPairMem_iff(a, b, table) ∧ b ∉ J⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  obtain_dep ⟨stage, stageBad, first⟩ := KP.mem_minimal_exists_d (ZF.modelsKP (ZFC.models_zf_l V))
    ⟨i, (readBad i).mpr ⟨iω, x, y, xi, xy, yOutside⟩⟩
  obtain_dep ⟨_, a, b, aRank, ab, bOutside⟩ := (readBad stage).mp stageBad
  rcases assigned.2 a b ab with ⟨_, seedRow⟩ | ⟨_, app⟩
  · exact bOutside (seedIn a b seedRow)
  obtain_dep ⟨oldKey, label, original, arity, actual, key,
    oldRow, oldCode, arityω, labelT, args, keyCode, output⟩ := app
  obtain_dep ⟨rowStage, _, _, _, oldArgs, _, rowRank, _, _, _, _, _, code, _, descent⟩ :=
    (certificate.row a oldKey oldRow).1
  have sameRank := certificate.rankFunction.1.2 a rowStage stage rowRank aRank
  subst rowStage
  have sameArgs := ((kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).injective code oldCode).2
  subst oldArgs
  have argsJ : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) actual arity J := by
    refine ⟨args.2.1.1, args.2.1.2.1, ?_⟩
    intro t ht
    obtain_dep ⟨v, _, tv⟩ := args.2.1.2.2 t ht
    obtain_dep ⟨z, tz, zv⟩ := args.2.2 t v tv
    obtain_dep ⟨j, before, zRank⟩ := descent t z tz
    refine ⟨v, ?_, tv⟩
    apply Classical.byContradiction
    intro vOutside
    exact first j ((readBad j).mpr
      ⟨certificate.rankFunction.output_mem_of_pairMember zRank, z, v, zRank, zv, vOutside⟩) before
  exact bOutside (closed b ⟨arity, actual, label, key, arityω, argsJ, labelT, keyCode, output⟩)

/-- 将低种子替换和固定厚种子送入整表构造，读出指定根在闭壳中的实际值。 -/
theoremₛ js_gap_internal_reassigned_root_in_closed_l
    {ω source X point C S T D K seed hull trace value nodes active ranks rows ν A low lowValues J : M.Domain}
    (certificate : Js_gap_internal_finite_dependency_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
      ω source X point T D K seed hull trace value nodes active ranks rows)
    (hω : M.IsOmega ω)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C S T D K)
    (seedUnion : ∀ x, M.mem x seed ↔ M.mem x ν ∨ M.mem x A)
    (lowCover : ∀ x, M.mem x nodes → M.mem x ν → ¬ M.mem x A → M.mem x low)
    (lowFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) lowValues low X)
    (AX : M.MemberSubset A X) (AJ : M.MemberSubset A J)
    (lowIn : ∀ x y, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x y lowValues → M.mem y J)
    (closed : Fc_closed_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω T K J) :
    ∃ seedValues table y,
      Js_gap_internal_reassignment_table_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K seed rows seedValues nodes table ∧
      (∀ a b, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a b seedValues ↔ M.mem a nodes ∧ M.mem a seed ∧
        ((M.mem a A ∧ b = a) ∨ (¬ M.mem a A ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a b lowValues))) ∧
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) value y table ∧ M.mem y J := by
  obtain_dep ⟨leaves, seedValues, leafSpec, seedFn, readSeeds⟩ :=
    js_gap_internal_seed_replacements_l V seedUnion lowCover lowFn AX
  obtain_dep ⟨table, assigned⟩ := Js_gap_internal_finite_dependency_d.reassignment_table_l V
    certificate hω skolem seedFn leafSpec
  obtain_dep ⟨y, _, vy⟩ := assigned.1.2.2 value certificate.root
  have seedIn (a b : M.Domain) (ab : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a b seedValues) : M.mem b J := by
    rcases ((readSeeds a b).mp ab).2 with ⟨aA, same⟩ | ⟨_, lowRow⟩
    · exact same.symm ▸ AJ a aA
    · exact lowIn a b lowRow
  refine ⟨seedValues, table, y, assigned, ?_, vy,
    Js_gap_internal_finite_dependency_d.reassignment_table_mem_closed_l V certificate assigned
      closed seedIn value y vy⟩
  intro a b
  exact (readSeeds a b).trans ⟨fun ⟨aLeaves, h⟩ =>
    ⟨((leafSpec a).mp aLeaves).1, ((leafSpec a).mp aLeaves).2, h⟩,
      fun ⟨aNodes, aSeed, h⟩ => ⟨(leafSpec a).mpr ⟨aNodes, aSeed⟩, h⟩⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

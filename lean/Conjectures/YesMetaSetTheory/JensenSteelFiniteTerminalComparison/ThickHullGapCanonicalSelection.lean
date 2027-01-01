import Conjectures.YesMetaSetTheory.JensenSteelTerminalOriginalNumberingDiagonal.ThickHullGapInternalSkolemLabelCode


/-! # 4.31 原选择表的规范择小和坐标搬运 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 有原式见证时选择给定良序上的最小见证。无见证时返回原基点。 -/
set_predicate Js_gap_ordered_witness_d / js_gap_ordered_witness_m
    (ω source X point L a i args x) in M using I :=
  ⟪(ssk_wit_sat_l(ω, source, X, point, a, i, args, x) ∧
      ¬ ∃ z ∈ X, Formula.satisfies_orderedPairMem_iff(z, x, L) ∧
        ssk_wit_sat_l(ω, source, X, point, a, i, args, z)) ∨
    ((¬ ∃ z ∈ X, ssk_wit_sat_l(ω, source, X, point, a, i, args, z)) ∧
      Formula.satisfies_extensionalEq_iff_eq(x, point))⟫

private set_predicate Js_gap_ordered_key_d / js_gap_ordered_key_m
    (ω source X point L key x) in M using I :=
  ⟪∃ a i label args, OrderedPairConvention.Interpretation.satisfies_code_iff(label, a, i) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(key, label, args) ∧
    Js_gap_ordered_witness_d(ω, source, X, point, L, a, i, args, x)⟫

/-- 原表的选取方式。较小候选在原载体上检验。 -/
structure Js_gap_ordered_skolem_d (ω source X point L C S T D K : M.Domain) : Prop where
  skolem : Ssk_d I ω source X point C S T D K
  selected : ∀ {key x}, M.PairMember I key x K →
    Js_gap_ordered_key_d I ω source X point L key x

theoremₛ Js_gap_ordered_skolem_d.value_l
    {ω source X point L C S T D K key label a i args x : M.Domain}
    (table : Js_gap_ordered_skolem_d I ω source X point L C S T D K)
    (labelCode : I.Codes label a i) (keyCode : I.Codes key label args)
    (row : M.PairMember I key x K) :
    Js_gap_ordered_witness_d I ω source X point L a i args x := by
  obtain_dep ⟨b, j, label', args', labelPair, keyPair, first⟩ := table.selected row
  obtain ⟨rfl, rfl⟩ := I.injective keyCode keyPair
  obtain ⟨rfl, rfl⟩ := I.injective labelCode labelPair
  exact first

private theoremₛ js_gap_ordered_witness_unique_l (Z : M.Models ZF)
    {ω source X point L a i args x y : M.Domain}
    (order : M.IsSetCodedWellOrder I L X) (hx : M.mem x X) (hy : M.mem y X)
    (first : Js_gap_ordered_witness_d I ω source X point L a i args x)
    (second : Js_gap_ordered_witness_d I ω source X point L a i args y) : x = y := by
  rcases first with ⟨wx, noneX⟩ | ⟨noWitness, xPoint⟩
  · rcases second with ⟨wy, noneY⟩ | ⟨noWitness, _⟩
    · rcases (order.linear.2.2 x hx y hy).imp_left (Z.1.eq_of_same_members x y) with same | xy | yx
      · exact same
      · exact (noneY ⟨x, hx, xy, wx⟩).elim
      · exact (noneX ⟨y, hy, yx, wy⟩).elim
    · exact (noWitness ⟨x, hx, wx⟩).elim
  · rcases second with ⟨wy, _⟩ | ⟨_, yPoint⟩
    · exact (noWitness ⟨y, hy, wy⟩).elim
    · exact xPoint.trans yPoint.symm

private theoremₛ js_gap_ordered_witness_exists_l (Z : M.Models ZF)
    {ω source X point L a i args : M.Domain} (pointX : M.mem point X)
    (order : M.IsSetCodedWellOrder I L X) :
    ∃ x, M.mem x X ∧ Js_gap_ordered_witness_d I ω source X point L a i args x := by
  classical
  by_cases hit : ∃ z, M.mem z X ∧ Ssk_wit_d I ω source X point a i args z
  · obtainₛ W, read := ⟪z ∈ X | ssk_wit_sat_l(ω, source, X, point, a, i, args, z)⟫ using I
    have nonempty : ∃ z, M.mem z W := hit.elim fun z hz => ⟨z, (read z).mpr hz⟩
    obtain_dep ⟨x, xW, least⟩ := order.least W (fun z hz => ((read z).mp hz).1) nonempty
    obtain ⟨hx, witness⟩ := (read x).mp xW
    refine ⟨x, hx, Or.inl ⟨witness, ?_⟩⟩
    rintro ⟨z, hz, zx, zw⟩
    rcases (least z ((read z).mpr ⟨hz, zw⟩)).imp_left (Z.1.eq_of_same_members x z) with eq | xz
    · exact order.linear.2.1.1 z hz (eq ▸ zx)
    · exact order.linear.2.1.1 z hz (order.linear.2.1.2 z hz x hx z hz zx xz)
  · exact ⟨point, pointX, Or.inr ⟨hit, rfl⟩⟩

/-- 在分离出的原见证纤维上取最小元，为厚壳历史提供实际选择图。 -/
theoremₛ js_gap_ordered_skolem_exists_l (Z : M.Models ZF)
    {ω source X point L : M.Domain} (hω : M.IsOmega ω) (pointX : M.mem point X)
    (order : M.IsSetCodedWellOrder I L X) :
    ∃ C S T D K, Js_gap_ordered_skolem_d I ω source X point L C S T D K := by
  obtain_dep ⟨C, codes⟩ := scode_exists_l I Z hω
  obtain_dep ⟨S, params⟩ := ZF.fseq_space_exists_l I Z hω X
  obtainₛ T, labels := ⟪C × ω⟫ using I
  obtainₛ D, domain := ⟪T × S⟫ using I
  obtainₛ K, fn, read :=
    ⟪key ∈ D ↦ x ∈ X | x ∈ X ∧ Js_gap_ordered_key_d(ω, source, X, point, L, key, x)⟫ using I
  case total =>
    intro key keyD
    obtain_dep ⟨label, labelT, args, _, keyCode⟩ := (domain key).mp keyD
    obtain_dep ⟨a, _, i, _, labelCode⟩ := (labels label).mp labelT
    obtain_dep ⟨x, hx, chosen⟩ := js_gap_ordered_witness_exists_l I Z
      (ω := ω) (source := source) (a := a) (i := i) (args := args) pointX order
    exact ⟨x, hx, a, i, label, args, labelCode, keyCode, chosen⟩
  case unique =>
    intro key _ x y first second
    obtain_dep ⟨hx, a, i, label, args, labelCode, keyCode, w⟩ := first
    obtain_dep ⟨hy, b, j, label', args', labelPair, keyPair, w'⟩ := second
    obtain ⟨rfl, rfl⟩ := I.injective keyCode keyPair
    obtain ⟨rfl, rfl⟩ := I.injective labelCode labelPair
    exact js_gap_ordered_witness_unique_l I Z order hx hy w w'
  have selected {key x : M.Domain} (row : M.PairMember I key x K) :
      Js_gap_ordered_key_d I ω source X point L key x := ((read key x).mp row).2.2
  refine ⟨C, S, T, D, K, ⟨pointX, codes, params, labels, domain, fn, ?_⟩, selected⟩
  intro key x row
  obtain_dep ⟨a, i, label, args, labelCode, keyCode, w⟩ := selected row
  exact ⟨a, i, label, args, labelCode, keyCode, w.elim (fun h => Or.inl h.1) Or.inr⟩

/-- 先建立择小图，再用同一个图开始原有限闭包链。 -/
theoremₛ js_gap_ordered_skolem_hull_l (Z : M.Models ZF)
    {ω source X R point L seed : M.Domain}
    (hω : M.IsOmega ω) (model : Smdl_d I source X R) (pointX : M.mem point X)
    (order : M.IsSetCodedWellOrder I L X) (seedX : M.MemberSubset seed X) :
    ∃ C S T D K N, Js_gap_ordered_skolem_d I ω source X point L C S T D K ∧
      Fc_hull_d I ω X T K seed N ∧ M.mem point N ∧ Ssk_closed_d I ω source X point C N := by
  obtain_dep ⟨C, S, T, D, K, table⟩ := js_gap_ordered_skolem_exists_l I Z hω pointX order
  obtain_dep ⟨_, _, N, _, _, _, _, _, hull⟩ :=
    ZF.fc_hull_chain_l I Z (T := T) hω table.skolem.graph seedX
  exact ⟨C, S, T, D, K, N, table, hull, table.skolem.point_mem_l I Z hω model hull.2.2.1,
    table.skolem.closed_l I hull.2.1 hull.2.2.1⟩

/-- 先取实际定义域上的行。两个择小分支的唯一性由原良序给出。 -/
theoremₛ Js_gap_ordered_skolem_d.row_iff_l (Z : M.Models ZF)
    {ω source X point L C S T D K key label a i arity args x : M.Domain}
    (table : Js_gap_ordered_skolem_d I ω source X point L C S T D K)
    (order : M.IsSetCodedWellOrder I L X) (labelT : M.mem label T)
    (arityω : M.mem arity ω) (argsFn : M.IsSetFunctionFromTo I args arity X) (hx : M.mem x X)
    (labelCode : I.Codes label a i) (keyCode : I.Codes key label args) :
    M.PairMember I key x K ↔ Js_gap_ordered_witness_d I ω source X point L a i args x := by
  refine ⟨table.value_l I labelCode keyCode, ?_⟩
  intro first
  have keyD := (table.skolem.domain key).mpr
    ⟨label, labelT, args, (table.skolem.params args).mpr ⟨arity, arityω, argsFn⟩, keyCode⟩
  obtain_dep ⟨y, hy, row⟩ := table.skolem.graph.2.2 key keyD
  have same := js_gap_ordered_witness_unique_l I Z order hx hy first
    (table.value_l I labelCode keyCode row)
  exact same.symm ▸ row

/-- 改变变量编号后，良序比较仍在原值上读取。 -/
def Js_gap_renamed_ordered_witness_d
    (ω source X point L a j g x : M.Domain) : Prop :=
  (Js_gap_rename_witness_d I ω source a j g x ∧
    ¬ ∃ z, M.mem z X ∧ M.PairMember I z x L ∧ Js_gap_rename_witness_d I ω source a j g z) ∨
  ((¬ ∃ z, M.mem z X ∧ Js_gap_rename_witness_d I ω source a j g z) ∧ x = point)

/-- 两边排除同一批更早候选。默认分支也读取同一个原见证纤维。 -/
theoremₛ js_gap_rename_ordered_key_iff_l (Z : M.Models ZF)
    {ω source X R point L C S T D K key label a a' n F G r coordinate i j arity args f g x : M.Domain}
    (model : Smdl_d I source X R)
    (table : Js_gap_ordered_skolem_d I ω source X point L C S T D K)
    (order : M.IsSetCodedWellOrder I L X)
    (original : Sformula_d I ω a n F r) (renamed : Sformula_d I ω a' n G r)
    (rows : ∀ k d, M.PairMember I k d G ↔ M.mem k n ∧ Js_gap_rename_row_d I ω coordinate F k d)
    (move : M.IsSetInjectionFromTo I coordinate ω ω) (ij : M.PairMember I i j coordinate)
    (arityω : M.mem arity ω) (argsFn : M.IsSetFunctionFromTo I args arity X)
    (fill : Senv_fill_d I ω point arity args f) (gFn : M.IsSetFunctionFromTo I g ω X)
    (agree : Js_gap_rename_agree_d I coordinate f g) (hx : M.mem x X)
    (labelT : M.mem label T) (labelCode : I.Codes label a i) (keyCode : I.Codes key label args) :
    M.PairMember I key x K ↔ Js_gap_renamed_ordered_witness_d I ω source X point L a' j g x := by
  have same {z : M.Domain} (hz : M.mem z X) :=
    js_gap_rename_skolem_witness_l I Z model original renamed rows move ij arityω argsFn
      table.skolem.point fill gFn agree hz
  refine (table.row_iff_l I Z order labelT arityω argsFn hx labelCode keyCode).trans ?_
  exact or_congr
    (and_congr (same hx) (not_congr (exists_congr fun z =>
      and_congr_right (fun hz => and_congr Iff.rfl (same hz)))))
    (and_congr (not_congr (exists_congr fun z => and_congr_right (fun hz => same hz))) Iff.rfl)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullStageReplay.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullGapInternalDependencyLabelReplay
import YesMetaZFC.SetTheory.Card.FiniteSequenceRecursion
import YesMetaZFC.SetTheory.Ord.Code.NaturalBound


/-! # 4.31 内部依赖图的变量布局

对原依赖图的实际结点编号。用内部自然数位置记录种子、应用、原秩和原实参。
原选择仍用同一标签，原结点只用于验证代码及读回赋值。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

section Coordinates

variable {𝒞 : OrderedPairConvention} (Jp : 𝒞.Interpretation M)

/-- 按固定的内部自然数列号为一条原公式分配实际变量图。 -/
theoremₛ js_gap_internal_label_coordinate_l
    (zfc : M.Models ZF) {ω tag : M.Domain}
    (hω : M.IsOmega ω) (tagω : M.mem tag ω) :
    ∃ coordinate, M.IsSetInjectionFromTo Jp coordinate ω ω ∧
      ∀ i j, M.PairMember Jp i j coordinate ↔ M.mem i ω ∧ Oc_pair_d Jp tag i j := by
  obtainₛ coordinate, fn, read := ⟪i ∈ ω ↦ j ∈ ω | Oc_pair_d(tag, i, j)⟫ using Jp
  case total =>
    intro i iω
    exact oc_pair_exists_l Jp zfc
      (hω.members_areOrdinals (ZF.modelsKP zfc) tag tagω)
      (hω.members_areOrdinals (ZF.modelsKP zfc) i iω)
  case unique =>
    intro i _ j k ij ik
    exact oc_pair_unique_l Jp zfc ij ik
  case bound =>
    intro i _ iω code
    exact oc_pair_natural_l Jp zfc hω tagω iω code
  refine ⟨coordinate, ⟨fn, ?_⟩, read⟩
  intro i k j ij kj
  exact (oc_pair_injective_l Jp zfc ((read i j).mp ij).2 ((read k j).mp kj).2).2

/-- 一条专用列的变量不会覆盖列号以下的公共位置。 -/
theoremₛ js_gap_internal_label_coordinate_above_l
    (zfc : M.Models ZF) {ω tag i j : M.Domain}
    (hω : M.IsOmega ω) (tagω : M.mem tag ω) (iω : M.mem i ω)
    (code : Oc_pair_d Jp tag i j) : ¬ M.mem j tag := by
  intro jtag
  exact KP.mem_irrefl_d (ZF.modelsKP zfc) j
    (oc_pair_left_bound_l Jp zfc hω tagω iω code j jtag)

/-- 不同专用列使用互不相交的内部变量位置。 -/
theoremₛ js_gap_internal_label_coordinate_disjoint_l
    (zfc : M.Models ZF) {tag tag' i i' j : M.Domain}
    (different : tag ≠ tag') (left : Oc_pair_d Jp tag i j)
    (right : Oc_pair_d Jp tag' i' j) : False :=
  different (oc_pair_injective_l Jp zfc left right).1

/-- 给定公共位置界及一条应用的位置，用同一对编码取得专用列。 -/
theoremₛ js_gap_internal_label_coordinate_of_slot_l
    (zfc : M.Models ZF) {ω commonBound p : M.Domain}
    (hω : M.IsOmega ω) (boundω : M.mem commonBound ω) (pω : M.mem p ω) :
    ∃ tag coordinate, M.mem tag ω ∧ Oc_pair_d Jp commonBound p tag ∧
      M.IsSetInjectionFromTo Jp coordinate ω ω ∧
      (∀ i j, M.PairMember Jp i j coordinate ↔ M.mem i ω ∧ Oc_pair_d Jp tag i j) ∧
      ∀ i j, M.PairMember Jp i j coordinate → ¬ M.mem j commonBound := by
  obtain_dep ⟨tag, tagCode⟩ := oc_pair_exists_l Jp zfc
    (hω.members_areOrdinals (ZF.modelsKP zfc) commonBound boundω)
    (hω.members_areOrdinals (ZF.modelsKP zfc) p pω)
  have tagω := oc_pair_natural_l Jp zfc hω boundω pω tagCode
  obtain_dep ⟨coordinate, injection, read⟩ :=
    js_gap_internal_label_coordinate_l Jp zfc hω tagω
  exact ⟨tag, coordinate, tagω, tagCode, injection, read, fun i j ij jb =>
    let slotCode := (read i j).mp ij
    js_gap_internal_label_coordinate_above_l Jp zfc hω tagω slotCode.1 slotCode.2
      (oc_pair_left_bound_l Jp zfc hω boundω pω tagCode j jb)⟩

/-- 实参位置是同坐标的原实参与原结点编号的实际复合。 -/
set_predicate Js_gap_internal_argument_slots_d / js_gap_internal_argument_slots_m
    (numbering original route) in M using Jp :=
  ⟪Formula.satisfies_isRelation_iff(route) ∧
    ∀ i p, Formula.satisfies_orderedPairMem_iff(i, p, route) ↔
      ∃ x, Formula.satisfies_orderedPairMem_iff(i, x, original) ∧
        Formula.satisfies_orderedPairMem_iff(x, p, numbering)⟫

/-- 原应用键的标签与该键的实参位置表一并构成编号后的应用记录。 -/
set_predicate Js_gap_internal_numbered_row_d / js_gap_internal_numbered_row_m
    (listing rows numbering p data) in M using Jp :=
  ⟪∃ x oldKey label original route,
    Formula.satisfies_orderedPairMem_iff(p, x, listing) ∧
    Formula.satisfies_orderedPairMem_iff(x, oldKey, rows) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(oldKey, label, original) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(data, label, route) ∧
    Js_gap_internal_argument_slots_d(numbering, original, route)⟫

/-- 从实际有限结点到变量位置的双射，保留根、种子边界和原秩图。 -/
structure Js_gap_internal_dependency_layout_d
    (ω seed value nodes active ranks width slots leafSlots applicationSlots numberGraph
      listGraph stageGraph root : M.Domain) : Prop where
  widthMem : M.mem width ω
  slotsBelow : M.MemberSubset slots width
  numbering : M.IsSetBijectionFromTo Jp numberGraph nodes slots
  listing : M.IsSetBijectionFromTo Jp listGraph slots nodes
  inverse : ∀ p x, M.PairMember Jp p x listGraph ↔ M.PairMember Jp x p numberGraph
  leaves : ∀ p, M.mem p leafSlots ↔
    M.mem p slots ∧ ∃ x, M.PairMember Jp p x listGraph ∧ M.mem x seed
  applications : ∀ p, M.mem p applicationSlots ↔
    M.mem p slots ∧ ∃ x, M.PairMember Jp p x listGraph ∧ M.mem x active
  stages : M.IsSetFunctionFromTo Jp stageGraph slots ω
  stageRead : ∀ p i, M.PairMember Jp p i stageGraph ↔
    ∃ x, M.PairMember Jp p x listGraph ∧ M.PairMember Jp x i ranks
  rootRow : M.PairMember Jp value root numberGraph

end Coordinates

section Conjunction

variable {𝒞 : OrderedPairConvention} (Jp : 𝒞.Interpretation M)

private set_predicate Js_gap_internal_prefix_conj_d / js_gap_internal_prefix_conj_m
    (ω F n roots b G m r) in M using Jp :=
  ⟪sfm_sat_l(ω, m, G) ∧ Formula.satisfies_isRestriction_iff(F, G, n) ∧ r ∈ m ∧
    ∀ X R E f, Formula.satisfies_isFunctionSpace_iff(E, ω, X) → f ∈ E →
      (ssat_sat_l(X, R, E, G, m, r, f) ↔
        ∀ i ∈ b, ∀ j, Formula.satisfies_orderedPairMem_iff(i, j, roots) →
          ssat_sat_l(X, R, E, F, n, j, f))⟫

/-- 一张内部有限根表可在原程序末尾合取，保留所有原程序行。 -/
theoremₛ js_gap_internal_conjunction_l
    (zfc : M.Models ZF) {ω n F start roots length : M.Domain}
    (hω : M.IsOmega ω) (program : Sfm_d Jp ω n F) (startIn : M.mem start n)
    (lengthω : M.mem length ω) (rootRows : M.IsSetFunctionFromTo Jp roots length n) :
    ∃ m G r, Sbuild_d Jp ω n F m G r ∧
      ∀ X R E f, M.IsFunctionSpace Jp E ω X → M.mem f E →
        (Ssat_d Jp X R E G m r f ↔
          ∀ i j, M.PairMember Jp i j roots → Ssat_d Jp X R E F n j f) := by
  have all : ∀ b, M.mem b ω → M.MemberSubset b length →
      ∃ m G r, Js_gap_internal_prefix_conj_d Jp ω F n roots b G m r := by
    apply hω.induction
    · obtainₛ good, read := ⟪b ∈ ω | b ⊆ length → ∃ m G r,
        Js_gap_internal_prefix_conj_d(ω, F, n, roots, b, G, m, r)⟫ using Jp
      exact ⟨good, read⟩
    · intro zero empty _
      obtain_dep ⟨m, G, r, build, read⟩ := sfm_imp_l Jp zfc hω program startIn startIn
      refine ⟨m, G, r, build.program, build.cut, build.root, ?_⟩
      intro X R E f _ hf
      exact (read X R E f hf).trans ⟨fun _ i hi => (empty i hi).elim, fun _ h => h⟩
    · intro b bω ih nextBound successor nextLength
      have bLength : M.MemberSubset b length := fun i hi =>
        nextLength i ((successor i).mpr (Or.inl hi))
      obtain_dep ⟨m, G, r, oldProgram, oldCut, oldRoot, oldRead⟩ := ih bLength
      have old : Sbuild_d Jp ω n F m G r :=
        ⟨oldProgram, oldCut, sfm_prefix_subset_l Jp program oldProgram oldCut, oldRoot⟩
      obtain_dep ⟨j, jn, bj⟩ := rootRows.2.2 b (nextLength b successor.predecessor_mem)
      obtain_dep ⟨p, H, s, step, read⟩ :=
        sfm_and_l Jp zfc hω old.program old.root (old.span j jn)
      refine ⟨p, H, s, step.program, (old.comp Jp step).cut, step.root, ?_⟩
      intro X R E f hE hf
      refine (read X R E f hf).trans ((and_congr (oldRead X R E f hE hf)
        (old.sat_l Jp zfc program jn X R E f).symm).trans ?_)
      constructor
      · rintro ⟨previous, last⟩ i hi k ik
        rcases (successor i).mp hi with earlier | equalMembers
        · exact previous i earlier k ik
        · have same := zfc.1.eq_of_same_members i b equalMembers
          subst i
          exact (rootRows.1.2 b j k bj ik) ▸ last
      · intro result
        exact ⟨fun i hi => result i ((successor i).mpr (Or.inl hi)),
          result b successor.predecessor_mem j bj⟩
  obtain_dep ⟨m, G, r, lastProgram, cut, root, read⟩ := all length lengthω (fun _ h => h)
  refine ⟨m, G, r, ⟨lastProgram, cut,
    sfm_prefix_subset_l Jp program lastProgram cut, root⟩, fun X R E f hE hf => ?_⟩
  exact (read X R E f hE hf).trans
    ⟨fun h i j ij => h i (rootRows.input_mem_of_pairMember ij) j ij,
      fun h i _ j ij => h i j ij⟩

end Conjunction

/-- 构造实际原结点的内部编号，原秩沿反编号图复合。 -/
theoremₛ Js_gap_internal_finite_dependency_d.layout_l
    {ω source X point T D K seed hull trace value nodes active ranks rows : M.Domain}
    (certificate : Js_gap_internal_finite_dependency_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
      ω source X point T D K seed hull trace value nodes active ranks rows) :
    ∃ width slots leaves applications numbering listing stages root,
      Js_gap_internal_dependency_layout_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω seed value nodes active ranks
        width slots leaves applications numbering listing stages root := by
  obtain_dep ⟨width, widthω, numbering, inject⟩ := certificate.finite
  obtainₛ slots, readSlots := ⟪ranₛ(numbering)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  have below : M.MemberSubset slots width := by
    intro p pp
    obtain_dep ⟨x, xp⟩ := (readSlots p).mp pp
    exact inject.1.output_mem_of_pairMember xp
  have numberFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) numbering nodes slots := by
    refine ⟨inject.1.1, inject.1.2.1, ?_⟩
    intro x xNodes
    obtain_dep ⟨p, _, xp⟩ := inject.1.2.2 x xNodes
    exact ⟨p, (readSlots p).mpr ⟨x, xp⟩, xp⟩
  have numberBij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) numbering nodes slots :=
    ⟨⟨numberFn, inject.2⟩, fun p pp => ((readSlots p).mp pp).imp
      (fun x xp => ⟨numberFn.input_mem_of_pairMember xp, xp⟩)⟩
  obtain_dep ⟨listing, listBij, inverse⟩ := ZF.exists_inverseBijectionWithPairs (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) numberBij
  obtainₛ leaves, readLeaves := ⟪p ∈ slots | ∃ x,
    Formula.satisfies_orderedPairMem_iff(p, x, listing) ∧ x ∈ seed⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  obtainₛ applications, readApplications := ⟪p ∈ slots | ∃ x,
    Formula.satisfies_orderedPairMem_iff(p, x, listing) ∧ x ∈ active⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  obtain_dep ⟨stages, stageFn, stageRead⟩ :=
    ZF.exists_compositionFunction (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) listBij.1.1 certificate.rankFunction
  obtain_dep ⟨root, _, rootRow⟩ := numberFn.2.2 value certificate.root
  refine ⟨width, slots, leaves, applications, numbering, listing, stages, root,
    ⟨widthω, below, numberBij, listBij, inverse, readLeaves, readApplications,
      stageFn, ?_, rootRow⟩⟩
  intro p i
  exact (stageRead p i).trans ⟨And.right, fun ⟨x, px, xi⟩ =>
    ⟨listBij.1.1.input_mem_of_pairMember px, x, px, xi⟩⟩

/-- 对共同赋值逐点读取原结点，取得原秩回放所需的实际函数图及根行。 -/
theoremₛ Js_gap_internal_dependency_layout_d.evaluate_l
    {ω seed value nodes active ranks width slots leaves applications numbering listing
      stages root environment Y : M.Domain}
    (layout : Js_gap_internal_dependency_layout_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω seed value nodes active ranks
      width slots leaves applications numbering listing stages root)
    (hω : M.IsOmega ω)
    (environmentFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) environment ω Y) :
    ∃ assignment, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) assignment nodes Y ∧
      (∀ x y, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x y assignment ↔
        ∃ p, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x p numbering ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p y environment) ∧
      ∀ y, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) value y assignment ↔ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) root y environment := by
  obtainₛ selected, restrict := ⟪environment ↾ slots⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  have slotsω : M.MemberSubset slots ω :=
    fun p pp => (hω.isOrdinal (ZF.modelsKP (ZFC.models_zf_l V))).transitive width layout.widthMem p (layout.slotsBelow p pp)
  obtain_dep ⟨assignment, fn, read⟩ :=
    ZF.exists_compositionFunction (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) layout.numbering.1.1
      (restrict.isSetFunctionFromTo environmentFn slotsω)
  have exactRows x y : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x y assignment ↔
      ∃ p, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x p numbering ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p y environment :=
    (read x y).trans ⟨fun ⟨_, p, xp, py⟩ => ⟨p, xp, ((restrict.2 p y).mp py).2⟩,
      fun ⟨p, xp, py⟩ => ⟨layout.numbering.1.1.input_mem_of_pairMember xp, p, xp,
        (restrict.2 p y).mpr ⟨layout.numbering.1.1.output_mem_of_pairMember xp, py⟩⟩⟩
  refine ⟨assignment, fn, exactRows, fun y => (exactRows value y).trans ?_⟩
  exact ⟨fun ⟨p, vp, py⟩ => (layout.numbering.1.1.1.2 value p root vp layout.rootRow) ▸ py,
    fun ry => ⟨root, layout.rootRow, ry⟩⟩

private theoremₛ js_gap_internal_argument_slots_exists_l
    {numbering nodes slots original arity prior : M.Domain}
    (numberFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) numbering nodes slots)
    (oldFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) original arity prior)
    (inNodes : ∀ i x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i x original → M.mem x nodes) :
    ∃ route, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) route arity slots ∧
      Js_gap_internal_argument_slots_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) numbering original route := by
  have oldToNodes : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) original arity nodes := by
    refine ⟨oldFn.1, oldFn.2.1, ?_⟩
    intro i hi
    obtain_dep ⟨x, _, ix⟩ := oldFn.2.2 i hi
    exact ⟨x, inNodes i x ix, ix⟩
  obtain_dep ⟨route, fn, read⟩ := ZF.exists_compositionFunction (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) oldToNodes numberFn
  refine ⟨route, fn, fn.1.1, fun i p => (read i p).trans ?_⟩
  exact ⟨And.right, fun ⟨x, ix, xp⟩ => ⟨oldFn.input_mem_of_pairMember ix, x, ix, xp⟩⟩

private theoremₛ js_gap_internal_argument_slots_function_l
    {numbering nodes slots original arity prior route : M.Domain}
    (numberFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) numbering nodes slots)
    (oldFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) original arity prior)
    (inNodes : ∀ i x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i x original → M.mem x nodes)
    (read : Js_gap_internal_argument_slots_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) numbering original route) :
    M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) route arity slots := by
  obtain_dep ⟨canonical, fn, canonicalRows⟩ :=
    js_gap_internal_argument_slots_exists_l V numberFn oldFn inNodes
  have same := read.1.eq_of_pairMember_iff (ZFC.models_zf_l V).1 canonicalRows.1
    (fun i q => (read.2 i q).trans (canonicalRows.2 i q).symm)
  exact same.symm ▸ fn

/-- 为每个原应用生成真实的同标签实参路由表，重复实参保留原坐标。 -/
theoremₛ Js_gap_internal_finite_dependency_d.numbered_rows_l
    {ω source X point T D K seed hull trace value nodes active ranks rows
      width slots leaves applications numbering listing stages root : M.Domain}
    (hω : M.IsOmega ω)
    (certificate : Js_gap_internal_finite_dependency_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
      ω source X point T D K seed hull trace value nodes active ranks rows)
    (layout : Js_gap_internal_dependency_layout_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω seed value nodes active ranks
      width slots leaves applications numbering listing stages root) :
    ∃ records routeSpace alphabet, Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω slots routeSpace ∧
      M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) alphabet T routeSpace ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) records applications alphabet ∧
      ∀ p data, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p data records ↔
        M.mem p applications ∧ Js_gap_internal_numbered_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) listing rows numbering p data := by
  obtain_dep ⟨routeSpace, space⟩ := ZF.fseq_space_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω slots
  obtainₛ alphabet, product := ⟪T × routeSpace⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  have originalRow {x oldKey label original : M.Domain}
      (xKey : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x oldKey rows) (decoded : (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).Codes oldKey label original) :
      M.mem label T ∧ ∃ arity prior, M.mem arity ω ∧
        M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) original arity prior ∧
        ∀ i y, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i y original → M.mem y nodes := by
    obtain_dep ⟨_, _, prior, arity, args, tag, _, _, _, arityω, argsFn, tagT, code, _, descent⟩ :=
      (certificate.row x oldKey xKey).1
    obtain ⟨sameTag, sameArgs⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).injective code decoded
    subst tag
    subst args
    refine ⟨tagT, arity, prior, arityω, argsFn, ?_⟩
    intro i y iy
    obtain_dep ⟨j, _, yj⟩ := descent i y iy
    exact certificate.rankFunction.input_mem_of_pairMember yj
  obtainₛ records, fn, read := ⟪p ∈ applications ↦ data ∈ alphabet |
    Js_gap_internal_numbered_row_d(listing, rows, numbering, p, data)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  case total =>
    intro p pp
    obtain_dep ⟨_, x, px, xActive⟩ := (layout.applications p).mp pp
    obtain_dep ⟨oldKey, _, xKey⟩ := certificate.rowFunction.2.2 x xActive
    obtain_dep ⟨_, _, _, _, original, label, _, _, _, _, _, _, oldCode, _, _⟩ :=
      (certificate.row x oldKey xKey).1
    obtain_dep ⟨_, arity, prior, _, oldFn, inNodes⟩ := originalRow xKey oldCode
    obtain_dep ⟨route, _, routes⟩ :=
      js_gap_internal_argument_slots_exists_l V layout.numbering.1.1 oldFn inNodes
    obtain_dep ⟨data, code⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).total label route
    exact ⟨data, x, oldKey, label, original, route, px, xKey, oldCode, code, routes⟩
  case unique =>
    intro p _ data data' left right
    obtain_dep ⟨x, oldKey, label, original, route, px, xKey, oldCode, code, routes⟩ := left
    obtain_dep ⟨x', oldKey', label', original', route', px', xKey', oldCode', code', routes'⟩ :=
      right
    have sameNode := layout.listing.1.1.1.2 p x x' px px'
    subst x'
    have sameKey := certificate.rowFunction.1.2 x oldKey oldKey' xKey xKey'
    subst oldKey'
    obtain ⟨sameLabel, sameArgs⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).injective oldCode oldCode'
    subst label'
    subst original'
    have sameRoute := routes.1.eq_of_pairMember_iff (ZFC.models_zf_l V).1 routes'.1
      (fun i q => (routes.2 i q).trans (routes'.2 i q).symm)
    subst route'
    exact (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).unique code code'
  case bound =>
    intro p data _ row
    obtain_dep ⟨x, oldKey, label, original, route, _, xKey, oldCode, code, routes⟩ := row
    obtain_dep ⟨labelT, arity, prior, arityω, oldFn, inNodes⟩ := originalRow xKey oldCode
    have routeFn := js_gap_internal_argument_slots_function_l V
      layout.numbering.1.1 oldFn inNodes routes
    exact (product data).mpr ⟨label, labelT, route, (space route).mpr
      ⟨arity, arityω, routeFn⟩, code⟩
  exact ⟨records, routeSpace, alphabet, space, product, fn, read⟩

/-- 编号后的应用行核对原标签、实际元数和同一条原秩下降。 -/
theoremₛ Js_gap_internal_finite_dependency_d.numbered_row_reads_l
    {ω source X point C S T D K seed hull trace value nodes active ranks rows
      width slots leaves applications numbering listing stages root p data : M.Domain}
    (certificate : Js_gap_internal_finite_dependency_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
      ω source X point T D K seed hull trace value nodes active ranks rows)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C S T D K)
    (layout : Js_gap_internal_dependency_layout_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω seed value nodes active ranks
      width slots leaves applications numbering listing stages root)
    (entry : Js_gap_internal_numbered_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) listing rows numbering p data) :
    ∃ x oldKey stage previous prior arity original label route,
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p x listing ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p stage stages ∧
      Js_gap_internal_label_certificate_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C T K trace ranks rows
        x oldKey stage previous prior arity original label ∧
      (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).Codes data label route ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) route arity slots ∧
      Js_gap_internal_argument_slots_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) numbering original route ∧
      ∀ i q, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i q route →
        ∃ j, M.mem j stage ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) q j stages := by
  obtain_dep ⟨x, oldKey, label, original, route, px, xKey, oldCode, code, routes⟩ := entry
  obtain_dep ⟨stage, previous, prior, arity, oldArgs, oldLabel, row⟩ :=
    js_gap_internal_label_certificate_l V certificate skolem xKey
  obtain ⟨sameLabel, sameOriginal⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).injective row.labelCode oldCode
  subst oldLabel
  subst oldArgs
  have argInNodes (i y : M.Domain) (iy : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i y original) : M.mem y nodes := by
    obtain_dep ⟨j, _, yj⟩ := row.descent i y iy
    exact certificate.rankFunction.input_mem_of_pairMember yj
  have routeFn := js_gap_internal_argument_slots_function_l V
    layout.numbering.1.1 row.argsFunction argInNodes routes
  refine ⟨x, oldKey, stage, previous, prior, arity, original, label, route,
    px, (layout.stageRead p stage).mpr ⟨x, px, row.stageRank⟩, row, code, routeFn, routes, ?_⟩
  intro i q iq
  obtain_dep ⟨y, iy, yq⟩ := (routes.2 i q).mp iq
  obtain_dep ⟨j, before, yj⟩ := row.descent i y iy
  exact ⟨j, before, (layout.stageRead q j).mpr ⟨y, (layout.inverse q y).mpr yq, yj⟩⟩

/-- 在同一个共同赋值中读取搬运后的实参，恢复原赋值表的逐点复合。 -/
theoremₛ Js_gap_internal_argument_slots_d.evaluate_l
    {ω slots numbering original route arity environment assignment Y : M.Domain}
    (read : Js_gap_internal_argument_slots_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) numbering original route)
    (routeFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) route arity slots) (slotsω : M.MemberSubset slots ω)
    (environmentFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) environment ω Y)
    (assignmentRows : ∀ x y, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x y assignment ↔
      ∃ p, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x p numbering ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p y environment) :
    ∃ actual, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) actual arity Y ∧
      ∀ i y, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i y actual ↔
        ∃ x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i x original ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x y assignment := by
  obtain_dep ⟨actual, fn, rows⟩ :=
    ZF.exists_compositionFunction (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (routeFn.mono_target_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) slotsω) environmentFn
  refine ⟨actual, fn, fun i y => (rows i y).trans ?_⟩
  constructor
  · rintro ⟨_, p, ip, py⟩
    obtain_dep ⟨x, ix, xp⟩ := (read.2 i p).mp ip
    exact ⟨x, ix, (assignmentRows x y).mpr ⟨p, xp, py⟩⟩
  · rintro ⟨x, ix, xy⟩
    obtain_dep ⟨p, xp, py⟩ := (assignmentRows x y).mp xy
    have ip := (read.2 i p).mpr ⟨x, ix, xp⟩
    exact ⟨routeFn.input_mem_of_pairMember ip, p, ip, py⟩

/-- 在共同变量环境上向内部公式程序追加 Mitchell 的两个根值界。 -/
theoremₛ js_gap_internal_append_order_guard_l
    {ω source X R code n F r loPos rootPos hiPos : M.Domain}
    (hω : M.IsOmega ω) (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (program : Sformula_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω code n F r)
    (loω : M.mem loPos ω) (rootω : M.mem rootPos ω) (hiω : M.mem hiPos ω) :
    ∃ query m G s, Sformula_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω query m G s ∧
      ∀ (f lower root upper : M.Domain), M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) f ω X →
        M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) loPos lower f → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) rootPos root f →
        M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hiPos upper f →
        (Satisfies_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source query f ↔
          Satisfies_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source code f ∧ M.mem lower root ∧ M.mem root upper) := by
  obtainₛ E, space := ⟪ω ⟶ X⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  obtain_dep ⟨m₁, F₁, h₁, read₁⟩ := sfm_rel_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω program.2.1 loω rootω
  obtain_dep ⟨m₂, F₂, h₂, read₂⟩ := sfm_rel_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω h₁.program rootω hiω
  obtain_dep ⟨m₃, F₃, r₃, h₃, read₃⟩ :=
    sfm_and_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω h₂.program (h₂.span n h₁.root) h₂.root
  have initial := ((h₁.comp (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) h₂).comp (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) h₃)
  obtain_dep ⟨m₄, F₄, r₄, h₄, read₄⟩ :=
    sfm_and_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω h₃.program (initial.span r program.2.2) h₃.root
  obtain_dep ⟨query, codeQuery⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).total F₄ r₄
  have form : Sformula_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω query m₄ F₄ r₄ := ⟨codeQuery, h₄.program, h₄.root⟩
  refine ⟨query, m₄, F₄, r₄, form, ?_⟩
  intro f lower root upper fn loRow rootRow hiRow
  have fE := (space f).mpr fn
  have memIff {i j x y : M.Domain}
      (xi : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i x f) (yj : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) j y f) :
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x y R ↔ M.mem x y :=
    (model.2 x y).trans ⟨fun h => h.2.2,
      fun h => ⟨fn.output_mem_of_pairMember xi, fn.output_mem_of_pairMember yj, h⟩⟩
  have lowerRead := (h₂.sat_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) h₁.program h₁.root X R E f).symm.trans
    ((read₁ X R E f lower root space fE loRow rootRow).trans (memIff loRow rootRow))
  have upperRead := (read₂ X R E f root upper space fE rootRow hiRow).trans
    (memIff rootRow hiRow)
  have boundsRead := (read₃ X R E f fE).trans (and_congr lowerRead upperRead)
  have originalRead := (initial.sat_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) program.2.1 program.2.2 X R E f).symm.trans
    (satisfies_decode_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V).1 model.1 program space).symm
  exact (satisfies_decode_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V).1 model.1 form space).trans
    ((read₄ X R E f fE).trans (and_congr originalRead boundsRead))

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullGapFunctionalSkolemTermCode

/-! # 4.31 Mitchell 项的内部有限参数后继移位

本文件从实际的 `Fn0_d n P d` 构造后继坐标图。纯移位图的定义域是 `n` 各元素
的后继坐标，位于 `n` 的后继中；项参数图另在空集坐标写入候选输入，其定义域
同样为 `n` 的后继。逐点方程由内部分离和函数图构造给出，不假设原图属于旧壳。

消费者先由有限参数数据构造第 53 轮矩阵，再接入原有复合项公式码与
Tarski–Vaught 见证。原公式码、一阶函数性以及输出坐标的承载条件均保留。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

section ShiftConstruction
include V

/-- 空集属于任意自然数的后继。 -/
theoremₛ js_gap_zero_mem_nat_successor_l
    {ω n m zero : M.Domain} (hω : M.IsOmega ω)
    (hn : M.mem n ω) (hm : M.SuccessorOf m n) (hz : Num_d 0 zero) :
    M.mem zero m := by
  classical
  by_cases hne : ∃ value, M.mem value n
  · obtain_dep ⟨value, hvalue⟩ := hne
    exact (hm zero).mpr (Or.inl (Structure.IsOrdinal.empty_mem_of_nonempty (ZF.modelsKP (ZFC.models_zf_l V))
      (hω.members_areOrdinals (ZF.modelsKP (ZFC.models_zf_l V)) n hn) ⟨value, hvalue⟩ hz))
  · have hnZero : n = zero := (ZFC.models_zf_l V).1.eq_of_same_members n zero
      (fun value => ⟨fun hvalue => (hne ⟨value, hvalue⟩).elim,
        fun hvalue => (hz value hvalue).elim⟩)
    exact hnZero ▸ hm.predecessor_mem

/-- 自然数内部任一元素的后继仍属于该自然数的后继。 -/
theoremₛ js_gap_nat_successor_mem_successor_l
    {ω n m j s : M.Domain} (hω : M.IsOmega ω)
    (hn : M.mem n ω) (hm : M.SuccessorOf m n)
    (hj : M.mem j n) (hs : M.SuccessorOf s j) :
    M.mem s m := by
  have on := hω.members_areOrdinals (ZF.modelsKP (ZFC.models_zf_l V)) n hn
  have hjω := (hω.isOrdinal (ZF.modelsKP (ZFC.models_zf_l V))).transitive n hn j hj
  obtain_dep ⟨t, ht, htω⟩ := hω.1.2 j hjω
  have same := Structure.SuccessorOf.eq (ZFC.models_zf_l V).1 hs ht
  have os := hω.members_areOrdinals (ZF.modelsKP (ZFC.models_zf_l V)) s (same.symm ▸ htω)
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l V)) os on with eq | below | above
  · exact eq.symm ▸ hm.predecessor_mem
  · exact (hm s).mpr (Or.inl below)
  · rcases (hs n).mp above with back | eq
    · exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) n (on.transitive j hj n back)).elim
    · exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) j (((ZFC.models_zf_l V).1.eq_of_same_members n j eq) ▸ hj)).elim

/-- 自然数后继中的每个坐标，不是空集就是 `n` 中某个元素的后继。 -/
theoremₛ js_gap_nat_successor_cases_l
    {ω n m i zero : M.Domain} (hω : M.IsOmega ω)
    (hn : M.mem n ω) (hm : M.SuccessorOf m n)
    (hz : Num_d 0 zero) (hi : M.mem i m) :
    i = zero ∨ ∃ j, M.mem j n ∧ M.SuccessorOf i j := by
  classical
  rcases (hm i).mp hi with hin | hSame
  · by_cases hiz : i = zero
    · exact Or.inl hiz
    · have hiω : M.mem i ω := (hω.isOrdinal (ZF.modelsKP (ZFC.models_zf_l V))).transitive n hn i hin
      have hzeroOrd : M.IsOrdinal zero := Structure.IsOrdinal.of_no_members
        (fun value hvalue => (hz value hvalue).elim)
      have hiOrd : M.IsOrdinal i := hω.members_areOrdinals (ZF.modelsKP (ZFC.models_zf_l V)) i hiω
      have hne : ∃ value, M.mem value i := by
        rcases Structure.IsOrdinal.trichotomy (ZF.modelsKP (ZFC.models_zf_l V)).1 hzeroOrd hiOrd
            (KP.difference_exists_d (ZF.modelsKP (ZFC.models_zf_l V))) (KP.intersection_exists_d (ZF.modelsKP (ZFC.models_zf_l V)) zero i) with
          hEq | hzeroi | hiZero
        · have hzeroEq : zero = i := (ZF.modelsKP (ZFC.models_zf_l V)).1.eq_of_same_members zero i hEq
          exact (hiz hzeroEq.symm).elim
        · exact ⟨zero, hzeroi⟩
        · exact (hz i hiZero).elim
      obtain_dep ⟨j, _, hs⟩ := hω.exists_predecessor_of_mem_of_nonempty (ZFC.models_zf_l V) hiω hne
      exact Or.inr ⟨j, (hω.members_areOrdinals (ZF.modelsKP (ZFC.models_zf_l V)) n hn).transitive i hin j
        hs.predecessor_mem, hs⟩
  · have hin : i = n := (ZFC.models_zf_l V).1.eq_of_same_members i n hSame
    subst i
    by_cases hne : ∃ value, M.mem value n
    · obtain_dep ⟨j, _, hs⟩ := hω.exists_predecessor_of_mem_of_nonempty (ZFC.models_zf_l V) hn hne
      exact Or.inr ⟨j, hs.predecessor_mem, hs⟩
    · have hnZero : n = zero := (ZFC.models_zf_l V).1.eq_of_same_members n zero
        (fun value => ⟨fun hvalue => (hne ⟨value, hvalue⟩).elim,
          fun hvalue => (hz value hvalue).elim⟩)
      exact Or.inl hnZero

/-- 纯后继移位图的正确定义域：`n` 各元素的后继坐标，位于 `n` 的后继中。 -/
theoremₛ js_gap_parameter_successor_shift_l
    {ω n P d : M.Domain} (hω : M.IsOmega ω)
    (hn : M.mem n ω) (params : Fn0_d n P d) :
    ∃ domain shifted,
      (∀ i, M.mem i domain ↔ ∃ j, M.mem j n ∧ M.SuccessorOf i j) ∧
      Fn0_d domain P shifted ∧
      ∀ i x, Rd_entry_d i x shifted ↔
        ∃ j, M.mem j n ∧ M.SuccessorOf i j ∧ Rd_entry_d j x d := by
  obtain_dep ⟨length, hlength, _⟩ := hω.1.2 n hn
  have ext : Extensional M := (ZFC.models_zf_l V).1
  obtainₛ domain, hdomain := ⟪i ∈ length | ∃ j ∈ n, KP.succ0_sat_l(i, j)⟫ via₀ (ZF.modelsKP (ZFC.models_zf_l V))
  have hdomain' (i : M.Domain) : M.mem i domain ↔
      ∃ j, M.mem j n ∧ M.SuccessorOf i j := by
    constructor
    · intro hi
      obtain_dep ⟨j, hj, hs⟩ := ((hdomain i).mp hi).2
      exact ⟨j, hj, by simpa only [KP.succ0_sat_l (ZFC.models_zf_l V).1] using hs⟩
    · rintro ⟨j, hj, hs⟩
      refine (hdomain i).mpr ⟨js_gap_nat_successor_mem_successor_l V hω hn hlength hj hs, ?_⟩
      exact ⟨j, hj, by simpa only [KP.succ0_sat_l (ZFC.models_zf_l V).1] using hs⟩
  obtainₛ shifted, hshifted, hrows :=
    ⟪i ∈ domain ↦ x ∈ P |
      ∃ j ∈ n, KP.succ0_sat_l(i, j) ∧ rd_entry0_sat_l(j, x, d)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  case total =>
    intro i hi
    obtain_dep ⟨j, hj, hs⟩ := (hdomain' i).mp hi
    obtain_dep ⟨x, _, row⟩ := (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) params).2.2 j hj
    refine ⟨x, j, hj, ?_, row⟩
    simpa only [KP.succ0_sat_l (ZFC.models_zf_l V).1] using hs
  case unique =>
    intro i _ x y hx hy
    obtain_dep ⟨j, hj, hs, rowx⟩ := hx
    obtain_dep ⟨k, hk, ht, rowy⟩ := hy
    have hs' : M.SuccessorOf i j := by simpa only [KP.succ0_sat_l (ZFC.models_zf_l V).1] using hs
    have ht' : M.SuccessorOf i k := by simpa only [KP.succ0_sat_l (ZFC.models_zf_l V).1] using ht
    have hjk : j = k := Structure.SuccessorOf.predecessor_eq (ZFC.models_zf_l V).1
      (hω.members_areOrdinals (ZF.modelsKP (ZFC.models_zf_l V)) j ((hω.isOrdinal (ZF.modelsKP (ZFC.models_zf_l V))).transitive n hn j hj)) hs' ht'
    subst k
    exact (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) params).1.2 j x y rowx rowy
  case bound =>
    intro i x _ hx
    obtain_dep ⟨j, hj, hs, row⟩ := hx
    exact (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) params).output_mem_of_pairMember row
  refine ⟨domain, shifted, hdomain', fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hshifted, ?_⟩
  intro i x
  constructor
  · intro row
    obtain_dep ⟨_, j, hj, hs, hrow⟩ := (hrows i x).mp row
    exact ⟨j, hj, by simpa only [KP.succ0_sat_l (ZFC.models_zf_l V).1] using hs, hrow⟩
  · rintro ⟨j, hj, hs, hrow⟩
    refine (hrows i x).mpr ⟨(hdomain' i).mpr ⟨j, hj, hs⟩, ?_⟩
    exact ⟨j, hj, by simpa only [KP.succ0_sat_l (ZFC.models_zf_l V).1] using hs, hrow⟩

/-- 在自然数后继上构造项参数图：空集坐标写候选输入，其余坐标读原参数图的真后继。 -/
theoremₛ js_gap_term_parameter_successor_graph_l
    {ω n P d B zero a : M.Domain} (hω : M.IsOmega ω)
    (hn : M.mem n ω) (hz : Num_d 0 zero) (params : Fn0_d n P d)
    (values : ∀ i x, Rd_entry_d i x d → M.mem x B)
    (ha : M.mem a B) :
    ∃ length graph, M.mem length ω ∧ M.SuccessorOf length n ∧
      Fn0_d length B graph ∧
      ∀ i x, Rd_entry_d i x graph ↔
        (i = zero ∧ x = a) ∨
          ∃ j, M.mem j n ∧ M.SuccessorOf i j ∧ Rd_entry_d j x d := by
  obtain_dep ⟨length, hlength, hlengthω⟩ := hω.1.2 n hn
  obtain_dep ⟨shiftDomain, shiftedGraph, hShiftDomain, hShiftFn, hShiftRows⟩ :=
    js_gap_parameter_successor_shift_l V hω hn params
  have ext : Extensional M := (ZFC.models_zf_l V).1
  obtainₛ graph, hgraph, hrows :=
    ⟪i ∈ length ↦ x ∈ B |
      (i = zero ∧ x = a) ∨ rd_entry0_sat_l(i, x, shiftedGraph)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  case total =>
    intro i hi
    rcases js_gap_nat_successor_cases_l V hω hn hlength hz hi with hiz | ⟨j, hj, hs⟩
    · subst i
      exact ⟨a, Or.inl ⟨rfl, rfl⟩⟩
    · obtain_dep ⟨x, _, row⟩ := (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) params).2.2 j hj
      have hshift : Rd_entry_d i x shiftedGraph := (hShiftRows i x).mpr ⟨j, hj, hs, row⟩
      exact ⟨x, Or.inr hshift⟩
  case unique =>
    intro i _ x y hx hy
    rcases hx with ⟨hiz, rfl⟩ | hxShift <;>
      rcases hy with ⟨hiz', rfl⟩ | hyShift
    · rfl
    · obtain_dep ⟨k, _, hs⟩ := (hShiftDomain i).mp
        ((fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hShiftFn).input_mem_of_pairMember hyShift)
      have hkzero : M.mem k zero := hiz ▸ hs.predecessor_mem
      exact (hz k hkzero).elim
    · obtain_dep ⟨j, _, hs⟩ := (hShiftDomain i).mp
        ((fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hShiftFn).input_mem_of_pairMember hxShift)
      have hjzero : M.mem j zero := hiz' ▸ hs.predecessor_mem
      exact (hz j hjzero).elim
    · exact (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hShiftFn).1.2 i x y hxShift hyShift
  case bound =>
    intro i x _ hx
    rcases hx with ⟨_, rfl⟩ | hxShift
    · exact ha
    · obtain_dep ⟨j, hj, hs, row⟩ := (hShiftRows i x).mp hxShift
      exact values j x row
  refine ⟨length, graph, hlengthω, hlength, fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hgraph, ?_⟩
  intro i x
  have hmem : ((i = zero ∧ x = a) ∨
      ∃ j, M.mem j n ∧ M.SuccessorOf i j ∧ Rd_entry_d j x d) → M.mem i length := by
    rintro (⟨rfl, _⟩ | ⟨j, hj, hs, _⟩)
    · exact js_gap_zero_mem_nat_successor_l V hω hn hlength hz
    · exact js_gap_nat_successor_mem_successor_l V hω hn hlength hj hs
  constructor
  · intro row
    obtain_dep ⟨_, hrow⟩ := (hrows i x).mp row
    rcases hrow with ⟨hiz, hxa⟩ | hxShift
    · exact Or.inl ⟨hiz, hxa⟩
    · obtain_dep ⟨j, hj, hs, hrow⟩ := (hShiftRows i x).mp hxShift
      exact Or.inr ⟨j, hj, hs, hrow⟩
  · intro hrow
    refine (hrows i x).mpr ⟨hmem hrow, ?_⟩
    rcases hrow with ⟨hiz, hxa⟩ | ⟨j, hj, hs, hrow⟩
    · exact Or.inl ⟨hiz, hxa⟩
    · exact Or.inr ((hShiftRows i x).mpr ⟨j, hj, hs, hrow⟩)

end ShiftConstruction

private theoremₛ js_gap_finite_parameter_read_witness
    {n P d : M.Domain} (params : Fn0_d n P d) (i : M.Domain) :
    ∃ x : M.Domain, M.mem i n → M.mem x P ∧ Rd_entry_d i x d := by
  classical
  by_cases hi : M.mem i n
  · obtain_dep ⟨x, hx, row⟩ := params.2.1 i hi
    exact ⟨x, fun _ => ⟨hx, row⟩⟩
  · obtain ⟨x⟩ := M.nonempty
    exact ⟨x, fun hi' => (hi hi').elim⟩

/-- 从实际内部有限参数函数码读取一个坐标的值。 -/
noncomputable def js_gap_finite_parameter_read
    {n P d : M.Domain} (params : Fn0_d n P d) (i : M.Domain) : M.Domain :=
  Classical.choose (js_gap_finite_parameter_read_witness params i)

/-- 读取值保留原码的目标归属和实际图行。 -/
theoremₛ js_gap_finite_parameter_read_spec
    {n P d : M.Domain} (params : Fn0_d n P d) {i : M.Domain} (hi : M.mem i n) :
    M.mem (js_gap_finite_parameter_read params i) P ∧
      Rd_entry_d i (js_gap_finite_parameter_read params i) d :=
  Classical.choose_spec (js_gap_finite_parameter_read_witness params i) hi

/-- 第 53 轮矩阵中除移位图外的全部数据；参数值由实际函数码读取。 -/
structure Js_gap_finite_parameter_term_matrix_d
    (ω source X R T term P n d : M.Domain) (hM : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R) : Type u where
  nω : M.mem n ω
  params : Fn0_d n P d
  valuesX : ∀ i x, Rd_entry_d i x d → M.mem x X
  arity : Nat
  coords : Fin arity → M.Domain
  coordsMem : ∀ j, M.mem (coords j) n
  shifted : Fin arity → M.Domain
  shiftedSucc : ∀ j, M.SuccessorOf (shifted j) (coords j)
  formula : Formula 1 (arity + 2)
  closed : formula.FreeClosed
  zero : M.Domain
  zeroEmpty : ∀ x, ¬ M.mem x zero
  termMem : M.mem term T
  code : M.Domain
  outputIndex : M.Domain
  outputω : M.mem outputIndex ω
  zeroFresh : zero ≠ outputIndex
  paramFresh : ∀ j, shifted j ≠ outputIndex
  label : KPair_d M term code outputIndex
  compiled : ∃ len F root, Sformula_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω code len F root ∧
    Scompile_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω len F root (Fin.cases outputIndex (Fin.cases zero shifted)) formula
  total : ∀ x (hx : M.mem x X), ∃ y, ∃ hy : M.mem y X,
    Definitional.Semantics.satisfies Semantics.interpretation
      (js_gap_term_source_env V hM
        (fun j => js_gap_finite_parameter_read params (coords j))
        (fun j => valuesX (coords j) (js_gap_finite_parameter_read params (coords j))
          (js_gap_finite_parameter_read_spec params (coordsMem j)).2) x y hx hy) formula
  unique : ∀ x y z (hx : M.mem x X) (hy : M.mem y X) (hz : M.mem z X),
    Definitional.Semantics.satisfies Semantics.interpretation
      (js_gap_term_source_env V hM
        (fun j => js_gap_finite_parameter_read params (coords j))
        (fun j => valuesX (coords j) (js_gap_finite_parameter_read params (coords j))
          (js_gap_finite_parameter_read_spec params (coordsMem j)).2) x y hx hy) formula →
    Definitional.Semantics.satisfies Semantics.interpretation
      (js_gap_term_source_env V hM
        (fun j => js_gap_finite_parameter_read params (coords j))
        (fun j => valuesX (coords j) (js_gap_finite_parameter_read params (coords j))
          (js_gap_finite_parameter_read_spec params (coordsMem j)).2) x z hx hz) formula → y = z

/-- 从实际内部有限参数图构造第 53 轮矩阵，不把移位图或图行作为额外前提。 -/
theoremₛ js_gap_finite_parameter_term_matrix_l
    {ω source X R T term P n d : M.Domain} (hω : M.IsOmega ω)
    (sourceModel : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (data : Js_gap_finite_parameter_term_matrix_d V ω source X R T term P n d sourceModel) :
    Nonempty (Js_gap_functional_term_matrix_d V ω source X R T term d sourceModel) := by
  classical
  obtain_dep ⟨length, hlength, hlengthω⟩ := hω.1.2 n data.nω
  have hz : Num_d 0 data.zero := by
    obtain_dep ⟨zero, hzero⟩ := num_exists_l (ZF.modelsKP (ZFC.models_zf_l V)) 0
    have hzeroEq : data.zero = zero := (ZFC.models_zf_l V).1.eq_of_same_members data.zero zero
      (fun x => ⟨fun hx => (data.zeroEmpty x hx).elim, fun hx => (hzero x hx).elim⟩)
    rw [hzeroEq]
    exact hzero
  have hgraphs : ∀ x : M.Domain, ∃ graph : M.Domain, M.mem x X →
      (Fn0_d length X graph ∧ ∀ i z, Rd_entry_d i z graph ↔
        (i = data.zero ∧ z = x) ∨
          ∃ j, M.mem j n ∧ M.SuccessorOf i j ∧ Rd_entry_d j z d) := by
    intro x
    by_cases hx : M.mem x X
    · obtain_dep ⟨graphLength, graph, _, hgraphLength, hgraph, hrows⟩ :=
        js_gap_term_parameter_successor_graph_l V hω data.nω hz data.params data.valuesX hx
      have hlengthEq : length = graphLength := Structure.SuccessorOf.eq (ZFC.models_zf_l V).1 hlength hgraphLength
      subst graphLength
      exact ⟨graph, fun _ => ⟨hgraph, hrows⟩⟩
    · exact ⟨data.zero, fun hx' => (hx hx').elim⟩
  obtain_dep ⟨graph, hgraph⟩ := Classical.axiomOfChoice hgraphs
  let q : Fin data.arity → M.Domain := fun j =>
    js_gap_finite_parameter_read data.params (data.coords j)
  have hq : ∀ j, M.mem (q j) X := fun j =>
    data.valuesX (data.coords j) (q j)
      (js_gap_finite_parameter_read_spec data.params (data.coordsMem j)).2
  have hparamRow : ∀ j, Rd_entry_d (data.coords j) (q j) d := fun j =>
    (js_gap_finite_parameter_read_spec data.params (data.coordsMem j)).2
  refine ⟨{
    arity := data.arity
    q := q
    hq := hq
    coords := data.coords
    shifted := data.shifted
    shiftedSucc := data.shiftedSucc
    paramRow := hparamRow
    formula := data.formula
    closed := data.closed
    length := length
    zero := data.zero
    lengthω := hlengthω
    zeroEmpty := data.zeroEmpty
    graph := graph
    graphFn := fun x hx => fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) (hgraph x hx).1
    graphRows := by
      intro x hx i z
      constructor
      · intro row
        rcases ((hgraph x hx).2 i z).mp row with result | ⟨j, _, hs, hrow⟩
        · exact Or.inl result
        · exact Or.inr ⟨j, hs, hrow⟩
      · rintro (result | ⟨j, hs, hrow⟩)
        · exact ((hgraph x hx).2 i z).mpr (Or.inl result)
        · have hj := (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) data.params).input_mem_of_pairMember hrow
          exact ((hgraph x hx).2 i z).mpr (Or.inr ⟨j, hj, hs, hrow⟩)
    termMem := data.termMem
    code := data.code
    outputIndex := data.outputIndex
    outputω := data.outputω
    zeroFresh := data.zeroFresh
    paramFresh := data.paramFresh
    label := data.label
    compiled := data.compiled
    total := data.total
    unique := data.unique }⟩

/-- 旧壳赋值可建立在已构造的后继参数图上；下界、上界仍按原布局追加。 -/
theoremₛ js_gap_finite_parameter_shifted_old_hull_layout_l
    {ω n P J d lower upper : M.Domain}
    (hω : M.IsOmega ω) (hn : M.mem n ω) (params : Fn0_d n P d)
    (valuesJ : ∀ i x, Rd_entry_d i x d → M.mem x J)
    (hLowerJ : M.mem lower J) (hUpperJ : M.mem upper J) :
    ∃ length base zero s bound index f,
      Num_d 0 zero ∧ M.SuccessorOf length n ∧ M.mem length ω ∧ Fn0_d length J base ∧
      (∀ i x, Rd_entry_d i x base ↔
        (i = zero ∧ x = lower) ∨
          ∃ j, M.mem j n ∧ M.SuccessorOf i j ∧ Rd_entry_d j x d) ∧
      Js_gap_formula_params_d length base lower upper s bound ∧
      Fn0_d bound J s ∧ M.mem bound index ∧ M.mem index ω ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) f ω J ∧ Senv_agree_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) bound s f := by
  obtain_dep ⟨zero, hzero⟩ := num_exists_l (ZF.modelsKP (ZFC.models_zf_l V)) 0
  obtain_dep ⟨length, base, hlengthω, hlength, hbase, hrows⟩ :=
    js_gap_term_parameter_successor_graph_l V hω hn hzero params valuesJ hLowerJ
  obtain_dep ⟨s, bound, index, f, layout, hs, indexFresh, indexω, hf, agree⟩ :=
    js_gap_formula_assignment_l V hω hlengthω hbase
      (fun i x row => (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hbase).output_mem_of_pairMember row)
      hLowerJ hUpperJ
  exact ⟨length, base, zero, s, bound, index, f, hzero, hlength, hlengthω, hbase, hrows,
    layout, hs, indexFresh, indexω, hf, agree⟩

/-- 后继参数布局的实际消费者：在旧壳中保留下界成员见证。 -/
theoremₛ js_gap_finite_parameter_shifted_lower_witness_of_tv_l
    {ω source X R C J n P d lower upper c : M.Domain}
    (hω : M.IsOmega ω)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (codes : Scode_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω C)
    (tv : Stv_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X C J)
    (hullSubset : M.MemberSubset J X)
    (hn : M.mem n ω) (params : Fn0_d n P d)
    (valuesJ : ∀ i x, Rd_entry_d i x d → M.mem x J)
    (hLowerJ : M.mem lower J) (hUpperJ : M.mem upper J)
    (hcX : M.mem c X) (hcLower : M.mem c lower) :
    ∃ e, M.mem e J ∧ M.mem e lower := by
  obtain_dep ⟨_, _, _, _, _, _, f,
    _, _, hlengthω, _, _, layout, _, indexFresh, indexω, hf, agree⟩ :=
    js_gap_finite_parameter_shifted_old_hull_layout_l V hω hn params valuesJ hLowerJ hUpperJ
  exact js_gap_parameterized_lower_witness_of_tv_l V hω sourceModel codes tv hullSubset
    hlengthω layout indexFresh indexω f agree hf hcX hcLower

/-- 有限参数矩阵直接供给原有复合项公式码接口，消去移位图存在性和图行前提。 -/
theoremₛ js_gap_finite_parameter_term_output_code_l
    {ω source X R u C S T₀ D₀ K T term P n d lower upper J : M.Domain}
    (hω : M.IsOmega ω) (sourceModel : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X u C S T₀ D₀ K)
    (data : Js_gap_finite_parameter_term_matrix_d V ω source X R T₀ term P n d sourceModel)
    (termMem : M.mem term T) (hullSubset : M.MemberSubset J X) :
    Js_gap_term_output_code_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X C J T K term P d lower upper := by
  obtain ⟨matrix⟩ := js_gap_finite_parameter_term_matrix_l V hω sourceModel data
  exact js_gap_functional_term_output_code_l V hω sourceModel skolem matrix termMem hullSubset

/-- 有限参数矩阵的完整旧壳 Tarski–Vaught 消费者。 -/
theoremₛ js_gap_finite_parameter_term_witness_of_tv_l
    {ω Ω source X R u C S T₀ D₀ K₀ T K ν A n c d term lower upper J : M.Domain}
    (hω : M.IsOmega ω) (hΩ : M.IsOrdinal Ω)
    (ΩX : M.MemberSubset Ω X) (νΩ : M.mem ν Ω)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X u C S T₀ D₀ K₀)
    (data : Js_gap_finite_parameter_term_matrix_d V ω source X R T₀ term A n d sourceModel.1)
    (termMem : M.mem term T)
    (tv : Stv_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X C J)
    (rows : ∀ p y, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p y K₀ → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p y K)
    (hullSubset : M.MemberSubset J X)
    (hcν : M.mem c ν) (termAt : Js_gap_term_value_d V ω T K₀ term c d ν)
    (hLowerν : M.mem lower ν) (hcLower : M.mem c lower) (hνUpper : M.mem ν upper)
    (hLowerJ : M.mem lower J) (hUpperJ : M.mem upper J)
    (paramsJ : ∀ i x, Rd_entry_d i x d → M.mem x J) :
    ∃ e y, M.mem e J ∧ M.mem e lower ∧ M.mem lower y ∧ M.mem y upper ∧
      Js_gap_term_value_d V ω T K term e d y := by
  have code := js_gap_finite_parameter_term_output_code_l V (J := J)
    (lower := lower) (upper := upper)
    hω sourceModel.1 skolem data termMem hullSubset
  exact js_gap_composite_skolem_witness_of_tv_l V (D := D₀) hω hΩ ΩX νΩ sourceModel skolem tv rows
    hullSubset code hcν ⟨n, data.nω, data.params⟩ termAt
    hLowerν hcLower hνUpper hLowerJ hUpperJ paramsJ

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

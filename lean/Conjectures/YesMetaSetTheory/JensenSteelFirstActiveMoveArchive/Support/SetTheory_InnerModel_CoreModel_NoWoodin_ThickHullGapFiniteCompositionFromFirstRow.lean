import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroCriticalCoordinate.Support.ComparisonSupport_ThickHullGapFiniteParameterShift
import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullGapSuccessorClosure

/-! # 4.31 首见输出的两层有限依赖

在原有限闭包链上，回溯首见输出零坐标上的一个新值。保留原选择图的两条行及其
原公式读法，并把外层其余坐标移回有限参数图。若内层的全部参数也在原厚种子，
两次真实图求值便把首见输出送入原厚种子的壳。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

/-- 原种子的内部闭包链与链上首见输出的实际图行。 -/
structure Js_gap_first_finite_output_trace_d
    (Jp : kpair_convention_l.Interpretation M)
    (ω X T K seed hull value : M.Domain) : Type u where
  stageSpace : M.Domain
  trace : M.Domain
  stage : M.Domain
  previous : M.Domain
  currentSet : M.Domain
  previousSet : M.Domain
  arity : M.Domain
  args : M.Domain
  label : M.Domain
  code : M.Domain
  power : M.IsPowerSetOf stageSpace X
  chain : M.IsSetFunctionFromTo Jp trace ω stageSpace
  base : ∀ z, (∀ x, ¬ M.mem x z) → M.PairMember Jp z seed trace
  step : ∀ j i P B, M.SuccessorOf i j → M.PairMember Jp j P trace →
    M.PairMember Jp i B trace → Fc_step_d Jp ω T K P B
  union : Cc_union_d Jp trace hull
  successor : M.SuccessorOf stage previous
  currentRow : M.PairMember Jp stage currentSet trace
  previousRow : M.PairMember Jp previous previousSet trace
  currentMem : M.mem value currentSet
  first : ∀ j P, M.mem j stage → M.PairMember Jp j P trace → ¬ M.mem value P
  arityω : M.mem arity ω
  argsFunction : M.IsSetFunctionFromTo Jp args arity previousSet
  labelMem : M.mem label T
  pair : KPair_d M code label args
  output : M.PairMember Jp code value K

private theoremₛ js_gap_first_finite_output_trace_l
    {ω X T D K seed hull value : M.Domain}
    (hω : M.IsOmega ω) (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K D X)
    (hullRel : Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K seed hull) (hValue : M.mem value hull)
    (hNotSeed : ¬ M.mem value seed) :
    Nonempty (Js_gap_first_finite_output_trace_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K seed hull value) := by
  classical
  obtain_dep ⟨space, trace, actual, power, traceFn, traceZero, traceStep, traceUnion, actualHull⟩ :=
    ZF.fc_hull_chain_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω (T := T) graph (fun x hx => hullRel.2.1 x (hullRel.1 x hx))
  have same := fc_hull_unique_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V).1 actualHull hullRel
  subst actual
  obtainₛ stages, read := ⟪i ∈ ω | ∃ B, rd_entry0_sat_l(i, B, trace) ∧ value ∈ B⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  have inhabited : ∃ i, M.mem i stages := by
    obtain_dep ⟨i, B, row, hB⟩ := (traceUnion value).mp hValue
    exact ⟨i, (read i).mpr ⟨traceFn.input_mem_of_pairMember row, B, row, hB⟩⟩
  obtain_dep ⟨i, hStage, least⟩ := KP.mem_minimal_exists_d (ZF.modelsKP (ZFC.models_zf_l V)) inhabited
  obtain_dep ⟨hi, B, iB, hB⟩ := (read i).mp hStage
  have first j P (hj : M.mem j i) (jP : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) j P trace) :
      ¬ M.mem value P := fun hP =>
    least j ((read j).mpr ⟨traceFn.input_mem_of_pairMember jP, P, jP, hP⟩) hj
  have iNonempty : ∃ j, M.mem j i := by
    apply Classical.byContradiction
    intro empty
    have none : ∀ x, ¬ M.mem x i := fun x hx => empty ⟨x, hx⟩
    have sameB := traceFn.1.2 i B seed iB (traceZero i none)
    exact hNotSeed (sameB ▸ hB)
  obtain_dep ⟨j, hj, succ⟩ := hω.exists_predecessor_of_mem_of_nonempty (ZFC.models_zf_l V) hi iNonempty
  obtain_dep ⟨P, _, jP⟩ := traceFn.2.2 j hj
  obtain_dep ⟨n, s, t, p, hn, hs, ht, hp, row⟩ :=
    ((traceStep j i P B succ jP iB value).mp hB).resolve_left
      (first j P succ.predecessor_mem jP)
  exact ⟨⟨space, trace, i, j, B, P, n, s, t, p, power, traceFn, traceZero,
    traceStep, traceUnion, succ, iB, jP, hB, first, hn, hs, ht, hp, row⟩⟩

/-- The actual outer arguments are recovered by inserting the head at zero and
taking a successor on every tail coordinate. -/
private theoremₛ js_gap_composite_outer_tail_l
    {ω A P n s zero middle : M.Domain}
    (hω : M.IsOmega ω) (hn : M.mem n ω) (hz : Num_d 0 zero)
    (hs : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) s n P)
    (head : Rd_entry_d zero middle s)
    (tail : ∀ i x, i ≠ zero → Rd_entry_d i x s → M.mem x A) :
    ∃ k d, M.mem k ω ∧ M.SuccessorOf n k ∧ Fn0_d k A d ∧
      ∀ i x, Rd_entry_d i x s ↔ (i = zero ∧ x = middle) ∨
        ∃ j, M.mem j k ∧ M.SuccessorOf i j ∧ Rd_entry_d j x d := by
  classical
  obtain_dep ⟨k, hk, hnk⟩ := hω.exists_predecessor_of_mem_of_nonempty (ZFC.models_zf_l V) hn
    ⟨zero, hs.input_mem_of_pairMember head⟩
  have ext : Extensional M := (ZFC.models_zf_l V).1
  obtainₛ d, fd, readD :=
    ⟪j ∈ k ↦ x ∈ A | ∃ i, KP.succ0_sat_l(i, j) ∧ rd_entry0_sat_l(i, x, s)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  case total =>
    intro j hj
    obtain_dep ⟨i, hij, _⟩ := hω.1.2 j ((hω.isOrdinal (ZF.modelsKP (ZFC.models_zf_l V))).transitive k hk j hj)
    have hi := js_gap_nat_successor_mem_successor_l V hω hk hnk hj hij
    obtain_dep ⟨x, _, row⟩ := hs.2.2 i hi
    exact ⟨x, i, hij, row⟩
  case unique =>
    intro j _ x y hx hy
    obtain_dep ⟨i, hi, ix⟩ := hx
    obtain_dep ⟨i', hi', iy⟩ := hy
    have same := Structure.SuccessorOf.eq (ZFC.models_zf_l V).1 hi hi'
    exact hs.1.2 i x y ix (same.symm ▸ iy)
  case bound =>
    intro j x _ h
    obtain_dep ⟨i, hi, ix⟩ := h
    have succ : M.SuccessorOf i j := hi
    exact tail i x (fun eq => hz j (eq ▸ succ.predecessor_mem)) ix
  refine ⟨k, d, hk, hnk, fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l V)) fd, ?_⟩
  intro i x
  constructor
  · intro ix
    rcases js_gap_nat_successor_cases_l V hω hk hnk hz
        (hs.input_mem_of_pairMember ix) with rfl | ⟨j, hj, hij⟩
    · exact Or.inl ⟨rfl, hs.1.2 i x middle ix head⟩
    · exact Or.inr ⟨j, hj, hij, (readD j x).mpr ⟨hj, i, hij, ix⟩⟩
  · rintro (⟨rfl, rfl⟩ | ⟨j, _, hij, jd⟩)
    · exact head
    · obtain_dep ⟨_, i', hij', ix⟩ := (readD j x).mp jd
      have same := Structure.SuccessorOf.eq (ZFC.models_zf_l V).1 hij' hij
      exact same ▸ ix

/-- 在原图行所给的有限赋值上，按原公式码和输出坐标读回真见证。 -/
def Js_gap_selected_source_formula_d
    (Jp : kpair_convention_l.Interpretation M)
    (ω source point C label n args value : M.Domain) : Prop :=
  ∃ a i f g, M.mem a C ∧ M.mem i ω ∧ KPair_d M label a i ∧
    Senv_fill_d Jp ω point n args f ∧ Senv_update_d Jp f i value g ∧
    Satisfies_d Jp ω source a g

private theoremₛ js_gap_selected_source_formula_l
    {ω source X point C S T D K label n args code value : M.Domain}
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C S T D K)
    (hn : M.mem n ω) (hs : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) args n X) (ht : M.mem label T)
    (hp : KPair_d M code label args) (row : Rd_entry_d code value K)
    (nePoint : value ≠ point) :
    Js_gap_selected_source_formula_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source point C label n args value := by
  obtain_dep ⟨a, ha, i, hi, haLabel⟩ := (skolem.labels label).mp ht
  obtain_dep ⟨b, j, label', args', haLabel', hp', selected⟩ := skolem.select code value row
  obtain ⟨sameLabel, sameArgs⟩ := kpair_injective_l M hp hp'
  subst label'
  subst args'
  obtain ⟨sameCode, sameIndex⟩ := kpair_injective_l M haLabel haLabel'
  subst b
  subst j
  have hvX := skolem.graph.output_mem_of_pairMember row
  obtain_dep ⟨f, hf, hfX⟩ := senv_fill_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) (ω := ω) hs skolem.point
  obtain_dep ⟨g, hg, _⟩ := senv_update_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hfX hi hvX
  refine ⟨a, i, f, g, ha, hi, haLabel, hf, hg, ?_⟩
  exact (ssk_wit_decode_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V).1 hn hs hf hg).mp
    (selected.resolve_right (fun absent => nePoint absent.2))

/-- An internally finite two-layer dependency through a head which is new at the
previous step. The stored tail is on its own predecessor coordinates in `A`. -/
structure Js_gap_two_layer_finite_rows_d
    (Jp : kpair_convention_l.Interpretation M)
    {ω X T K seed hull value : M.Domain}
    (first : Js_gap_first_finite_output_trace_d Jp ω X T K seed hull value)
    (source point C A earlier zero middle : M.Domain) : Type u where
  tailLength : M.Domain
  tailGraph : M.Domain
  innerLength : M.Domain
  innerArgs : M.Domain
  innerLabel : M.Domain
  innerCode : M.Domain
  tailω : M.mem tailLength ω
  tailSucc : M.SuccessorOf first.arity tailLength
  tailFunction : Fn0_d tailLength A tailGraph
  outerRows : ∀ i x, M.PairMember Jp i x first.args ↔
    (i = zero ∧ x = middle) ∨
      ∃ j, M.mem j tailLength ∧ M.SuccessorOf i j ∧ M.PairMember Jp j x tailGraph
  innerω : M.mem innerLength ω
  innerFunction : M.IsSetFunctionFromTo Jp innerArgs innerLength earlier
  innerLabelMem : M.mem innerLabel T
  innerPair : KPair_d M innerCode innerLabel innerArgs
  innerOutput : M.PairMember Jp innerCode middle K
  innerRead : Js_gap_selected_source_formula_d Jp ω source point C
    innerLabel innerLength innerArgs middle
  outerRead : Js_gap_selected_source_formula_d Jp ω source point C
    first.label first.arity first.args value

private theoremₛ js_gap_first_finite_output_two_layer_l
    {ω X T K seed hull value source point C S D A k earlier zero middle : M.Domain}
    (hω : M.IsOmega ω) (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C S T D K)
    (first : Js_gap_first_finite_output_trace_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K seed hull value)
    (previousSucc : M.SuccessorOf first.previous k)
    (earlierRow : Rd_entry_d k earlier first.trace)
    (hz : Num_d 0 zero) (head : Rd_entry_d zero middle first.args)
    (middleNew : ¬ M.mem middle earlier)
    (middleNePoint : middle ≠ point) (valueNePoint : value ≠ point)
    (tail : ∀ i x, i ≠ zero → Rd_entry_d i x first.args → M.mem x A) :
    Nonempty (Js_gap_two_layer_finite_rows_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) first source point C A earlier zero middle) := by
  have middlePrevious := first.argsFunction.output_mem_of_pairMember head
  have previousStep := first.step k first.previous earlier first.previousSet
    previousSucc earlierRow first.previousRow
  obtain_dep ⟨m, r, t, q, hm, hr, ht, hq, innerRow⟩ :=
    ((previousStep middle).mp middlePrevious).resolve_left middleNew
  obtain_dep ⟨n, d, hn, hSucc, hd, outerRows⟩ :=
    js_gap_composite_outer_tail_l V hω first.arityω hz first.argsFunction head tail
  have earlierX := (first.power earlier).mp (first.chain.output_mem_of_pairMember earlierRow)
  have previousX := (first.power first.previousSet).mp
    (first.chain.output_mem_of_pairMember first.previousRow)
  have innerRead := js_gap_selected_source_formula_l V skolem hm
    (hr.mono_target_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) earlierX) ht hq innerRow middleNePoint
  have outerRead := js_gap_selected_source_formula_l V skolem first.arityω
    (first.argsFunction.mono_target_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) previousX) first.labelMem first.pair first.output valueNePoint
  exact ⟨⟨n, d, m, r, t, q, hn, hSucc, hd, outerRows, hm, hr, ht, hq, innerRow,
    innerRead, outerRead⟩⟩

/-- Replaying the two original rows inside the hull of `A` restores the same
outer argument graph after successor renaming and reads the same output in `K`. -/
private theoremₛ js_gap_two_layer_finite_rows_mem_hull_l
    {ω X T K seed hull value source point C A earlier zero middle J : M.Domain}
    (hω : M.IsOmega ω) (hz : Num_d 0 zero)
    (first : Js_gap_first_finite_output_trace_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K seed hull value)
    (rows : Js_gap_two_layer_finite_rows_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) first source point C A earlier zero middle)
    (hullA : Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K A J)
    (innerLeaves : ∀ i x, Rd_entry_d i x rows.innerArgs → M.mem x A) :
    M.mem value J := by
  have innerFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) rows.innerArgs rows.innerLength J := by
    refine ⟨rows.innerFunction.1, rows.innerFunction.2.1, fun i hi => ?_⟩
    obtain_dep ⟨x, _, ix⟩ := rows.innerFunction.2.2 i hi
    exact ⟨x, hullA.1 x (innerLeaves i x ix), ix⟩
  have middleJ := hullA.2.2.1 middle ⟨rows.innerLength, rows.innerArgs, rows.innerLabel,
    rows.innerCode, rows.innerω, innerFn, rows.innerLabelMem, rows.innerPair, rows.innerOutput⟩
  obtain_dep ⟨length, args, _, hlength, hargs, read⟩ :=
    js_gap_term_parameter_successor_graph_l V hω rows.tailω hz rows.tailFunction
      (fun _ _ ix => js_finite_params_values_mem_hull_l V hullA rows.tailFunction
        (fun _ hx => hx) ix) middleJ
  have lengthEq : length = first.arity := Structure.SuccessorOf.eq (ZFC.models_zf_l V).1 hlength rows.tailSucc
  have argsEq : args = first.args :=
    (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hargs).1.1.eq_of_pairMember_iff (ZFC.models_zf_l V).1 first.argsFunction.1.1
      (fun i x => (read i x).trans (rows.outerRows i x).symm)
  have argsJ : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) first.args first.arity J := by
    simpa only [lengthEq, argsEq] using fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hargs
  exact hullA.2.2.1 value ⟨first.arity, first.args, first.label, first.code, first.arityω,
    argsJ, first.labelMem, first.pair, first.output⟩

/-- 在 Mitchell 闭点处，若首见输出的零坐标来自种子之后且其余外参在 `A` 中，
读取同一条链的再前层。若首参恰在前一层生成，其真实内层行至少有一个参数
在 `A` 之外。 -/
theoremₛ js_thick_gap_closure_point_first_two_layer_dependency_l
    {ω Ω δ τ X allowed T D K Q g length seedFamily hullFamily gapFamily
      G H B zero₀ b₀ source R point C S ν ν₁ A seed hull : M.Domain}
    (history : Js_thick_gap_history_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g length
      seedFamily hullFamily gapFamily G H B)
    (hω : M.IsOmega ω) (hΩ : M.IsOrdinal Ω) (hν : M.IsLimitOrdinal ν)
    (νΩ : M.mem ν Ω) (hν₁ : M.SuccessorOf ν₁ ν) (ν₁Length : M.mem ν₁ length)
    (zeroEmpty : ∀ x, ¬ M.mem x zero₀) (zeroRow : Rd_entry_d zero₀ b₀ B)
    (defBelowZeroGap : ∀ x, M.mem x Ω → M.mem x Q → M.mem x b₀)
    (closed : ∀ ξ b, M.mem ξ ν → Rd_entry_d ξ b B → M.mem b ν)
    (sourceModel : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C S T D K)
    (hA : Rd_entry_d ν₁ A G)
    (seedUnion : ∀ x, M.mem x seed ↔ M.mem x ν ∨ M.mem x A)
    (hullRel : Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K seed hull) (νHull : M.mem ν hull) :
    ∃ first : Js_gap_first_finite_output_trace_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K seed hull ν,
      ∀ zero middle, Num_d 0 zero →
        Rd_entry_d zero middle first.args → ¬ M.mem middle seed →
        (∀ i x, i ≠ zero → Rd_entry_d i x first.args → M.mem x A) →
        ∃ k earlier, M.mem k ω ∧ M.SuccessorOf first.previous k ∧
          Rd_entry_d k earlier first.trace ∧
          (M.mem middle earlier ∨
            ∃ rows : Js_gap_two_layer_finite_rows_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) first source point C A earlier zero middle,
              ∃ i x, Rd_entry_d i x rows.innerArgs ∧ ¬ M.mem x A) := by
  classical
  have νν₁ := hν₁.predecessor_mem
  have νLength := history.lengthOrdinal.transitive ν₁ ν₁Length ν νν₁
  obtain_dep ⟨J, _, hJ⟩ := history.hulls.2.1 ν₁ ν₁Length
  obtain_dep ⟨upper, _, hUpper⟩ := history.gaps.2.1 ν₁ ν₁Length
  have hullA := history.oldHulls ν₁ A J hA hJ
  have nextFirst := history.firstGaps ν₁ J upper hJ hUpper
  obtain_dep ⟨bν, _, hbν⟩ := history.gaps.2.1 ν νLength
  have bνUpper := history.increasing ν ν₁ bν upper νν₁ hbν hUpper
  have νUpper : M.mem ν upper := by
    rcases js_thick_gap_index_le_gap_l V history hΩ ν bν hbν with eq | lt
    · exact eq.symm ▸ bνUpper
    · exact (hΩ.mem nextFirst.1).transitive bν bνUpper ν lt
  have zeroν : M.mem zero₀ ν := by
    obtain_dep ⟨β, hβ⟩ := hν.2.1
    have oz : M.IsOrdinal zero₀ := Structure.IsOrdinal.of_no_members zeroEmpty
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l V)) oz (hν.1.mem hβ) with eq | lt | gt
    · exact eq ▸ hβ
    · exact hν.1.transitive β hβ zero₀ lt
    · exact (zeroEmpty β gt).elim
  have νNotJ : ¬ M.mem ν J := by
    intro inJ
    have νQ := js_gap_old_hull_below_mem_def_l V hΩ history hJ hUpper inJ νUpper
    have νb₀ := defBelowZeroGap ν νΩ νQ
    exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) ν (hν.1.transitive b₀ (closed zero₀ b₀ zeroν zeroRow) ν νb₀)
  have νNotSeed : ¬ M.mem ν seed := by
    intro inSeed
    rcases (seedUnion ν).mp inSeed with self | inA
    · exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) ν self
    · exact νNotJ (hullA.1 ν inA)
  obtain ⟨first⟩ :=
    js_gap_first_finite_output_trace_l V hω skolem.graph hullRel νHull νNotSeed
  refine ⟨first, ?_⟩
  intro zero middle hz head middleNotSeed tail
  have middlePrevious := first.argsFunction.output_mem_of_pairMember head
  have previousNonempty : ∃ k, M.mem k first.previous := by
    apply Classical.byContradiction
    intro empty
    have base := first.base first.previous (fun k hk => empty ⟨k, hk⟩)
    have same := first.chain.1.2 first.previous first.previousSet seed first.previousRow base
    exact middleNotSeed (same ▸ middlePrevious)
  obtain_dep ⟨k, hk, previousSucc⟩ := hω.exists_predecessor_of_mem_of_nonempty (ZFC.models_zf_l V)
    (first.chain.input_mem_of_pairMember first.previousRow) previousNonempty
  obtain_dep ⟨earlier, _, earlierRow⟩ := first.chain.2.2 k hk
  refine ⟨k, earlier, hk, previousSucc, earlierRow, ?_⟩
  by_cases middleEarlier : M.mem middle earlier
  · exact Or.inl middleEarlier
  right
  have pointJ := skolem.point_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω sourceModel hullA.2.2.1
  have middleNotJ : ¬ M.mem middle J := by
    intro middleJ
    have argsJ : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) first.args first.arity J := by
      refine ⟨first.argsFunction.1, first.argsFunction.2.1, fun i hi => ?_⟩
      obtain_dep ⟨x, _, ix⟩ := first.argsFunction.2.2 i hi
      refine ⟨x, ?_, ix⟩
      by_cases eq : i = zero
      · subst i
        have xEq := first.argsFunction.1.2 zero x middle ix head
        exact xEq.symm ▸ middleJ
      · exact hullA.1 x (tail i x eq ix)
    exact νNotJ (hullA.2.2.1 ν ⟨first.arity, first.args, first.label, first.code, first.arityω,
      argsJ, first.labelMem, first.pair, first.output⟩)
  obtain ⟨rows⟩ := js_gap_first_finite_output_two_layer_l V hω skolem first
    previousSucc earlierRow hz head middleEarlier
    (fun eq => middleNotJ (eq.symm ▸ pointJ)) (fun eq => νNotJ (eq.symm ▸ pointJ)) tail
  refine ⟨rows, ?_⟩
  apply Classical.byContradiction
  intro noOutside
  have innerLeaves (i x : M.Domain) (ix : Rd_entry_d i x rows.innerArgs) : M.mem x A := by
    apply Classical.byContradiction
    intro hx
    exact noOutside ⟨i, x, ix, hx⟩
  exact νNotJ (js_gap_two_layer_finite_rows_mem_hull_l V hω hz first rows hullA innerLeaves)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

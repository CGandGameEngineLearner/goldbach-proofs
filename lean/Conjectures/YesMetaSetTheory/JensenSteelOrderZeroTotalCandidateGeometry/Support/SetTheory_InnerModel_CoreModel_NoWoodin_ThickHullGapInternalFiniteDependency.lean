import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroNativeArchiveReadback.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullGapFiniteDependencyTree
import YesMetaZFC.SetTheory.Card.FiniteChoice
import YesMetaZFC.SetTheory.Card.FiniteFiber
import YesMetaZFC.SetTheory.DependentChoice

/-! # 4.31 Mitchell 闭点的内部有限依赖

节点按原闭包链的首次出现阶段编号。非种子节点携带原司寇伦图的键，
其两个坐标给出标签与原参数图。有限性由模型自己的自然数和单射见证。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

section Syntax

variable {𝒞 : OrderedPairConvention} (Jp : 𝒞.Interpretation M)

set_predicate Js_gap_internal_first_stage_d / js_gap_internal_first_stage_m (trace x stage)
    in M using Jp :=
  ⟪(∃ B, Formula.satisfies_orderedPairMem_iff(stage, B, trace) ∧ x ∈ B) ∧
    ∀ j ∈ stage, ∀ P, Formula.satisfies_orderedPairMem_iff(j, P, trace) → x ∉ P⟫

set_predicate Js_gap_internal_ranked_row_d / js_gap_internal_ranked_row_m
    (ω T K trace ranks x key) in M using Jp :=
  ⟪∃ stage prev P n args label,
    Formula.satisfies_orderedPairMem_iff(x, stage, ranks) ∧
    Formula.satisfies_isSuccessor_iff(stage, prev) ∧
    Formula.satisfies_orderedPairMem_iff(prev, P, trace) ∧
    n ∈ ω ∧ Formula.satisfies_isFunctionFromTo_iff(args, n, P) ∧ label ∈ T ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(key, label, args) ∧
    Formula.satisfies_orderedPairMem_iff(key, x, K) ∧
    ∀ i y, Formula.satisfies_orderedPairMem_iff(i, y, args) →
      ∃ j ∈ stage, Formula.satisfies_orderedPairMem_iff(y, j, ranks)⟫

set_predicate Js_gap_internal_argument_closed_d / js_gap_internal_argument_closed_m (rows E)
    in M using Jp :=
  ⟪∀ x ∈ E, ∀ key label args,
    Formula.satisfies_orderedPairMem_iff(x, key, rows) →
    OrderedPairConvention.Interpretation.satisfies_code_iff(key, label, args) →
    ∀ i y, Formula.satisfies_orderedPairMem_iff(i, y, args) → y ∈ E⟫

private set_predicate Js_gap_internal_support_d / js_gap_internal_support_m (ω hull rows E)
    in M using Jp :=
  ⟪finite_sat_l(ω, E) ∧ E ⊆ hull ∧ Js_gap_internal_argument_closed_d(rows, E)⟫

private set_predicate Js_gap_internal_argument_support_d / js_gap_internal_argument_support_m
    (ω hull rows args i E) in M using Jp :=
  ⟪Js_gap_internal_support_d(ω, hull, rows, E) ∧
    ∃ y, Formula.satisfies_orderedPairMem_iff(i, y, args) ∧ y ∈ E⟫

end Syntax

/-- 原阶段、原选行以及由根生成的内部有限节点集。 -/
structure Js_gap_internal_finite_dependency_d
    {𝒞 : OrderedPairConvention} (Jp : 𝒞.Interpretation M)
    (ω source X point T D K seed hull trace value nodes active ranks rows : M.Domain) :
    Prop where
  finite : Finite_d Jp ω nodes
  root : M.mem value nodes
  subsetHull : M.MemberSubset nodes hull
  activeSpec : ∀ x, M.mem x active ↔ M.mem x nodes ∧ ¬ M.mem x seed
  rankFunction : M.IsSetFunctionFromTo Jp ranks nodes ω
  first : ∀ x i, M.PairMember Jp x i ranks → Js_gap_internal_first_stage_d Jp trace x i
  rowFunction : M.IsSetFunctionFromTo Jp rows active D
  row : ∀ x key, M.PairMember Jp x key rows →
    Js_gap_internal_ranked_row_d Jp ω T K trace ranks x key ∧
    Ssk_choice_d Jp ω source X point key x
  generated : ∀ E, M.MemberSubset E nodes → M.mem value E →
    Js_gap_internal_argument_closed_d Jp rows E → M.MemberSubset nodes E

include V in
private theoremₛ js_gap_internal_stage_induction_l
    {ω bad : M.Domain} {good : M.Domain → Prop} (hω : M.IsOmega ω)
    (read : ∀ i, M.mem i bad ↔ M.mem i ω ∧ ¬ good i)
    (step : ∀ i, M.mem i ω → (∀ j, M.mem j i → good j) → good i) :
    ∀ i, M.mem i ω → good i := by
  intro i iω
  apply Classical.byContradiction
  intro badI
  obtain_dep ⟨j, badJ, least⟩ := KP.mem_minimal_exists_d (ZF.modelsKP (ZFC.models_zf_l V))
    ⟨i, (read i).mpr ⟨iω, badI⟩⟩
  obtain ⟨jω, notGood⟩ := (read j).mp badJ
  apply notGood
  apply step j jω
  intro k kj
  apply Classical.byContradiction
  intro badK
  have kω := (hω.isOrdinal (ZF.modelsKP (ZFC.models_zf_l V))).transitive j jω k kj
  exact least k ((read k).mpr ⟨kω, badK⟩) kj

include V in
private theoremₛ js_gap_internal_rank_graph_l
    {ω X T K seed hull space trace : M.Domain}
    (hω : M.IsOmega ω)
    (chain : Js_gap_dependency_chain_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K seed hull space trace) :
    ∃ ranks, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ranks hull ω ∧
      ∀ x i, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x i ranks → Js_gap_internal_first_stage_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) trace x i := by
  obtainₛ ranks, fn, read :=
    ⟪x ∈ hull ↦ i ∈ ω | Js_gap_internal_first_stage_d(trace, x, i)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  case total =>
    intro x xHull
    obtainₛ hitStages, hit :=
      ⟪i ∈ ω | ∃ B, Formula.satisfies_orderedPairMem_iff(i, B, trace) ∧ x ∈ B⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
    obtain_dep ⟨b, B, bB, xB⟩ := (chain.union x).mp xHull
    obtain_dep ⟨i, iHit, first⟩ := KP.mem_minimal_exists_d (ZF.modelsKP (ZFC.models_zf_l V))
      ⟨b, (hit b).mpr ⟨chain.graph.input_mem_of_pairMember bB, B, bB, xB⟩⟩
    refine ⟨i, ((hit i).mp iHit).2, ?_⟩
    intro j ji P jP xP
    exact first j ((hit j).mpr ⟨chain.graph.input_mem_of_pairMember jP, P, jP, xP⟩) ji
  case unique =>
    intro x _ i j firstI firstJ
    obtain_dep ⟨B, iB, xB⟩ := firstI.1
    obtain_dep ⟨P, jP, xP⟩ := firstJ.1
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l V))
        (hω.members_areOrdinals (ZF.modelsKP (ZFC.models_zf_l V)) i (chain.graph.input_mem_of_pairMember iB))
        (hω.members_areOrdinals (ZF.modelsKP (ZFC.models_zf_l V)) j (chain.graph.input_mem_of_pairMember jP)) with
      same | ij | ji
    · exact same
    · exact (firstJ.2 i ij B iB xB).elim
    · exact (firstI.2 j ji P jP xP).elim
  case bound =>
    intro x i _ firstI
    obtain_dep ⟨B, iB, _⟩ := firstI.1
    exact chain.graph.input_mem_of_pairMember iB
  exact ⟨ranks, fn, fun x i xi => ((read x i).mp xi).2⟩

include V in
private theoremₛ js_gap_internal_row_graph_l
    {ω source X point C S T D K seed hull space trace active ranks : M.Domain}
    (hω : M.IsOmega ω)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C S T D K)
    (chain : Js_gap_dependency_chain_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K seed hull space trace)
    (activeSpec : ∀ x, M.mem x active ↔ M.mem x hull ∧ ¬ M.mem x seed)
    (rankFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ranks hull ω)
    (rankRead : ∀ x i, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x i ranks → Js_gap_internal_first_stage_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) trace x i) :
    ∃ rows, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) rows active D ∧
      ∀ x key, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x key rows →
        Js_gap_internal_ranked_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω T K trace ranks x key := by
  let φ : BinarySchema 5 := { code := closedₛ (
    js_gap_internal_ranked_row_m (𝒞 := kpair_convention_l)
      (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest) }
  let ρ : Env M 5 :=
    ((((⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push T).push K).push trace).push ranks
  have sat x key : φ.denote ρ x key ↔
      Js_gap_internal_ranked_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω T K trace ranks x key :=
    readₛ js_gap_internal_ranked_row_sat_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V).1 ..
  obtain_dep ⟨rows, rowFn, read⟩ :=
    ZFC.uniformize_formula_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) V φ ρ (X := active) (Y := D) (by
      intro x hx
      obtain ⟨xHull, xNotSeed⟩ := (activeSpec x).mp hx
      obtain_dep ⟨stage, stageω, xRank⟩ := rankFn.2.2 x xHull
      have first := rankRead x stage xRank
      obtain_dep ⟨B, stageB, xB⟩ := first.1
      rcases omega_cases_l (ZF.modelsKP (ZFC.models_zf_l V)) hω stageω with empty | ⟨prev, prevω, succ⟩
      · have same := chain.graph.1.2 stage B seed stageB (chain.base stage empty)
        exact (xNotSeed (same ▸ xB)).elim
      · obtain_dep ⟨P, _, prevP⟩ := chain.graph.2.2 prev prevω
        have xNotP := first.2 prev succ.predecessor_mem P prevP
        obtain_dep ⟨n, args, label, key, nω, argsFn, labelT, pair, output⟩ :=
          ((chain.step prev stage P B succ prevP stageB x).mp xB).resolve_left xNotP
        refine ⟨key, skolem.graph.input_mem_of_pairMember output, (sat x key).mpr
          ⟨stage, prev, P, n, args, label, xRank, succ, prevP, nω, argsFn, labelT, pair, output, ?_⟩⟩
        intro i y iy
        have yP := argsFn.output_mem_of_pairMember iy
        have yHull := (chain.union y).mpr ⟨prev, P, prevP, yP⟩
        obtain_dep ⟨j, jω, yRank⟩ := rankFn.2.2 y yHull
        refine ⟨j, ?_, yRank⟩
        rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l V)) (hω.members_areOrdinals (ZF.modelsKP (ZFC.models_zf_l V)) j jω)
            (hω.members_areOrdinals (ZF.modelsKP (ZFC.models_zf_l V)) prev prevω) with same | less | greater
        · exact same.symm ▸ succ.predecessor_mem
        · exact (succ j).mpr (Or.inl less)
        · exact ((rankRead y j yRank).2 prev greater P prevP yP).elim)
  exact ⟨rows, rowFn, fun x key entry => (sat x key).mp (read x key entry)⟩

include V in
/-- 同时为原参数图的全部内部坐标选取支撑，再对实际有限支撑族取并。 -/
private theoremₛ js_gap_internal_argument_union_l
    {ω hull rows n args P : M.Domain} (hω : M.IsOmega ω)
    (nω : M.mem n ω) (argsFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) args n P)
    (supports : ∀ i y, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i y args →
      ∃ E, M.mem y E ∧ Js_gap_internal_support_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω hull rows E) :
    ∃ U, Js_gap_internal_support_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω hull rows U ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) args n U := by
  obtainₛ space, readSpace := ⟪𝒫(hull)⟫
  let φ : BinarySchema 4 := { code := closedₛ (
    js_gap_internal_argument_support_m (𝒞 := kpair_convention_l)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest) }
  let ρ : Env M 4 :=
    (((⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push hull).push rows).push args
  have sat i E : φ.denote ρ i E ↔ Js_gap_internal_argument_support_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω hull rows args i E :=
    readₛ js_gap_internal_argument_support_sat_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V).1 ..
  obtain_dep ⟨f, fn, read⟩ := ZF.finite_uniformize_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω nω φ ρ (Y := space) (by
    intro i hi
    obtain_dep ⟨y, _, iy⟩ := argsFn.2.2 i hi
    obtain_dep ⟨E, yE, support⟩ := supports i y iy
    exact ⟨E, (readSpace E).mpr support.2.1, (sat i E).mpr ⟨support, y, iy, yE⟩⟩)
  obtainₛ family, readFamily := ⟪ranₛ(f)⟫
  obtainₛ U, readU := ⟪⋃family⟫
  have familyFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) f n family := ⟨fn.1, fn.2.1, by
    intro i hi
    obtain_dep ⟨E, _, iE⟩ := fn.2.2 i hi
    exact ⟨E, (readFamily E).mpr ⟨i, iE⟩, iE⟩⟩
  have familyFinite : Finite_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω family :=
    ZF.finite_image_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω ⟨n, nω, ZF.exists_inclusionInjection (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (fun _ h => h)⟩
      familyFn (fun E eF => by
        obtain_dep ⟨i, iE⟩ := (readFamily E).mp eF
        exact ⟨i, fn.input_mem_of_pairMember iE, iE⟩)
  have memberSupport E (eF : M.mem E family) : Js_gap_internal_support_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω hull rows E := by
    obtain_dep ⟨i, iE⟩ := (readFamily E).mp eF
    exact ((sat i E).mp (read i E iE)).1
  refine ⟨U, ⟨ZF.finite_union_family_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω familyFinite
    (fun E eF => (memberSupport E eF).1) readU, ?_, ?_⟩, ?_⟩
  · intro y yU
    obtain_dep ⟨E, eF, yE⟩ := (readU y).mp yU
    exact (memberSupport E eF).2.1 y yE
  · intro x xU key label s xKey code i y iy
    obtain_dep ⟨E, eF, xE⟩ := (readU x).mp xU
    exact (readU y).mpr ⟨E, eF, (memberSupport E eF).2.2 x xE key label s xKey code i y iy⟩
  · refine ⟨argsFn.1, argsFn.2.1, ?_⟩
    intro i hi
    obtain_dep ⟨E, eF, iE⟩ := familyFn.2.2 i hi
    obtain_dep ⟨_, y, iy, yE⟩ := (sat i E).mp (read i E iE)
    exact ⟨y, (readU y).mpr ⟨E, eF, yE⟩, iy⟩

include V in
private theoremₛ js_gap_internal_supports_l
    {ω hull seed T K D trace active ranks rows : M.Domain}
    (hω : M.IsOmega ω)
    (activeSpec : ∀ x, M.mem x active ↔ M.mem x hull ∧ ¬ M.mem x seed)
    (rankFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ranks hull ω)
    (rowFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) rows active D)
    (rowRead : ∀ x key, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x key rows →
      Js_gap_internal_ranked_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω T K trace ranks x key) :
    ∀ x, M.mem x hull → ∃ E, M.mem x E ∧ Js_gap_internal_support_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω hull rows E := by
  classical
  have stages : ∀ i, M.mem i ω → ∀ x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x i ranks →
      ∃ E, M.mem x E ∧ Js_gap_internal_support_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω hull rows E := by
    obtainₛ bad, readBad := ⟪i ∈ ω | ¬ (∀ x, Formula.satisfies_orderedPairMem_iff(x, i, ranks) →
      ∃ E, x ∈ E ∧ Js_gap_internal_support_d(ω, hull, rows, E))⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
    apply js_gap_internal_stage_induction_l V hω readBad
    intro i _ earlier x xRank
    have xHull := rankFn.input_mem_of_pairMember xRank
    by_cases xSeed : M.mem x seed
    · obtainₛ empty, noMem := ⟪∅[M]⟫
      obtainₛ E, readE := ⟪{x}⟫
      have finite : Finite_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω E := ZF.finite_insert_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω
        (ZF.finite_empty_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω noMem) (fun y => (readE y).trans
          ⟨Or.inr, fun h => h.elim (fun hy => (noMem y hy).elim) id⟩)
      refine ⟨E, (readE x).mpr rfl, ⟨finite, ?_, ?_⟩⟩
      · intro y yE
        exact ((readE y).mp yE).symm ▸ xHull
      · intro y yE key _ _ yKey
        have yActive := rowFn.input_mem_of_pairMember yKey
        exact (((activeSpec y).mp yActive).2 (((readE y).mp yE).symm ▸ xSeed)).elim
    · obtain_dep ⟨key, _, xKey⟩ := rowFn.2.2 x ((activeSpec x).mpr ⟨xHull, xSeed⟩)
      obtain_dep ⟨stage, _, P, n, args, label, rank, _, _, nω, argsFn, _, code, _, descent⟩ :=
        rowRead x key xKey
      have same := rankFn.1.2 x stage i rank xRank
      subst stage
      obtain_dep ⟨U, supportU, argsU⟩ := js_gap_internal_argument_union_l V hω nω argsFn
        (fun b y byRow => by
          obtain_dep ⟨j, ji, yRank⟩ := descent b y byRow
          exact earlier j ji y yRank)
      obtainₛ E, readE := ⟪U ∪ {x}⟫
      refine ⟨E, (readE x).mpr (Or.inr rfl), ⟨ZF.finite_insert_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω supportU.1 readE, ?_, ?_⟩⟩
      · intro y yE
        exact ((readE y).mp yE).elim (supportU.2.1 y) (fun same => same.symm ▸ xHull)
      · intro y yE otherKey otherLabel otherArgs yKey otherCode b z bz
        apply (readE z).mpr
        apply Or.inl
        rcases (readE y).mp yE with yU | same
        · exact supportU.2.2 y yU otherKey otherLabel otherArgs yKey otherCode b z bz
        · subst y
          have keyEq := rowFn.1.2 x otherKey key yKey xKey
          subst otherKey
          have argsEq := ((kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).injective otherCode code).2
          subst otherArgs
          exact argsU.output_mem_of_pairMember bz
  intro x xHull
  obtain_dep ⟨i, iω, xRank⟩ := rankFn.2.2 x xHull
  exact stages i iω x xRank

include V in
/-- 从指定的同一条内部闭包链构造实际有限依赖图。 -/
theoremₛ js_gap_internal_finite_dependency_of_chain_l
    {ω source X point C S T D K seed hull space trace value : M.Domain}
    (hω : M.IsOmega ω)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C S T D K)
    (chain : Js_gap_dependency_chain_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K seed hull space trace)
    (hit : M.mem value hull) :
    ∃ nodes active ranks rows, Js_gap_internal_finite_dependency_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
      ω source X point T D K seed hull trace value nodes active ranks rows := by
  obtain_dep ⟨allRanks, allRankFn, allRankRead⟩ := js_gap_internal_rank_graph_l V hω chain
  obtainₛ allActive, allActiveSpec := ⟪x ∈ hull | x ∉ seed⟫
  obtain_dep ⟨allRows, allRowFn, allRowRead⟩ := js_gap_internal_row_graph_l V
    hω skolem chain allActiveSpec allRankFn allRankRead
  obtain_dep ⟨E, valueE, support⟩ := js_gap_internal_supports_l V hω allActiveSpec
    allRankFn allRowFn allRowRead value hit
  obtainₛ nodes, readNodes := ⟪x ∈ E | ∀ F, F ⊆ E → value ∈ F →
    Js_gap_internal_argument_closed_d(allRows, F) → x ∈ F⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  have nodesE : M.MemberSubset nodes E := fun x hx => ((readNodes x).mp hx).1
  have root : M.mem value nodes := (readNodes value).mpr ⟨valueE, fun _ _ h _ => h⟩
  have nodesHull : M.MemberSubset nodes hull := fun x hx => support.2.1 x (nodesE x hx)
  have closedNodes : Js_gap_internal_argument_closed_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) allRows nodes := by
    intro x xN key label args xKey code i y iy
    refine (readNodes y).mpr
      ⟨support.2.2 x (nodesE x xN) key label args xKey code i y iy, ?_⟩
    intro F fE valueF closedF
    exact closedF x (((readNodes x).mp xN).2 F fE valueF closedF) key label args xKey code i y iy
  obtainₛ active, activeSpec := ⟪x ∈ nodes | x ∉ seed⟫
  have activeSub : M.MemberSubset active allActive := by
    intro x hx
    obtain ⟨xN, xNotSeed⟩ := (activeSpec x).mp hx
    exact (allActiveSpec x).mpr ⟨nodesHull x xN, xNotSeed⟩
  obtainₛ ranks, restrictRanks := ⟪allRanks ↾ nodes⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  obtainₛ rows, restrictRows := ⟪allRows ↾ active⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  refine ⟨nodes, active, ranks, rows, {
    finite := ZF.finite_subset_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) support.1 nodesE
    root := root
    subsetHull := nodesHull
    activeSpec := activeSpec
    rankFunction := restrictRanks.isSetFunctionFromTo allRankFn nodesHull
    first := fun x i xi => allRankRead x i ((restrictRanks.2 x i).mp xi).2
    rowFunction := restrictRows.isSetFunctionFromTo allRowFn activeSub
    row := ?_
    generated := ?_ }⟩
  · intro x key xKey
    have xActive := ((restrictRows.2 x key).mp xKey).1
    have xN := ((activeSpec x).mp xActive).1
    have xAllKey := ((restrictRows.2 x key).mp xKey).2
    obtain_dep ⟨stage, prev, P, n, args, label, rank, succ, prevP, nω, argsFn, labelT,
      code, output, descent⟩ := allRowRead x key xAllKey
    refine ⟨⟨stage, prev, P, n, args, label, (restrictRanks.2 x stage).mpr ⟨xN, rank⟩,
      succ, prevP, nω, argsFn, labelT, code, output, ?_⟩, skolem.select key x output⟩
    intro i y iy
    obtain_dep ⟨j, jStage, yRank⟩ := descent i y iy
    exact ⟨j, jStage, (restrictRanks.2 y j).mpr
      ⟨closedNodes x xN key label args xAllKey code i y iy, yRank⟩⟩
  · intro F fNodes valueF closedF x xN
    apply ((readNodes x).mp xN).2 F (fun y hy => nodesE y (fNodes y hy)) valueF
    intro y yF key label args yKey code i z iz
    have yAllActive := allRowFn.input_mem_of_pairMember yKey
    have yActive := (activeSpec y).mpr ⟨fNodes y yF, ((allActiveSpec y).mp yAllActive).2⟩
    exact closedF y yF key label args ((restrictRows.2 y key).mpr ⟨yActive, yKey⟩) code i z iz

include V in
/-- 构造原 K 的闭包链，再用最小闭壳的唯一性识别链并。 -/
theoremₛ js_gap_internal_finite_dependency_of_hull_l
    {ω source X point C S T D K seed hull value : M.Domain}
    (hω : M.IsOmega ω)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C S T D K)
    (hullRel : Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K seed hull) (hit : M.mem value hull) :
    ∃ space trace nodes active ranks rows,
      Js_gap_dependency_chain_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K seed hull space trace ∧
      Js_gap_internal_finite_dependency_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
        ω source X point T D K seed hull trace value nodes active ranks rows := by
  obtain_dep ⟨space, trace, actual, power, fn, base, step, union, actualHull⟩ :=
    ZF.fc_hull_chain_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω (T := T) skolem.graph (fun x hx => hullRel.2.1 x (hullRel.1 x hx))
  have eq := fc_hull_unique_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V).1 actualHull hullRel
  subst actual
  have chain : Js_gap_dependency_chain_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K seed hull space trace :=
    ⟨power, fn, base, step, union⟩
  obtain_dep ⟨nodes, active, ranks, rows, certificate⟩ :=
    js_gap_internal_finite_dependency_of_chain_l V hω skolem chain hit
  exact ⟨space, trace, nodes, active, ranks, rows, chain, certificate⟩

include V in
/-- 在目标闭壳中重放原参数图和原 K 行。 -/
theoremₛ Js_gap_internal_finite_dependency_d.mem_closed_l
    {ω source X point T D K seed hull trace value nodes active ranks rows J : M.Domain}
    (certificate : Js_gap_internal_finite_dependency_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
      ω source X point T D K seed hull trace value nodes active ranks rows)
    (hω : M.IsOmega ω) (closed : Fc_closed_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω T K J)
    (seedNodes : ∀ x, M.mem x nodes → M.mem x seed → M.mem x J) :
    M.mem value J := by
  classical
  have replay : ∀ i, M.mem i ω → ∀ x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x i ranks → M.mem x J := by
    obtainₛ bad, readBad :=
      ⟪i ∈ ω | ¬ (∀ x, Formula.satisfies_orderedPairMem_iff(x, i, ranks) → x ∈ J)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
    apply js_gap_internal_stage_induction_l V hω readBad
    intro i _ earlier x xRank
    have xNodes := certificate.rankFunction.input_mem_of_pairMember xRank
    by_cases xSeed : M.mem x seed
    · exact seedNodes x xNodes xSeed
    · obtain_dep ⟨key, _, xKey⟩ :=
        certificate.rowFunction.2.2 x ((certificate.activeSpec x).mpr ⟨xNodes, xSeed⟩)
      obtain_dep ⟨stage, _, _, n, args, label, rank, _, _, nω, argsFn, labelT, code, output, descent⟩ :=
        (certificate.row x key xKey).1
      have same := certificate.rankFunction.1.2 x stage i rank xRank
      subst stage
      have argsJ : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) args n J := by
        refine ⟨argsFn.1, argsFn.2.1, ?_⟩
        intro b bn
        obtain_dep ⟨y, _, byRow⟩ := argsFn.2.2 b bn
        obtain_dep ⟨j, ji, yRank⟩ := descent b y byRow
        exact ⟨y, earlier j ji y yRank, byRow⟩
      exact closed x ⟨n, args, label, key, nω, argsJ, labelT, code, output⟩
  obtain_dep ⟨i, iω, rootRank⟩ := certificate.rankFunction.2.2 value certificate.root
  exact replay i iω value rootRank

include V in
theoremₛ Js_gap_internal_finite_dependency_d.seed_outside_l
    {ω source X point T D K seed hull trace value nodes active ranks rows J : M.Domain}
    (certificate : Js_gap_internal_finite_dependency_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
      ω source X point T D K seed hull trace value nodes active ranks rows)
    (hω : M.IsOmega ω) (closed : Fc_closed_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω T K J) (outside : ¬ M.mem value J) :
    ∃ c, M.mem c nodes ∧ M.mem c seed ∧ ¬ M.mem c J := by
  apply Classical.byContradiction
  intro none
  apply outside
  exact Js_gap_internal_finite_dependency_d.mem_closed_l V certificate hω closed
    (fun x xNodes xSeed => Classical.byContradiction (fun xNot => none ⟨x, xNodes, xSeed, xNot⟩))

include V in
/-- 在 Mitchell 闭点的原历史上，从实际内部依赖图取出下一厚壳遗漏的 ν 叶。 -/
theoremₛ js_thick_gap_closure_point_internal_finite_dependency_l
    {ω Ω δ τ X allowed T D K Q g length seedFamily hullFamily gapFamily
      G H B zero b₀ source point C S ν ν₁ A seed hull : M.Domain}
    (history : Js_thick_gap_history_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g length
      seedFamily hullFamily gapFamily G H B)
    (hω : M.IsOmega ω) (hΩ : M.IsOrdinal Ω) (hν : M.IsLimitOrdinal ν) (νΩ : M.mem ν Ω)
    (hν₁ : M.SuccessorOf ν₁ ν) (ν₁Length : M.mem ν₁ length)
    (zeroEmpty : ∀ x, ¬ M.mem x zero) (zeroRow : Rd_entry_d zero b₀ B)
    (defBelowZeroGap : ∀ x, M.mem x Ω → M.mem x Q → M.mem x b₀)
    (closed : ∀ ξ b, M.mem ξ ν → Rd_entry_d ξ b B → M.mem b ν)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C S T D K) (hA : Rd_entry_d ν₁ A G)
    (seedUnion : ∀ x, M.mem x seed ↔ M.mem x ν ∨ M.mem x A)
    (hullRel : Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K seed hull) (νHull : M.mem ν hull) :
    ∃ J space trace nodes active ranks rows, Rd_entry_d ν₁ J H ∧
      Js_gap_dependency_chain_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K seed hull space trace ∧
      Js_gap_internal_finite_dependency_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
        ω source X point T D K seed hull trace ν nodes active ranks rows ∧
      ∃ c, M.mem c nodes ∧ M.mem c ν ∧ ¬ M.mem c J := by
  have νν₁ := hν₁.predecessor_mem
  have νLength := history.lengthOrdinal.transitive ν₁ ν₁Length ν νν₁
  obtain_dep ⟨J, _, hJ⟩ := history.hulls.2.1 ν₁ ν₁Length
  obtain_dep ⟨upper, _, upperRow⟩ := history.gaps.2.1 ν₁ ν₁Length
  have upperΩ := (history.firstGaps ν₁ J upper hJ upperRow).1
  obtain_dep ⟨bν, _, hbν⟩ := history.gaps.2.1 ν νLength
  have bνUpper := history.increasing ν ν₁ bν upper νν₁ hbν upperRow
  have νUpper : M.mem ν upper := by
    rcases js_thick_gap_index_le_gap_l V history hΩ ν bν hbν with same | less
    · exact same.symm ▸ bνUpper
    · exact (hΩ.mem upperΩ).transitive bν bνUpper ν less
  have zeroν : M.mem zero ν := by
    obtain_dep ⟨β, hβ⟩ := hν.2.1
    have oz : M.IsOrdinal zero := Structure.IsOrdinal.of_no_members zeroEmpty
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l V)) oz (hν.1.mem hβ) with same | less | greater
    · exact same ▸ hβ
    · exact hν.1.transitive β hβ zero less
    · exact (zeroEmpty β greater).elim
  have νNotJ : ¬ M.mem ν J := by
    intro νJ
    have νQ := js_gap_old_hull_below_mem_def_l V hΩ history hJ upperRow νJ νUpper
    have νb₀ := defBelowZeroGap ν νΩ νQ
    exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) ν (hν.1.transitive b₀ (closed zero b₀ zeroν zeroRow) ν νb₀)
  have oldHull := history.oldHulls ν₁ A J hA hJ
  obtain_dep ⟨space, trace, nodes, active, ranks, rows, chain, certificate⟩ :=
    js_gap_internal_finite_dependency_of_hull_l V hω skolem hullRel νHull
  obtain_dep ⟨c, cNodes, cSeed, cNotJ⟩ :=
    Js_gap_internal_finite_dependency_d.seed_outside_l V certificate hω oldHull.2.2.1 νNotJ
  have cν := ((seedUnion c).mp cSeed).resolve_right (fun cA => cNotJ (oldHull.1 c cA))
  exact ⟨J, space, trace, nodes, active, ranks, rows, hJ, chain, certificate, c, cNodes, cν, cNotJ⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

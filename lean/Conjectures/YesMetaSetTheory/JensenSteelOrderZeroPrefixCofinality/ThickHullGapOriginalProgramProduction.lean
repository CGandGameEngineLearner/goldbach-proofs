import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroLowOrdinalImages.ThickHullGapOriginalSharedInstantiation


/-! # 4.31 从首现见证生产原依赖和共同程序 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

section Syntax

variable {𝒞 : OrderedPairConvention} (J : 𝒞.Interpretation M)

set_predicate_rule js_query_entry := Formula.satisfies_orderedPairMem_iff
set_predicate_rule js_query_pair := OrderedPairConvention.Interpretation.satisfies_code_iff
set_predicate_rule js_query_eq := Formula.satisfies_extensionalEq_iff_eq

private set_predicate Js_gap_original_query_row_d / js_gap_original_query_row_m
    (ω T K trace E x key) in M using J :=
  ⟪∃ stage previous P n args label,
    Js_gap_internal_first_stage_d(trace, x, stage) ∧
    Formula.satisfies_isSuccessor_iff(stage, previous) ∧ js_query_entry(previous, P, trace) ∧
    n ∈ ω ∧ Formula.satisfies_isFunctionFromTo_iff(args, n, P) ∧ label ∈ T ∧
    js_query_pair(key, label, args) ∧ js_query_entry(key, x, K) ∧
    ∀ i y, js_query_entry(i, y, args) → y ∈ E⟫

private set_predicate Js_gap_original_query_support_d / js_gap_original_query_support_m
    (ω T K trace hull seed E) in M using J :=
  ⟪finite_sat_l(ω, E) ∧ E ⊆ hull ∧
    ∀ x ∈ E, x ∈ seed ∨ ∃ key, Js_gap_original_query_row_d(ω, T, K, trace, E, x, key)⟫

private set_predicate Js_gap_original_query_argument_support_d / js_gap_original_query_argument_support_m
    (ω T K trace hull seed args i E) in M using J :=
  ⟪Js_gap_original_query_support_d(ω, T, K, trace, hull, seed, E) ∧
    ∃ y, js_query_entry(i, y, args) ∧ y ∈ E⟫

private set_predicate Js_gap_original_query_pinned_row_d / js_gap_original_query_pinned_row_m
    (ω T K trace E value pinned x key) in M using J :=
  ⟪Js_gap_original_query_row_d(ω, T, K, trace, E, x, key) ∧
    (js_query_eq(x, value) → js_query_eq(key, pinned))⟫

end Syntax

include V in
private theoremₛ js_gap_original_query_row_mono_l
    {ω T K trace E E' x key : M.Domain} (sub : M.MemberSubset E E')
    (row : Js_gap_original_query_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω T K trace E x key) :
    Js_gap_original_query_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω T K trace E' x key := by
  obtain_dep ⟨stage, previous, P, n, args, label, first, succ, prevP, nω, argsFn,
    labelT, code, chosen, inE⟩ := row
  exact ⟨stage, previous, P, n, args, label, first, succ, prevP, nω, argsFn,
    labelT, code, chosen, fun i y iy => sub y (inE i y iy)⟩

include V in
private theoremₛ js_gap_original_query_support_for_l
    {ω source X point C S T D K seed hull space trace x : M.Domain}
    (hω : M.IsOmega ω) (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C S T D K)
    (chain : Js_gap_dependency_chain_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K seed hull space trace)
    (hit : M.mem x hull) :
    ∃ E, M.mem x E ∧ Js_gap_original_query_support_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω T K trace hull seed E := by
  obtain_dep ⟨nodes, active, ranks, rows, cert⟩ :=
    js_gap_internal_finite_dependency_of_chain_l V hω skolem chain hit
  refine ⟨nodes, cert.root, ⟨cert.finite, cert.subsetHull, fun y hy => ?_⟩⟩
  rcases Classical.em (M.mem y seed) with inSeed | outside
  · exact Or.inl inSeed
  · obtain_dep ⟨key, _, yKey⟩ := cert.rowFunction.2.2 y ((cert.activeSpec y).mpr ⟨hy, outside⟩)
    obtain_dep ⟨stage, previous, P, n, args, label, rank, succ, prevP, nω, argsFn,
      labelT, code, chosen, descent⟩ := (cert.row y key yKey).1
    refine Or.inr ⟨key, stage, previous, P, n, args, label, cert.first y stage rank,
      succ, prevP, nω, argsFn, labelT, code, chosen, fun i z iz => ?_⟩
    obtain_dep ⟨j, _, zj⟩ := descent i z iz
    exact cert.rankFunction.input_mem_of_pairMember zj

include V in
/-- Each coordinate of the original argument graph selects an internally finite
support in the same trace. A union of these supports leaves the root key free
to be fixed by the designated original witness. -/
private theoremₛ js_gap_original_query_argument_union_l
    {ω source X point C S T D K seed hull space trace n args P : M.Domain}
    (hω : M.IsOmega ω) (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C S T D K)
    (chain : Js_gap_dependency_chain_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K seed hull space trace)
    (nω : M.mem n ω) (argsFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) args n P) (pHull : M.MemberSubset P hull) :
    ∃ U, Js_gap_original_query_support_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω T K trace hull seed U ∧
      ∀ i y, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i y args → M.mem y U := by
  obtainₛ pool, power := ⟪𝒫(hull)⟫
  let φ : BinarySchema 7 := { code := closedₛ (
    js_gap_original_query_argument_support_m (𝒞 := kpair_convention_l)
      (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3)
      (.bound 2) (.bound 1) .newest) }
  let ρ : Env M 7 :=
    ((((((⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push T).push K).push trace).push hull).push seed).push args
  have sat i E : φ.denote ρ i E ↔ Js_gap_original_query_argument_support_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
      ω T K trace hull seed args i E :=
    readₛ js_gap_original_query_argument_support_sat_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V).1 ..
  obtain_dep ⟨supports, fn, agrees⟩ := ZF.finite_uniformize_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω nω φ ρ (Y := pool) (by
    intro i hi
    obtain_dep ⟨y, yP, iy⟩ := argsFn.2.2 i hi
    obtain_dep ⟨E, yE, support⟩ := js_gap_original_query_support_for_l V hω skolem chain (pHull y yP)
    exact ⟨E, (power E).mpr support.2.1, (sat i E).mpr ⟨support, y, iy, yE⟩⟩)
  obtainₛ family, readFamily := ⟪ranₛ(supports)⟫
  obtainₛ U, readU := ⟪⋃family⟫
  have familyFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) supports n family := by
    refine ⟨fn.1, fn.2.1, fun i hi => ?_⟩
    obtain_dep ⟨E, _, iE⟩ := fn.2.2 i hi
    exact ⟨E, (readFamily E).mpr ⟨i, iE⟩, iE⟩
  have familyFinite : Finite_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω family :=
    ZF.finite_image_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω ⟨n, nω, ZF.exists_inclusionInjection (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (fun _ h => h)⟩
      familyFn (fun E eF => by
        obtain_dep ⟨i, iE⟩ := (readFamily E).mp eF
        exact ⟨i, fn.input_mem_of_pairMember iE, iE⟩)
  have memberSupport E (eF : M.mem E family) : Js_gap_original_query_support_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω T K trace hull seed E := by
    obtain_dep ⟨i, iE⟩ := (readFamily E).mp eF
    exact ((sat i E).mp (agrees i E iE)).1
  refine ⟨U, ⟨ZF.finite_union_family_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω familyFinite
    (fun E eF => (memberSupport E eF).1) readU, ?_, ?_⟩, ?_⟩
  · intro y yU
    obtain_dep ⟨E, eF, yE⟩ := (readU y).mp yU
    exact (memberSupport E eF).2.1 y yE
  · intro y yU
    obtain_dep ⟨E, eF, yE⟩ := (readU y).mp yU
    rcases (memberSupport E eF).2.2 y yE with inSeed | ⟨key, row⟩
    · exact Or.inl inSeed
    · exact Or.inr ⟨key, js_gap_original_query_row_mono_l V
        (fun z zE => (readU z).mpr ⟨E, eF, zE⟩) row⟩
  · intro i y iy
    obtain_dep ⟨E, eF, iE⟩ := familyFn.2.2 i (argsFn.input_mem_of_pairMember iy)
    obtain_dep ⟨_, z, iz, zE⟩ := (sat i E).mp (agrees i E iE)
    have same := argsFn.1.2 i z y iz iy
    exact (readU y).mpr ⟨E, eF, same ▸ zE⟩

include V in
private theoremₛ js_gap_original_query_first_stage_l
    {ω X T K seed hull space trace x : M.Domain}
    (chain : Js_gap_dependency_chain_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K seed hull space trace)
    (hit : M.mem x hull) :
    ∃ stage, M.mem stage ω ∧ Js_gap_internal_first_stage_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) trace x stage := by
  obtainₛ stages, read := ⟪i ∈ ω | ∃ B, js_query_entry(i, B, trace) ∧ x ∈ B⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  obtain_dep ⟨i, B, iB, xB⟩ := (chain.union x).mp hit
  obtain_dep ⟨j, jPresent, least⟩ := KP.mem_minimal_exists_d (ZF.modelsKP (ZFC.models_zf_l V))
    ⟨i, (read i).mpr ⟨chain.graph.input_mem_of_pairMember iB, B, iB, xB⟩⟩
  obtain_dep ⟨jω, hasJ⟩ := (read j).mp jPresent
  exact ⟨j, jω, hasJ, fun k kj P kP xP =>
    least k ((read k).mpr ⟨chain.graph.input_mem_of_pairMember kP, P, kP, xP⟩) kj⟩

include V in
private theoremₛ js_gap_original_query_rank_table_l
    {ω X T K seed hull space trace E : M.Domain}
    (hω : M.IsOmega ω) (chain : Js_gap_dependency_chain_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K seed hull space trace)
    (sub : M.MemberSubset E hull) :
    ∃ ranks, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ranks E ω ∧
      ∀ x i, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x i ranks ↔ M.mem x E ∧ Js_gap_internal_first_stage_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) trace x i := by
  obtainₛ ranks, fn, read := ⟪x ∈ E ↦ i ∈ ω | Js_gap_internal_first_stage_d(trace, x, i)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  case total =>
    intro x hx
    obtain_dep ⟨i, _, first⟩ := js_gap_original_query_first_stage_l V chain (sub x hx)
    exact ⟨i, first⟩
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
    intro x i _ first
    obtain_dep ⟨B, iB, _⟩ := first.1
    exact chain.graph.input_mem_of_pairMember iB
  exact ⟨ranks, fn, read⟩

include V in
private theoremₛ js_gap_original_query_row_table_l
    {ω source X point C S T D K seed hull trace E active value pinned : M.Domain}
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C S T D K)
    (support : Js_gap_original_query_support_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω T K trace hull seed E)
    (activeRead : ∀ x, M.mem x active ↔ M.mem x E ∧ ¬ M.mem x seed)
    (pin : Js_gap_original_query_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω T K trace E value pinned) :
    ∃ rows, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) rows active D ∧
      ∀ x key, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x key rows →
        Js_gap_original_query_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω T K trace E x key ∧ (x = value → key = pinned) := by
  let φ : BinarySchema 7 := { code := closedₛ (
    js_gap_original_query_pinned_row_m (𝒞 := kpair_convention_l)
      (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3)
      (.bound 2) (.bound 1) .newest) }
  let ρ : Env M 7 :=
    ((((((⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push T).push K).push trace).push E).push value).push pinned
  have sat x key : φ.denote ρ x key ↔ Js_gap_original_query_pinned_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
      ω T K trace E value pinned x key :=
    readₛ js_gap_original_query_pinned_row_sat_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V).1 ..
  have bound {x key : M.Domain} (row : Js_gap_original_query_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω T K trace E x key) :
      M.mem key D := by
    obtain_dep ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, output, _⟩ := row
    exact skolem.graph.input_mem_of_pairMember output
  obtain_dep ⟨rows, fn, read⟩ := ZFC.uniformize_formula_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) V φ ρ (X := active) (Y := D) (by
    intro x hx
    have xSpec := (activeRead x).mp hx
    rcases Classical.em (x = value) with same | different
    · subst x
      exact ⟨pinned, bound pin, (sat value pinned).mpr ⟨pin, fun _ => rfl⟩⟩
    · obtain_dep ⟨key, row⟩ := (support.2.2 x xSpec.1).resolve_left xSpec.2
      exact ⟨key, bound row, (sat x key).mpr ⟨row, fun same => (different same).elim⟩⟩)
  exact ⟨rows, fn, fun x key edge => (sat x key).mp (read x key edge)⟩

include V in
private theoremₛ js_gap_original_query_ranked_rows_l
    {ω X T D K seed hull space trace E active ranks rows : M.Domain}
    (hω : M.IsOmega ω) (chain : Js_gap_dependency_chain_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K seed hull space trace)
    (activeRead : ∀ x, M.mem x active ↔ M.mem x E ∧ ¬ M.mem x seed)
    (rankFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ranks E ω)
    (rankRead : ∀ x i, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x i ranks ↔ M.mem x E ∧ Js_gap_internal_first_stage_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) trace x i)
    (rowsFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) rows active D)
    (rowsRead : ∀ x key, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x key rows → Js_gap_original_query_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω T K trace E x key) :
    ∀ x key, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x key rows → Js_gap_internal_ranked_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω T K trace ranks x key := by
  intro x key entry
  obtain_dep ⟨stage, previous, P, n, args, label, first, succ, prevP, nω, argsFn,
    labelT, code, output, argsE⟩ := rowsRead x key entry
  have xE := ((activeRead x).mp (rowsFn.input_mem_of_pairMember entry)).1
  refine ⟨stage, previous, P, n, args, label, (rankRead x stage).mpr ⟨xE, first⟩,
    succ, prevP, nω, argsFn, labelT, code, output, fun i y iy => ?_⟩
  obtain_dep ⟨j, jω, yj⟩ := rankFn.2.2 y (argsE i y iy)
  have yFirst := ((rankRead y j).mp yj).2
  have previousω := chain.graph.input_mem_of_pairMember prevP
  refine ⟨j, ?_, yj⟩
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l V)) (hω.members_areOrdinals (ZF.modelsKP (ZFC.models_zf_l V)) j jω)
    (hω.members_areOrdinals (ZF.modelsKP (ZFC.models_zf_l V)) previous previousω) with same | earlier | later
  · exact same.symm ▸ succ.predecessor_mem
  · exact (succ j).mpr (Or.inl earlier)
  · exact (yFirst.2 previous later P prevP (argsFn.output_mem_of_pairMember iy)).elim

include V in
/-- Restrict a table of actual descending rows to the nodes generated by
the specified root, keeping its given key. -/
private theoremₛ js_gap_original_query_generated_l
    {ω source X point C S T D K seed hull trace value pinned E allActive allRanks allRows : M.Domain}
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C S T D K)
    (finite : Finite_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω E) (sub : M.MemberSubset E hull) (valueE : M.mem value E)
    (activeRead : ∀ x, M.mem x allActive ↔ M.mem x E ∧ ¬ M.mem x seed)
    (rankFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) allRanks E ω)
    (rankRead : ∀ x i, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x i allRanks → Js_gap_internal_first_stage_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) trace x i)
    (rowsFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) allRows allActive D)
    (rowsRead : ∀ x key, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x key allRows → Js_gap_internal_ranked_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω T K trace allRanks x key)
    (pinnedRow : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) value pinned allRows) :
    ∃ nodes active ranks rows,
      Js_gap_internal_finite_dependency_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point T D K seed hull trace value nodes active ranks rows ∧
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) value pinned rows := by
  obtainₛ nodes, readNodes := ⟪x ∈ E | ∀ F, F ⊆ E → value ∈ F →
    Js_gap_internal_argument_closed_d(allRows, F) → x ∈ F⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  have nodesE : M.MemberSubset nodes E := fun x hx => ((readNodes x).mp hx).1
  have root : M.mem value nodes := (readNodes value).mpr ⟨valueE, fun _ _ h _ => h⟩
  have closedNodes : Js_gap_internal_argument_closed_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) allRows nodes := by
    intro x xNodes key label args xKey decode i y iy
    obtain_dep ⟨_, _, _, _, args', label', _, _, _, _, _, _, code, _, descent⟩ := rowsRead x key xKey
    have same := ((kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).injective code decode).2
    subst args'
    obtain_dep ⟨j, _, yj⟩ := descent i y iy
    exact (readNodes y).mpr ⟨rankFn.input_mem_of_pairMember yj, fun F fE valueF closedF =>
      closedF x (((readNodes x).mp xNodes).2 F fE valueF closedF) key label args xKey decode i y iy⟩
  obtainₛ active, activeSpec := ⟪x ∈ nodes | x ∉ seed⟫
  have activeSub : M.MemberSubset active allActive := by
    intro x hx
    obtain ⟨xNodes, xOutside⟩ := (activeSpec x).mp hx
    exact (activeRead x).mpr ⟨nodesE x xNodes, xOutside⟩
  obtainₛ ranks, restrictRanks := ⟪allRanks ↾ nodes⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  obtainₛ rows, restrictRows := ⟪allRows ↾ active⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  have valueActive := (activeSpec value).mpr ⟨root,
    ((activeRead value).mp (rowsFn.input_mem_of_pairMember pinnedRow)).2⟩
  refine ⟨nodes, active, ranks, rows, ?_, (restrictRows.2 value pinned).mpr ⟨valueActive, pinnedRow⟩⟩
  refine {
    finite := ZF.finite_subset_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) finite nodesE
    root := root
    subsetHull := fun x hx => sub x (nodesE x hx)
    activeSpec := activeSpec
    rankFunction := restrictRanks.isSetFunctionFromTo rankFn nodesE
    first := fun x i xi => rankRead x i ((restrictRanks.2 x i).mp xi).2
    rowFunction := restrictRows.isSetFunctionFromTo rowsFn activeSub
    row := ?_
    generated := ?_ }
  · intro x key xKey
    obtain ⟨xActive, original⟩ := (restrictRows.2 x key).mp xKey
    have xNodes := ((activeSpec x).mp xActive).1
    obtain_dep ⟨stage, previous, P, n, args, label, rank, succ, prevP, nω, argsFn, labelT,
      code, output, descent⟩ := rowsRead x key original
    refine ⟨⟨stage, previous, P, n, args, label, (restrictRanks.2 x stage).mpr ⟨xNodes, rank⟩,
      succ, prevP, nω, argsFn, labelT, code, output, fun i y iy => ?_⟩, skolem.select key x output⟩
    obtain_dep ⟨j, smaller, yj⟩ := descent i y iy
    exact ⟨j, smaller, (restrictRanks.2 y j).mpr
      ⟨closedNodes x xNodes key label args original code i y iy, yj⟩⟩
  · intro F fNodes valueF closedF x xNodes
    apply ((readNodes x).mp xNodes).2 F (fun y hy => nodesE y (fNodes y hy)) valueF
    intro y yF key label args yKey code i z iz
    have yAllActive := rowsFn.input_mem_of_pairMember yKey
    have yActive := (activeSpec y).mpr ⟨fNodes y yF, ((activeRead y).mp yAllActive).2⟩
    exact closedF y yF key label args ((restrictRows.2 y key).mpr ⟨yActive, yKey⟩) code i z iz

include V in
/-- The first-gap witness fixes the exact original root key. Its actual
predecessor arguments generate the internal finite dependency certificate
in the original trace. -/
theoremₛ Js_gap_first_dependency_row_d.finite_query_l
    {ω source X point C S T D K seed hull space trace stage value : M.Domain}
    (hω : M.IsOmega ω) (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C S T D K)
    (chain : Js_gap_dependency_chain_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K seed hull space trace)
    (witness : Js_gap_first_dependency_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point T K trace stage value) :
    ∃ nodes active ranks rows,
      Js_gap_internal_finite_dependency_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point T D K seed hull trace value nodes active ranks rows ∧
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) value witness.key rows := by
  have valueHull := (chain.union value).mpr ⟨stage, witness.currentSet, witness.currentRow, witness.currentMem⟩
  have previousHull : M.MemberSubset witness.previousSet hull :=
    fun y hy => (chain.union y).mpr ⟨witness.previous, witness.previousSet, witness.previousRow, hy⟩
  obtain_dep ⟨U, supportU, argsU⟩ := js_gap_original_query_argument_union_l V hω skolem chain
    witness.arityω witness.argsFunction previousHull
  obtainₛ E, readE := ⟪U ∪ {value}⟫
  have sub : M.MemberSubset U E := fun x hx => (readE x).mpr (Or.inl hx)
  have pin : Js_gap_original_query_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω T K trace E value witness.key :=
    ⟨stage, witness.previous, witness.previousSet, witness.arity, witness.args, witness.label,
      ⟨⟨witness.currentSet, witness.currentRow, witness.currentMem⟩,
        fun j hj P jP => witness.first j P hj jP⟩,
      witness.successor, witness.previousRow, witness.arityω, witness.argsFunction, witness.labelMem,
      witness.pair, witness.output, fun i y iy => sub y (argsU i y iy)⟩
  have supportE : Js_gap_original_query_support_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω T K trace hull seed E := by
    refine ⟨ZF.finite_insert_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω supportU.1 readE, ?_, ?_⟩
    · intro y hy
      exact ((readE y).mp hy).elim (supportU.2.1 y) (fun same => same.symm ▸ valueHull)
    · intro y hy
      rcases (readE y).mp hy with earlier | rfl
      · rcases supportU.2.2 y earlier with inSeed | ⟨key, row⟩
        · exact Or.inl inSeed
        · exact Or.inr ⟨key, js_gap_original_query_row_mono_l V sub row⟩
      · exact Or.inr ⟨witness.key, pin⟩
  have valueE := (readE value).mpr (Or.inr rfl)
  have notSeed : ¬ M.mem value seed := by
    obtain_dep ⟨zero, empty, _⟩ := hω.1.1
    have previousω := chain.graph.input_mem_of_pairMember witness.previousRow
    have zeroStage : M.mem zero stage := by
      rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l V)) (Structure.IsOrdinal.of_no_members empty)
        (hω.members_areOrdinals (ZF.modelsKP (ZFC.models_zf_l V)) witness.previous previousω) with same | earlier | impossible
      · exact same.symm ▸ witness.successor.predecessor_mem
      · exact (witness.successor zero).mpr (Or.inl earlier)
      · exact (empty witness.previous impossible).elim
    exact witness.first zero seed zeroStage (chain.base zero empty)
  obtainₛ allActive, activeRead := ⟪x ∈ E | x ∉ seed⟫
  obtain_dep ⟨allRanks, rankFn, rankRead⟩ := js_gap_original_query_rank_table_l V hω chain supportE.2.1
  obtain_dep ⟨allRows, rowsFn, rowsRead⟩ := js_gap_original_query_row_table_l V skolem supportE activeRead pin
  obtain_dep ⟨key, _, valueKey⟩ := rowsFn.2.2 value ((activeRead value).mpr ⟨valueE, notSeed⟩)
  have same := (rowsRead value key valueKey).2 rfl
  have ranked := js_gap_original_query_ranked_rows_l V hω chain activeRead rankFn rankRead rowsFn
    (fun x k edge => (rowsRead x k edge).1)
  exact js_gap_original_query_generated_l V skolem supportE.1 supportE.2.1 valueE activeRead rankFn
    (fun x i edge => ((rankRead x i).mp edge).2) rowsFn ranked (same ▸ valueKey)

private theoremₛ js_gap_original_query_hull_subset_l
    {ω X T K seed hull space trace : M.Domain}
    (chain : Js_gap_dependency_chain_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K seed hull space trace) :
    M.MemberSubset hull X := by
  intro x hx
  obtain_dep ⟨i, B, iB, xB⟩ := (chain.union x).mp hx
  exact (chain.power B).mp (chain.graph.output_mem_of_pairMember iB) x xB

include V in
/-- Compile the actual finite query starting at the retained first-gap row.
The original argument archive and the copied program both read that same
root, including the full argument graph and the original label. -/
theoremₛ Js_gap_first_dependency_row_d.original_shared_program_l
    {ω source X point C S T D K seed hull space trace stage value : M.Domain}
    (hω : M.IsOmega ω) (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C S T D K)
    (chain : Js_gap_dependency_chain_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K seed hull space trace)
    (witness : Js_gap_first_dependency_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point T K trace stage value) :
    ∃ nodes active ranks rows width slots leaves applications numbering listing stages root
      records routeSpace alphabet n F members originals,
      Js_gap_internal_finite_dependency_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point T D K seed hull trace value nodes active ranks rows ∧
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) value witness.key rows ∧
      Js_gap_internal_dependency_layout_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω seed value nodes active ranks
        width slots leaves applications numbering listing stages root ∧
      Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω slots routeSpace ∧ M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) alphabet T routeSpace ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) records applications alphabet ∧
      (∀ p data, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p data records ↔
        M.mem p applications ∧ Js_gap_internal_numbered_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) listing rows numbering p data) ∧
      Sfm_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω n F ∧ Js_gap_join_members_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω width records width n F members ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) originals applications S ∧
      (∀ p args, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p args originals ↔
        M.mem p applications ∧ Js_gap_original_shared_args_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) listing rows K p args) ∧
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) root witness.args originals ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) witness.args witness.arity nodes ∧
      ∃ data route saved, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) root data records ∧ (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).Codes data witness.label route ∧
        Js_gap_internal_argument_slots_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) numbering witness.args route ∧
        M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) root saved members ∧ Js_gap_join_label_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω width root data n F saved := by
  obtain_dep ⟨nodes, active, ranks, rows, certificate, valueKey⟩ := witness.finite_query_l V hω skolem chain
  obtain_dep ⟨width, slots, leaves, applications, numbering, listing, stages, root, layout⟩ :=
    certificate.layout_l V
  obtain_dep ⟨zero, empty, zeroω⟩ := hω.1.1
  have emptyProgram : Sfm_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω zero zero :=
    ⟨zeroω, Structure.IsSequenceOfLength.empty (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) empty, fun _ _ ⟨p, _, hp⟩ => (empty p hp).elim⟩
  obtain_dep ⟨records, routeSpace, alphabet, n, F, members, routes, product, recordsFn, recordsRead,
    raw, _, joined, copies⟩ := certificate.join_programs_l V hω skolem layout emptyProgram
  obtain_dep ⟨originals, originalsFn, originalsRead, originalsArity⟩ :=
    certificate.original_shared_arguments_l V skolem layout (js_gap_original_query_hull_subset_l V chain)
  have rootValue := (layout.inverse root value).mpr layout.rootRow
  have rootSlot := layout.numbering.1.1.output_mem_of_pairMember layout.rootRow
  have rootApp := (layout.applications root).mpr
    ⟨rootSlot, value, rootValue, certificate.rowFunction.input_mem_of_pairMember valueKey⟩
  have originalArgs := (originalsRead root witness.args).mpr
    ⟨rootApp, value, witness.key, witness.label, rootValue, valueKey, witness.pair, witness.output⟩
  obtain_dep ⟨arity, _, argsFn⟩ := originalsArity root witness.args originalArgs
  have sameArity := argsFn.2.1.eq (ZFC.models_zf_l V).1 witness.argsFunction.2.1
  refine ⟨nodes, active, ranks, rows, width, slots, leaves, applications, numbering, listing, stages, root,
    records, routeSpace, alphabet, n, F, members, originals, certificate, valueKey, layout, routes, product,
    recordsFn, recordsRead, raw, joined, originalsFn, originalsRead, originalArgs, sameArity ▸ argsFn, ?_⟩
  obtain_dep ⟨data, _, pd⟩ := recordsFn.2.2 root rootApp
  obtain_dep ⟨saved, ps, copied⟩ := copies root data pd
  obtain_dep ⟨x, key, label, args, route, px, xKey, oldCode, code, routeRead⟩ :=
    ((recordsRead root data).mp pd).2
  have sameNode := layout.listing.1.1.1.2 root x value px rootValue
  subst x
  have sameKey := certificate.rowFunction.1.2 value key witness.key xKey valueKey
  have exactCode : (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).Codes witness.key label args := sameKey ▸ oldCode
  obtain ⟨sameLabel, sameArgs⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).injective exactCode witness.pair
  exact ⟨data, route, saved, pd, sameLabel ▸ code, sameArgs ▸ routeRead, ps, copied⟩

include V in
/-- Use the dependency of the specified root row to choose the old gap.
The reassignment reflects the witness on this graph with its original
thick seeds and with the bounds from the same first-gap history. -/
theoremₛ js_thick_gap_closure_point_contradiction_of_original_query_l
    {ω Ω δ τ X allowed T D K Q gaps length seedFamily hullFamily gapFamily G H B U zero b₀
      source R A α γ L point C S ν ν₁ thick seed hull space trace stage : M.Domain}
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
    (chain : Js_gap_dependency_chain_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K seed hull space trace)
    (witness : Js_gap_first_dependency_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point T K trace stage ν) : False := by
  obtain_dep ⟨nodes, active, ranks, rows, certificate, _⟩ := witness.finite_query_l V hω table.skolem chain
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
  obtain_dep ⟨ξ, lower, ξν, lowerRow, cLower, _⟩ := js_thick_gap_first_crossing_l V history hΩ hν νLength cν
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
  have fixedOld : M.MemberSubset thick Jξ := fun x hx =>
    oldHull.1 x (decreasing ξ ν₁ Aξ thick ξν₁ hAξ hThick x hx)
  have nextOld := nextHull.2.2.2 Jξ fixedOld oldHull.2.2.1
  have lowerOld := (history.firstGaps ξ Jξ lower hJξ lowerRow).2.1
  have upperOld := nextOld upper upperGap.2.1
  have initialSeeds (x : M.Domain) (xNodes : M.mem x nodes)
      (xSeed : M.mem x seed) (outside : ¬ M.mem x thick) : M.mem x lower :=
    (hν.1.mem lowerν).transitive c cLower x (lowC x ((readLow x).mpr ⟨xNodes, xSeed, outside⟩))
  obtain_dep ⟨assignment, arguments, root, assignmentFn, checked⟩ :=
    certificate.reflect_shared_canonical_l V hω model oa level og order table
      (js_gap_original_query_hull_subset_l V chain) oldHull fixedOld lowerOld upperOld lowerν νUpper initialSeeds
  exact js_thick_gap_closure_point_contradiction_of_internal_reassignment_l V history hΩ δX
    thickSpec defSpec zeroEmpty zeroRow defBelowZeroGap hThick hJξ hJ lowerRow upperRow
    certificate table.skolem checked (fun _ _ _ _ xy => assignmentFn.output_mem_of_pairMember xy)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

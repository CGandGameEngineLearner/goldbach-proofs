import Conjectures.YesMetaSetTheory.JensenSteelTerminalCoordinateSharedNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreOldRootNativePredicateWitness


/-! # Native candidate-cut comparison for the old root

The candidate cut supplies an actual row of the premouse sequence at the
exchange cut.  Row-function injectivity identifies it with the row selected by
the native indexed application, and `Rd_triple_d.unique_l` then identifies the
completed index with the cut.  The native predicate witness consequently gives
the missing sequence disagreement at that same cut, without assuming
`index = α` in the comparison premise.

The final theorem exposes the dependent old-root premises after the produced
witness.  It invokes the existing indexed-length contradiction for that witness
and the same cut, without choosing a witness or packaging the old-root context.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- The actual native row and an existing candidate row at the cut determine
the completed index and give first disagreement at the cut.  The explicit
`index = α` assumption used by the earlier native producer is not needed. -/
theoremₛ js_local_core_native_predicate_candidate_cut_l
    {ω Q E owners rows i index α A B candidateRow point graph : M.Domain}
    (indexed : Steel_indexed_moves_d Z ω Q E owners rows)
    (ownersFunction : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) owners)
    (application : Steel_indexed_application_d ω Q E owners rows i index)
    (ownerRow : Rd_entry_d i A owners)
    (first : Js_cover_first_disagreement_d A B index)
    (singleA : Js_cover_single_index_d A index)
    (singleB : Js_cover_single_index_d B index)
    (candidateRowEntry : Rd_entry_d i candidateRow rows)
    (candidateTag : Rd_triple_d candidateRow α point graph) :
    index = α ∧ Js_cover_first_disagreement_d A B α := by
  obtain_dep ⟨row, nativePoint, nativeGraph, rowEntry, code, owned, absent⟩ :=
    js_local_core_native_predicate_witness_l Z ownersFunction application ownerRow
      first singleA singleB
  have rowEq : row = candidateRow :=
    indexed.row_function.2 i row candidateRow rowEntry candidateRowEntry
  subst candidateRow
  have indexEq : index = α := (Rd_triple_d.unique_l code candidateTag).1
  have cutCode : Rd_triple_d row α nativePoint nativeGraph := indexEq ▸ code
  have differsAtCut : Js_cover_sequence_disagree_d A B α :=
    ⟨row, nativePoint, nativeGraph, cutCode, Or.inl ⟨owned, absent⟩⟩
  have oIndex : M.IsOrdinal index := by
    obtain_dep ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ordinal, _⟩ :=
      application
    exact ordinal
  have cutFirst : Js_cover_first_disagreement_d A B α :=
    js_local_core_native_cut_disagreement_l oIndex first (Or.inl indexEq.symm)
      differsAtCut
  exact ⟨indexEq, cutFirst⟩

/-- Candidate-cut version of the native indexed-length producer.  The
comparison now supplies a candidate sequence row at `α`; its equality with the
native selected row proves `index = α` and supplies the cut disagreement needed
by `js_local_core_right_indexed_length_witness_native_l`. -/
theoremₛ js_local_core_right_indexed_length_witness_native_candidate_l
    {ω zero rootCode γ T Q E G t g W R tipCode Y S κ image
      owners rows competitorOwners α : M.Domain}
    (tree : It_tree_d Z ω rootCode γ T Q G E)
    (empty : ∀ x, ¬ M.mem x zero)
    (root : Smem_d (kp_pair_l (ZF.modelsKP Z)) rootCode W R) (tw : M.TransitiveSet W)
    (targetRow : Rd_entry_d t tipCode Q)
    (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) tipCode Y S) (ty : M.TransitiveSet Y)
    (literal : ∀ i a, Rd_entry_d i a Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) a)
    (terminal : It_map_d G zero t g) (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W g κ image)
    (indexed : Steel_indexed_moves_d Z ω Q E owners rows) (oα : M.IsOrdinal α)
    (ownersFunction : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) owners)
    (comparison : ∀ i index A, Steel_indexed_application_d ω Q E owners rows i index →
      Rd_entry_d i A owners →
      ∃ j B candidateRow point graph,
        Rd_entry_d j B competitorOwners ∧
        Js_cover_first_disagreement_d A B index ∧
        Js_cover_single_index_d A index ∧ Js_cover_single_index_d B index ∧
        Rd_entry_d i candidateRow rows ∧ Rd_triple_d candidateRow α point graph) :
    Nonempty (Js_local_core_right_indexed_length_witness_d ω κ α) := by
  refine js_local_core_right_indexed_length_witness_native_l Z
    (competitorOwners := competitorOwners) tree empty root tw
    targetRow target ty literal terminal critical indexed oα ?_
  intro i index A application ownerRow
  obtain_dep ⟨j, B, candidateRow, point, graph, competitorOwnerRow, first,
      singleA, singleB, candidateRowEntry, candidateTag⟩ :=
    comparison i index A application ownerRow
  obtain_dep ⟨_, cutFirst⟩ :=
    js_local_core_native_predicate_candidate_cut_l Z indexed ownersFunction
      application ownerRow first singleA singleB candidateRowEntry candidateTag
  exact ⟨j, B, competitorOwnerRow, first, cutFirst.differs, cutFirst.below⟩

/-- Dependent consumer of the candidate-cut producer.  The existential keeps
the produced witness concrete; the trailing universal quantifiers are exactly
the old-root premises that mention its fields.  Instantiating them invokes the
existing actual-cut contradiction at the same `α`. -/
theoremₛ js_local_core_old_root_native_candidate_contradiction_l
    {ω zero one β treeTable modelTable mapTable extenderTable
      collapseTable t g γ rootCode W R tipCode Y S stageCode X P κ image α
      stageDefault stageCodes stageParams stageRuleGraph
      reflectedParams reflectedDomain stageGraph
      seed targetSeed hull hullTable sourceAllowed targetAllowed rootRangeSet
      owners rows competitorOwners : M.Domain}
    (tree : It_tree_d Z ω rootCode γ treeTable modelTable mapTable extenderTable)
    (empty : ∀ x, ¬ M.mem x zero)
    (root : Smem_d (kp_pair_l (ZF.modelsKP Z)) rootCode W R) (tw : M.TransitiveSet W)
    (targetRow : Rd_entry_d t tipCode modelTable)
    (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) tipCode Y S) (ty : M.TransitiveSet Y)
    (literal : ∀ i a, Rd_entry_d i a modelTable → It_mem_d (kp_pair_l (ZF.modelsKP Z)) a)
    (terminal : It_map_d mapTable zero t g) (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W g κ image)
    (indexed : Steel_indexed_moves_d Z ω modelTable extenderTable owners rows)
    (oα : M.IsOrdinal α) (ownersFunction : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) owners)
    (comparison : ∀ i index A,
      Steel_indexed_application_d ω modelTable extenderTable owners rows i index →
      Rd_entry_d i A owners →
      ∃ j B candidateRow point graph,
        Rd_entry_d j B competitorOwners ∧
        Js_cover_first_disagreement_d A B index ∧
        Js_cover_single_index_d A index ∧ Js_cover_single_index_d B index ∧
        Rd_entry_d i candidateRow rows ∧
        Rd_triple_d candidateRow α point graph)
    (maps : Js_phalanx_actual_maps_d Z ω one treeTable modelTable mapTable collapseTable)
    (rootRow : Rd_entry_d zero rootCode modelTable)
    (stageModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) stageCode X P) (stageTransitive : M.TransitiveSet X)
    (stageRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω stageCode X stageDefault stageCodes stageParams
      hullTable reflectedDomain stageRuleGraph)
    (hωX : M.mem ω X)
    (stagePair : ∀ a b, M.mem a X → M.mem b X →
      ∃ code, M.mem code X ∧ Pair_d M code a b)
    (stageUnion : ∀ value, M.mem value X →
      ∃ code, M.mem code X ∧ M.IsUnionOf code value)
    (reflectedDomainSpec : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) reflectedDomain hullTable reflectedParams)
    (reflectedSpace : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω X reflectedParams)
    (stageGraphFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) stageGraph reflectedDomain X)
    (reflectedFinite : ∀ s', M.mem s' reflectedParams →
      ∃ n, M.mem n ω ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s' n X)
    (sourceHull : Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω X hullTable stageGraph seed hull)
    (sourceSeedMem : M.mem seed sourceAllowed)
    (targetSeedMem : M.mem targetSeed targetAllowed)
    (rootRange : ∀ y, M.mem y rootRangeSet → ∃ x, Rd_entry_d x y g) :
    ∃ selected : Js_local_core_right_indexed_length_witness_d ω κ α,
      ∀ (start : Js_cover_branch_start_d one β treeTable mapTable extenderTable zero t
          selected.base.stage selected.base.moveIndex selected.base.operation
          selected.base.firstMap selected.base.tailMap)
        (stageRow : Rd_entry_d selected.base.stage stageCode modelTable)
        (tailFixed : Rd_entry_d κ κ selected.base.tailMap)
        (sourceRowDef : It_payload_d selected.base.operation κ selected.base.length
            selected.base.extender →
          Rd_triple_d selected.base.row selected.base.index κ selected.base.full →
          ∀ v U, Rd_entry_d v U selected.base.extender →
            (selected.base.length = α ∨ M.mem selected.base.length α) →
            Js_thick_def_member_d (kp_pair_l (ZF.modelsKP Z)) ω X hullTable stageGraph sourceAllowed κ)
        (seedImage : Ev_image_d (kp_pair_l (ZF.modelsKP Z)) selected.base.tailMap seed targetSeed)
        (reflectionHullRange : ∀ tipDomain' tipGraph',
          M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) tipGraph' tipDomain' Y →
          M.mem targetSeed targetAllowed →
          ∀ imageSet, Ev_image_d (kp_pair_l (ZF.modelsKP Z)) selected.base.tailMap hull imageSet →
            Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω Y hullTable tipGraph' targetSeed imageSet →
            M.mem κ imageSet → M.mem κ rootRangeSet),
        False := by
  obtain ⟨selected⟩ :=
    js_local_core_right_indexed_length_witness_native_candidate_l Z
      (competitorOwners := competitorOwners) tree empty root tw targetRow target ty
      literal terminal critical indexed oα ownersFunction comparison
  refine ⟨selected, ?_⟩
  intro start stageRow tailFixed sourceRowDef seedImage reflectionHullRange
  exact js_local_core_old_root_indexed_length_contradiction_l Z selected maps start
    terminal rootRow root tw targetRow target ty stageRow stageModel stageTransitive
    critical tailFixed sourceRowDef stageRule hωX stagePair stageUnion
    reflectedDomainSpec reflectedSpace stageGraphFn reflectedFinite seedImage
    sourceHull sourceSeedMem targetSeedMem rootRange reflectionHullRange

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

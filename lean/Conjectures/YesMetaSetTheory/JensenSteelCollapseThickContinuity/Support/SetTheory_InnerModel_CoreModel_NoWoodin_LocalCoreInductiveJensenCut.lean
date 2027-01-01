import Conjectures.YesMetaSetTheory.JensenSteelCollapseThickContinuity.Support.TerminalComparison
import Conjectures.YesMetaSetTheory.JensenSteelCollapseInternalCofinality.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreStableCollapseInternalCofinality
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxExchangeBound.PhalanxExchangeCardinal
import YesMetaZFC.Model.SetTheory.Internal.RealTrace
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHierarchy
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHistory


/-!
# Candidate Jensen cuts on the actual terminal comparison branch

This draft transports an actual relative Jensen layer along the terminal map
produced by the Jensen--Steel 6.1 comparison.  When the candidate index is
below the exchange cut, the terminal map fixes it, so uniqueness of Jensen
layers identifies the image with the actual tail layer at the same index.

For an arbitrary candidate index below the candidate internal successor of the
exchange cut, the draft only obtains the image layer at the image index and
the transported strict upper bound.  It does not assume a common successor
test or identify the image successor with a successor computed in the tail.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- Move the actual bounded history along the elementary comparison map.
    Bounded absoluteness and soundness recover the target Jensen layer in the
    ambient structure. -/
theoremₛ js_local_core_jensen_layer_image_l
    {ω c d X R Y S A β layer F A' β' layer' F' j : M.Domain}
    (hω : M.IsOmega ω)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (sourceTrans : M.TransitiveSet X) (targetTrans : M.TransitiveSet Y)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y j)
    (predicate : Rd_entry_d A A' j) (index : Rd_entry_d β β' j)
    (layerEdge : Rd_entry_d layer layer' j) (historyEdge : Rd_entry_d F F' j)
    (history : Ra_history_d A β layer F) :
    Ja_value_d A' β' layer' := by
  let ρ : Env M 4 := ⟨Fin.cases F (Fin.cases layer (Fin.cases β (fun _ => A))), fun _ => A⟩
  let η : Env M 4 := ⟨Fin.cases F' (Fin.cases layer' (Fin.cases β' (fun _ => A'))), fun _ => A'⟩
  let φ : Formula 1 4 := ra_history_m (.bound 3) (.bound 2) (.bound 1) .newest
  have closed : φ.FreeClosed := ra_history_m_freeClosed _ _ _ _ rfl rfl rfl rfl
  have bounded : φ.IsDelta0 := ra_history_delta_l ..
  have readSource : Formula.satisfies ρ φ ↔ Ra_history_d A β layer F :=
    ra_history_sat_l (ZF.modelsKP Z) ρ (.bound 3) (.bound 2) (.bound 1) .newest
  have readTarget : Formula.satisfies η φ ↔ Ra_history_d A' β' layer' F' :=
    ra_history_sat_l (ZF.modelsKP Z) η (.bound 3) (.bound 2) (.bound 1) .newest
  have moves := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hω sourceTrans targetTrans source target map φ closed bounded ρ η
    (Fin.cases historyEdge (Fin.cases layerEdge (Fin.cases index (fun _ => predicate))))
  exact (ra_history_sound_l Z (readTarget.mp (moves.mp (readSource.mpr history)))).1

/-- The actual terminal comparison transports a candidate Jensen cut into the
tail model.  The returned map is the one produced by the selected real branch,
and the returned layer is an actual Jensen layer in the tail. -/
theoremₛ js_local_core_terminal_jensen_cut_image_l
    {ω zero one T Q G E A Degrees N L D α t c X R d Y S
      predicate β layer F lh : M.Domain}
    (tree : Js_phalanx_tables_d Z one lh T Q G E A Degrees N L D)
    (maps : Js_phalanx_actual_maps_d Z ω one T Q G D)
    (steps : ∀ i s, M.mem s lh → M.mem one s → M.SuccessorOf s i →
      It_step_d Z ω T Q G E i s)
    (limits : ∀ s, M.mem s lh → M.mem one s → M.IsLimitOrdinal s →
      It_limit_d T Q G s)
    (sources : ∀ i d, Rd_entry_d i d Q → It_source_d Z ω d)
    (literal : ∀ i d, Rd_entry_d i d Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) d)
    (second : M.SuccessorOf one zero)
    (first : Js_first_exchange_d T E N) (exchange : Rd_entry_d zero α N)
    (oα : M.IsOrdinal α)
    (lastRootRow : Rd_entry_d one c Q) (lastRoot : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (low : M.MemberSubset α X)
    (targetRow : Rd_entry_d t d Q) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (onBranch : Rd_entry_d one t T)
    (noDrop : ∀ i, Rd_entry_d one i T → Rd_entry_d i t T → i ≠ one → ¬ M.mem i D)
    (predicateMem : M.mem predicate X) (indexMem : M.mem β X)
    (layerMem : M.mem layer X) (historyMem : M.mem F X) (history : Ra_history_d predicate β layer F) :
    ∃ π predicate' β' layer',
      It_map_d G one t π ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y π ∧
      (∀ x, M.mem x α → Rd_entry_d x x π) ∧
      Rd_entry_d predicate predicate' π ∧ Rd_entry_d β β' π ∧
      Rd_entry_d layer layer' π ∧ M.mem layer' Y ∧
      Ja_value_d predicate' β' layer' := by
  obtain_dep ⟨X₀, R₀, lastRootMem, lastRootTrans⟩ := literal one c lastRootRow
  obtain ⟨rfl, rfl⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) lastRoot.1 lastRootMem.1
  obtain_dep ⟨Y₀, S₀, targetMem, targetTrans⟩ := literal t d targetRow
  obtain ⟨rfl, rfl⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) target.1 targetMem.1
  obtain_dep ⟨π, lastMap, lastArrow, _clean, lastFixed⟩ :=
    js_local_core_terminal_embedding_l Z tree maps steps limits sources literal
      second first exchange oα lastRootRow lastRoot low targetRow target
      onBranch noDrop
  obtain_dep ⟨predicate', _predicate'Mem, predicateEdge⟩ :=
    lastArrow.1.1.2.2 predicate predicateMem
  obtain_dep ⟨β', _β'Mem, indexEdge⟩ := lastArrow.1.1.2.2 β indexMem
  obtain_dep ⟨layer', layer'Mem, layerEdge⟩ := lastArrow.1.1.2.2 layer layerMem
  obtain_dep ⟨F', _F'Mem, historyEdge⟩ := lastArrow.1.1.2.2 F historyMem
  have image := js_local_core_jensen_layer_image_l Z maps.omega lastRoot target
    lastRootTrans targetTrans lastArrow predicateEdge indexEdge layerEdge historyEdge history
  exact ⟨π, predicate', β', layer', lastMap, lastArrow, lastFixed,
    predicateEdge, indexEdge, layerEdge, layer'Mem, image⟩

/-- Below the exchange cut, the candidate index is fixed by the actual
terminal map.  Uniqueness of relative Jensen layers then identifies the image
cut with every actual tail layer at the transported predicate and same index. -/
theoremₛ js_local_core_terminal_jensen_cut_fixed_below_l
    {ω zero one T Q G E A Degrees N L D α t c X R d Y S
      predicate β layer F lh : M.Domain}
    (tree : Js_phalanx_tables_d Z one lh T Q G E A Degrees N L D)
    (maps : Js_phalanx_actual_maps_d Z ω one T Q G D)
    (steps : ∀ i s, M.mem s lh → M.mem one s → M.SuccessorOf s i →
      It_step_d Z ω T Q G E i s)
    (limits : ∀ s, M.mem s lh → M.mem one s → M.IsLimitOrdinal s →
      It_limit_d T Q G s)
    (sources : ∀ i d, Rd_entry_d i d Q → It_source_d Z ω d)
    (literal : ∀ i d, Rd_entry_d i d Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) d)
    (second : M.SuccessorOf one zero)
    (first : Js_first_exchange_d T E N) (exchange : Rd_entry_d zero α N)
    (oα : M.IsOrdinal α)
    (lastRootRow : Rd_entry_d one c Q) (lastRoot : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (low : M.MemberSubset α X)
    (targetRow : Rd_entry_d t d Q) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (onBranch : Rd_entry_d one t T)
    (noDrop : ∀ i, Rd_entry_d one i T → Rd_entry_d i t T → i ≠ one → ¬ M.mem i D)
    (below : M.mem β α)
    (predicateMem : M.mem predicate X) (layerMem : M.mem layer X)
    (historyMem : M.mem F X) (history : Ra_history_d predicate β layer F) :
    ∃ π predicate' layer',
      It_map_d G one t π ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y π ∧
      (∀ x, M.mem x α → Rd_entry_d x x π) ∧
      Rd_entry_d predicate predicate' π ∧ Rd_entry_d β β π ∧
      Rd_entry_d layer layer' π ∧ M.mem layer' Y ∧
      Ja_value_d predicate' β layer' ∧
      ∀ tailLayer, Ja_value_d predicate' β tailLayer → layer' = tailLayer := by
  obtain_dep ⟨π, predicate', β', layer', lastMap, lastArrow, lastFixed,
      predicateEdge, indexEdge, layerEdge, layer'Mem, image⟩ :=
    js_local_core_terminal_jensen_cut_image_l Z tree maps steps limits sources
      literal second first exchange oα lastRootRow lastRoot low
      targetRow target onBranch noDrop predicateMem (low β below) layerMem historyMem history
  have fixedIndex := lastFixed β below
  have imageIndex : β' = β := lastArrow.1.1.1.2 β β' β indexEdge fixedIndex
  subst β'
  refine ⟨π, predicate', layer', lastMap, lastArrow, lastFixed,
    predicateEdge, fixedIndex, layerEdge, layer'Mem, image, ?_⟩
  intro tailLayer tailLevel
  exact ja_value_unique_l (ZF.models_kpi_l Z) image tailLevel

/-- If the predicate is also below the exchange cut, the fixed-index bridge
identifies the image with the actual tail layer at the original predicate. -/
theoremₛ js_local_core_terminal_jensen_cut_fixed_predicate_below_l
    {ω zero one T Q G E A Degrees N L D α t c X R d Y S
      predicate β layer F lh : M.Domain}
    (tree : Js_phalanx_tables_d Z one lh T Q G E A Degrees N L D)
    (maps : Js_phalanx_actual_maps_d Z ω one T Q G D)
    (steps : ∀ i s, M.mem s lh → M.mem one s → M.SuccessorOf s i →
      It_step_d Z ω T Q G E i s)
    (limits : ∀ s, M.mem s lh → M.mem one s → M.IsLimitOrdinal s →
      It_limit_d T Q G s)
    (sources : ∀ i d, Rd_entry_d i d Q → It_source_d Z ω d)
    (literal : ∀ i d, Rd_entry_d i d Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) d)
    (second : M.SuccessorOf one zero)
    (first : Js_first_exchange_d T E N) (exchange : Rd_entry_d zero α N)
    (oα : M.IsOrdinal α)
    (lastRootRow : Rd_entry_d one c Q) (lastRoot : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (low : M.MemberSubset α X)
    (targetRow : Rd_entry_d t d Q) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (onBranch : Rd_entry_d one t T)
    (noDrop : ∀ i, Rd_entry_d one i T → Rd_entry_d i t T → i ≠ one → ¬ M.mem i D)
    (predicateBelow : M.mem predicate α) (below : M.mem β α)
    (predicateMem : M.mem predicate X) (layerMem : M.mem layer X)
    (historyMem : M.mem F X) (history : Ra_history_d predicate β layer F) :
    ∃ π layer',
      It_map_d G one t π ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y π ∧
      (∀ x, M.mem x α → Rd_entry_d x x π) ∧
      Rd_entry_d predicate predicate π ∧ Rd_entry_d β β π ∧
      Rd_entry_d layer layer' π ∧ M.mem layer' Y ∧
      Ja_value_d predicate β layer' ∧
      ∀ tailLayer, Ja_value_d predicate β tailLayer → layer' = tailLayer := by
  obtain_dep ⟨π, predicate', layer', lastMap, lastArrow, lastFixed,
      predicateEdge, fixedIndex, layerEdge, layer'Mem, image, unique⟩ :=
    js_local_core_terminal_jensen_cut_fixed_below_l Z tree maps steps limits sources
      literal second first exchange oα lastRootRow lastRoot low
      targetRow target onBranch noDrop below predicateMem layerMem historyMem history
  have fixedPredicate := lastFixed predicate predicateBelow
  have imagePredicate : predicate' = predicate :=
    lastArrow.1.1.1.2 predicate predicate' predicate predicateEdge fixedPredicate
  subst predicate'
  exact ⟨π, layer', lastMap, lastArrow, lastFixed, fixedPredicate, fixedIndex,
    layerEdge, layer'Mem, image, unique⟩

/-- Candidate indices below the candidate internal successor split into a
fixed-index case and a height-migration case.  The latter only transports the
strict bound and the Jensen layer; it does not assert a common successor test. -/
theoremₛ js_local_core_candidate_jensen_cut_bridge_l
    {ω zero one T Q G E A Degrees N L D α t c X R d Y S
      predicate β layer F αSuccessor lh : M.Domain}
    (tree : Js_phalanx_tables_d Z one lh T Q G E A Degrees N L D)
    (maps : Js_phalanx_actual_maps_d Z ω one T Q G D)
    (steps : ∀ i s, M.mem s lh → M.mem one s → M.SuccessorOf s i →
      It_step_d Z ω T Q G E i s)
    (limits : ∀ s, M.mem s lh → M.mem one s → M.IsLimitOrdinal s →
      It_limit_d T Q G s)
    (sources : ∀ i d, Rd_entry_d i d Q → It_source_d Z ω d)
    (literal : ∀ i d, Rd_entry_d i d Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) d)
    (second : M.SuccessorOf one zero)
    (first : Js_first_exchange_d T E N) (exchange : Rd_entry_d zero α N)
    (oα : M.IsOrdinal α)
    (lastRootRow : Rd_entry_d one c Q) (lastRoot : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (low : M.MemberSubset α X)
    (targetRow : Rd_entry_d t d Q) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (onBranch : Rd_entry_d one t T)
    (noDrop : ∀ i, Rd_entry_d one i T → Rd_entry_d i t T → i ≠ one → ¬ M.mem i D)
    (oβ : M.IsOrdinal β)
    (successor : Js_internal_cardinal_successor_d Z X α αSuccessor)
    (belowSuccessor : M.mem β αSuccessor)
    (predicateMem : M.mem predicate X) (layerMem : M.mem layer X)
    (historyMem : M.mem F X) (history : Ra_history_d predicate β layer F) :
    ∃ π predicate' β' layer' successorImage,
      It_map_d G one t π ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y π ∧
      (∀ x, M.mem x α → Rd_entry_d x x π) ∧
      Rd_entry_d predicate predicate' π ∧ Rd_entry_d β β' π ∧
      Rd_entry_d layer layer' π ∧ Rd_entry_d αSuccessor successorImage π ∧
      M.mem β' successorImage ∧ M.mem layer' Y ∧ M.mem successorImage Y ∧
      Ja_value_d predicate' β' layer' ∧
      ((M.mem β α ∧ β' = β ∧
          ∀ tailLayer, Ja_value_d predicate' β tailLayer → layer' = tailLayer) ∨
        (α = β ∨ M.mem α β)) := by
  obtain_dep ⟨transitiveX, _pairs, _αMem, successorMem, _isSuccessor⟩ := successor
  have indexMem : M.mem β X := transitiveX αSuccessor successorMem β belowSuccessor
  obtain_dep ⟨π, predicate', β', layer', lastMap, lastArrow, lastFixed,
      predicateEdge, indexEdge, layerEdge, layer'Mem, image⟩ :=
    js_local_core_terminal_jensen_cut_image_l Z tree maps steps limits sources
      literal second first exchange oα lastRootRow lastRoot low
      targetRow target onBranch noDrop predicateMem indexMem layerMem historyMem history
  obtain_dep ⟨successorImage, successorImageMem, successorEdge⟩ :=
    lastArrow.1.1.2.2 αSuccessor successorMem
  have transportedBound : M.mem β' successorImage :=
    (Smap_d.member_l (kp_pair_l (ZF.modelsKP Z)) Z maps.omega lastRoot target lastArrow
      indexEdge successorEdge).mp belowSuccessor
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oβ oα with same | below | above
  · refine ⟨π, predicate', β', layer', successorImage, lastMap, lastArrow,
      lastFixed, predicateEdge, indexEdge, layerEdge, successorEdge,
      transportedBound, layer'Mem, successorImageMem, image, Or.inr (Or.inl same.symm)⟩
  · have fixedIndex := lastFixed β below
    have imageIndex : β' = β := lastArrow.1.1.1.2 β β' β indexEdge fixedIndex
    subst β'
    refine ⟨π, predicate', β, layer', successorImage, lastMap, lastArrow,
      lastFixed, predicateEdge, fixedIndex, layerEdge, successorEdge,
      transportedBound, layer'Mem, successorImageMem, image, Or.inl ⟨below, rfl, ?_⟩⟩
    intro tailLayer tailLevel
    exact ja_value_unique_l (ZF.models_kpi_l Z) image tailLevel
  · exact ⟨π, predicate', β', layer', successorImage, lastMap, lastArrow,
      lastFixed, predicateEdge, indexEdge, layerEdge, successorEdge,
      transportedBound, layer'Mem, successorImageMem, image, Or.inr (Or.inr above)⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

import Conjectures.YesMetaSetTheory.JensenSteelCollapseThickContinuity.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreInductiveJensenCut
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHistoryLocal
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHighHull


/-!
# Producing the bounded Jensen history on the actual candidate carrier

The round-109 terminal-cut bridge consumes a background certificate
`Ra_history_d predicate β layer F` together with `F ∈ X`.  This file produces
that certificate instead of assuming it.  The existing macrostep history theorem
`ra_history_local_l` works in a transitive carrier closed under the predicate;
the first theorem below transfers its output along a closed subcarrier of `X`.
The second theorem specializes this to a rudimentarily closed source carrier.

The terminal consumers use the same actual comparison map and the same
round-109 image theorem.  They do not introduce a second terminal comparison,
an external history or an extra assumption.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

section HistoryProduction

include Z

variable {A a Y C X : M.Domain}

/-- A closed transitive subcarrier produces the background history and the
    index membership needed by the round-109 terminal bridge.  No history or
    history function is an input. -/
theoremₛ js_local_core_candidate_history_of_closed_carrier_l
    (oa : M.IsOrdinal a)
    (level : Ja_value_d A a Y)
    (layerInCarrier : M.mem Y C)
    (carrierTrans : M.TransitiveSet C)
    (closedCarrier : Ra_closed_d A C)
    (carrierInside : M.MemberSubset C X) :
    ∃ F, M.mem F X ∧ Ra_history_d A a Y F ∧ M.mem a X ∧ M.mem Y X := by
  obtain_dep ⟨F, hFC, history⟩ :=
    ra_history_local_l Z oa level layerInCarrier carrierTrans closedCarrier
  have indexC : M.mem a C :=
    ra_index_mem_l (ZF.models_kpi_l Z) oa level layerInCarrier carrierTrans closedCarrier.1
  exact ⟨F, carrierInside F hFC, history, carrierInside a indexC,
    carrierInside Y layerInCarrier⟩

/-- On the actual source carrier, rudimentary closure plus membership of the
    predicate is exactly the closure needed by the macrostep history producer. -/
theoremₛ js_local_core_candidate_history_of_rudimentary_source_l
    (oa : M.IsOrdinal a)
    (level : Ja_value_d A a Y)
    (layerMem : M.mem Y X)
    (sourceTrans : M.TransitiveSet X)
    (closedSource : Rd_closed_d X)
    (predicateMem : M.mem A X) :
    ∃ F, M.mem F X ∧ Ra_history_d A a Y F ∧ M.mem a X := by
  obtain_dep ⟨F, historyMem, history, indexMem, _layerMem⟩ :=
    js_local_core_candidate_history_of_closed_carrier_l Z oa level layerMem
      sourceTrans (closedSource.with_pred_l (ZF.modelsKP Z) predicateMem) (fun _ h => h)
  exact ⟨F, historyMem, history, indexMem⟩

end HistoryProduction

section TerminalConsumers

variable {ω zero one T Q G E A Degrees N L D α t c X R d Y S
  predicate β layer lh : M.Domain}

/-- The produced history is consumed by the actual round-109 terminal-cut
    theorem.  The returned map is the map produced by the selected real
    comparison branch, and the returned layer is an actual tail Jensen layer. -/
theoremₛ js_local_core_terminal_jensen_cut_of_rudimentary_source_l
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
    (level : Ja_value_d predicate β layer)
    (predicateMem : M.mem predicate X) (layerMem : M.mem layer X)
    (sourceTrans : M.TransitiveSet X)
    (closedSource : Rd_closed_d X) :
    ∃ F π predicate' β' layer',
      M.mem F X ∧ Ra_history_d predicate β layer F ∧
      It_map_d G one t π ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y π ∧
      (∀ x, M.mem x α → Rd_entry_d x x π) ∧
      Rd_entry_d predicate predicate' π ∧ Rd_entry_d β β' π ∧
      Rd_entry_d layer layer' π ∧ M.mem layer' Y ∧
      Ja_value_d predicate' β' layer' := by
  obtain_dep ⟨F, historyMem, history, indexMem⟩ :=
    js_local_core_candidate_history_of_rudimentary_source_l Z oβ level layerMem
      sourceTrans closedSource predicateMem
  obtain_dep ⟨π, predicate', β', layer', lastMap, lastArrow, lastFixed,
      predicateEdge, indexEdge, layerEdge, layer'Mem, image⟩ :=
    js_local_core_terminal_jensen_cut_image_l Z tree maps steps limits sources
      literal second first exchange oα lastRootRow lastRoot low
      targetRow target onBranch noDrop predicateMem indexMem layerMem historyMem history
  exact ⟨F, π, predicate', β', layer', historyMem, history, lastMap, lastArrow,
    lastFixed, predicateEdge, indexEdge, layerEdge, layer'Mem, image⟩

/-- Fixed-index consumer for round 109.  The history is produced on the
    candidate carrier, then the existing terminal theorem fixes `β` below `α`
    and identifies the image with every actual tail layer at that index. -/
theoremₛ js_local_core_terminal_jensen_cut_fixed_below_of_rudimentary_source_l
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
    (oβ : M.IsOrdinal β)
    (level : Ja_value_d predicate β layer)
    (predicateMem : M.mem predicate X) (layerMem : M.mem layer X)
    (sourceTrans : M.TransitiveSet X)
    (closedSource : Rd_closed_d X) :
    ∃ F π predicate' layer',
      M.mem F X ∧ Ra_history_d predicate β layer F ∧
      It_map_d G one t π ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y π ∧
      (∀ x, M.mem x α → Rd_entry_d x x π) ∧
      Rd_entry_d predicate predicate' π ∧ Rd_entry_d β β π ∧
      Rd_entry_d layer layer' π ∧ M.mem layer' Y ∧
      Ja_value_d predicate' β layer' ∧
      ∀ tailLayer, Ja_value_d predicate' β tailLayer → layer' = tailLayer := by
  obtain_dep ⟨F, historyMem, history, _indexMem⟩ :=
    js_local_core_candidate_history_of_rudimentary_source_l Z oβ level layerMem
      sourceTrans closedSource predicateMem
  obtain_dep ⟨π, predicate', layer', lastMap, lastArrow, lastFixed,
      predicateEdge, fixedIndex, layerEdge, layer'Mem, image, unique⟩ :=
    js_local_core_terminal_jensen_cut_fixed_below_l Z tree maps steps limits sources
      literal second first exchange oα lastRootRow lastRoot low
      targetRow target onBranch noDrop below predicateMem layerMem historyMem history
  exact ⟨F, π, predicate', layer', historyMem, history, lastMap, lastArrow,
    lastFixed, predicateEdge, fixedIndex, layerEdge, layer'Mem, image, unique⟩

end TerminalConsumers

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

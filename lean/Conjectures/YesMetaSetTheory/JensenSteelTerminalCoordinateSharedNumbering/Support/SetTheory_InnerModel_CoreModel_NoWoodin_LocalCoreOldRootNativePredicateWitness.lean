import Conjectures.YesMetaSetTheory.JensenSteelTerminalSharedPairNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreNativeCutDisagreement


/-! # Native predicate witness for the old-root comparison
The two actual owner predicates have at most one extender at the first
disagreement index. The selected native row then belongs to its own predicate
alone. Its code and the comparison's leastness give the native cut inputs.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- Read the selected row and its native coordinates, and prove that the
competitor omits it. The owner table determines which predicate the
application supplies. -/
theoremₛ js_local_core_native_predicate_witness_l
    {ω Q E owners rows i index A B : M.Domain}
    (ownersFunction : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) owners)
    (application : Steel_indexed_application_d ω Q E owners rows i index)
    (ownerRow : Rd_entry_d i A owners)
    (first : Js_cover_first_disagreement_d A B index)
    (singleA : Js_cover_single_index_d A index)
    (singleB : Js_cover_single_index_d B index) :
    ∃ row point graph, Rd_entry_d i row rows ∧ Rd_triple_d row index point graph ∧
      M.mem row A ∧ ¬ M.mem row B := by
  obtain_dep ⟨_, actualOwner, row, _, point, _, _, graph, _, actualOwnerRow,
    rowEntry, rowMem, code, _, _, _, _⟩ := application
  have ownerEq := ownersFunction.2 i actualOwner A actualOwnerRow ownerRow
  have owned : M.mem row A := ownerEq ▸ rowMem
  exact ⟨row, point, graph, rowEntry, code, owned,
    first.selected_absent_l singleA singleB owned code⟩

/-- Drop-in producer for the native old-root indexed-length consumer.  The
comparison premise supplies the first disagreement and the exact cut-domain
premise; the native row supplies the previously missing local sequence
disagreement at the cut. -/
theoremₛ js_local_core_right_indexed_length_witness_native_predicate_l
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
      ∃ j B, Rd_entry_d j B competitorOwners ∧
        Js_cover_first_disagreement_d A B index ∧
        Js_cover_single_index_d A index ∧ Js_cover_single_index_d B index ∧ index = α) :
    Nonempty (Js_local_core_right_indexed_length_witness_d ω κ α) := by
  refine js_local_core_right_indexed_length_witness_native_l Z
    (competitorOwners := competitorOwners) tree empty root tw
    targetRow target ty literal terminal critical indexed oα ?_
  intro i index A application ownerRow
  obtain_dep ⟨j, B, competitorOwnerRow, first, singleA, singleB, indexEq⟩ :=
    comparison i index A application ownerRow
  obtain_dep ⟨row, point, graph, _, code, owned, absent⟩ :=
    js_local_core_native_predicate_witness_l Z ownersFunction application ownerRow
      first singleA singleB
  have cutCode : Rd_triple_d row α point graph := indexEq ▸ code
  have cutFirst : Js_cover_first_disagreement_d A B α := by
    subst α
    exact first
  exact ⟨j, B, competitorOwnerRow, first,
    ⟨row, point, graph, cutCode, Or.inl ⟨owned, absent⟩⟩, cutFirst.below⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

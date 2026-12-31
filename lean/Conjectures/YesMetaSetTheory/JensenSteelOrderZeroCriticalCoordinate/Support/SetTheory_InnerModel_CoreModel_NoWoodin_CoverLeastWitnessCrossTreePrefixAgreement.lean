import Conjectures.YesMetaSetTheory.JensenSteelOrderedCoverWitnessCuts.CoverLeastWitnessCoherentPrefixes
import YesMetaZFC.SetTheory.Collapse.RelationBounded

/-!
# Claim 5.4: Comparison at a common strategy limit

Two presentations of the same strategy-branch quotient have the same actual
transitive target. The two original model tables therefore agree at that limit
node. The final theorem uses this agreement to complete a restriction and pass
it to the ordered-cut nesting theorem.
-/


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- Both presentations collapse the same relation on the common branch quotient.
The equality of model codes follows from equality of the actual transitive
carriers. Each use of function uniqueness stays within its own model graph. -/
theoremₛ js_least_witness_common_limit_model_iff_l
    {ω a s t δ C R c X S f d Y T g : M.Domain}
    {v w : Fin 11 → M.Domain}
    (lower : Js_cover_tree_row_d Z ω a s v)
    (upper : Js_cover_tree_row_d Z ω a t w)
    (lowerRow : Rd_entry_d δ c (v 2)) (upperRow : Rd_entry_d δ d (w 2))
    (lowerModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X S) (upperModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y T)
    (lowerCollapse : Wc_iso_d C R X f) (upperCollapse : Wc_iso_d C R Y g) :
    ∀ e, Rd_entry_d δ e (v 2) ↔ Rd_entry_d δ e (w 2) := by
  have carrier := lowerCollapse.unique_l Z upperCollapse
  have code : c = d := (smem_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 (carrier ▸ lowerModel) upperModel).1
  subst d
  intro e
  exact ⟨fun row => lower.tree.models.2 δ c e lowerRow row ▸ upperRow,
    fun row => upper.tree.models.2 δ c e upperRow row ▸ lowerRow⟩

/-- The other columns and the model rows off the selected limit node are
checked independently. The common quotient fills the missing model row; the
resulting cut is compared with another actual cut of the upper tree. -/
theoremₛ js_least_witness_nested_cut_of_common_limit_l
    {ω a s t δ C R c X S f d Y T g : M.Domain}
    {v w u : Fin 11 → M.Domain}
    (lower : Js_cover_tree_row_d Z ω a s v)
    (upper : Js_cover_tree_row_d Z ω a t w)
    (δv : M.mem δ (v 0))
    (lowerRow : Rd_entry_d δ c (v 2)) (upperRow : Rd_entry_d δ d (w 2))
    (lowerModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X S) (upperModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y T)
    (lowerCollapse : Wc_iso_d C R X f) (upperCollapse : Wc_iso_d C R Y g)
    (order : ∀ i j, Rd_entry_d i j (v 1) ↔ Rd_entry_d i j (w 1) ∧ M.mem j (v 0))
    (oldModels : ∀ i e, i ≠ δ →
      (Rd_entry_d i e (v 2) ↔ M.mem i (v 0) ∧ Rd_entry_d i e (w 2)))
    (maps : ∀ i j h, It_map_d (v 3) i j h ↔ M.mem j (v 0) ∧ It_map_d (w 3) i j h)
    (moves : ∀ i p, Rd_entry_d i p (v 4) ↔
      (∃ j, M.mem j (v 0) ∧ M.SuccessorOf j i) ∧ Rd_entry_d i p (w 4))
    (applied : ∀ i e, Rd_entry_d i e (v 5) ↔ M.mem i (v 0) ∧ Rd_entry_d i e (w 5))
    (degree : ∀ i k, Rd_entry_d i k (v 6) ↔ M.mem i (v 0) ∧ Rd_entry_d i k (w 6))
    (nu : ∀ i n, Rd_entry_d i n (v 7) ↔
      (∃ j, M.mem j (v 0) ∧ M.SuccessorOf j i) ∧ Rd_entry_d i n (w 7))
    (lambdaRow : ∀ i l, Rd_entry_d i l (v 8) ↔
      (∃ j, M.mem j (v 0) ∧ M.SuccessorOf j i) ∧ Rd_entry_d i l (w 8))
    (drop : ∀ i, M.mem i (v 9) ↔ M.mem i (w 9) ∧ M.mem i (v 0))
    (predicates : ∀ i A, Rd_entry_d i A (v 10) ↔ M.mem i (v 0) ∧ Rd_entry_d i A (w 10))
    (cut : Js_cover_tree_restriction_d u w)
    (inside : M.MemberSubset (v 0) (u 0)) :
    Js_cover_tree_restriction_d v u ∧
    ∀ e, Rd_entry_d δ e (v 2) ↔ Rd_entry_d δ e (w 2) := by
  have terminal := js_least_witness_common_limit_model_iff_l Z lower upper lowerRow upperRow
    lowerModel upperModel lowerCollapse upperCollapse
  have models (i e : M.Domain) :
      Rd_entry_d i e (v 2) ↔ M.mem i (v 0) ∧ Rd_entry_d i e (w 2) := by
    by_cases same : i = δ
    · subst i
      exact (terminal e).trans ⟨fun row => ⟨δv, row⟩, And.right⟩
    · exact oldModels i e same
  have restriction : Js_cover_tree_restriction_d v w :=
    ⟨⟨order, models, maps, moves, applied, degree, nu, lambdaRow, drop⟩, predicates⟩
  exact ⟨Js_cover_tree_restriction_d.of_ordered_cuts_l restriction cut inside, terminal⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

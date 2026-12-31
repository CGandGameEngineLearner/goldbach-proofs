import Conjectures.YesMetaSetTheory.JensenSteelOrderedCoverWitnessCuts.CoverLeastWitnessCoherentPrefixes
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxCanonicalLimitExtension.PhalanxLimitSparseMaps
import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement.PhalanxLimitTableMerge
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.StepSyntax

/-! # Claim 5.4: the first common passive successor -/


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ js_passive_first_move_payload_impossible_l
    {p κ ℓ F : M.Domain} (empty : ∀ x, ¬ M.mem x p)
    (payload : It_payload_d p κ ℓ F) : False := by
  obtain_dep ⟨_, pair, _⟩ := payload
  obtain_dep ⟨q, _, _, _, read⟩ := pair
  exact empty q ((read q).mpr (Or.inl rfl))

/-- The comparison has put an empty operation at this successor. An entry of
the applied-source table has to come from an actual extender application at
the same operation key. These are conditions on one presentation. -/
structure Js_cover_passive_choice_d
    (Z : M.Models ZF) (ω i j : M.Domain) (v : Fin 11 → M.Domain) : Prop where
  step : It_step_d Z ω (v 1) (v 2) (v 3) (v 4) i j
  chosen : ∃ p, Rd_entry_d i p (v 4) ∧ ∀ x, ¬ M.mem x p
  applied_origin : ∀ b, Rd_entry_d j b (v 5) →
    ∃ p κ ℓ F, Rd_entry_d i p (v 4) ∧ It_payload_d p κ ℓ F

private structure Js_cover_passive_readback_d
    (I : kpair_convention_l.Interpretation M)
    (ω i j c X p f : M.Domain) (v : Fin 11 → M.Domain) : Prop where
  operation : Rd_entry_d i p (v 4)
  empty : ∀ x, ¬ M.mem x p
  predecessor : It_pred_d (v 1) i j
  target : Rd_entry_d j c (v 2)
  edge : It_map_d (v 3) i j f
  embedding : Smap_d I ω c c X X f
  fixed : ∀ x y, Rd_entry_d x y f → x = y
  no_applied : ∀ b, ¬ Rd_entry_d j b (v 5)
  no_drop : ¬ M.mem j (v 9)

private theoremₛ js_cover_passive_choice_readback_l
    {ω a s i j c X R : M.Domain} {v : Fin 11 → M.Domain}
    (row : Js_cover_tree_row_d Z ω a s v) (hj : M.mem j (v 0))
    (successor : M.SuccessorOf j i) (choice : Js_cover_passive_choice_d Z ω i j v)
    (owner : Rd_entry_d i c (v 2)) (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R) :
    ∃ p f, Js_cover_passive_readback_d (kp_pair_l (ZF.modelsKP Z)) ω i j c X p f v := by
  obtain_dep ⟨p, operation, empty⟩ := choice.chosen
  obtain_dep ⟨k, c₀, _, b, f, q, pred, owner₀, _, target, edge, move, kind⟩ :=
    choice.step
  have sameOperation := row.tree.moves.2 i q p move operation
  subst q
  have sameOwner := row.tree.models.2 i c₀ c owner₀ owner
  subst c₀
  rcases kind with ⟨_, samePred, sameTarget, fixed⟩ | active
  · subst k b
    have typed := row.maps.typed i j f c X R c X R edge owner target model model
    refine ⟨p, f, operation, empty, pred, target, edge, typed, fixed, ?_, ?_⟩
    · intro b applied
      obtain_dep ⟨q, κ, ℓ, F, move, payload⟩ := choice.applied_origin b applied
      have same := row.tree.moves.2 i q p move operation
      exact js_passive_first_move_payload_impossible_l empty (same ▸ payload)
    · intro drop
      have same := row.tree.map_drop i j f j edge drop
        (row.tree.map_order i j f edge) (row.tree.order.refl j hj)
      exact KP.mem_irrefl_d (ZF.modelsKP Z) i (same ▸ successor.predecessor_mem)
  · obtain_dep ⟨κ, ℓ, F, _, _, _, _, payload, _⟩ := active
    exact (js_passive_first_move_payload_impossible_l empty payload).elim

private theoremₛ js_cover_fixed_map_entries_l
    {ω c d X Y f : M.Domain}
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y f)
    (fixed : ∀ x y, Rd_entry_d x y f → x = y) :
    ∀ x y, Rd_entry_d x y f ↔ M.mem x X ∧ x = y := by
  intro x y
  constructor
  · intro xy
    exact ⟨map.1.1.input_mem_of_pairMember xy, fixed x y xy⟩
  · rintro ⟨hx, rfl⟩
    obtain_dep ⟨y, _, xy⟩ := map.1.1.2.2 x hx
    exact (fixed x y xy).symm ▸ xy

/-- The original tables agree at the new operation and application keys,
and at the new model and its actual incoming successor arrow. The common
model and predecessor column are read from the actual common old initialSegment. -/
theoremₛ js_least_witness_first_passive_move_agreement_l
    {ω a s t i j : M.Domain} {old v w : Fin 11 → M.Domain}
    (oldRow : Js_cover_tree_row_d Z ω a j old)
    (lower : Js_cover_tree_row_d Z ω a s v)
    (upper : Js_cover_tree_row_d Z ω a t w)
    (height : old 0 = j) (lowerOld : Js_cover_tree_restriction_d old v)
    (upperOld : Js_cover_tree_restriction_d old w)
    (jv : M.mem j (v 0)) (jw : M.mem j (w 0)) (successor : M.SuccessorOf j i)
    (leftChoice : Js_cover_passive_choice_d Z ω i j v)
    (rightChoice : Js_cover_passive_choice_d Z ω i j w) :
    (∀ p, Rd_entry_d i p (v 4) ↔ Rd_entry_d i p (w 4)) ∧
    (∀ b, Rd_entry_d j b (v 5) ↔ Rd_entry_d j b (w 5)) ∧
    (∀ b, Rd_entry_d j b (v 2) ↔ Rd_entry_d j b (w 2)) ∧
    (∀ f, It_map_d (v 3) i j f ↔ It_map_d (w 3) i j f) ∧
    (∀ k, Rd_entry_d k j (v 1) ↔ Rd_entry_d k j (w 1)) ∧
    (M.mem j (v 9) ↔ M.mem j (w 9)) := by
  have hi : M.mem i (old 0) := height.symm ▸ successor.predecessor_mem
  obtain_dep ⟨c, oldCode⟩ := (oldRow.tree.model_domain i).mp hi
  obtain_dep ⟨X, R, model, _⟩ := oldRow.literal i c oldCode
  have ownerV := ((lowerOld.tables.model i c).mp oldCode).2
  have ownerW := ((upperOld.tables.model i c).mp oldCode).2
  obtain_dep ⟨p, f, left⟩ :=
    js_cover_passive_choice_readback_l Z lower jv successor leftChoice ownerV model.1
  obtain_dep ⟨q, g, right⟩ :=
    js_cover_passive_choice_readback_l Z upper jw successor rightChoice ownerW model.1
  have sameOperation : p = q :=
    Z.1.eq_of_same_members p q (fun x => iff_of_false (left.empty x) (right.empty x))
  have sameArrow : f = g :=
    left.embedding.1.1.1.1.eq_of_pairMember_iff Z.1 right.embedding.1.1.1.1 (fun x y =>
      (js_cover_fixed_map_entries_l Z left.embedding left.fixed x y).trans
        (js_cover_fixed_map_entries_l Z right.embedding right.fixed x y).symm)
  subst q g
  refine ⟨?_, fun b => iff_of_false (left.no_applied b) (right.no_applied b),
    ?_, ?_, ?_, iff_of_false left.no_drop right.no_drop⟩
  · intro q
    exact ⟨fun h => lower.tree.moves.2 i p q left.operation h ▸ right.operation,
      fun h => upper.tree.moves.2 i p q right.operation h ▸ left.operation⟩
  · intro b
    exact ⟨fun h => lower.tree.models.2 j c b left.target h ▸ right.target,
      fun h => upper.tree.models.2 j c b right.target h ▸ left.target⟩
  · intro g
    exact ⟨fun h => js_phalanx_sparse_map_unique_l Z lower.tree.maps left.edge h ▸ right.edge,
      fun h => js_phalanx_sparse_map_unique_l Z upper.tree.maps right.edge h ▸ left.edge⟩
  · intro k
    have previous : Rd_entry_d k i (v 1) ↔ Rd_entry_d k i (w 1) :=
      ((lowerOld.tables.order k i).trans (and_iff_left hi)).symm.trans
        ((upperOld.tables.order k i).trans (and_iff_left hi))
    exact (left.predecessor.2 k).trans
      ((or_congr Iff.rfl previous).trans (right.predecessor.2 k).symm)

/-- Extend the common old cut through the passive successor and feed the
result into the ordered-cut consumer. The remaining successor inputs concern
the other incoming arrows and the degree, exchange and predicate columns. -/
theoremₛ js_least_witness_nested_cut_of_first_passive_move_l
    {ω a s t i j ν exchangeValue degree predicate : M.Domain}
    {old v w u : Fin 11 → M.Domain}
    (oldRow : Js_cover_tree_row_d Z ω a j old)
    (lower : Js_cover_tree_row_d Z ω a s v)
    (upper : Js_cover_tree_row_d Z ω a t w)
    (height : old 0 = j) (lowerOld : Js_cover_tree_restriction_d old v)
    (upperOld : Js_cover_tree_restriction_d old w)
    (last : M.SuccessorOf (v 0) j) (jw : M.mem j (w 0))
    (successor : M.SuccessorOf j i)
    (leftChoice : Js_cover_passive_choice_d Z ω i j v)
    (rightChoice : Js_cover_passive_choice_d Z ω i j w)
    (incoming : ∀ k f, k ≠ i → (It_map_d (v 3) k j f ↔ It_map_d (w 3) k j f))
    (lowerNu : Rd_entry_d i ν (v 7)) (upperNu : Rd_entry_d i ν (w 7))
    (lowerLambda : Rd_entry_d i exchangeValue (v 8)) (upperLambda : Rd_entry_d i exchangeValue (w 8))
    (lowerDegree : Rd_entry_d j degree (v 6)) (upperDegree : Rd_entry_d j degree (w 6))
    (lowerPredicate : Rd_entry_d j predicate (v 10))
    (upperPredicate : Rd_entry_d j predicate (w 10))
    (cut : Js_cover_tree_restriction_d u w)
    (inside : M.MemberSubset (v 0) (u 0)) :
    Js_cover_tree_restriction_d v w ∧ Js_cover_tree_restriction_d v u := by
  obtain ⟨move, applied, model, edge, order, drop⟩ :=
    js_least_witness_first_passive_move_agreement_l Z oldRow lower upper height lowerOld upperOld
      last.predecessor_mem jw successor leftChoice rightChoice
  have entryEq {P Q key val : M.Domain}
      (left : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) P) (right : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Q)
      (p : Rd_entry_d key val P) (q : Rd_entry_d key val Q)
      (b : M.Domain) : Rd_entry_d key b P ↔ Rd_entry_d key b Q :=
    ⟨fun h => left.2 key val b p h ▸ q, fun h => right.2 key val b q h ▸ p⟩
  have nodeRead (P : (Fin 11 → M.Domain) → M.Domain → Prop)
      (oldV : ∀ k, P old k ↔ M.mem k (old 0) ∧ P v k)
      (oldW : ∀ k, P old k ↔ M.mem k (old 0) ∧ P w k)
      (bound : ∀ k, P v k → M.mem k (v 0))
      (top : P v j ↔ P w j) :
      ∀ k, P v k ↔ M.mem k (v 0) ∧ P w k := by
    intro k
    have agrees (hk : M.mem k (v 0)) : P v k ↔ P w k := by
      rcases (last k).mp hk with before | same
      · have oldK : M.mem k (old 0) := height.symm ▸ before
        exact ((oldV k).trans (and_iff_right oldK)).symm.trans
          ((oldW k).trans (and_iff_right oldK))
      · have eq := Z.1.eq_of_same_members k j same
        subst k
        exact top
    exact ⟨fun h => ⟨bound k h, (agrees (bound k h)).mp h⟩,
      fun ⟨hk, h⟩ => (agrees hk).mpr h⟩
  have successorRead (P : (Fin 11 → M.Domain) → M.Domain → Prop)
      (oldV : ∀ k, P old k ↔ (∃ n, M.mem n (old 0) ∧ M.SuccessorOf n k) ∧ P v k)
      (oldW : ∀ k, P old k ↔ (∃ n, M.mem n (old 0) ∧ M.SuccessorOf n k) ∧ P w k)
      (bound : ∀ k, P v k → ∃ n, M.mem n (v 0) ∧ M.SuccessorOf n k)
      (top : P v i ↔ P w i) :
      ∀ k, P v k ↔ (∃ n, M.mem n (v 0) ∧ M.SuccessorOf n k) ∧ P w k := by
    intro k
    have agrees (enabled : ∃ n, M.mem n (v 0) ∧ M.SuccessorOf n k) : P v k ↔ P w k := by
      obtain ⟨n, hn, step⟩ := enabled
      rcases (last n).mp hn with before | same
      · have oldK : ∃ n, M.mem n (old 0) ∧ M.SuccessorOf n k :=
          ⟨n, height.symm ▸ before, step⟩
        exact ((oldV k).trans (and_iff_right oldK)).symm.trans
          ((oldW k).trans (and_iff_right oldK))
      · have eq := Z.1.eq_of_same_members n j same
        subst n
        have oi := (lower.tree.order.ordinal.mem last.predecessor_mem).mem successor.predecessor_mem
        have ki : k = i := (successor.predecessor_eq Z.1 oi step).symm
        subst k
        exact top
    exact ⟨fun h => ⟨bound k h, (agrees (bound k h)).mp h⟩,
      fun ⟨hk, h⟩ => (agrees hk).mpr h⟩
  have restriction : Js_cover_tree_restriction_d v w := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro k n
      exact (nodeRead (fun row n => Rd_entry_d k n (row 1))
        (fun n => (lowerOld.tables.order k n).trans and_comm)
        (fun n => (upperOld.tables.order k n).trans and_comm)
        (fun n h => (lower.tree.order.bound k n h).2) (order k) n).trans and_comm
    · intro n b
      exact nodeRead (fun row n => Rd_entry_d n b (row 2))
        (fun n => lowerOld.tables.model n b) (fun n => upperOld.tables.model n b)
        (fun n h => (lower.tree.model_domain n).mpr ⟨b, h⟩) (model b) n
    · intro k n f
      have top : It_map_d (v 3) k j f ↔ It_map_d (w 3) k j f := by
        by_cases eq : k = i
        · subst k
          exact edge f
        · exact incoming k f eq
      exact nodeRead (fun row n => It_map_d (row 3) k n f)
        (fun n => lowerOld.tables.map k n f) (fun n => upperOld.tables.map k n f)
        (fun n h => (lower.tree.order.bound k n (lower.tree.map_order k n f h)).2) top n
    · intro k p
      exact successorRead (fun row k => Rd_entry_d k p (row 4))
        (fun k => lowerOld.tables.move k p) (fun k => upperOld.tables.move k p)
        (fun k h => ((lower.tree.move_domain k).mp ⟨p, h⟩).2) (move p) k
    · intro n b
      exact nodeRead (fun row n => Rd_entry_d n b (row 5))
        (fun n => lowerOld.tables.applied n b) (fun n => upperOld.tables.applied n b)
        (fun n h => (lower.tree.applied_bound n b h).1) (applied b) n
    · intro n d
      exact nodeRead (fun row n => Rd_entry_d n d (row 6))
        (fun n => lowerOld.tables.degree n d) (fun n => upperOld.tables.degree n d)
        (fun n h => (lower.tree.degree_domain n).mpr ⟨d, h⟩)
        (entryEq lower.tree.degrees upper.tree.degrees lowerDegree upperDegree d) n
    · intro k b
      exact successorRead (fun row k => Rd_entry_d k b (row 7))
        (fun k => lowerOld.tables.nu k b) (fun k => upperOld.tables.nu k b)
        (fun k h => (lower.tree.nu_domain k).mp ⟨b, h⟩)
        (entryEq lower.tree.nus upper.tree.nus lowerNu upperNu b) k
    · intro k b
      exact successorRead (fun row k => Rd_entry_d k b (row 8))
        (fun k => lowerOld.tables.lambda k b) (fun k => upperOld.tables.lambda k b)
        (fun k h => (lower.tree.lambda_domain k).mp ⟨b, h⟩)
        (entryEq lower.tree.lambdas upper.tree.lambdas lowerLambda upperLambda b) k
    · intro n
      exact (nodeRead (fun row n => M.mem n (row 9))
        (fun n => (lowerOld.tables.drop n).trans and_comm)
        (fun n => (upperOld.tables.drop n).trans and_comm)
        (fun n h => (lower.tree.drop_bound n h).1) drop n).trans and_comm
    · intro n b
      exact nodeRead (fun row n => Rd_entry_d n b (row 10))
        (fun n => lowerOld.predicates n b) (fun n => upperOld.predicates n b)
        (fun n h => (lower.predicates.2.2 n).mpr ⟨b, h⟩)
        (entryEq lower.predicates.2.1 upper.predicates.2.1 lowerPredicate upperPredicate b) n
  exact ⟨restriction, Js_cover_tree_restriction_d.of_ordered_cuts_l restriction cut inside⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

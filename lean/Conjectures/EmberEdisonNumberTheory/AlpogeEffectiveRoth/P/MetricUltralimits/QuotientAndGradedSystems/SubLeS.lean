module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.ExistsLimSig
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.ComapSubmodule

@[expose] public section

open MeasureTheory
noncomputable section
namespace ArithmeticProofFramework.ComplSubsetComplComplUnionTheory
universe u
open SubmoduleSystem SubmoduleSystem.Sub FiniteMassSubmoduleSystem

variable {R : Type} [CommRing R] {M : FiniteMassSubmoduleSystem.{u} R} {Ω : Type*} [MeasurableSpace Ω] (C : MeasurableSpaceMeasureFinCellData Ω (M.Sub Unit))

theorem subalgebraEndEqSub : ∃ e : Set Ω → M.toSubmoduleSystem.subalgebraEnd, ∀ E, MeasurableSet E →
    e E * e E = e E ∧ Sub.subInProof_3 (e E) ⊤ = C.cell E ∧ Sub.subInProof_3 (1 - e E) ⊤ = C.cell Eᶜ := by
  classical
  choose e he using fun E (hE : MeasurableSet E) => mulEqSub (C.isComplCell hE)
  exact ⟨fun E => if hE : MeasurableSet E then e E hE else 0, fun E hE => by simpa only [hE, dite_true] using he E hE⟩

theorem fEqG_27 {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) {f g : M.toSubmoduleSystem.subalgebraEnd}
    (h : ∀ G, MeasurableSet G → (G ⊆ E ∨ G ⊆ Eᶜ) → (G ⊆ F ∨ G ⊆ Fᶜ) →
      ∀ x ∈ (C.cell G).1, f.1 (x ()) = g.1 (x ())) : f = g := by
  have part : ∀ G, MeasurableSet G → (G ⊆ E ∨ G ⊆ Eᶜ) → (G ⊆ F ∨ G ⊆ Fᶜ) → C.cell G ≤ subInProof_18 (f - g) ⊥ :=
    fun G hG s t x hx => iffIffSub_2.2 (subIff_3.2 (funext fun _ => sub_eq_zero.2 (h G hG s t x hx)))
  have mulMemOfReal : ∀ G, MeasurableSet G → (G ⊆ E ∨ G ⊆ Eᶜ) → C.cell G ≤ subInProof_18 (f - g) ⊥ := fun G hG s => by
    rw [← Set.inter_union_compl G F, C.hCellIdentity_2 _ _ (hG.inter hF) (hG.inter hF.compl)]
    exact sup_le (part _ (hG.inter hF) (s.imp Set.inter_subset_left.trans Set.inter_subset_left.trans)
      (.inl Set.inter_subset_right)) (part _ (hG.inter hF.compl)
      (s.imp Set.inter_subset_left.trans Set.inter_subset_left.trans) (.inr Set.inter_subset_right))
  rw [← sub_eq_zero, ← subIff_8, ← le_bot_iff, galoisConnectionSub, ← (C.isComplCell hE).sup_eq_top]
  exact sup_le (mulMemOfReal E hE (.inl subset_rfl)) (mulMemOfReal _ hE.compl (.inr subset_rfl))

section cellInProof_8
variable {C} {e : Set Ω → M.toSubmoduleSystem.subalgebraEnd} (he : ∀ E, MeasurableSet E →
  e E * e E = e E ∧ Sub.subInProof_3 (e E) ⊤ = C.cell E ∧ Sub.subInProof_3 (1 - e E) ⊤ = C.cell Eᶜ)
  {E F G : Set Ω} {x : Unit → M.W}
include he

theorem cellBoundEventuallyLEEq (hE : MeasurableSet E) (hG : MeasurableSet G) (hx : x ∈ (C.cell G).1) (h : G ⊆ E) :
    (e E).1 (x ()) = x () :=
  linearMapCongrFunEq_3 (he E hE).1 ((he E hE).2.1.ge (C.cellBound hG hE (Filter.Eventually.of_forall fun _ hx => h hx) hx)) ()

theorem valueEqZero_563 (hE : MeasurableSet E) (hG : MeasurableSet G) (hx : x ∈ (C.cell G).1) (h : G ⊆ Eᶜ) :
    (e E).1 (x ()) = 0 :=
  valueEqZero_272 (by rw [mul_sub, mul_one, (he E hE).1, sub_self])
    ((he E hE).2.2.ge (C.cellBound hG hE.compl (Filter.Eventually.of_forall fun _ hx => h hx) hx)) ()

theorem univEqOne_3 : e Set.univ = 1 :=
  fEqG_27 C .univ .univ fun G hG _ _ _ hx => cellBoundEventuallyLEEq he .univ hG hx G.subset_univ

theorem interEqMul (hE : MeasurableSet E) (hF : MeasurableSet F) : e (E ∩ F) = e E * e F := by
  refine fEqG_27 C hE hF fun G hG s t x hx => ?_
  change _ = (e E).1 ((e F).1 (x ()))
  obtain t | t := t
  · rw [cellBoundEventuallyLEEq he hF hG hx t]
    obtain s | s := s
    · rw [cellBoundEventuallyLEEq he hE hG hx s, cellBoundEventuallyLEEq he (hE.inter hF) hG hx (Set.subset_inter s t)]
    · rw [valueEqZero_563 he hE hG hx s,
        valueEqZero_563 he (hE.inter hF) hG hx (s.trans (Set.compl_subset_compl.2 Set.inter_subset_left))]
  · rw [valueEqZero_563 he hF hG hx t, map_zero,
      valueEqZero_563 he (hE.inter hF) hG hx (t.trans (Set.compl_subset_compl.2 Set.inter_subset_right))]

theorem unionEqAdd_4 (hE : MeasurableSet E) (hF : MeasurableSet F) (h : Disjoint E F) : e (E ∪ F) = e E + e F := by
  refine fEqG_27 C hE hF fun G hG s t x hx => ?_
  change _ = (e E).1 (x ()) + (e F).1 (x ())
  obtain s | s := s
  · rw [cellBoundEventuallyLEEq he hE hG hx s, valueEqZero_563 he hF hG hx (s.trans h.subset_compl_right), add_zero,
      cellBoundEventuallyLEEq he (hE.union hF) hG hx (s.trans Set.subset_union_left)]
  · rw [valueEqZero_563 he hE hG hx s, zero_add]
    obtain t | t := t
    · rw [cellBoundEventuallyLEEq he hF hG hx t, cellBoundEventuallyLEEq he (hE.union hF) hG hx (t.trans Set.subset_union_right)]
    · rw [valueEqZero_563 he hF hG hx t, valueEqZero_563 he (hE.union hF) hG hx (Set.compl_union E F ▸ Set.subset_inter s t)]

theorem subLeS_2 (S : M.Sub Unit) : C.MeasurableSetCellCondition S ↔ ∀ E, MeasurableSet E → Sub.subInProof_3 (e E) S ≤ S :=
  forall₂_congr fun E hE => by rw [subIff_10 (he E hE).1, (he E hE).2.1, (he E hE).2.2]
end cellInProof_8

end ArithmeticProofFramework.ComplSubsetComplComplUnionTheory

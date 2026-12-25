module

public import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.Vojta.Main
public import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.Vojta.KrullDimension
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-! Weak Bombieri–Lang for the projective varieties in `OAI.NumberTheory.Vojta`. -/

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta

/-- Over a field finitely generated over `ℚ`, the rational points of a positive-dimensional,
geometrically integral projective variety of general type lie in a proper closed subset. -/
def WeakBombieriLang : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] (_ : (⊤ : IntermediateField ℚ K).FG)
    {X : Scheme.{0}} (π : X ⟶ sp K) [GeometricallyIntegral π] (_ : Projective π)
    (_ : 0 < topologicalKrullDim X) (_ : GeneralType π ∅),
    ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧
      ∀ p : sp K ⟶ X, p ≫ π = 𝟙 _ → Set.range p ⊆ Z

theorem weak_bombieri_lang_of_strong (setup : Setup) (strong : StrongBombieriLang) :
    WeakBombieriLang := by
  intro K _ _ hK X π _ hProjective hDim hGeneralType
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton π
  have : Nontrivial X := (nontrivial_iff_topologicalKrullDim_pos X).mpr hDim
  have hEmpty : (∅ : Set X) ≠ Set.univ := Set.empty_ne_univ
  have geometry := (setup.projective π hProjective).geometric ∅ isClosed_empty hEmpty
  have hPair : Pair π ∅ := geometry.pair_iff.mpr hGeneralType
  have hExceptional := geometry.pair hPair
  let outside := {p : sp K ⟶ X | p ≫ π = 𝟙 _ ∧ Set.range p ⊆ (E π ∅)ᶜ}
  have hFinite : outside.Finite := by
    simpa [outside, spMap] using
      (strong hK π hProjective ∅ isClosed_empty hEmpty hPair (K' := K)
        (IntermediateField.fg_top K K)).1 rfl
  have hClosed (p : sp K ⟶ X) (hp : p ≫ π = 𝟙 _) : IsClosed (Set.range p) := by
    have : IsClosedImmersion p := isClosedImmersion_of_comp_eq_id π p hp
    exact p.isClosedEmbedding.isClosed_range
  refine ⟨E π ∅ ∪ ⋃ p ∈ outside, Set.range p,
    hExceptional.closed.union (hFinite.isClosed_biUnion (fun p hp => hClosed p hp.1)), ?_, ?_⟩
  · intro hAll
    have hGeneric : genericPoint X ∈ E π ∅ ∪ ⋃ p ∈ outside, Set.range p := by
      rw [hAll]
      exact Set.mem_univ _
    rcases hGeneric with hE | hOutside
    · exact hExceptional.ne_univ
        (Set.eq_univ_of_univ_subset
          (((genericPoint_spec X).mem_closed_set_iff hExceptional.closed).mp hE))
    · obtain ⟨p, hp, hη⟩ := Set.mem_iUnion₂.mp hOutside
      have hRange := ((genericPoint_spec X).mem_closed_set_iff (hClosed p hp.1)).mp hη
      obtain ⟨a, b, hab⟩ := exists_pair_ne X
      obtain ⟨u, hu⟩ := hRange (Set.mem_univ a)
      obtain ⟨v, hv⟩ := hRange (Set.mem_univ b)
      exact hab (hu.symm.trans ((congrArg (fun t : sp K => p t) (Subsingleton.elim u v)).trans hv))
  · rintro p hp _ ⟨u, rfl⟩
    by_cases hE : p u ∈ E π ∅
    · exact Or.inl hE
    · have hRange : Set.range p ⊆ (E π ∅)ᶜ := by
        rintro _ ⟨v, rfl⟩
        exact Subsingleton.elim u v ▸ hE
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨p, ⟨hp, hRange⟩, Set.mem_range_self u⟩)

theorem weak_bombieri_lang : WeakBombieriLang :=
  weak_bombieri_lang_of_strong geometric_and_arithmetic_setup strong_bombieri_lang

end OAI.NumberTheory.Vojta

#print axioms OAI.NumberTheory.Vojta.weak_bombieri_lang_of_strong
#print axioms OAI.NumberTheory.Vojta.weak_bombieri_lang

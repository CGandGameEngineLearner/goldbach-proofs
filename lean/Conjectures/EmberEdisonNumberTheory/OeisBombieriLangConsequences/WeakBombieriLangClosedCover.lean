import Conjectures.EmberEdisonNumberTheory.OeisBombieriLangConsequences.WeakBombieriLang
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.Vojta.Noetherian

namespace OAI.NumberTheory.Vojta

open AlgebraicGeometry CategoryTheory TopologicalSpace

/-- Weak Bombieri–Lang gives a finite cover by proper irreducible closed subsets.
Each rational point factors topologically through one member of the cover. -/
theorem exists_finite_irreducible_cover_of_weak_bombieri_lang
    (weak : WeakBombieriLang) {K : Type} [Field K] [CharZero K]
    (hK : (⊤ : IntermediateField ℚ K).FG)
    {X : Scheme.{0}} (π : X ⟶ sp K) [GeometricallyIntegral π]
    (hProjective : Projective π) (hDim : 0 < topologicalKrullDim X)
    (hGeneralType : GeneralType π ∅) :
    ∃ C : Set (Set X), C.Finite ∧
      (∀ T ∈ C, IsClosed T ∧ IsIrreducible T ∧ T ≠ Set.univ) ∧
      ∀ p : sp K ⟶ X, p ≫ π = 𝟙 _ → ∃ T ∈ C, Set.range p ⊆ T := by
  obtain ⟨Z, hZclosed, hZproper, hZcovers⟩ := weak hK π hProjective hDim hGeneralType
  letI : IsProper π := (geometric_and_arithmetic_setup.projective π hProjective).proper
  letI : IsNoetherian X := isNoetherian_of_finiteType π
  obtain ⟨C, hCfinite, hCclosed, hCirreducible, hUnion⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible hZclosed
  refine ⟨C, hCfinite, ?_, ?_⟩
  · intro T hT
    refine ⟨hCclosed T hT, hCirreducible T hT, ?_⟩
    have hTZ : T ⊆ Z := by
      rw [hUnion]
      exact Set.subset_sUnion_of_mem hT
    intro h
    exact hZproper (Set.eq_univ_of_univ_subset (h ▸ hTZ))
  · intro p hp
    let k := IsLocalRing.closedPoint K
    have hk : p k ∈ ⋃₀ C := hUnion ▸ hZcovers p hp (Set.mem_range_self k)
    obtain ⟨T, hT, hkT⟩ := Set.mem_sUnion.mp hk
    refine ⟨T, hT, ?_⟩
    rintro _ ⟨u, rfl⟩
    exact Subsingleton.elim k u ▸ hkT

end OAI.NumberTheory.Vojta

#print axioms OAI.NumberTheory.Vojta.exists_finite_irreducible_cover_of_weak_bombieri_lang

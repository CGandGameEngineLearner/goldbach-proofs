import Conjectures.EmberEdisonNumberTheory.OeisBombieriLangConsequences.WeakBombieriLangSurfaceCover
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.Vojta.Geometry.NoetherianInduction
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.Transcendence.Geo.Point.Section

namespace OAI.NumberTheory.Vojta

open AlgebraicGeometry CategoryTheory

/-- Every rational point of a projective surface of general type factors over the
base field through one of finitely many integral closed subschemes of dimension at most one. -/
theorem exists_finite_integral_surface_cover_of_weak_bombieri_lang
    (weak : WeakBombieriLang) {K : Type} [Field K] [CharZero K]
    (hK : (⊤ : IntermediateField ℚ K).FG)
    {X : Scheme.{0}} (π : X ⟶ sp K) [GeometricallyIntegral π]
    (hProjective : Projective π) (hDim : topologicalKrullDim X = 2)
    (hGeneralType : GeneralType π ∅) :
    ∃ (ι : Type) (_ : Fintype ι) (Y : ι → Scheme.{0}) (i : ∀ j, Y j ⟶ X),
      (∀ j, IsIntegral (Y j) ∧ IsClosedImmersion (i j) ∧ topologicalKrullDim (Y j) ≤ 1) ∧
      ∀ p : sp K ⟶ X, p ≫ π = 𝟙 _ →
        ∃ (j : ι) (q : sp K ⟶ Y j), q ≫ i j = p ∧ q ≫ (i j ≫ π) = 𝟙 _ := by
  classical
  obtain ⟨C, hC, hClosed, hCover⟩ :=
    exists_finite_curve_cover_of_weak_bombieri_lang weak hK π hProjective hDim hGeneralType
  letI : Fintype C := hC.fintype
  have hSub (T : C) : ∃ (Y : Scheme.{0}) (i : Y ⟶ X),
      IsIntegral Y ∧ IsClosedImmersion i ∧ Set.range i = (T : Set X) :=
    Geometry.exists_closed_subvar (hClosed T T.property).1 (hClosed T T.property).2.1
  choose Y i hFacts using hSub
  have hRange (T : C) : Set.range (i T) = (T : Set X) := (hFacts T).2.2
  refine ⟨C, inferInstance, Y, i, ?_, ?_⟩
  · intro T
    letI : IsClosedImmersion (i T) := (hFacts T).2.1
    let e : Y T ≃ₜ Set.range (i T) := (i T).isClosedEmbedding.isEmbedding.toHomeomorph
    have hDimRange : topologicalKrullDim (Set.range (i T)) ≤ 1 := by
      rw [hRange T]
      exact (hClosed T T.property).2.2
    exact ⟨(hFacts T).1, inferInstance,
      (IsHomeomorph.topologicalKrullDim_eq e e.isHomeomorph).le.trans hDimRange⟩
  · intro p hp
    obtain ⟨T, hT, hImage⟩ := hCover p hp
    let j : C := ⟨T, hT⟩
    letI : IsClosedImmersion (i j) := (hFacts j).2.1
    obtain ⟨q, hq⟩ := IsClosedImmersion.exists_lift_of_reduced p (i j) (by
      rw [hRange j]
      exact hImage)
    exact ⟨j, q, hq, by rw [← Category.assoc, hq, hp]⟩

/-- An integral zero-dimensional component contributes at most one rational
point over the base field. -/
theorem subsingleton_sections_of_integral_dim_zero {K : Type} [Field K]
    {Y : Scheme.{0}} [IsIntegral Y] (π : Y ⟶ sp K)
    (hDim : topologicalKrullDim Y ≤ 0) :
    Subsingleton {q : sp K ⟶ Y // q ≫ π = 𝟙 _} := by
  have hY (x y : Y) : x = y := by
    by_contra h
    exact (not_lt_of_ge hDim) ((nontrivial_iff_topologicalKrullDim_pos Y).mp ⟨x, y, h⟩)
  constructor
  intro p q
  apply Subtype.ext
  haveI : IsClosedImmersion p.val := isClosedImmersion_of_comp_eq_id π p.val p.property
  obtain ⟨u, hu⟩ := IsClosedImmersion.exists_lift_of_reduced q.val p.val (by
    intro x _
    exact ⟨IsLocalRing.closedPoint K, hY _ _⟩)
  have hId : u = 𝟙 _ := by
    calc
      u = u ≫ 𝟙 _ := (Category.comp_id u).symm
      _ = u ≫ (p.val ≫ π) := by rw [p.property]
      _ = 𝟙 _ := by rw [← Category.assoc, hu, q.property]
  simpa only [hId, Category.id_comp] using hu

end OAI.NumberTheory.Vojta

#print axioms OAI.NumberTheory.Vojta.exists_finite_integral_surface_cover_of_weak_bombieri_lang
#print axioms OAI.NumberTheory.Vojta.subsingleton_sections_of_integral_dim_zero

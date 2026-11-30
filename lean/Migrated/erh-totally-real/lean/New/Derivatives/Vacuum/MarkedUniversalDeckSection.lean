import Lib.Shimura.DiagonalizableSectionWeights

/-! # Specialization of a single descended line frame on every deck translate -/

noncomputable section
open CategoryTheory AlgebraicGeometry New New.Variety
open scoped MonoidalCategory

namespace New.DiagonalizableSectionWeights

/-- Pull the *same* line comparison to the group algebra and translate on its
descended presentation. Every ground-ring character then specializes to the
ground-ring deck operator in the original frame. -/
theorem exists_deckTranslate_over_characters {R H : Type} [CommRing R] [CommGroup H]
    {A : Over (Spec (.of R))} {Z : Over (Spec (.of (MonoidAlgebra R H)))}
    (j : Z.left ⟶ A.left) (cart : IsPullback j Z.hom A.hom (specMap (algebraMap R (MonoidAlgebra R H))))
    {I J : Type} (L : LineBundle A.left I) (Q : LineBundle A.left J)
    (E : Q.H0 R →ₗ[R] L.H0 R) (hE : IsSectionLift L Q (𝟙 A.left) E)
    (F : Z ⟶ Z) (fixed : Q.pull j = (Q.pull j).pull F.left) (s : Q.H0 R) :
    ∃ S : (L.pull j).H0 (MonoidAlgebra R H),
      ∀ (χ : H →* R) (f : A ⟶ A) (hf : Q = Q.pull f.left),
      characterPoint j cart χ ≫ F.left ≫ j = f.left →
      sectionAtCharacter j cart L χ S = E (pullSections (RingHom.id R) (by simp) hf s) := by
  obtain ⟨w,hw⟩ := hE
  let C := MonoidAlgebra R H
  let wC (i : I × J) := (w i).pull j
  have fr : ((L.pull j).mul ((Q.pull j).pull (𝟙 Z.left)).inv).IsFrame wC := hw.1.pull j
  obtain ⟨lift,hl⟩ := exists_isPullbackVia (L := Q.pull j) (N := L.pull j) (𝟙 Z) wC fr
  let sc := pullSections (algebraMap R C) cart.w rfl s
  let deck := pullSections (RingHom.id C) (by simp) fixed sc
  refine ⟨lift deck,fun χ f hf comm ↦ H0_ext fun {i} h₁ h₂ ↦ ?_⟩
  let t := characterPoint j cart χ
  have tj : t ≫ j = 𝟙 A.left := cart.lift_fst _ _ _
  refine h₁.ext_of_dominant (𝟙 _) h₂ Q fun a B x hi ha ↦ ?_
  simp only [Category.comp_id] at hi ha ⊢
  have xj : (x ≫ t) ≫ j = x := by rw [Category.assoc,tj,Category.comp_id]
  have hi' : LandsIn (x ≫ t) ((L.pull j).opens i) := by
    change LandsIn ((x ≫ t) ≫ j) _
    rwa [xj]
  have ha' : LandsIn ((x ≫ t) ≫ (𝟙 Z.left)) ((Q.pull j).opens a) := by
    change LandsIn (((x ≫ t) ≫ 𝟙 _) ≫ j) _
    rwa [Category.comp_id,xj]
  change (lift deck).val i B (x ≫ t) = _
  rw [hl.2 deck i a B (x ≫ t) hi' ha',hw.2 _ i a B x hi (by simpa using ha)]
  change w (i,a) B ((x ≫ t) ≫ j) * s.val a B ((((x ≫ t) ≫ 𝟙 _) ≫ F.left) ≫ j) =
    w (i,a) B x * s.val a B ((x ≫ 𝟙 _) ≫ f.left)
  rw [xj,Category.comp_id,Category.comp_id,Category.assoc,Category.assoc,comm]

end New.DiagonalizableSectionWeights

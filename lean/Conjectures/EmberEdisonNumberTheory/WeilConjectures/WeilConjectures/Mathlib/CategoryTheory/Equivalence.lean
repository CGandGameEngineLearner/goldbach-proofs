/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.Equivalence

/-!
# Adjointification of a unit satisfying the triangle identity

`CategoryTheory.Equivalence.mk F G η ε` replaces the unit `η` by its adjointification
`CategoryTheory.Equivalence.adjointifyη η ε`, so that the triangle identity holds. If `η` and `ε`
already satisfy the triangle identity, the adjointification does not change `η`.

## Main results

- `CategoryTheory.Equivalence.adjointifyη_eq`: if `F η ≫ ε F = 𝟙`, then
  `adjointifyη η ε = η`.
- `CategoryTheory.Equivalence.conjugateComparison`, `CategoryTheory.Equivalence.conjugateBack`:
  conjugating an isomorphism `A ⋙ K ⋙ B⁻¹ ≅ Q` by equivalences `A`, `B`, and back; the round
  trip is the identity (`CategoryTheory.Equivalence.conjugateBack_conjugateComparison`).
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Equivalence

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {F : C ⥤ D}
  {G : D ⥤ C}

/-- If the unit `η` and the counit `ε` already satisfy the triangle identity
`F η ≫ ε F = 𝟙`, then the adjointification of `η` is `η`: both are sent by the faithful functor
`F` to the inverse of `ε F`. -/
lemma adjointifyη_eq (η : 𝟭 C ≅ F ⋙ G) (ε : G ⋙ F ≅ 𝟭 D)
    (h : ∀ X, F.map (η.hom.app X) ≫ ε.hom.app (F.obj X) = 𝟙 _) : adjointifyη η ε = η := by
  ext X
  apply (Equivalence.mk F G η ε).functor.map_injective
  change F.map _ = F.map _
  rw [← cancel_mono (ε.hom.app (F.obj X)), adjointify_η_ε, h]
  rfl

section Conjugation

variable {C₁ D₁ C₂ D₂ : Type*} [Category C₁] [Category D₁] [Category C₂] [Category D₂]
  (A : C₁ ≌ D₁) (B : C₂ ≌ D₂) {K : D₁ ⥤ D₂} {Q : C₁ ⥤ C₂}

/-- Transport an isomorphism `A ⋙ K ⋙ B⁻¹ ≅ Q` to `A⁻¹ ⋙ Q ⋙ B ≅ K`. -/
def conjugateComparison (β : A.functor ⋙ K ⋙ B.inverse ≅ Q) :
    A.inverse ⋙ Q ⋙ B.functor ≅ K :=
  let e : A.inverse ⋙ Q ⋙ B.functor ≅ (A.inverse ⋙ A.functor) ⋙ K ⋙ (B.inverse ⋙ B.functor) :=
    Functor.isoWhiskerLeft A.inverse (Functor.isoWhiskerRight β.symm B.functor)
  e ≪≫ Functor.isoWhiskerRight A.counitIso _ ≪≫ Functor.leftUnitor _ ≪≫
    Functor.isoWhiskerLeft _ B.counitIso ≪≫ Functor.rightUnitor _

/-- Transport an isomorphism `A⁻¹ ⋙ Q ⋙ B ≅ K` back to `A ⋙ K ⋙ B⁻¹ ≅ Q`, using the units
and explicit associators. -/
def conjugateBack (φ : A.inverse ⋙ Q ⋙ B.functor ≅ K) :
    A.functor ⋙ K ⋙ B.inverse ≅ Q :=
  Functor.isoWhiskerLeft A.functor (Functor.isoWhiskerRight φ.symm B.inverse) ≪≫
    Functor.isoWhiskerLeft A.functor (Functor.associator _ _ _) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight A.unitIso.symm _ ≪≫ Functor.leftUnitor _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ B.unitIso.symm ≪≫ Functor.rightUnitor _

theorem conjugateBack_conjugateComparison (β : A.functor ⋙ K ⋙ B.inverse ≅ Q) :
    conjugateBack A B (conjugateComparison A B β) = β := by
  ext M
  simp only [conjugateBack, conjugateComparison, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    Iso.symm_inv, NatTrans.comp_app, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_inv, Functor.isoWhiskerRight_inv, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.leftUnitor_hom_app, Functor.leftUnitor_inv_app, Functor.rightUnitor_hom_app,
    Functor.rightUnitor_inv_app, Category.id_comp, Functor.comp_obj,
    Functor.comp_map, Functor.map_comp, Category.assoc]
  erw [Category.id_comp, Category.comp_id]
  have hn := B.unitIso.inv.naturality
    (B.inverse.map (K.map (A.counitIso.inv.app (A.functor.obj M))) ≫
      β.hom.app (A.inverse.obj (A.functor.obj M)) ≫ Q.map (A.unitIso.inv.app M))
  simp only [Functor.comp_map, Functor.id_map, Functor.map_comp, Category.assoc,
    Functor.comp_obj, Functor.id_obj] at hn
  rw [hn]
  have ht : B.inverse.map (B.counitIso.inv.app (K.obj (A.functor.obj M))) ≫
      B.unitIso.inv.app (B.inverse.obj (K.obj (A.functor.obj M))) = 𝟙 _ :=
    B.inverse_counitInv_comp _
  rw [reassoc_of% ht]
  have hc : A.counitIso.inv.app (A.functor.obj M) = A.functor.map (A.unitIso.hom.app M) :=
    A.counitInv_app_functor M
  have hb := β.hom.naturality (A.unitIso.hom.app M)
  simp only [Functor.comp_map] at hb
  rw [hc, ← Category.assoc]
  erw [hb]
  rw [Category.assoc, ← Q.map_comp, Iso.hom_inv_id_app]
  simp


end Conjugation

end CategoryTheory.Equivalence

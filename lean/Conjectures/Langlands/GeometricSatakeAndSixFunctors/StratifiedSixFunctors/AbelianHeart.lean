import Mathlib.CategoryTheory.Triangulated.TStructure.Heart
import Mathlib.CategoryTheory.Triangulated.TStructure.AbelianSubcategory
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts


/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
universe v v' u u'

open CategoryTheory CategoryTheory.Triangulated
namespace LFInfra.StratifiedSixFunctors.HeartTheory

open TStructure Category Limits Pretriangulated ZeroObject Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
  (t : TStructure C)

section Heart

variable [IsTriangulated C] (H : Type u') [Category.{v'} H] [Preadditive H] [t.Heart H]

omit [IsTriangulated C] in
variable {H} in
lemma ιHeart_hom_shift_eq_zero {X Y : H} {n : ℤ}
    (f : t.ιHeart.obj X ⟶ (t.ιHeart.obj Y)⟦n⟧) (hn : n < 0) : f = 0 :=
  have := t.isGE_shift (t.ιHeart.obj Y) 0 n (-n) (by lia)
  t.zero f 0 (-n) (by lia)

omit [IsTriangulated C] in
variable {H} in
lemma exists_ιHeart_obj_iso {X : C} (hX : t.heart X) :
    ∃ (Y : H), Nonempty (t.ιHeart.obj Y ≅ X) := by
  rw [← t.essImage_ιHeart H] at hX
  exact hX

lemma admissibleMorphism_ιHeart_eq_top :
    AbelianSubcategory.admissibleMorphism (t.ιHeart (H := H)) = ⊤ := by
  ext X₁ X₂ f₁
  simp only [MorphismProperty.top_apply, iff_true]
  intro X₃ f₂ f₃ hT
  have h₁ : t.IsLE X₃ 0 := t.isLE₂ _ (rot_of_distTriang _ hT) 0
    (inferInstanceAs (t.IsLE (t.ιHeart.obj X₂) 0))
    (by
      have := t.isLE_shift (t.ιHeart.obj X₁) 0 1 (-1) (by lia)
      exact t.isLE_of_le ((t.ιHeart.obj X₁)⟦(1 : ℤ)⟧) (-1) 0)
  have h₂ : t.IsGE X₃ (-1) := t.isGE₂ _ (rot_of_distTriang _ hT) (-1)
    (by exact t.isGE_of_ge (t.ιHeart.obj X₂) (-1) 0)
    (by exact t.isGE_shift (t.ιHeart.obj X₁) 0 1 (-1) (by lia))
  have hK : t.heart (((t.truncLE (-1)).obj X₃)⟦(-1 : ℤ)⟧) := by
    rw [mem_heart_iff]
    exact ⟨t.isLE_shift _ (-1) (-1) 0 (by lia), t.isGE_shift _ (-1) (-1) 0 (by lia)⟩
  have hQ : t.heart ((t.truncGE 0).obj X₃) := by
    rw [mem_heart_iff]
    constructor <;> infer_instance
  obtain ⟨K, ⟨eK⟩⟩ := exists_ιHeart_obj_iso t (H := H) hK
  obtain ⟨Q, ⟨eQ⟩⟩ := exists_ιHeart_obj_iso t (H := H) hQ
  have hT' := t.triangleLEGE_distinguished (-1) 0 (by lia) X₃
  let e₁ : (t.ιHeart.obj K)⟦(1 : ℤ)⟧ ≅ (t.truncLE (-1)).obj X₃ :=
    (shiftFunctor C (1 : ℤ)).mapIso eK ≪≫ (shiftFunctorCompIsoId C (-1) 1 (by lia)).app _
  refine ⟨K, Q, e₁.hom ≫ (t.truncLEι (-1)).app X₃, (t.truncGEπ 0).app X₃ ≫ eQ.inv,
    eQ.hom ≫ (t.truncGEδLE (-1) 0 (by lia)).app X₃ ≫ e₁.inv⟦(1 : ℤ)⟧',
    isomorphic_distinguished _ hT' _ (Triangle.isoMk _ _ e₁ (Iso.refl _) eQ ?_ ?_ ?_)⟩
  · dsimp; exact Category.comp_id _
  · dsimp; erw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]; rfl
  · dsimp; simp [← Functor.map_comp]; erw [Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id]; rfl

omit [IsTriangulated C] in
variable {H} in
lemma heart_biprod (X Y : H) : t.heart (t.ιHeart.obj X ⊞ t.ιHeart.obj Y) := by
  have hT := binaryBiproductTriangle_distinguished (t.ιHeart.obj X) (t.ιHeart.obj Y)
  rw [mem_heart_iff]
  exact ⟨t.isLE₂ _ hT 0 (inferInstanceAs (t.IsLE (t.ιHeart.obj X) 0))
    (inferInstanceAs (t.IsLE (t.ιHeart.obj Y) 0)),
    t.isGE₂ _ hT 0 (inferInstanceAs (t.IsGE (t.ιHeart.obj X) 0))
    (inferInstanceAs (t.IsGE (t.ιHeart.obj Y) 0))⟩

omit [IsTriangulated C] in
include t in
lemma hasBinaryBiproducts_heart : HasBinaryBiproducts H where
  has_binary_biproduct X Y := by
    obtain ⟨Z, ⟨e⟩⟩ := exists_ιHeart_obj_iso t (H := H) (heart_biprod t X Y)
    exact HasBinaryBiproduct.mk
      { bicone :=
          { pt := Z
            fst := (t.ιHeart (H := H)).preimage (e.hom ≫ biprod.fst)
            snd := (t.ιHeart (H := H)).preimage (e.hom ≫ biprod.snd)
            inl := (t.ιHeart (H := H)).preimage (biprod.inl ≫ e.inv)
            inr := (t.ιHeart (H := H)).preimage (biprod.inr ≫ e.inv)
            inl_fst := (t.ιHeart (H := H)).map_injective (by simp)
            inl_snd := (t.ιHeart (H := H)).map_injective (by simp)
            inr_fst := (t.ιHeart (H := H)).map_injective (by simp)
            inr_snd := (t.ιHeart (H := H)).map_injective (by simp) }
        isBilimit := isBinaryBilimitOfTotal _ ((t.ιHeart (H := H)).map_injective (by
          simp only [Functor.map_add, Functor.map_comp, Functor.map_preimage, CategoryTheory.Functor.map_id]
          have : e.hom ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫ e.inv = 𝟙 _ := by
            rw [biprod.total, id_comp, Iso.hom_inv_id]
          simpa only [Preadditive.comp_add, Preadditive.add_comp, assoc] using this)) }

omit [IsTriangulated C] in
include t in
lemma hasZeroObject_heart : HasZeroObject H := by
  obtain ⟨Z, ⟨e⟩⟩ := exists_ιHeart_obj_iso t (H := H) (X := 0) (by
    rw [mem_heart_iff]; constructor <;> infer_instance)
  refine ⟨Z, ?_⟩
  rw [IsZero.iff_id_eq_zero]
  exact (t.ιHeart (H := H)).map_injective
    (by rw [CategoryTheory.Functor.map_id, Functor.map_zero, ← IsZero.iff_id_eq_zero];
        exact IsZero.of_iso (isZero_zero C) e)

omit [IsTriangulated C] in
include t in
lemma hasFiniteProducts_heart : HasFiniteProducts H :=
  have := hasBinaryBiproducts_heart t H
  have := hasZeroObject_heart t H
  hasFiniteProducts_of_has_binary_and_terminal

/-- The heart of a t-structure on a triangulated category is an abelian category
([BBD, Théorème 1.3.6]). -/

noncomputable abbrev abelianHeart : Abelian H :=
  have := hasFiniteProducts_heart t H
  AbelianSubcategory.abelian t.ιHeart (fun _ _ _ f hn ↦ ιHeart_hom_shift_eq_zero t f hn)
    (admissibleMorphism_ιHeart_eq_top t H)

include t in
/-- The heart of a t-structure is idempotent complete. -/
theorem isIdempotentComplete_heart : IsIdempotentComplete H := by
  let := abelianHeart t H
  rw [Idempotents.isIdempotentComplete_iff_idempotents_have_kernels]
  intro X p _
  infer_instance
end Heart

/-- Canonical truncation at any cut, including bounds on the outer vertices. -/
theorem truncation_triangle [IsTriangulated C] (K : C) (n : ℤ) :
    (t.triangleLEGE n (n + 1) rfl).obj K ∈ distTriang C ∧
    t.IsLE ((t.truncLE n).obj K) n ∧ t.IsGE ((t.truncGE (n + 1)).obj K) (n + 1) :=
  ⟨t.triangleLEGE_distinguished n (n + 1) rfl K, inferInstance, inferInstance⟩

end LFInfra.StratifiedSixFunctors.HeartTheory

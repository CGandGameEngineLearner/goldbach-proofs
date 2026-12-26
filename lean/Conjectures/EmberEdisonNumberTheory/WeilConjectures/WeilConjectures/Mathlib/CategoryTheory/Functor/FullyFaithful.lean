/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.CategoryTheory.Yoneda

/-!
# Fully faithful functors and the Yoneda embedding

For a fully faithful functor `F : C ⥤ D` and `A : C`, the functor `T ↦ Hom(F T, F A)` is
isomorphic to `T ↦ Hom(T, A)`, naturally in `A` and `T`.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

universe v u₁ u₂

namespace CategoryTheory.Functor.FullyFaithful

variable {C : Type u₁} {D : Type u₂} [Category.{v} C] [Category.{v} D] {F : C ⥤ D}

/-- For a fully faithful functor `F`, the isomorphisms `Hom(F T, F A) ≅ Hom(T, A)`, natural in
`A` and `T`. -/
noncomputable def compYonedaCompWhiskeringLeftIso (hF : F.FullyFaithful) :
    F ⋙ yoneda ⋙ (whiskeringLeft _ _ _).obj F.op ≅ yoneda :=
  NatIso.ofComponents hF.opCompYonedaObjIso
    (fun g ↦ by ext T x; exact hF.map_injective (by simp [opCompYonedaObjIso]))

/-- For a fully faithful functor `L`, post-composition with `L.map f` is bijective on morphisms
out of `L.obj X` if and only if post-composition with `f` is bijective on morphisms out of `X`. -/
theorem bijective_comp_map_iff {C D : Type*}
    [Category* C] [Category* D] {L : C ⥤ D} (hL : L.FullyFaithful) (X : C) {A B : C}
    (f : A ⟶ B) :
    Function.Bijective (fun β : L.obj X ⟶ L.obj A ↦ β ≫ L.map f) ↔
      Function.Bijective (fun β : X ⟶ A ↦ β ≫ f) := by
  have key : (fun β : L.obj X ⟶ L.obj A ↦ β ≫ L.map f) ∘ L.map =
      L.map ∘ (fun β : X ⟶ A ↦ β ≫ f) := by
    funext β
    simp
  rw [← Function.Bijective.of_comp_iff _ (hL.map_bijective X A), key]
  exact Function.Bijective.of_comp_iff' (hL.map_bijective X B) _

end CategoryTheory.Functor.FullyFaithful

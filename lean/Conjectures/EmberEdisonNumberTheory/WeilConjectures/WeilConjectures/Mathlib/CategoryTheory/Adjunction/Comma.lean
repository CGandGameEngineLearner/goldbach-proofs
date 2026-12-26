/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.Adjunction.Comma

/-!
# Natural families of universal arrows and counits

Let `adj : F ⊣ G`. A natural transformation `ε : G ⋙ F ⟶ 𝟭` whose components are universal
arrows, that is `β ↦ F.map β ≫ ε_Y` is a bijection `(M ⟶ G Y) ≃ (F M ⟶ Y)` for all `M` and `Y`,
is the counit of `adj` up to an automorphism of `G`. Dually, a natural transformation
`η : 𝟭 ⟶ F ⋙ G` whose components are universal arrows is the unit of `adj` up to an automorphism
of `F`.

## Main results

- `CategoryTheory.Adjunction.exists_iso_counit_eq_of_bijective`.
- `CategoryTheory.Adjunction.exists_iso_unit_eq_of_bijective`.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Adjunction

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- A natural transformation `ε : G ⋙ F ⟶ 𝟭 D` whose components are universal arrows, that is
`β ↦ F.map β ≫ ε_Y` is bijective on `M ⟶ G Y`, is the counit of `adj : F ⊣ G` up to an
automorphism `θ` of `G`. -/
theorem exists_iso_counit_eq_of_bijective {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    (ε : G ⋙ F ⟶ 𝟭 D)
    (h : ∀ (M : C) (Y : D), Function.Bijective fun β : M ⟶ G.obj Y ↦ F.map β ≫ ε.app Y) :
    ∃ θ : G ≅ G, ∀ Y : D, ε.app Y = F.map (θ.hom.app Y) ≫ adj.counit.app Y := by
  let θ : G ⟶ G :=
    { app Y := adj.homEquiv _ _ (ε.app Y)
      naturality {Y Y'} f := by
        have := ε.naturality f
        dsimp at this
        rw [← adj.homEquiv_naturality_right, ← this, adj.homEquiv_naturality_left] }
  have hθ (Y : D) : F.map (θ.app Y) ≫ adj.counit.app Y = ε.app Y :=
    (adj.homEquiv_counit _ _ _).symm.trans ((adj.homEquiv _ _).symm_apply_apply _)
  have hcomp (M : C) (Y : D) (β : M ⟶ G.obj Y) :
      (adj.homEquiv _ _).symm (β ≫ θ.app Y) = F.map β ≫ ε.app Y := by
    rw [adj.homEquiv_naturality_left_symm]
    exact congrArg (F.map β ≫ ·) ((adj.homEquiv _ _).symm_apply_apply _)
  have (Y : D) : IsIso (θ.app Y) := by
    have hb (M : C) : Function.Bijective fun β : M ⟶ G.obj Y ↦ β ≫ θ.app Y := by
      have e : (fun β : M ⟶ G.obj Y ↦ β ≫ θ.app Y) =
          (adj.homEquiv _ _) ∘ fun β : M ⟶ G.obj Y ↦ F.map β ≫ ε.app Y := by
        funext β
        rw [Function.comp_apply, ← hcomp]
        exact ((adj.homEquiv _ _).apply_symm_apply _).symm
      rw [e]
      exact (adj.homEquiv _ _).bijective.comp (h M Y)
    obtain ⟨s, hs⟩ := (hb (G.obj Y)).2 (𝟙 _)
    refine ⟨s, (hb (G.obj Y)).1 ?_, hs⟩
    simp only [Category.assoc, hs, Category.comp_id, Category.id_comp]
  have := NatIso.isIso_of_isIso_app θ
  exact ⟨asIso θ, fun Y ↦ (hθ Y).symm⟩

/-- A natural transformation `η : 𝟭 C ⟶ F ⋙ G` whose components are universal arrows, that is
`β ↦ η_X ≫ G.map β` is bijective on `F X ⟶ Y`, is the unit of `adj : F ⊣ G` up to an
automorphism `α` of `F`. -/
theorem exists_iso_unit_eq_of_bijective {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    (η : 𝟭 C ⟶ F ⋙ G)
    (h : ∀ (X : C) (Y : D), Function.Bijective fun β : F.obj X ⟶ Y ↦ η.app X ≫ G.map β) :
    ∃ α : F ≅ F, ∀ X : C, η.app X = adj.unit.app X ≫ G.map (α.hom.app X) := by
  let α : F ⟶ F :=
    { app X := (adj.homEquiv _ _).symm (η.app X)
      naturality {X X'} f := by
        have := η.naturality f
        dsimp at this
        rw [← adj.homEquiv_naturality_left_symm, this, adj.homEquiv_naturality_right_symm] }
  have hα (X : C) : adj.unit.app X ≫ G.map (α.app X) = η.app X :=
    (adj.homEquiv_unit _ _ _).symm.trans ((adj.homEquiv _ _).apply_symm_apply _)
  have hcomp (X : C) (Y : D) (β : F.obj X ⟶ Y) :
      adj.homEquiv _ _ (α.app X ≫ β) = η.app X ≫ G.map β := by
    rw [adj.homEquiv_naturality_right]
    exact congrArg (· ≫ G.map β) ((adj.homEquiv _ _).apply_symm_apply _)
  have (X : C) : IsIso (α.app X) := by
    have hb (Y : D) : Function.Bijective fun β : F.obj X ⟶ Y ↦ α.app X ≫ β := by
      have e : (fun β : F.obj X ⟶ Y ↦ α.app X ≫ β) =
          (adj.homEquiv _ _).symm ∘ fun β : F.obj X ⟶ Y ↦ η.app X ≫ G.map β := by
        funext β
        rw [Function.comp_apply, ← hcomp]
        exact ((adj.homEquiv _ _).symm_apply_apply _).symm
      rw [e]
      exact (adj.homEquiv _ _).symm.bijective.comp (h X Y)
    obtain ⟨s, hs⟩ := (hb (F.obj X)).2 (𝟙 _)
    refine ⟨s, hs, (hb (F.obj X)).1 ?_⟩
    simp only [reassoc_of% hs, Category.comp_id]
  have := NatIso.isIso_of_isIso_app α
  exact ⟨asIso α, fun X ↦ (hα X).symm⟩

end CategoryTheory.Adjunction

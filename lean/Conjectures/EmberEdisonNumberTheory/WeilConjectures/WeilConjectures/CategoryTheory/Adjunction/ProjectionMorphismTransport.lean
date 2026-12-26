/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.Monoidal.Category
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Adjunction.KunnethMap

/-!
# Transporting a projection formula along isomorphic realizations

Let `Lḡ ⊣ Rḡ` be an adjunction between monoidal categories `D_Y`, `D_Z` with `Lḡ` oplax monoidal,
and let `N_Y`, `N_Z` be realizations of categories `W_Y`, `W_Z` in `D_Y`, `D_Z`, isomorphic to
composites `Φ_Y ∘ U_Y`, `Φ_Z ∘ U_Z`. If, through `N`, a morphism `PF : Rg A ⊗ T ⟶ Rg (A ⊗ g T)`
in `W_Y` is the projection morphism of `Lḡ ⊣ Rḡ` (up to comparisons of `N` with `Rg`, `g` and the
tensor products), then so it is through `Φ ∘ U`, with the comparisons conjugated by the
isomorphisms `N ≅ Φ ∘ U` (`CategoryTheory.Adjunction.map_map_comp_projectionMorphism_of_iso`).
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

namespace CategoryTheory.MonoidalCategory

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- Commuting a left whiskering past an invertible right whiskering and two further right
whiskerings. -/
lemma whiskerRight_whiskerLeft_inv_whiskerRight {X₁ X₂ X₃ X₄ Y₁ Y₂ : C} (a : X₁ ≅ X₂)
    (b : Y₁ ⟶ Y₂) (d : X₁ ⟶ X₃) (e : X₃ ⟶ X₄) :
    a.hom ▷ Y₁ ≫ X₂ ◁ b ≫ a.inv ▷ Y₂ ≫ d ▷ Y₂ ≫ e ▷ Y₂ = d ▷ Y₁ ≫ e ▷ Y₁ ≫ X₄ ◁ b := by
  rw [whisker_exchange_assoc, ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight,
    Category.id_comp, whisker_exchange_assoc, whisker_exchange]

end CategoryTheory.MonoidalCategory

namespace CategoryTheory.Adjunction

open MonoidalCategory

variable {W_Y W_Z A_Y A_Z D_Y D_Z : Type*} [Category* W_Y] [Category* W_Z] [Category* A_Y]
  [Category* A_Z] [Category* D_Y] [Category* D_Z] [MonoidalCategory D_Y] [MonoidalCategory D_Z]
  {L : D_Y ⥤ D_Z} {R : D_Z ⥤ D_Y} (adj : L ⊣ R) [L.OplaxMonoidal]
  {N_Y : W_Y ⥤ D_Y} {N_Z : W_Z ⥤ D_Z} {U_Y : W_Y ⥤ A_Y} {U_Z : W_Z ⥤ A_Z}
  {Φ_Y : A_Y ⥤ D_Y} {Φ_Z : A_Z ⥤ D_Z} (κ_Y : N_Y ≅ U_Y ⋙ Φ_Y) (κ_Z : N_Z ≅ U_Z ⋙ Φ_Z)
  {Rg : W_Z ⥤ W_Y} {g : W_Y ⥤ W_Z} {T_Y : W_Y × W_Y ⥤ W_Y} {T_Z : W_Z × W_Z ⥤ W_Z}
  (τ_Y : T_Y ⋙ N_Y ⟶ N_Y.prod N_Y ⋙ Functor.uncurry.obj (curriedTensor D_Y))
  (τ_Z : T_Z ⋙ N_Z ⟶ N_Z.prod N_Z ⋙ Functor.uncurry.obj (curriedTensor D_Z))
  (β : Rg ⋙ N_Y ⟶ N_Z ⋙ R) (α : N_Y ⋙ L ≅ g ⋙ N_Z)

/-- **Transport of a projection formula along isomorphic realizations.** If `N_Y PF`, followed by
the comparisons `β`, `τ_Z` and `α`, is `τ_Y` followed by `β ▷ _` and the projection morphism of
`L ⊣ R`, then the same holds for `Φ_Y (U_Y PF)`, with all comparisons conjugated by `κ_Y`, `κ_Z`. -/
theorem map_map_comp_projectionMorphism_of_iso (A : W_Z) (T : W_Y)
    (PF : T_Y.obj (Rg.obj A, T) ⟶ Rg.obj (T_Z.obj (A, g.obj T)))
    (hPF : N_Y.map PF ≫ β.app (T_Z.obj (A, g.obj T)) ≫ R.map (τ_Z.app (A, g.obj T)) ≫
        R.map (N_Z.obj A ◁ α.inv.app T) =
      τ_Y.app (Rg.obj A, T) ≫ β.app A ▷ N_Y.obj T ≫
        adj.projectionMorphism (N_Z.obj A) (N_Y.obj T)) :
    Φ_Y.map (U_Y.map PF) ≫
      (κ_Y.inv.app (Rg.obj (T_Z.obj (A, g.obj T))) ≫ β.app (T_Z.obj (A, g.obj T)) ≫
        R.map (κ_Z.hom.app (T_Z.obj (A, g.obj T)))) ≫
      R.map (κ_Z.inv.app (T_Z.obj (A, g.obj T)) ≫ τ_Z.app (A, g.obj T) ≫
        κ_Z.hom.app A ▷ N_Z.obj (g.obj T) ≫ Φ_Z.obj (U_Z.obj A) ◁ κ_Z.hom.app (g.obj T)) ≫
      R.map (Φ_Z.obj (U_Z.obj A) ◁
        (κ_Z.inv.app (g.obj T) ≫ α.inv.app T ≫ L.map (κ_Y.hom.app T))) =
    (κ_Y.inv.app (T_Y.obj (Rg.obj A, T)) ≫ τ_Y.app (Rg.obj A, T) ≫
        κ_Y.hom.app (Rg.obj A) ▷ N_Y.obj T ≫ Φ_Y.obj (U_Y.obj (Rg.obj A)) ◁ κ_Y.hom.app T) ≫
      (κ_Y.inv.app (Rg.obj A) ≫ β.app A ≫ R.map (κ_Z.hom.app A)) ▷ Φ_Y.obj (U_Y.obj T) ≫
      adj.projectionMorphism (Φ_Z.obj (U_Z.obj A)) (Φ_Y.obj (U_Y.obj T)) := by
  have h₁ : Φ_Y.map (U_Y.map PF) ≫ κ_Y.inv.app (Rg.obj (T_Z.obj (A, g.obj T))) =
      κ_Y.inv.app (T_Y.obj (Rg.obj A, T)) ≫ N_Y.map PF := κ_Y.inv.naturality PF
  have h₃ : R.map (κ_Z.hom.app A ▷ N_Z.obj (g.obj T)) ≫
      R.map (Φ_Z.obj (U_Z.obj A) ◁ α.inv.app T) =
      R.map (N_Z.obj A ◁ α.inv.app T) ≫ R.map (κ_Z.hom.app A ▷ L.obj (N_Y.obj T)) := by
    rw [← R.map_comp, ← R.map_comp]
    exact congrArg _ (whisker_exchange _ _).symm
  have h₄ := adj.projectionMorphism_natural_left (κ_Z.hom.app A) (N_Y.obj T)
  have h₅ := adj.projectionMorphism_natural_right (Φ_Z.obj (U_Z.obj A)) (κ_Y.hom.app T)
  have h₆ : κ_Y.hom.app (Rg.obj A) ▷ N_Y.obj T ≫ Φ_Y.obj (U_Y.obj (Rg.obj A)) ◁ κ_Y.hom.app T ≫
      κ_Y.inv.app (Rg.obj A) ▷ Φ_Y.obj (U_Y.obj T) ≫ β.app A ▷ Φ_Y.obj (U_Y.obj T) ≫
      R.map (κ_Z.hom.app A) ▷ Φ_Y.obj (U_Y.obj T) =
      β.app A ▷ N_Y.obj T ≫ R.map (κ_Z.hom.app A) ▷ N_Y.obj T ≫
      R.obj (Φ_Z.obj (U_Z.obj A)) ◁ κ_Y.hom.app T := by
    exact MonoidalCategory.whiskerRight_whiskerLeft_inv_whiskerRight (κ_Y.app (Rg.obj A))
      (κ_Y.hom.app T) (β.app A) (R.map (κ_Z.hom.app A))
  simp only [Functor.map_comp, Category.assoc, MonoidalCategory.whiskerLeft_comp,
    comp_whiskerRight] at hPF ⊢
  rw [reassoc_of% h₁, ← R.map_comp_assoc (κ_Z.hom.app _), Iso.hom_inv_id_app, R.map_id,
    Category.id_comp, ← R.map_comp_assoc (_ ◁ κ_Z.hom.app _),
    ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id_app, MonoidalCategory.whiskerLeft_id,
    R.map_id, Category.id_comp, reassoc_of% h₃, reassoc_of% hPF, ← reassoc_of% h₄, ← h₅,
    reassoc_of% h₆]
  rfl

end CategoryTheory.Adjunction

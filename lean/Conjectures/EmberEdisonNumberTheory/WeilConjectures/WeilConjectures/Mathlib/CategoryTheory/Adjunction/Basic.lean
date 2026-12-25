/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects

/-!

# Transposing the image of a counit under a composed adjunction

Let `adj : L ⊣ R` and `adjS : S ⊣ S'` be adjunctions with `L : D ⥤ C`, `R : C ⥤ D`,
`S : C ⥤ E` and `S' : E ⥤ C`, so that `adj.comp adjS : L ⋙ S ⊣ S' ⋙ R`. For an object `Y`
of `C` the counit `adj.counit.app Y : L (R Y) ⟶ Y` gives, after applying `S`, a morphism
`S (L (R Y)) ⟶ S Y` out of `(L ⋙ S) (R Y)`, and this file computes its transpose along
`adj.comp adjS`: it is the image under `R` of the transpose along `adjS`.

We also record that representability of a presheaf `F` by `Y` gives representability of its
restriction `L.op ⋙ F` along a left adjoint `L ⊣ R` by `R.obj Y`.

## Main results

- `CategoryTheory.Adjunction.comp_homEquiv_map_counit_app_comp`.
- `CategoryTheory.Functor.RepresentableBy.ofAdjunction`.
- `CategoryTheory.Adjunction.comp_map_counit_eq_comp_homEquiv_symm`: composing with a counit
  read through an identification of a right adjoint with a left adjoint factors through a unit.
- `CategoryTheory.Adjunction.isIso_unit_app_obj_of_isIso_counit_app`: the unit is invertible at
  `R Y` when the counit is invertible at `Y`.
- `CategoryTheory.Adjunction.subsingleton_hom_of_isZero_leftAdjoint`: there is at most one
  morphism from an object killed by a left adjoint to an object in the image of its right adjoint.
- `CategoryTheory.Adjunction.bijective_map_comp_inv_app_comp_map`: transfer of a representing
  pair along adjunctions with an invertible mate.

-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

universe w v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace CategoryTheory.Adjunction

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E] {L : D ⥤ C} {R : C ⥤ D} (adj : L ⊣ R)
  {S : C ⥤ E} {S' : E ⥤ C} (adjS : S ⊣ S')

/-- The transpose along `adj.comp adjS : L ⋙ S ⊣ S' ⋙ R` of the morphism
`S (ε_Y) ≫ g : S (L (R Y)) ⟶ M` is the image under `R` of the transpose of `g` along
`adjS`, where `ε` is the counit of `adj : L ⊣ R`. -/
theorem comp_homEquiv_map_counit_app_comp (Y : C) (M : E) (g : S.obj Y ⟶ M) :
    (adj.comp adjS).homEquiv (R.obj Y) M (S.map (adj.counit.app Y) ≫ g) =
      R.map (adjS.homEquiv Y M g) := by
  have h := adjS.unit.naturality (adj.counit.app Y)
  dsimp at h
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Adjunction.comp_unit_app]
  simp only [Functor.comp_map, Category.assoc, ← Functor.map_comp]
  rw [S'.map_comp, ← Category.assoc, ← h, Category.assoc, R.map_comp, ← Category.assoc,
    adj.right_triangle_components, Category.id_comp]

end CategoryTheory.Adjunction

namespace CategoryTheory.Functor.RepresentableBy

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {L : D ⥤ C}
  {R : C ⥤ D} {F : Cᵒᵖ ⥤ Type w} {Y : C}

/-- If `adj : L ⊣ R` and `Y` represents `F`, then `R.obj Y` represents `L.op ⋙ F`: a morphism
`X ⟶ R.obj Y` is a morphism `L.obj X ⟶ Y`, that is, an element of `F (L.obj X)`. The
representation is the composite
```
  (X ⟶ R.obj Y) --(adj.homEquiv X Y).symm--> (L.obj X ⟶ Y) --r.homEquiv--> F (L.obj X).
```

For `L = Over.map p` and `R = Over.pullback p` this says that the base change of a representing
object represents the restriction of the functor to the slice. -/
@[simps]
def ofAdjunction (r : F.RepresentableBy Y) (adj : L ⊣ R) :
    (L.op ⋙ F).RepresentableBy (R.obj Y) where
  homEquiv {X} := (adj.homEquiv X Y).symm.trans r.homEquiv
  homEquiv_comp f g := by
    simp [Adjunction.homEquiv_naturality_left_symm, r.homEquiv_comp]

end CategoryTheory.Functor.RepresentableBy

namespace CategoryTheory.Adjunction

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- Let `adj₁ : L ⊣ R` and `adj₂ : S ⊣ T` be adjunctions between `C` and `D` whose right adjoint
`R` and left adjoint `S` are identified by `θ : S ≅ R`. For `e : L A ≅ B`, `σ : N ≅ S M` and
`γ : M ≅ T A`, composing a morphism `f : A ⟶ N` with the counit of `adj₂` read through `σ`
and `γ` factors through the morphism `A ⟶ R (L A) ≅ R B ≅ S B` given by the unit of `adj₁`:
the second factor `S B ⟶ A` is the transpose of `f` along `adj₁`, `e`, `γ` and `adj₂`. -/
theorem comp_map_counit_eq_comp_homEquiv_symm {L : D ⥤ C} {R : C ⥤ D} {S : C ⥤ D} {T : D ⥤ C}
    (adj₁ : L ⊣ R) (adj₂ : S ⊣ T) (θ : S ≅ R) {A N : D} {B M : C} (e : L.obj A ≅ B)
    (σ : N ≅ S.obj M) (γ : M ≅ T.obj A) (f : A ⟶ N) :
    f ≫ σ.hom ≫ S.map γ.hom ≫ adj₂.counit.app A =
      (adj₁.unit.app A ≫ R.map e.hom ≫ θ.inv.app B) ≫
        (adj₂.homEquiv B A).symm
          (e.inv ≫ (adj₁.homEquiv A M).symm (f ≫ (σ ≪≫ θ.app M).hom) ≫ γ.hom) := by
  have h₁ : adj₁.unit.app A ≫ R.map ((adj₁.homEquiv A M).symm (f ≫ (σ ≪≫ θ.app M).hom)) =
      f ≫ (σ ≪≫ θ.app M).hom :=
    (adj₁.homEquiv_unit _ _ _).symm.trans (Equiv.apply_symm_apply _ _)
  rw [homEquiv_counit, Category.assoc, Category.assoc, ← Category.assoc (θ.inv.app B),
    ← θ.inv.naturality, Category.assoc, ← Functor.map_comp_assoc, ← Category.assoc e.hom,
    Iso.hom_inv_id, Category.id_comp, Functor.map_comp_assoc, ← Category.assoc (adj₁.unit.app A),
    h₁]
  simp

section UnitIso

variable {C D : Type*} [Category* C] [Category* D]

/-- If the counit of an adjunction is invertible at `Y`, the unit is invertible at `R Y`. -/
instance isIso_unit_app_obj_of_isIso_counit_app {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) (Y : D)
    [IsIso (adj.counit.app Y)] : IsIso (adj.unit.app (R.obj Y)) := by
  have h : adj.unit.app (R.obj Y) ≫ R.map (adj.counit.app Y) = 𝟙 _ :=
    adj.right_triangle_components Y
  have : IsIso (adj.unit.app (R.obj Y) ≫ R.map (adj.counit.app Y)) := by rw [h]; infer_instance
  exact IsIso.of_isIso_comp_right _ (R.map (adj.counit.app Y))

end UnitIso

end CategoryTheory.Adjunction

namespace CategoryTheory.Adjunction

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {F : C ⥤ D} {G : D ⥤ C}

/-- For an adjunction `F ⊣ G` with unit `η` and counit `ε`, and morphisms `φ : F A ⟶ B`,
`ψ : A ⟶ G B`, one has `ψ = η_A ≫ G φ` if and only if `F ψ ≫ ε_B = φ`. In particular the adjunct
`η_A ≫ G φ` of `φ` gives back `φ` after applying `F` and composing with the counit. -/
theorem eq_unit_comp_map_iff_map_comp_counit (adj : F ⊣ G) {A : C} {B : D} (φ : F.obj A ⟶ B)
    (ψ : A ⟶ G.obj B) : ψ = adj.unit.app A ≫ G.map φ ↔ F.map ψ ≫ adj.counit.app B = φ :=
  adj.eq_unit_comp_map_iff φ ψ

/-- **An adjunction from hom-set bijections natural in both variables.** A family of bijections
`Ψ : (F X ⟶ Y) ≃ (X ⟶ G Y)` natural in `X` and `Y` (a `CoreHomEquiv F G`) defines the
adjunction `mkOfHomEquiv Ψ : F ⊣ G` with hom bijection `Ψ`, unit `η_X = Ψ (𝟙 (F X))` and counit
`ε_Y = Ψ⁻¹ (𝟙 (G Y))`. -/
theorem mkOfHomEquiv_homEquiv_unit_counit (adj : CoreHomEquiv F G) :
    (∀ X Y, (mkOfHomEquiv adj).homEquiv X Y = adj.homEquiv X Y) ∧
      (∀ X, (mkOfHomEquiv adj).unit.app X = adj.homEquiv X _ (𝟙 (F.obj X))) ∧
      (∀ Y, (mkOfHomEquiv adj).counit.app Y = (adj.homEquiv _ Y).symm (𝟙 (G.obj Y))) := by
  refine ⟨fun X Y ↦ ?_, fun _ ↦ rfl, fun _ ↦ rfl⟩
  ext f
  simp

/-- If `F ⊣ G`, there is at most one morphism from an object `A` killed by `F` to an object
isomorphic to an object in the image of `G`. -/
lemma subsingleton_hom_of_isZero_leftAdjoint (adj : F ⊣ G) {A B : C} {N : D} (e : B ≅ G.obj N)
    (hA : Limits.IsZero (F.obj A)) : Subsingleton (A ⟶ B) :=
  ⟨fun a b ↦ by
    rw [← cancel_mono e.hom]
    exact (adj.homEquiv _ _).symm.injective (hA.eq_of_src _ _)⟩

end CategoryTheory.Adjunction

section UniversalCounit

namespace CategoryTheory

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- The counit of an adjunction is a representing pair: `β ↦ F.map β ≫ ε_Y` is bijective. -/
theorem Adjunction.bijective_map_comp_counit {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    (M : C) (Y : D) :
    Function.Bijective fun β : M ⟶ G.obj Y ↦ F.map β ≫ adj.counit.app Y := by
  have h : (fun β : M ⟶ G.obj Y ↦ F.map β ≫ adj.counit.app Y) = (adj.homEquiv M Y).symm :=
    funext fun β ↦ by rw [adj.homEquiv_counit]
  rw [h]
  exact Equiv.bijective _

variable {A : Type u₃} [Category.{v₃} A] {B : Type u₄} [Category.{v₄} B]

/-- Transfer of a representing pair along adjunctions `L ⊣ Ev`, `L' ⊣ Ev'` and a comparison
`κ : F ⋙ Ev' ≅ Ev ⋙ f`. If `ε : F.obj X ⟶ Y` represents at `L.obj M`, and the mate
`L'.obj (f.obj M) ⟶ F.obj (L.obj M)` of `κ⁻¹` is an isomorphism, then
`β ↦ f.map β ≫ κ.inv.app X ≫ Ev'.map ε` is bijective on `M ⟶ Ev.obj X`. -/
theorem Adjunction.bijective_map_comp_inv_app_comp_map {F : C ⥤ D} {Ev : C ⥤ A} {Ev' : D ⥤ B}
    {f : A ⥤ B} (κ : F ⋙ Ev' ≅ Ev ⋙ f) {L : A ⥤ C} {L' : B ⥤ D} (a : L ⊣ Ev)
    (a' : L' ⊣ Ev') {X : C} {Y : D} (ε : F.obj X ⟶ Y) (M : A)
    (hε : Function.Bijective fun γ : L.obj M ⟶ X ↦ F.map γ ≫ ε)
    (hμ : IsIso ((a'.homEquiv _ _).symm (f.map (a.unit.app M) ≫ κ.inv.app (L.obj M)))) :
    Function.Bijective fun β : M ⟶ Ev.obj X ↦ f.map β ≫ κ.inv.app X ≫ Ev'.map ε := by
  set μ := (a'.homEquiv _ _).symm (f.map (a.unit.app M) ≫ κ.inv.app (L.obj M))
  have hcomp : (fun β : M ⟶ Ev.obj X ↦ f.map β ≫ κ.inv.app X ≫ Ev'.map ε) =
      (a'.homEquiv _ _) ∘ (fun g : F.obj (L.obj M) ⟶ Y ↦ μ ≫ g) ∘
        (fun γ : L.obj M ⟶ X ↦ F.map γ ≫ ε) ∘ (a.homEquiv _ _).symm := by
    funext β
    simp only [Function.comp_apply]
    rw [Adjunction.homEquiv_naturality_right]
    simp only [μ, Equiv.apply_symm_apply, Category.assoc, Functor.map_comp]
    have hκ := κ.inv.naturality ((a.homEquiv _ _).symm β)
    simp only [Functor.comp_map] at hκ
    have hβ : a.unit.app M ≫ Ev.map ((a.homEquiv M X).symm β) = β :=
      (a.homEquiv_unit _ _ _).symm.trans ((a.homEquiv M X).apply_symm_apply β)
    rw [← reassoc_of% hκ, ← f.map_comp_assoc, hβ]
  rw [hcomp]
  refine (a'.homEquiv _ _).bijective.comp ?_
  refine Function.Bijective.comp ?_ (hε.comp (a.homEquiv _ _).symm.bijective)
  exact ⟨fun g g' hg ↦ (cancel_epi μ).1 hg, fun g ↦ ⟨inv μ ≫ g, by simp⟩⟩

end CategoryTheory

end UniversalCounit

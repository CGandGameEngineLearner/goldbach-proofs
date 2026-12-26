/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Adjunction.ConjugateHomEquiv

/-!
# Adjoints through a unit and a base change isomorphism

Abstract forms of the two descriptions of the supported restriction of a cartesian square
`ι ≫ c = d ≫ Δ` and of the factorization of the trace class through it.

* `CategoryTheory.Adjunction.homEquiv_symm_comp_map_homEquiv`: for adjunctions `ι^* ⊣ ι_*`,
  `Δ^* ⊣ Δ_*` and an isomorphism `e : Δ_* ⋙ c^! ≅ d^! ⋙ ι_*`, the `ι`-adjoint of a composite
  through `c^!` of a `Δ`-adjoint factors through the `ι`-adjoint of `c^!(unit) ≫ e`.
* `CategoryTheory.Adjunction.homEquiv_symm_homEquiv_symm_map_unit_comp_conjugateIsoEquiv`: when
  `e` is the conjugate of a base change isomorphism `σ : c_! ⋙ Δ^* ≅ ι^* ⋙ d_!`, the `d`-adjoint
  of the `ι`-adjoint of `c^!(unit) ≫ e` is `σ⁻¹` followed by `Δ^*` of the counit of `c_! ⊣ c^!`.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

namespace CategoryTheory

variable {C D E F' : Type*} [Category* C] [Category* D] [Category* E] [Category* F']
  {L : C ⥤ D} {R : D ⥤ C} {S : C ⥤ E} {T : D ⥤ F'} {U : F' ⥤ E}

/-- For an adjunction `L ⊣ R` and an isomorphism `e : R ⋙ S ≅ T ⋙ U`, the image under `S` of the
adjoint `M ⟶ R N` of `g : L M ⟶ N`, followed by `e`, is the image of the unit followed by `e` and
`U (T g)`. -/
lemma Adjunction.map_homEquiv_comp_app_hom (e : R ⋙ S ≅ T ⋙ U) (adj : L ⊣ R) {M : C} {N : D}
    (g : L.obj M ⟶ N) :
    S.map (adj.homEquiv M N g) ≫ (e.app N).hom =
      S.map (adj.unit.app M) ≫ (e.app (L.obj M)).hom ≫ U.map (T.map g) := by
  rw [Adjunction.homEquiv_unit, S.map_comp, Category.assoc]
  congr 1
  exact e.hom.naturality g

/-- Abstract form of the trace class through the supported restriction: for adjunctions
`ι^* ⊣ ι_*`, `Δ^* ⊣ Δ_*` and an isomorphism `e : Δ_* ⋙ c^! ≅ d^! ⋙ ι_*`, the `ι`-adjoint of
`m ≫ m' ≫ c^! (Δ-adjoint of g) ≫ e ≫ ι_* h` is `ι^* (m ≫ m')` followed by the `ι`-adjoint of
`c^!(unit) ≫ e`, then `d^! g ≫ h`. -/
lemma Adjunction.homEquiv_symm_comp_map_homEquiv {C₁ C₂ D₁ D₂ : Type*} [Category* C₁]
    [Category* C₂] [Category* D₁] [Category* D₂] {Li : C₁ ⥤ D₁} {Ri : D₁ ⥤ C₁}
    {LΔ : C₂ ⥤ D₂} {RΔ : D₂ ⥤ C₂} {S : C₂ ⥤ C₁} {T : D₂ ⥤ D₁} (adjι : Li ⊣ Ri)
    (adjΔ : LΔ ⊣ RΔ) (e : RΔ ⋙ S ≅ T ⋙ Ri) {A Q : C₁} {P : C₂} {ω : D₂} {ω' : D₁}
    (m : A ⟶ Q) (m' : Q ⟶ S.obj P) (g : LΔ.obj P ⟶ ω) (h : T.obj ω ⟶ ω') :
    (adjι.homEquiv _ _).symm
        (m ≫ m' ≫ S.map (adjΔ.homEquiv _ _ g) ≫ (e.app ω).hom ≫ Ri.map h) =
      Li.map (m ≫ m') ≫ (adjι.homEquiv _ _).symm (S.map (adjΔ.unit.app P) ≫ (e.app _).hom) ≫
        T.map g ≫ h := by
  rw [Equiv.symm_apply_eq, Adjunction.homEquiv_naturality_left,
    Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply, Functor.map_comp,
    reassoc_of% (map_homEquiv_comp_app_hom e adjΔ g)]
  simp only [Category.assoc]

/-- Abstract form of the two descriptions of the supported restriction: for adjunctions
`c_! ⊣ c^!`, `Δ^* ⊣ Δ_*`, `ι^* ⊣ ι_*`, `d_! ⊣ d^!` and a base change isomorphism
`σ : c_! ⋙ Δ^* ≅ ι^* ⋙ d_!` with conjugate `e : Δ_* ⋙ c^! ≅ d^! ⋙ ι_*`, the `d`-adjoint of the
`ι`-adjoint of `c^!(unit) ≫ e` is `σ⁻¹` followed by `Δ^*` of the counit of `c_! ⊣ c^!`. -/
lemma Adjunction.homEquiv_symm_homEquiv_symm_map_unit_comp_conjugateIsoEquiv {C₁ C₂ C₃ C₄ : Type*}
    [Category* C₁] [Category* C₂] [Category* C₃] [Category* C₄] {A : C₁ ⥤ C₂} {A' : C₂ ⥤ C₁}
    {B : C₂ ⥤ C₃} {B' : C₃ ⥤ C₂} {E : C₁ ⥤ C₄} {E' : C₄ ⥤ C₁} {G : C₄ ⥤ C₃} {G' : C₃ ⥤ C₄}
    (a : A ⊣ A') (b : B ⊣ B') (e : E ⊣ E') (g : G ⊣ G') (σ : A ⋙ B ≅ E ⋙ G) (P : C₂) :
    (g.homEquiv _ _).symm ((e.homEquiv _ _).symm (A'.map (b.unit.app P) ≫
        ((conjugateIsoEquiv (a.comp b) (e.comp g) σ.symm).app (B.obj P)).hom)) =
      σ.inv.app (A'.obj P) ≫ B.map (a.counit.app P) := by
  rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq]
  refine Eq.trans ?_ (homEquiv_homEquiv_comp_conjugateIsoEquiv_app a b e g σ
    (M := A'.obj P) (N := B.obj P) (B.map (a.counit.app P)))
  congr 1
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Adjunction.unit_naturality,
    Functor.map_comp,
    Adjunction.right_triangle_components_assoc]

end CategoryTheory

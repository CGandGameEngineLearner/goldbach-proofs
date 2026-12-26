/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.ExtendScalarsProjectionMap

/-!
# Derived extension of scalars and the compact-support projection map

Let `φ : Λ →+* Λ'` be a morphism of commutative rings, not necessarily flat, and write
`Ψ = L(sheafExtendScalars φ -)` for the derived extension of scalars of étale sheaves. For a
compactification `c = (X ⟶[i] Z ⟶[g] Y)` of `f : X ⟶ Y`, the projection map
`PF_c : Rf_!(c)K ⊗ᴸ L ⟶ Rf_!(c)(K ⊗ᴸ Lf^*L)` is the projection map of `Rg_*` followed by
isomorphisms. We show that `Ψ PF_c` at `(K, L)` is isomorphic, as an arrow, to `PF_c` at
`(Ψ K, Ψ L)`, as soon as the base change map `Ψ (Rg_* M) ⟶ Rg_* (Ψ M)` is an isomorphism for
every `M`.

## Main results

- `AlgebraicGeometry.Etale.nonempty_arrowIso_map_projectionMapOfCompactification`: derived
  extension of scalars commutes with the projection map `PF_c`.

## Implementation details

The shortcut instance `ModuleCat.isGrothendieckAbelian_of_commRing` is switched off, so that the
derived categories are built on Mathlib's `instIsGrothendieckAbelianModuleCat`, as in
`AlgebraicGeometry.Etale.comparisonCompatible_leftDerivedUpperStarEtaleSheafExtendScalarsIso`;
identifying derived categories built on the two instances makes the kernel unfold huge terms.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme

attribute [local instance 2000] CommRing.toRing
attribute [local instance 0] ModuleCat.isGrothendieckAbelian_of_commRing

variable {Λ Λ' : Type (u + 1)} [CommRing Λ] [CommRing Λ'] (φ : Λ →+* Λ')

/-- Derived extension of scalars `Ψ` along `φ : Λ →+* Λ'` carries the projection map `PF_c` at
`(K, L)` to the projection map `PF_c` at `(Ψ K, Ψ L)`, as arrows, for a compactification
`c = (X ⟶[i] Z ⟶[g] Y)` such that the base change map `Ψ (Rg_* M) ⟶ Rg_* (Ψ M)` is an
isomorphism for every `M`, given an isomorphism `σ : Ψ ⋙ i_! ≅ i_! ⋙ Ψ`. -/
theorem nonempty_arrowIso_map_projectionMapOfCompactification {X Y : Scheme.{u}} {f : X ⟶ Y}
    (c : Compactification f)
    (h : ∀ M, IsIso ((rightDerivedLowerStarExtendScalarsMap φ c.g).app M))
    (σ : L(sheafExtendScalars φ X) ⋙ D((c.i)_!open[ModuleCat.{u + 1} Λ']) ≅
      D((c.i)_!open[ModuleCat.{u + 1} Λ]) ⋙ L(sheafExtendScalars φ c.Z))
    (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (L : DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    Nonempty (Arrow.mk (L(sheafExtendScalars φ Y).map
        (((projectionMapOfCompactification (ModuleCat.{u + 1} Λ) c).app K).app L)) ≅
      Arrow.mk (((projectionMapOfCompactification (ModuleCat.{u + 1} Λ') c).app
        (L(sheafExtendScalars φ X).obj K)).app (L(sheafExtendScalars φ Y).obj L))) := by
  have := c.isOpenImmersion
  have : ∀ M, IsIso ((mateEquiv (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) c.g)
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ') c.g)
      (leftDerivedUpperStarEtaleSheafExtendScalarsIso φ c.g).hom).app M) := h
  have e1 := Adjunction.arrowIsoRightAdjointProjectionMap
    (derivedUpperStarLowerStarAdjunction _ c.g) (derivedUpperStarLowerStarAdjunction _ c.g)
    (comparisonCompatible_leftDerivedUpperStarEtaleSheafExtendScalarsIso φ c.g)
    (D((c.i)_!open[ModuleCat.{u + 1} Λ]).obj K) L
  have e2 := NatTrans.arrowIsoAppApp
    (rightDerivedLowerStarProjectionMap (ModuleCat.{u + 1} Λ') c.g)
    (σ.app K).symm (L(sheafExtendScalars φ Y).obj L)
  rw [projectionMapOfCompactification_app_app (ModuleCat.{u + 1} Λ) c K L]
  let a := ((rightDerivedLowerStarProjectionMap (ModuleCat.{u + 1} Λ) c.g).app
    (D((c.i)_!open[ModuleCat.{u + 1} Λ]).obj K)).app L
  let e := R((c.g)_*[ModuleCat.{u + 1} Λ]).mapIso
      (((derivedOpenImmersionLowerShriekProjectionIso _ c.i).app K).app
        (L((c.g)^*[ModuleCat.{u + 1} Λ]).obj L)).symm ≪≫
    R((c.g)_*[ModuleCat.{u + 1} Λ]).mapIso (D((c.i)_!open[ModuleCat.{u + 1} Λ]).mapIso
      (((-⊗ᴸ-(X)[ModuleCat.{u + 1} Λ]).obj K).mapIso
        ((leftDerivedUpperStarCompactificationIso _ c).app L)))
  have e3 : Arrow.mk (L(sheafExtendScalars φ Y).map (a ≫ e.hom)) ≅
      Arrow.mk (L(sheafExtendScalars φ Y).map a) :=
    Arrow.isoMk (Iso.refl _) (L(sheafExtendScalars φ Y).mapIso e).symm (by simp)
  have e4 := Arrow.isoOfCompIso
    (((rightDerivedLowerStarProjectionMap (ModuleCat.{u + 1} Λ') c.g).app
      (D((c.i)_!open[ModuleCat.{u + 1} Λ']).obj (L(sheafExtendScalars φ X).obj K))).app
        (L(sheafExtendScalars φ Y).obj L))
    (R((c.g)_*[ModuleCat.{u + 1} Λ']).mapIso
          (((derivedOpenImmersionLowerShriekProjectionIso _ c.i).app _).app
            (L((c.g)^*[ModuleCat.{u + 1} Λ']).obj _)).symm ≪≫
        R((c.g)_*[ModuleCat.{u + 1} Λ']).mapIso (D((c.i)_!open[ModuleCat.{u + 1} Λ']).mapIso
          (((-⊗ᴸ-(X)[ModuleCat.{u + 1} Λ']).obj _).mapIso
            ((leftDerivedUpperStarCompactificationIso _ c).app _))))
  exact ⟨e3 ≪≫ e1 ≪≫ e2 ≪≫ e4.symm⟩

end AlgebraicGeometry.Etale

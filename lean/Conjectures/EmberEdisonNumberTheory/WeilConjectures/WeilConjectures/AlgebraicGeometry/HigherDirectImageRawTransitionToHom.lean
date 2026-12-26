/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.HigherDirectImageRawTrianglePullback


public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.HigherDirectImageTransitions
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.HigherDirectImageRawTrianglePullbackExtension
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.HigherDirectImageRawTransitionToHomCore
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.PlusAdjunction
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.UpperLowerStar.Defs
public import
  Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.SmoothBaseChange.HigherDirectImage.CohomPresheaf

/-! # Raw pullback and the derived-Hom comparison

## References

* Stacks Project, Tags 03Q8 and 09Z1
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

universe u
open CategoryTheory Opposite
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale
namespace AlgebraicGeometry.Etale

/-- Pullback of raw classes commutes with the comparison to morphisms from the free sheaf,
before evaluating those morphisms on sections, with a specified coefficient morphism.
(Stacks, Tags 03Q8 and 09Z1) -/
theorem higherDirectImageRawTransition_toHom
    (Λ : Type (u + 1)) [CommRing Λ] {Y Y' S : Scheme.{u}}
    (a : Y' ⟶ Y) (h : Y ⟶ S) (h' : Y' ⟶ S) (w : a ≫ h = h') (q : ℤ)
    (K : DerivedCategory.Plus (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (K' : DerivedCategory.Plus (Sheaf Y'.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (v : D+((a)^*[ModuleCat.{u + 1} Λ]).obj K ⟶ K')
    (U : S.Etale) (z : (higherDirectImagePresheaf Λ h q K).obj (op U)) :
    (higherDirectImagePresheafToHom Λ h' q K').app (op U)
        (higherDirectImageRawTrianglePullback Λ a h h' w q K K' v U z) =
      (higherDirectImagePresheafToHom Λ h q K).app (op U) z ≫
        (DerivedCategory.Plus.homologyFunctor _ q).map
          (lowerStarPlusTransition Λ a h h' w K ≫
            R+((h')_*[ModuleCat.{u + 1} Λ]).map v) := by
  have H := higherDirectImageRawTransition_toHom_core Λ a h h' w q K K' v U
  have Hz := congrArg (fun f => f z) H
  exact Hz

end AlgebraicGeometry.Etale

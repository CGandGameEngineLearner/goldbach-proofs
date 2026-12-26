/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtale.Finite.ProEtaleFiniteModuleIntrinsicComparison
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.Tensor
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.ConstructibleSheaf.LisseRankOne
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.TensorProductOfUniverses
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtale.Intrinsic.ProEtaleIntrinsicTensorComparison
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.ProEtale.Comparison.Monoidal
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.DerivedCategory.HomologyTensorColimit
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.TensorColimitsIndependentCoefficients
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.EtaleLineFlatBraiding

/-!
# The étale to pro-étale comparison and tensor products with lines

Let `A` be a finite ring and `L` a lisse sheaf of rank one of `A`-modules on the small étale site
of `T`. The comparison from étale to pro-étale constant coefficients carries the derived tensor
product with `L` to the tensor product with the comparison `M` of `L`, which is exact since `M`
is locally free of rank one.

## Main statements

* `AlgebraicGeometry.ProEtale.finiteCoefficientIntrinsicComparisonTensorRightIso`: the
  underived statement, for any object `L`.
* `AlgebraicGeometry.ProEtale.finiteCoefficientIntrinsicDerivedComparisonTensorIso`: the
  derived statement, for `L` lisse of rank one.

## Implementation details

Since `L` is flat, the derived tensor product with `L` is the termwise tensor product
(`DerivedCategory.tensorRightSingleFunctorIso`); the comparison `ν^*`
is monoidal (`CategoryTheory.Functor.Monoidal.commTensorRight`), and the intrinsic realization
intertwines the tensor products by a fixed object
(`AlgebraicGeometry.ProEtale.proEtale_intrinsic_tensorRight_comparison`). All three functors
are exact, so the resulting isomorphism of exact functors descends termwise to derived
categories (`Functor.mapDerivedCategoryNatIso`).
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory Limits MonoidalCategory

namespace AlgebraicGeometry.ProEtale

open Scheme

/-- The comparison from étale to pro-étale constant coefficients intertwines the tensor product
with a sheaf `L` with the tensor product with any object `M` isomorphic to the comparison of
`L`: the comparison `ν^*` is strong monoidal and the intrinsic realization respects tensor
products. -/
def finiteCoefficientIntrinsicComparisonTensorRightIso (T : Scheme.{u})
    (A : Type u) [CommRing A] [Finite A]
    (L : Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} (ULift.{u + 1, u} A)))
    (M : proEtaleRingModules T (proEtaleConstantRing T A))
    (e : (finiteCoefficientIntrinsicComparison T A).obj L ≅ M) :
    finiteCoefficientIntrinsicComparison T A ⋙
        SheafOfModules.siteSheafTensorRight.{u, u + 1, u + 1, u + 1}
          (A := proEtaleConstantRing T A) M ≅
      tensorRight L ⋙ finiteCoefficientIntrinsicComparison T A := by
  let R := proEtaleConstantRing T A
  let ν := comparisonUpperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) T
  let i := (proEtale_intrinsic_tensorRight_comparison T A (ν.obj L)).some
  let := SheafOfModules.isMonoidal_W_independentCoefficients R
  let := SheafOfModules.monoidalCategory R
  exact Functor.isoWhiskerLeft _
    (SheafOfModules.siteSheafTensorRightIso R M ≪≫ (curriedTensor _).flip.mapIso e.symm ≪≫
      (SheafOfModules.siteSheafTensorRightIso R _).symm) ≪≫
    Functor.isoWhiskerLeft ν i ≪≫
    Functor.isoWhiskerRight (Functor.Monoidal.commTensorRight ν L)
      (finiteCoefficientIntrinsicRealization T A)

/-- The comparison from étale to pro-étale constant coefficients intertwines the derived tensor
product with a lisse sheaf `L` of rank one with the tensor product with an exact comparison
`M` of `L`. -/
def finiteCoefficientIntrinsicDerivedComparisonTensorIso (T : Scheme.{u})
    (A : Type u) [CommRing A] [Finite A]
    (L : Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} (ULift.{u + 1, u} A)))
    (hL : Scheme.IsLisseRankOneSheaf L) (M : proEtaleRingModules T (proEtaleConstantRing T A))
    [(SheafOfModules.siteSheafTensorRight.{u, u + 1, u + 1, u + 1}
      (A := proEtaleConstantRing T A) M).Additive]
    [PreservesFiniteLimits (SheafOfModules.siteSheafTensorRight.{u, u + 1, u + 1, u + 1}
      (A := proEtaleConstantRing T A) M)]
    [PreservesFiniteColimits (SheafOfModules.siteSheafTensorRight.{u, u + 1, u + 1, u + 1}
      (A := proEtaleConstantRing T A) M)]
    (e : (finiteCoefficientIntrinsicComparison T A).obj L ≅ M) :
    (Etale.derivedTensor (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) T).flip.obj
        ((DerivedCategory.singleFunctor _ 0).obj L) ⋙
          finiteCoefficientIntrinsicDerivedComparison T A ≅
      finiteCoefficientIntrinsicDerivedComparison T A ⋙
        (SheafOfModules.siteSheafTensorRight.{u, u + 1, u + 1, u + 1}
          (A := proEtaleConstantRing T A) M).mapDerivedCategory := by
  have hflat := (Etale.CoordinateTrace.etaleLineFlatAndBraiding _ L hL).1
  have : PreservesFiniteLimits (tensorRight L) := hflat.2.1
  have : PreservesFiniteColimits (tensorRight L) := hflat.2.2
  let i := finiteCoefficientIntrinsicComparisonTensorRightIso T A L M e
  exact Functor.isoWhiskerRight
      (DerivedCategory.tensorRightSingleFunctorIso L hflat) _ ≪≫
    Functor.mapDerivedCategoryCompIso _ _ ≪≫ Functor.mapDerivedCategoryNatIso i.symm ≪≫
    (Functor.mapDerivedCategoryCompIso _ _).symm

end AlgebraicGeometry.ProEtale

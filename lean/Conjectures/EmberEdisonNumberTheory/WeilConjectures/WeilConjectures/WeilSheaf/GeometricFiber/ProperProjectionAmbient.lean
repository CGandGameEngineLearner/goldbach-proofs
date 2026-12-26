/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.WeilSheaf.GeometricFiber.ProperProjectionComponents
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Adjunction.ProjectionMorphismTransport

/-!
# The proper projection formula of forgetful functors on the ambient derived categories

For a proper morphism `g : Z ⟶ Y` of separated `k₀`-schemes of finite type, the derived condensed
realization carries the canonical proper projection map of Weil complexes to the projection
morphism of `Lḡ^* ⊣ Rḡ_*`
(`AlgebraicGeometry.WeilComplex.map_rightDerivedLowerStarNativeDerivedTensorIso_hom_app`). We
rewrite this compatibility through the factorization `N = forget ⋙ Φ` of the condensed
realization (`AlgebraicGeometry.WeilComplex.forget_map_projection_eq`), in the form in which the
comparisons of forgetting the Weil structure with the direct images, pullbacks and tensor products
appear on the ambient derived categories.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Endofunctor

namespace AlgebraicGeometry.WeilComplex

open ProEtale

variable {k₀ : Type u} [Field k₀] [Finite k₀] {l : ℕ} [Fact l.Prime] [Fact (ringChar k₀ ≠ l)]
  {Z Y : Scheme.{u}} [Z.Over (Spec (CommRingCat.of k₀))] [Y.Over (Spec (CommRingCat.of k₀))]
  [IsSeparated (Z ↘ Spec (CommRingCat.of k₀))]
  [LocallyOfFiniteType (Z ↘ Spec (CommRingCat.of k₀))]
  [QuasiCompact (Z ↘ Spec (CommRingCat.of k₀))]
  [IsSeparated (Y ↘ Spec (CommRingCat.of k₀))]
  [LocallyOfFiniteType (Y ↘ Spec (CommRingCat.of k₀))]
  [QuasiCompact (Y ↘ Spec (CommRingCat.of k₀))]
  (g : Z ⟶ Y) [g.IsOver (Spec (CommRingCat.of k₀))] [IsProper g]

set_option quotPrecheck false

local notation "κ_" X => (Functor.mapDerivedCategoryCompIso
  (IsoAlgebra.forget (WeilSheaf.frobeniusPullback k₀ l X))
  (adicSheafEquivCondensedMod l (X ↘ Spec (CommRingCat.of k₀)).geometricFiber).functor).symm

local notation "Φ_" X => (adicSheafEquivCondensedMod l
  (X ↘ Spec (CommRingCat.of k₀)).geometricFiber).functor.mapDerivedCategory

local notation "U_" X => (IsoAlgebra.forget (WeilSheaf.frobeniusPullback k₀ l X)).mapDerivedCategory

local notation "Rg" => (ProEtaleWeilSheaf.lowerStar k₀ l g).rightDerivedFunctor

local notation "Rḡ" => (CondensedRing.lowerStar (Profinite.padicAlgClRingObj l)
  (Scheme.Hom.geometricFiberMap g (comp_over g (Spec (CommRingCat.of k₀))))).rightDerivedFunctor

local notation "Lḡ" => (CondensedRing.upperStar (Profinite.padicAlgClRingObj l)
  (Scheme.Hom.geometricFiberMap g (comp_over g (Spec (CommRingCat.of k₀))))).leftDerivedFunctor

local notation "gW" => (ProEtaleWeilSheaf.upperStar k₀ l g).mapDerivedCategory

local notation "β₀" => (mateEquiv (ProEtaleWeilSheaf.derivedUpperStarLowerStarAdjunction k₀ l g)
  (CondensedRing.derivedUpperStarLowerStarAdjunction (Profinite.padicAlgClRingObj l)
    (Scheme.Hom.geometricFiberMap g (comp_over g (Spec (CommRingCat.of k₀)))))
  (ProEtaleWeilSheaf.derivedCondensedRealizationUpperStarIso k₀ l g).hom)

local notation "α₀" => ProEtaleWeilSheaf.derivedCondensedRealizationUpperStarIso k₀ l g

local notation "τ_" X => ProEtaleWeilSheaf.condensedRealizationTensor k₀ l X

local notation "⊗W_" X => ProEtaleWeilSheaf.nativeDerivedTensor k₀ l X

/-- The canonical proper projection map of Weil complexes under the condensed realization,
used in `forget_map_projection_eq`. -/
private lemma derivedCondensedRealization_map_projection_eq (A : WeilComplex k₀ l Z)
    (T : WeilComplex k₀ l Y) :
    (ProEtaleWeilSheaf.derivedCondensedRealization k₀ l Y).map
        ((((ProEtaleWeilSheaf.derivedUpperStarLowerStarAdjunction k₀ l g).rightAdjointProjectionMap
          (ProEtaleWeilSheaf.nativeCurriedPullTensor k₀ l g)).app A.obj).app T.obj) ≫
      (β₀).app ((⊗W_ Z).obj (A.obj, (gW).obj T.obj)) ≫
        (Rḡ).map ((τ_ Z).hom.app (A.obj, (gW).obj T.obj)) ≫
          (Rḡ).map ((ProEtaleWeilSheaf.derivedCondensedRealization k₀ l Z).obj A.obj ◁
            (α₀).inv.app T.obj) =
    (τ_ Y).hom.app ((Rg).obj A.obj, T.obj) ≫
      (β₀).app A.obj ▷ (ProEtaleWeilSheaf.derivedCondensedRealization k₀ l Y).obj T.obj ≫
        (CondensedRing.derivedUpperStarLowerStarAdjunction (Profinite.padicAlgClRingObj l)
          (Scheme.Hom.geometricFiberMap g
            (comp_over g (Spec (CommRingCat.of k₀))))).projectionMorphism
          ((ProEtaleWeilSheaf.derivedCondensedRealization k₀ l Z).obj A.obj)
          ((ProEtaleWeilSheaf.derivedCondensedRealization k₀ l Y).obj T.obj) := by
  have hPF := map_rightDerivedLowerStarNativeDerivedTensorIso_hom_app g A T
  simp only [rightDerivedLowerStarNativeDerivedTensorIso_hom_app, curriedTensor_obj_map,
    curriedTensor_map_app, ProEtaleWeilSheaf.condensedRealizationCurriedTensor,
    Functor.curryCompIsoOfIso', NatIso.ofComponents_hom_app, Iso.app_hom,
    Functor.curry_obj_obj_obj, rightAdjointProjectionMap_leftDerivedUpperStarTensor_app_app,
    Functor.map_comp] at hPF
  exact hPF

/-- **The proper projection formula of forgetful functors, on the ambient derived categories.**
The image under `D(Φ) ∘ D(forget)` of the canonical proper projection map of Weil complexes,
followed by the inverse of the derived base change map of the condensed realization, by the
tensor comparison and by the pullback comparison, is the tensor comparison followed by the
inverse of the derived base change map and the projection morphism of `Lḡ^* ⊣ Rḡ_*`, all up to
the identifications `D(forget ⋙ Φ) ≅ D(forget) ⋙ D(Φ)`. -/
theorem forget_map_projection_eq (A : WeilComplex k₀ l Z) (T : WeilComplex k₀ l Y) :
    (Φ_ Y).map ((U_ Y).map ((((ProEtaleWeilSheaf.derivedUpperStarLowerStarAdjunction k₀ l
          g).rightAdjointProjectionMap (ProEtaleWeilSheaf.nativeCurriedPullTensor k₀ l g)).app
          A.obj).app T.obj)) ≫
      ((κ_ Y).inv.app ((Rg).obj ((⊗W_ Z).obj (A.obj, (gW).obj T.obj))) ≫
        (β₀).app ((⊗W_ Z).obj (A.obj, (gW).obj T.obj)) ≫
        (Rḡ).map ((κ_ Z).hom.app ((⊗W_ Z).obj (A.obj, (gW).obj T.obj)))) ≫
      (Rḡ).map ((κ_ Z).inv.app ((⊗W_ Z).obj (A.obj, (gW).obj T.obj)) ≫
        (τ_ Z).hom.app (A.obj, (gW).obj T.obj) ≫
        (κ_ Z).hom.app A.obj ▷ (ProEtaleWeilSheaf.derivedCondensedRealization k₀ l Z).obj
          ((gW).obj T.obj) ≫
        (Φ_ Z).obj ((U_ Z).obj A.obj) ◁ (κ_ Z).hom.app ((gW).obj T.obj)) ≫
      (Rḡ).map ((Φ_ Z).obj ((U_ Z).obj A.obj) ◁
        ((κ_ Z).inv.app ((gW).obj T.obj) ≫ (α₀).inv.app T.obj ≫ (Lḡ).map ((κ_ Y).hom.app T.obj))) =
    ((κ_ Y).inv.app ((⊗W_ Y).obj ((Rg).obj A.obj, T.obj)) ≫
        (τ_ Y).hom.app ((Rg).obj A.obj, T.obj) ≫
        (κ_ Y).hom.app ((Rg).obj A.obj) ▷ (ProEtaleWeilSheaf.derivedCondensedRealization k₀ l Y).obj
          T.obj ≫
        (Φ_ Y).obj ((U_ Y).obj ((Rg).obj A.obj)) ◁ (κ_ Y).hom.app T.obj) ≫
      ((κ_ Y).inv.app ((Rg).obj A.obj) ≫ (β₀).app A.obj ≫ (Rḡ).map ((κ_ Z).hom.app A.obj)) ▷
        (Φ_ Y).obj ((U_ Y).obj T.obj) ≫
      (CondensedRing.derivedUpperStarLowerStarAdjunction (Profinite.padicAlgClRingObj l)
        (Scheme.Hom.geometricFiberMap g
          (comp_over g (Spec (CommRingCat.of k₀))))).projectionMorphism
        ((Φ_ Z).obj ((U_ Z).obj A.obj)) ((Φ_ Y).obj ((U_ Y).obj T.obj)) := by
  exact Adjunction.map_map_comp_projectionMorphism_of_iso _ (κ_ Y) (κ_ Z) (τ_ Y).hom (τ_ Z).hom
    (β₀) (α₀) A.obj T.obj _ (derivedCondensedRealization_map_projection_eq g A T)

end AlgebraicGeometry.WeilComplex

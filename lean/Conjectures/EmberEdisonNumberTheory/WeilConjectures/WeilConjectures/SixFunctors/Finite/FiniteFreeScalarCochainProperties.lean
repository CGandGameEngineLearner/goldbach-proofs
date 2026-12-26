/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.TraceFormula.Supporting.FiniteFreeCompletedScalarComparison
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.TraceFormula.Supporting.FiniteFreeCompletedScalarComparison
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.PrincipalQuotientCompletion.FiniteFreeQuotientRoosComparison
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.ChangeOfRingsKFlatIndependentCoefficients
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.TensorProduct
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.KFlatIndependentCoefficients
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.KFlatCoefficientUniverse
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.SmoothPurity.KFlatSupplement
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Homology.BifunctorShift
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.CategoryTheory.Sites.Equivalence
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Limits.EssentiallySmall
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FromJoel.CategoryTheory.Monoidal.KFlat
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FromJoel.Algebra.Homology.TotalComplexMap
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.SmoothPurity.ChangeOfRingsTensorCancellationIndependentCoefficientsSupplement

/-! # A step of strict scalar pullback cone naturality

Finite-free completed scalar extension of integral tower modules preserves countable products
and good (K-flat, termwise flat) representatives, and its scalar counit is invertible on every
complex.

## Implementation details

The completed coefficient module is finite free, `S = R^d`, so restriction of ordinary scalar
extension is a finite direct sum of copies of the identity; the product comparison is inverted
by summing basis coordinates. Restriction of scalars creates limits and colimits and is exact
and conservative, giving exactness of the extension. Change of rings preserves K-flatness, and
the tensor-association comparison gives flatness of each extended flat term. For the counit,
resolve a complex by a K-flat one; the counit is invertible on the resolution and hence, by
naturality and two-out-of-three, on the original complex. The argument concerns completed
finite-free coefficients and does not assume flatness of any ramified finite quotient map.

## References

* [Stacks, Tags 03EK, 06YY]
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
universe t u
open CategoryTheory CategoryTheory.Limits Opposite
namespace WeilConjectures

attribute [local irreducible] HasDerivedCategory.standard
attribute [local instance 5000] integralTowerHasDerivedCategory

private local instance (W : AlgebraicGeometry.Scheme.{t}) :
    EssentiallySmall.{max u (t + 1)} W.ProEt :=
  essentiallySmallSelf.{u, t, t + 1} _

private local instance (W : AlgebraicGeometry.Scheme.{t}) :
    HasSheafify (AlgebraicGeometry.Scheme.ProEt.topology W)
      AddCommGrpCat.{max u (t + 1)} := integralCoefficientAbSheafify.{t, u} W

private local instance (W : AlgebraicGeometry.Scheme.{t}) :
    (AlgebraicGeometry.Scheme.ProEt.topology W).WEqualsLocallyBijective
      AddCommGrpCat.{max u (t + 1)} := integralCoefficientAbLocallyBijective.{t, u} W

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]
  (L : Type u) [Field L] [Algebra ℚ_[l] L] [FiniteDimensional ℚ_[l] L]
  (ι : E →ₐ[ℚ_[l]] L)

attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall
  CategoryTheory.GrothendieckTopology.hasSheafify_proEtTopology
  WeilConjectures.PrincipalKoszulStrictReplacement.abSheafify
  WeilConjectures.PrincipalKoszulStrictReplacement.abLocallyBijective
  WeilConjectures.PrincipalKoszulStrictReplacement.siteSmall
  WeilConjectures.integralOperationsAbSheafify
  WeilConjectures.integralOperationsAbLocallyBijective
  WeilConjectures.integralOperationsSiteSmall
  WeilConjectures.integralOperationsCommHasDerivedCategory in
/-- Finite-free completed scalar extension preserves products, good representatives,
and computes its derived functor on every complex. -/
theorem finiteFreeScalarCochainProperties (W : AlgebraicGeometry.Scheme.{t}) :
    PreservesLimitsOfShape (Discrete ℕ) (completedOrdinaryScalarExtension l E L ι W) ∧
    (∀ P : (integralOperationsGoodComplex l E W).FullSubcategory,
      integralOperationsGoodComplex l L W
        ((completedOrdinaryScalarComplex l E L ι W).obj P.obj)) ∧
    (∀ P : CochainComplex (integralTowerModules l E W) ℤ,
      IsIso (completedScalarCounit l E L ι W P)) := by
  classical
  let F := completedScalarCochainModel l E L ι W
  have hfree := (finiteFreeCompletedScalarComparison l E L ι W).1
  have hf : ∃ d : ℕ, Nonempty
      (((SheafOfModules.restrictScalars
        ((sheafCompose (AlgebraicGeometry.Scheme.ProEt.topology W)
          (forget₂ CommRingCat RingCat)).map (completedCoefficientMap l E L ι W))).obj
            (SheafOfModules.unit (completedIntegralCoefficientSheafUnrestricted l L W))) ≅
        ∐ (fun _ : Fin d ↦
          SheafOfModules.unit (completedIntegralCoefficientSheafUnrestricted l E W))) := by
    let f : Fin (completedScalarRelativeDegree l E L ι) → integralTowerModules l E W :=
      fun _ ↦ SheafOfModules.unit (completedIntegralCoefficientSheafUnrestricted l E W)
    let : HasBiproduct f :=
      (Abelian.hasFiniteBiproducts (C := integralTowerModules l E W)).out _ |>.has_biproduct f
    obtain ⟨b⟩ := hfree
    exact ⟨completedScalarRelativeDegree l E L ι, ⟨b ≪≫ biproductIso f⟩⟩
  obtain ⟨hl, hc, hp⟩ := PrincipalQuotientCompletion.scalarExactProducts F hf
  let := hl
  let := hc
  have he : IsIso F.ε := by
    let := F.universal
    apply Functor.isIso_of_isLeftDerivedFunctor_of_inverts
      (W := HomologicalComplex.quasiIso _ (.up ℤ)) F.T F.ε
    intro P P' f hf
    have : QuasiIso f := hf
    change IsIso (DerivedCategory.Q.map ((F.E.mapHomologicalComplex (.up ℤ)).map f))
    infer_instance
  refine ⟨hp, ?_, ?_⟩
  · intro P
    let R := completedIntegralCommRingSheafUnrestricted l E W
    let S := completedIntegralCommRingSheafUnrestricted l L W
    let φ := completedCoefficientMap l E L ι W
    let := SheafOfModules.isMonoidal_W_independentCoefficients R
    let := SheafOfModules.isMonoidal_W_independentCoefficients S
    have hflat (i : ℤ) : exactFunctor _ _
        (@MonoidalCategory.tensorRight _ _ (SheafOfModules.monoidalCategory R) (P.obj.X i)) :=
      (exactFunctor _ _).prop_of_iso
        (SheafOfModules.siteSheafTensorRightIso R (P.obj.X i)) (P.property.2 i)
    obtain ⟨hk, hterms⟩ :=
      SheafOfModules.changeOfRings_isKFlat_of_flat_terms_independentCoefficients φ P.obj
        F.E F.obj_eq F.map_eq P.property.1 hflat
    refine ⟨hk, ?_⟩
    intro i
    exact (exactFunctor _ _).prop_of_iso
      (SheafOfModules.siteSheafTensorRightIso S
        (((F.E.mapHomologicalComplex (.up ℤ)).obj P.obj).X i)).symm (hterms i)
  · intro P
    rw [← completedScalarCochainModel_counit l E L ι W P]
    change IsIso (F.ε.app P)
    infer_instance

end WeilConjectures

/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Compactification.FiniteFieldDatum.FiniteFieldFiberSupplement
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.SixFunctors.PointProEtaleSectionsExact
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SmoothPurity.Sf.SfIntegralConstructible
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SmoothPurity.Completed.CompletedIntegralCoefficientGerm
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SmoothPurity.Derived.DerivedScalarExtensionRestrictionAdjunctionSupplement
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.DerivedCategory.Picard.DerivedTensorSecondFactorFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact

/-!
# Point sections and derived integral reduction

Data for comparing point sections of integral complexes with derived reduction to finite
coefficients over the point `Spec k`: exactness instances for point sections, the quotient
map, and the two sides `pointReductionTensorSections` and `pointReductionSectionsTensor` of
the integral-to-finite comparison.

## Implementation details

The natural-number index `n` means the positive quotient exponent `n + 1`.
The coefficient lift is the size convention already used by the dependency modules.

## References

* [Stacks, Tags 05RU, 0946, 0982, 06Y6, 06YY]
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section
set_option autoImplicit false
universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme AlgebraicGeometry.ProEtale

namespace WeilConjectures

/-- The closure in the finite-field datum is algebraically closed. -/
noncomputable instance pointReductionDatumAlgClosed (D : FiniteFieldDatum.{u}) :
    IsAlgClosed D.k :=
  IsAlgClosure.isAlgClosed D.k₀

/-- Standard localization of ordinary coefficient-module complexes in the section universe. -/
noncomputable instance pointReductionModuleDerived (A : Type (u + 1)) [Ring A] :
    HasDerivedCategory (ModuleCat.{u + 1} A) := HasDerivedCategory.standard _

variable (D : FiniteFieldDatum.{u}) (l : ℕ) [Fact l.Prime]
  (E : Type u) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]

/-- Exactness of completed-coefficient evaluation before restricting integral scalars. -/
noncomputable instance pointReductionIntegralEvalLimits :
    PreservesFiniteLimits (pointModuleSections D.k
      (completedIntegralCommRingSheafUnrestricted l E (Spec (.of D.k)))) :=
  ((@point_proEtale_sections_exact.{u, u + 1, u + 1} D.k).2
    (completedIntegralCommRingSheafUnrestricted l E (Spec (.of D.k)))).1

/-- Exactness of completed-coefficient evaluation at cokernels. -/
noncomputable instance pointReductionIntegralEvalColimits :
    PreservesFiniteColimits (pointModuleSections D.k
      (completedIntegralCommRingSheafUnrestricted l E (Spec (.of D.k)))) :=
  ((@point_proEtale_sections_exact.{u, u + 1, u + 1} D.k).2
    (completedIntegralCommRingSheafUnrestricted l E (Spec (.of D.k)))).2.1

/-- Exact integral sections, with action through the canonical constant-to-completed map. -/
noncomputable instance pointReductionIntegralLimits :
    PreservesFiniteLimits (pointIntegralSections l E D.k) :=
  inferInstanceAs (PreservesFiniteLimits
    (pointModuleSections D.k _ ⋙
      ModuleCat.restrictScalars.{u + 1, u + 1, u + 1} (pointIntegralSectionMap l E D.k)))

/-- Exact integral sections at cokernels, with the same coefficient action. -/
noncomputable instance pointReductionIntegralColimits :
    PreservesFiniteColimits (pointIntegralSections l E D.k) :=
  inferInstanceAs (PreservesFiniteColimits
    (pointModuleSections D.k _ ⋙
      ModuleCat.restrictScalars.{u + 1, u + 1, u + 1} (pointIntegralSectionMap l E D.k)))

/-- Exact evaluation over the finite coefficient sheaf at exponent `n+1`. -/
noncomputable instance pointReductionFiniteEvalLimits (n : ℕ) :
    PreservesFiniteLimits (pointModuleSections D.k
      (integralCoefficientCommRingSheaf l E (Spec (.of D.k)) n)) :=
  ((@point_proEtale_sections_exact.{u, u + 1, u + 1} D.k).2
    (integralCoefficientCommRingSheaf l E (Spec (.of D.k)) n)).1

/-- Exact finite-coefficient evaluation at cokernels. -/
noncomputable instance pointReductionFiniteEvalColimits (n : ℕ) :
    PreservesFiniteColimits (pointModuleSections D.k
      (integralCoefficientCommRingSheaf l E (Spec (.of D.k)) n)) :=
  ((@point_proEtale_sections_exact.{u, u + 1, u + 1} D.k).2
    (integralCoefficientCommRingSheaf l E (Spec (.of D.k)) n)).2.1

/-- Exact finite sections, retaining the action of the actual quotient coefficient ring. -/
noncomputable instance pointReductionFiniteLimits (n : ℕ) :
    PreservesFiniteLimits (pointFiniteSections D.k (Padic.coefficientExtensionRing l E (n + 1))) :=
  inferInstanceAs (PreservesFiniteLimits
    (pointModuleSections D.k
      (integralCoefficientCommRingSheaf l E (Spec (.of D.k)) n) ⋙
        ModuleCat.restrictScalars.{u + 1, u + 1, u + 1}
      (pointConstantSectionMap D.k (Padic.coefficientExtensionRing l E (n + 1)))))

/-- Exact finite sections at cokernels. -/
noncomputable instance pointReductionFiniteColimits (n : ℕ) :
    PreservesFiniteColimits
      (pointFiniteSections D.k (Padic.coefficientExtensionRing l E (n + 1))) :=
  inferInstanceAs (PreservesFiniteColimits
    (pointModuleSections D.k
      (integralCoefficientCommRingSheaf l E (Spec (.of D.k)) n) ⋙
        ModuleCat.restrictScalars.{u + 1, u + 1, u + 1}
      (pointConstantSectionMap D.k (Padic.coefficientExtensionRing l E (n + 1)))))

/-- The quotient map, transported only through the recorded coefficient-universe lift. -/
noncomputable def pointReductionQuotient (n : ℕ) :
    ULift.{u + 1, u} (Padic.coefficientExtensionIntegers l E) →+*
      ULift.{u + 1, u} (Padic.coefficientExtensionRing l E (n + 1)) :=
  RingHom.ulift (Ideal.Quotient.mk (Padic.coefficientExtensionIdeal l E (n + 1)))

/-- Ordinary-module derived tensor with the quotient in degree zero. The chosen universal
left-derived tensor and its K-flat computation determine the functor up to canonical
isomorphism; no underived exactness of quotient tensor is assumed. -/
noncomputable def pointReductionModuleTensor (n : ℕ) :
    DerivedCategory (ModuleCat.{u + 1}
      (ULift.{u + 1, u} (Padic.coefficientExtensionIntegers l E))) ⥤
    DerivedCategory (ModuleCat.{u + 1}
      (ULift.{u + 1, u} (Padic.coefficientExtensionRing l E (n + 1)))) :=
  (Classical.choose (DerivedCategory.exists_derivedTensor_second_factor_functor
    (pointReductionQuotient l E n)).2).obj
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
        (ModuleCat.of (ULift.{u + 1, u} (Padic.coefficientExtensionRing l E (n + 1)))
          (ULift.{u + 1, u} (Padic.coefficientExtensionRing l E (n + 1)))))

/-- The left side of the comparison, on precisely the integral constructible subcategory. -/
noncomputable def pointReductionTensorSections (n : ℕ) :=
  (sfIntegralConstructible l E (Spec (.of D.k))).ι ⋙
    (pointIntegralSections l E D.k).mapDerivedCategory ⋙ pointReductionModuleTensor l E n

/-- The right side: canonical sheaf derived reduction, followed by exact point sections. -/
noncomputable def pointReductionSectionsTensor (n : ℕ) :=
  (sfIntegralConstructible l E (Spec (.of D.k))).ι ⋙
    scalarReductionDerivedExtension l E (Spec (.of D.k)) n ⋙
      (pointFiniteSections D.k (Padic.coefficientExtensionRing l E (n + 1))).mapDerivedCategory

end WeilConjectures

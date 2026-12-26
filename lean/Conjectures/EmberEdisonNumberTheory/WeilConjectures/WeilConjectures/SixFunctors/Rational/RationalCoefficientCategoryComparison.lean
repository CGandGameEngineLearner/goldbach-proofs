/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FourierTransform.FdCoefficientComparisonSystem
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Compactification.FiniteFieldDatum.FiniteFieldFiberSupplement
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SmoothPurity.FiniteFieldDatum.FrobeniusDetailed
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.DeligneLaumon.SfWeilSheafComplex
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FourierTransform.FdIntegralIdentityRationalEquivalence
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FourierTransform.FdCompletionInverseScalarCoherence
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FourierTransform.FdCommonStageComparisonDescent
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FourierTransform.FdCoefficientComparisonSystem
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Compactification.FiniteFieldDatum.FiniteFieldFiberSupplement
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FourierTransform.IntegralCompletedComparison.IntegralPullbackShiftCoordinates
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FourierTransform.FrobeniusFixedPairComparison

/-! # Canonical coefficient comparison and Frobenius pairs

The data use the recorded raw categories and operations. No completion of their
object sets and no arbitrary replacement comparison is introduced.

## Main definitions and statement

* `FdComparisonSchemeCoherence`: canonical identity, composition and scalar equations.
* `FdFrobeniusComparison`: finite and common-stage Weil-pair equivalences.
* `rationalCoefficientCategoryComparison`: existence of the coherent comparison.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public noncomputable section
set_option autoImplicit false
-- Avoid generating unused auxiliary lemmas for these large comparison structures.
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

universe u v w
open CategoryTheory CategoryTheory.Limits Opposite TensorProduct AlgebraicGeometry
open AlgebraicGeometry.Scheme

namespace WeilConjectures

open AlgebraicallyClosedCoefficients (Coefficient)

variable (l : ℕ) [Fact l.Prime]

variable (Ω : Type w) [Field Ω] [Algebra ℚ_[l] Ω] [IsAlgClosure ℚ_[l] Ω]

/-- Specialization to geometric Frobenius, including finite-stage and algebraically
closed fixed-pair categories and their actual intertwining morphisms. -/
structure FdFrobeniusComparison (D : FiniteFieldDatum.{u}) (hl : l ≠ D.p)
    (S : FdCoefficientComparisonSystem.{u} l Ω)
    (X₀ : Over (Spec (.of D.k₀))) [LocallyOfFiniteType X₀.hom] [QuasiCompact X₀.hom]
    [IsSeparated X₀.hom] where
  [noetherian : IsNoetherian (D.geometricFiber X₀).left]
  [dimension : Fact (∃ n : ℕ, topologicalKrullDim (D.geometricFiber X₀).left ≤ n)]
  [invertible : Fact (∀ x : (D.geometricFiber X₀).left,
    IsUnit (l : (D.geometricFiber X₀).left.presheaf.stalk x))]
  common : sfCommonStageWeilComplex D l hl X₀ Ω ≌
    CategoryTheory.Endofunctor.IsoAlgebra
      (pbcQbarCompletedPull l Ω (D.geometricFrobenius X₀).asIso.hom)
  common_functor : HEq common.functor
    (CategoryTheory.Endofunctor.IsoAlgebra.mapOfNatIso
      (S.pullback (D.geometricFrobenius X₀).asIso).pair)
  finite : ∀ E : Padic.FiniteCoefficientFields l Ω,
    sfWeilComplex D l hl X₀ (pbcFiniteField.{u} l Ω E) ≌
      CategoryTheory.Endofunctor.IsoAlgebra
        ((pbcQbarPullFamily l Ω (D.geometricFrobenius X₀).asIso.hom).Φ E)
  finite_functors : ∀ E, HEq (finite E).functor
    (CategoryTheory.Endofunctor.IsoAlgebra.mapOfNatIso
      ((S.pullback (D.geometricFrobenius X₀).asIso).finite E).rational)

end WeilConjectures

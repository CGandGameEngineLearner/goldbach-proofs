/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Compactification.FiniteFieldDatum.FiniteFieldFiberSupplement
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SmoothPurity.Sf.SfRationalizationKaroubi
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Pbc.PbcRationalCategory
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.DeligneLaumon.SfScalarExtensionComposition
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Pbc.PbcScalarExtension
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SmoothPurity.GeneralAlgebraicallyClosedCoefficients.GeneralAlgebraicallyClosedCoefficients
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SmoothPurity.Derived.DerivedPullbackTensorHom
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Pbc.PbcQbarCompletedPullback
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FourierTransform.FdCoefficientComparison
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FourierTransform.FdCoefficientComparisonSystem
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Integral.IntegralStratifiedPerfectCharacterization
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.StageSystem.PbcQbarCategory
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Supporting.IntrinsicQbarCategory
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.StageSystem.StageSystemFunctorDescent
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Finite.FiniteStagePairCategory
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Pbc.PbcCommonStageCones
import Mathlib.CategoryTheory.Equivalence

/-! # Exact linear common-stage comparison descent

Descent of the exact linear comparison between common stages, used in the definition of the
trace function.

## Implementation details

The functors and transformations used are the existing literal-pair constructions.
The beta maps are the inverses of the scalar comparisons `j`.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false

universe d u w
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
open AlgebraicGeometry.Scheme
open Opposite TensorProduct
namespace WeilConjectures

variable (l : ℕ) [Fact l.Prime]
  (Ω : Type w) [Field Ω] [Algebra ℚ_[l] Ω] [IsAlgClosure ℚ_[l] Ω]
  (T : Scheme.{u}) [IsNoetherian T]
  [dT : Fact (∃ n : ℕ, topologicalKrullDim T ≤ n)]
  [iT : Fact (∀ t : T, IsUnit (l : T.presheaf.stalk t))]

section Pullback
variable {T} {U : Scheme.{u}} [IsNoetherian U]
  [dU : Fact (∃ n : ℕ, topologicalKrullDim U ≤ n)]
  [iU : Fact (∀ t : U, IsUnit (l : U.presheaf.stalk t))]

end Pullback
end WeilConjectures

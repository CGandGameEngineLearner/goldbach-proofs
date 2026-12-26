/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.TraceFormula.Compact.CompactSupportSystemEvaluationDiagram
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.SequenceModuleEvaluation.SequenceModulePullbackEvaluation
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.VaryingRing.VaryingRingOperations

/-! # Ordinary evaluation mate for geometric direct image

The inverse mate of an ordinary direct-image evaluation is invertible.

## Implementation details

The sequence-module pullback evaluation theorem is applied to the product of the pro-étale
base-change functor with the identity on the natural-number poset. The mate under the
evaluation/coextension adjunctions acts pointwise by the sectionwise bijection of the ordinary
comparison, and the iterated-mates identity reflects invertibility back to the inverse mate.

## References

* Zheng, Construction 4.1 and Lemma 4.10.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public noncomputable section
set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option synthInstance.maxSize 4096

attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall
attribute [-instance] WeilConjectures.sfAbSheafify WeilConjectures.sfAbBijective
attribute [local irreducible] CategoryTheory.Functor.rightDerivedFunctor

universe t u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

namespace WeilConjectures

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]

/-- The inverse mate of an ordinary direct-image evaluation is invertible. -/
theorem compactSupportEvaluationOrdinaryMate_isIso
    {Z Y : Scheme.{t}} (p : Z ⟶ Y) (n : ℕ)
    (ordinary : integralComparisonSequenceDirectImage l E p ⋙
        coefficientSequenceEvaluation l E Y n ≅
      coefficientSequenceEvaluation l E Z n ⋙ compactSupportLevelDirectImage l E p n) :
    IsIso (((mateEquiv
      (Adjunction.ofIsRightAdjoint (integralComparisonSequenceDirectImage l E p))
      (Adjunction.ofIsRightAdjoint (compactSupportLevelDirectImage l E p n))).symm
        (TwoSquare.mk _ _ _ _ ordinary.hom))) := by
  let : ((𝟭 ℕ).prod (Scheme.proEtaleBaseChange p)).IsContinuous
      (coefficientSequenceTopology (Scheme.ProEt.topology Y))
      (coefficientSequenceTopology (Scheme.ProEt.topology Z)) :=
    ProEtale.VaryingRing.baseChange_continuous p
  exact SequenceModuleEvaluation.sequenceModulePullbackEvaluation_isIso
    (Scheme.ProEt.topology Y) (Scheme.ProEt.topology Z) (Scheme.proEtaleBaseChange p)
    _ _ n _ _ _
    (coefficientSequenceEvaluationRing_eq l E Y n)
    (coefficientSequenceEvaluationRing_eq l E Z n)
    _ _ _
    (Adjunction.ofIsRightAdjoint (integralComparisonSequenceDirectImage l E p))
    (Adjunction.ofIsRightAdjoint (compactSupportLevelDirectImage l E p n)) ordinary

end WeilConjectures

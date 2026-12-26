/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Adic.AdicReductionAdjunction
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Koszul.KoszulQuotientLimit
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Adic.AdicReductionAdjunction
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Intrinsic.IntrinsicKoszulCompletion
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProperBaseChange.NilpotentKoszulCompletionUnit

/-!
# Reduction of adic completion


The completion object and its evaluation are those of the landed strict product-cone
construction. Its reduction is computed on an arbitrary K-flat model of that object.
The comparison is defined by the derived scalar adjunction, using its unit, so the
isomorphism assertion concerns the specified evaluation map. Positive level a is n+1.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

universe t

open CategoryTheory CategoryTheory.Limits
open scoped ChangeOfRings TensorProduct

namespace AlgebraicGeometry.Scheme

/-- Evaluation from the specified strict product-cone limit at level n+1. -/
noncomputable def adicCompletionEvaluation (X : Scheme.{t}) {Λ : Type t} [CommRing Λ]
    (d : CompleteCoefficientDatum Λ) {K : proEtaleDerivedCategory X Λ}
    (M : AdicKFlatModel X Λ K) (n : ℕ) :
    adicCompletionObject X d M ⟶ adicReductionSequence X d M n :=
  (adicLocalization X Λ).map
    (adicCompletionProjection X d M ≫ Pi.π (adicReductionComplex X d M) n)

end AlgebraicGeometry.Scheme

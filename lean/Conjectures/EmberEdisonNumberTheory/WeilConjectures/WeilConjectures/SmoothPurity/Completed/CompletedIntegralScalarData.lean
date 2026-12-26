/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.TraceFormula.Supporting.FiniteFreeCompletedScalarComparison
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Integral.IntegralScalarExtensionWellDefined

/-! # Canonical completed integral scalar data

The completed integral scalar data are the published constructions, reexported here:
`completedCoefficientMap` (the unique completed map with the prescribed finite residues),
`completedScalarChangeData`, `completedOrdinaryScalarExtension`,
`completedScalarTensorSection` and `completedScalarRelativeDegree` from
`WeilConjectures.TraceFormula.Supporting.FiniteFreeCompletedScalarComparison`, and
`integralScalarIntegerInclusion`, `integralScalarFiniteConstant` and `integralScalarConstant` from
`WeilConjectures.SixFunctors.Integral.IntegralScalarExtensionWellDefined`.
No construction is redeclared.

## References

* Bhatt--Scholze, Lemma 6.8.2(1), Proposition 6.8.14(1).
* Stacks Project, Tag 03EK.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public noncomputable section
set_option autoImplicit false

universe t u
namespace WeilConjectures

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]
  (L : Type u) [Field L] [Algebra ℚ_[l] L] [FiniteDimensional ℚ_[l] L]
  (ι : E →ₐ[ℚ_[l]] L) (Y : AlgebraicGeometry.Scheme.{t})

end WeilConjectures

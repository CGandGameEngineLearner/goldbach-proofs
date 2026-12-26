/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.AmbientPullbackTensor.AmbientPullbackTensorData
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.AmbientPullbackTensor.AmbientPullbackOrdinaryCompositionLaws
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.AmbientPullbackTensor.AmbientPullbackDerivedCompositionLaws

/-! # Components of ambient pullback coherence

Associativity and unit laws for the ambient pullback comparisons, on ordinary sheaf categories
and on derived categories.

## Implementation details

The ordinary laws come from `Adjunction.leftAdjointCompIso_assoc`,
`Adjunction.leftAdjointCompIso_comp_id` and `Adjunction.leftAdjointCompIso_id_comp` applied to
the specified adjunctions. Full faithfulness of restriction along the quasi-isomorphism
localization transfers them to derived categories.

## References

* Stacks 03CB, 03D3, 03EL, 07A4, 04VG; Categories 0B65.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall
universe t u
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open WeilConjectures.SemilinearSections
namespace WeilConjectures.AmbientPullbackTensor
variable (ell : ℕ) [Fact ell.Prime] (E : Type u) [Field E]
  [Algebra ℚ_[ell] E] [FiniteDimensional ℚ_[ell] E]
attribute [local irreducible] pull CategoryTheory.Functor.leftAdjoint
  CategoryTheory.Functor.mapDerivedCategory

/-- Associativity and the two unit laws for the specified pullback comparisons, both ordinary
and derived. -/
theorem pullback_compositionLaws (K : Scheme.{t}) (s : Option ℕ) :
    CompositionLaws ell E K s := by
  obtain ⟨ho₁, ho₂, ho₃⟩ := ordinary_pullback_compositionLaws ell E K s
  obtain ⟨hd₁, hd₂, hd₃⟩ := derived_pullback_compositionLaws ell E K s
  exact ⟨ho₁, ho₂, ho₃, hd₁, hd₂, hd₃⟩

end WeilConjectures.AmbientPullbackTensor

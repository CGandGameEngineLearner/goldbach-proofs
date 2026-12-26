/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Compact.CompactSupportQuotientCocycleData
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Compact.CompactSupportQuotientNative
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Compact.CompactSupportQuotientComparisonLaws

/-! # Transport of the input quotient identity through compact support

We deduce the identity law for compact-support quotients from the input identity law, using
the normalized compact-support coefficient-restriction square.

## References

* [Stacks, Tag 03DA]
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option synthInstance.maxSize 4096
-- Keep distinct quotient levels from unfolding their valuation-theoretic ideal data.
attribute [local irreducible] Padic.coefficientExtensionIdeal
  HasDerivedCategory.standard SheafOfModules.monoidalCategory
  WeilConjectures.completedIntegralCommRingSheafUnrestricted

attribute [local irreducible] CategoryTheory.Functor.mapDerivedCategory
  WeilConjectures.scalarReductionDerivedExtension

universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
namespace WeilConjectures
variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

/-- Compact-support quotient identity from the input law. -/
theorem compactSupportQuotient_output_identity
    {X Y : Scheme.{u}} {f : X ⟶ Y}
    (c : Compactification f) (K : DerivedCategory (scalarReductionSource.{u, u} l E X))
    (hid : (∀ n : ℕ, compactSupportQuotientNativeMap l E X n n le_rfl K ≫
      (compactSupportQuotientNativeResId l E X n).hom.app
        ((compactSupportQuotientNativeLevel l E X n).obj K) = 𝟙 _)) :
    (∀ n : ℕ, ((sfAmbientCompactSupportCandidate (Padic.coefficientExtensionRing l E (n + 1)) c).map
        (compactSupportQuotientNativeMap l E X n n le_rfl K) ≫
      (compactSupportQuotientNativeComparison l E c n n le_rfl).hom.app
        ((compactSupportQuotientNativeLevel l E X n).obj K)) ≫
      (compactSupportQuotientNativeResId l E Y n).hom.app
        ((sfAmbientCompactSupportCandidate (Padic.coefficientExtensionRing l E (n + 1)) c).obj
          ((compactSupportQuotientNativeLevel l E X n).obj K)) = 𝟙 _) := by
  intro n
  have hσ := compactSupportQuotientNativeComparison_id l E c n
    ((compactSupportQuotientNativeLevel l E X n).obj K)
  rw [Category.assoc, hσ, ← CategoryTheory.Functor.map_comp, hid n]
  exact (sfAmbientCompactSupportCandidate
    (Padic.coefficientExtensionRing l E (n + 1)) c).map_id _

end WeilConjectures

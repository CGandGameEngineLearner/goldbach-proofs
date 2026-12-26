/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Etale.Hom.EtaleHomComparisonModels
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Native.NativeDerivedHomNormalizedShift

/-! # Evaluation-normalized exact shift for one étale Hom functor

## References

* Stacks Project, Tags 08J9, 08JC
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section
set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated MonoidalCategory
open CategoryTheory.Pretriangulated.Opposite Opposite
namespace AlgebraicGeometry.Etale
attribute [local instance high] SymmetricCategory.toBraidedCategory
attribute [local instance 20000] Etale.sheafBraidedCategory

/-- A single coefficient Hom functor admits the evaluation-normalized exact shift. -/
theorem etaleHom_normalizedShift_exists
    (C : Type (u + 2)) [Category.{u + 1} C] [Abelian C]
    [IsGrothendieckAbelian.{u + 1} C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalClosed C] [SymmetricCategory C] [Abelian.HasFunctorialFlatResolution C]
    (X : Scheme.{u}) (M : _root_.DerivedCategory (Sheaf X.smallEtaleTopology C)) :
    ∃ s : ((derivedHom C X).flip.obj M).CommShift ℤ,
      EtaleHomShiftNormalization C X M s ∧
        (letI := s; ((derivedHom C X).flip.obj M).IsTriangulated) := by
  exact derivedHom_normalizedShift_exists.{u, u + 2}
    (C := Sheaf X.smallEtaleTopology C) M

end AlgebraicGeometry.Etale

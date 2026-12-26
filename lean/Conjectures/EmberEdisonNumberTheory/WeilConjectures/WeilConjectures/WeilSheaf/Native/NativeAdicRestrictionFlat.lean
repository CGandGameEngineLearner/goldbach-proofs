/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.ProEtale.Adic.OpenImmersion
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Abelian.Flat.PreservesFlat
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.ModuleObjects.DerivedCategory
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.ProEtale.Adic.InternalHom
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.WeilSheaf.DerivedHomPrecomposition
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.WeilSheaf.DerivedHom
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.ModuleObjects.GrothendieckAbelian
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Monoidal.Mod.Transpose
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.GrothendieckAbelian.Monoidal.FlatResolution
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.BifunctorHomCone
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.BifunctorHomComplex
import all Mathlib.Algebra.Homology.DerivedCategory.Basic
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FromJoel.Algebra.Homology.ShortComplex.HomologicalComplex
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.IsoAlgebra

/-! # Flatness under ordinary geometric open restriction

Ordinary inverse image along the geometric open preserves flat module objects.

## References

* Stacks Project, Tags 05VD and 0E8I
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section
set_option autoImplicit false
universe u a b
open CategoryTheory CategoryTheory.Limits Opposite
namespace AlgebraicGeometry.ProEtaleWeilSheaf
variable (l : ℕ) [Fact l.Prime] {U Z : Scheme.{u}}
  (j : U ⟶ Z) [IsOpenImmersion j]

/-- Ordinary inverse image along the geometric open preserves flat module objects. -/
theorem native_adic_restriction_flat :
    (ProEtale.adicUpperStar l j).PreservesFlat := by
  let f := j
  let R := ProEtale.adicUpperStar l f
  let E := ProEtale.adicOpenImmersionLowerShriek l f
  let adj := ProEtale.adicOpenImmersionLowerShriekAdjunction l f
  let ff : E.FullyFaithful := adj.fullyFaithfulLOfIsIsoUnit
  let : E.Full := ff.full
  let : E.Faithful := ff.faithful
  constructor
  intro M hM
  have e : E ⋙ MonoidalCategory.tensorRight M ≅
      MonoidalCategory.tensorRight (R.obj M) ⋙ E :=
    Functor.isoWhiskerLeft E (PrecompositionAux.tensorIso M).symm ≪≫
      ((adj.comp (Mod.ihomAdjunction M)).ofNatIsoRight
        (ProEtale.adicUpperStarIhomIso l f M)).leftAdjointUniq
          ((Mod.ihomAdjunction (R.obj M)).comp adj) ≪≫
      Functor.isoWhiskerRight (PrecompositionAux.tensorIso (R.obj M)) E
  have : PreservesFiniteLimits (MonoidalCategory.tensorRight M) := hM.2.1
  have : PreservesFiniteColimits (MonoidalCategory.tensorRight M) := hM.2.2
  have : PreservesFiniteLimits (MonoidalCategory.tensorRight (R.obj M) ⋙ E) :=
    preservesFiniteLimits_of_natIso e
  have : PreservesFiniteColimits (MonoidalCategory.tensorRight (R.obj M) ⋙ E) :=
    preservesFiniteColimits_of_natIso e
  have : PreservesFiniteLimits (MonoidalCategory.tensorRight (R.obj M)) :=
    preservesFiniteLimits_of_reflects_of_preserves _ E
  have : PreservesFiniteColimits (MonoidalCategory.tensorRight (R.obj M)) :=
    preservesFiniteColimits_of_reflects_of_preserves _ E
  exact ⟨⟨preservesFiniteLimits_of_natIso
      (BraidedCategory.tensorLeftIsoTensorRight (R.obj M)).symm,
    preservesFiniteColimits_of_natIso
      (BraidedCategory.tensorLeftIsoTensorRight (R.obj M)).symm⟩,
    (inferInstance : PreservesFiniteLimits _),
    (inferInstance : PreservesFiniteColimits _)⟩

end AlgebraicGeometry.ProEtaleWeilSheaf

/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.DerivedCategory
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.KFlat
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.KFlatPullback
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.TensorPullback

/-! # K-flat models under open restriction

## References

* Stacks Project, Tag 08DX.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace AlgebraicGeometry

attribute [local instance] Functor.additive_of_preserves_binary_products
  comp_preservesFiniteLimits comp_preservesFiniteColimits

/-- The recorded sheaf tensor, used for total complexes. (Stacks, Tag 06Y7) -/
noncomputable local instance openRestrictionKFlatModelTensor (X : Scheme.{u}) :
    MonoidalCategory (SheafOfModules.{u} (moduleRings X.toRingedSpace)) :=
  SheafOfModules.monoidalCategory X.sheaf

/-- Open restriction preserves K-flatness for the canonical over-site restriction.
(Stacks, Tags 06YC and 08DX) -/
theorem openRestriction_isKFlat (X : Scheme.{u}) (U : X.Opens)
    (P : CochainComplex (SheafOfModules.{u} (moduleRings X.toRingedSpace)) ℤ)
    (hP : CochainComplex.IsKFlatTensor (R := X.sheaf) P) :
    let R :=
    SheafOfModules.overFunctor.{u} (moduleRings X.toRingedSpace) U ⋙
      Equivalence.functor
        (C := SheafOfModules.{u} ((moduleRings X.toRingedSpace).over U))
        (D := SheafOfModules.{u} (moduleRings U.toScheme.toRingedSpace))
        (Scheme.Modules.overEquiv U)
    CochainComplex.IsKFlatTensor (R := U.toScheme.sheaf)
      ((R.mapHomologicalComplex (.up ℤ)).obj P) := by
  intro R
  classical
  -- Tensor pullback and restriction are left adjoints to the same pushforward.
  let T := Scheme.Modules.tensorPullback U.ι
  have : T.IsLeftAdjoint := ⟨_, Scheme.Modules.nonempty_tensorPullbackAdjunction U.ι⟩
  have : T.Additive := CategoryTheory.preservesFiniteColimits_le_additiveFunctor _ _ _
    ((ObjectProperty.preservesFiniteColimits_iff T).mpr inferInstance)
  let e : T ≅ Scheme.Modules.restrictFunctor U.ι :=
    (Scheme.Modules.nonempty_tensorPullbackAdjunction U.ι).some.leftAdjointUniq
      (Scheme.Modules.restrictAdjunction U.ι)
  let c : T ≅ R := e ≪≫ (Scheme.Modules.overFunctorEquiv U).symm
  have : R.Additive := Functor.additive_of_iso c
  have : R.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_additive R
  have : T.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_additive T
  -- The explicit pullback complex has exactly the termwise tensor-pullback formula.
  have hT : CochainComplex.IsKFlatTensor (R := U.toScheme.sheaf)
      ((T.mapHomologicalComplex (.up ℤ)).obj P) := by
    have h := CochainComplex.isKFlat_pullback U.ι.base U.toScheme.sheaf X.sheaf
      ⟨U.ι.c⟩ P hP
    convert h using 1
    rfl
  let := SheafOfModules.monoidalCategory U.toScheme.sheaf
  -- Total tensor with any fixed acyclic complex preserves this chain isomorphism.
  intro F hF i
  exact (hT F hF i).of_iso
    (((curriedTensor _).map₂CochainComplex.obj F).mapIso
      ((NatIso.mapHomologicalComplex c (.up ℤ)).app P))

end AlgebraicGeometry

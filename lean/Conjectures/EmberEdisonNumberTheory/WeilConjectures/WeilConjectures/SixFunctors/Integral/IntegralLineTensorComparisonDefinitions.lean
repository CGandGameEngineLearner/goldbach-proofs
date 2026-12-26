/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.CompletedIntegralConstantMapOfUniverses
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SmoothPurity.Completed.CompletedIntegralCoefficientGerm
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SmoothPurity.IntegralOnSlice.DerivedCompleteOnSlices
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SmoothPurity.IntegralOnSlice.IntegralDerivedOperationsOnSlices
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.SmoothPurity.KFlatSupplement
public import Mathlib.Algebra.Homology.BifunctorShift
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.KFlatIndependentCoefficients
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.KFlatCoefficientUniverse
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.Monoidal
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
public import Mathlib.CategoryTheory.Limits.EssentiallySmall
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FromJoel.CategoryTheory.Monoidal.KFlat
/-!
# Ordinary and completed tensor with an integral coefficient line

The comparison is the recorded completion unit, whose representative is the map
(c,0) into Cone(1-s)[-1]. Finite comparisons are normalized on sheafified pure
tensors; the projection equation uses the actual cone projections.

## References

* [Bhatt--Scholze, Definition 3.4.10, Lemma 3.4.12(4), Proposition 3.5.1 and Definition 3.5.2]
* [Stacks, Tag 06YN], [Stacks, Tag 06YY]
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall
universe t u
open CategoryTheory CategoryTheory.Limits Opposite
open scoped ChangeOfRings
namespace WeilConjectures
open IntegralOnSlice

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]
  (X : AlgebraicGeometry.Scheme.{t})

/-- The line is placed in degree zero, using the existing single-complex functor. -/
def integralLineSingle : Mod l E X none ⥤ Cx l E X none :=
  HomologicalComplex.single _ (ComplexShape.up ℤ) 0

/-- Ordinary derived tensor with a sheaf in degree zero. The tensor model is the
recorded total tensor on K-flat representatives. -/
def integralLineOrdinary : (D l E X none) × (Mod l E X none) ⥤ D l E X none :=
  ((𝟭 (D l E X none)).prod (integralLineSingle l E X ⋙ DerivedCategory.Q)) ⋙
    (duality l E X none).closed.tensor

/-- The recorded completed tensor with the same degree-zero line. -/
def integralLineCompleted : (D l E X none) × (Mod l E X none) ⥤ D l E X none :=
  ((𝟭 (D l E X none)).prod (integralLineSingle l E X ⋙ DerivedCategory.Q)) ⋙
    completedTensor l E X none

/-- The canonical comparison, with its existing (c,0) cone normalization. -/
def integralLineComparison : integralLineOrdinary l E X ⟶ integralLineCompleted l E X :=
  Functor.whiskerLeft (integralLineOrdinary l E X) (completionUnit l E X none)

/-- The ordinary total complex P tensor T[0], with the signed direct-sum differential. -/
def integralLineComplex (P : Cx l E X none) (T : Mod l E X none) : Cx l E X none :=
  (coefficientTotalTensor.{u, t + 1, t} (topology X none) (ring l E X none)).obj
    (P, (integralLineSingle l E X).obj T)

/-- Canonical K-flat representative comparison, transported along QP isomorphic to C. -/
def integralLineRepresentativeIso (P : (Good l E X none).FullSubcategory)
    (T : Mod l E X none)
    (hT : CochainComplex.IsKFlatIndependentCoefficients
      (J := topology X none) (R := ring l E X none) ((integralLineSingle l E X).obj T))
    (C : D l E X none) (e : DerivedCategory.Q.obj P.obj ≅ C) :
    DerivedCategory.Q.obj (integralLineComplex l E X P.obj T) ≅
      (integralLineOrdinary l E X).obj (C, T) :=
  ((duality l E X none).models.iso (topology X none) (ring l E X none)
      (duality l E X none).closed P.obj ((integralLineSingle l E X).obj T) P.property.1 hT) ≪≫
    (duality l E X none).closed.tensor.mapIso (Iso.prod e (Iso.refl _))

/-- The finite scalar-extension complex, before restoring the completed-ring action. -/
def integralLineFiniteComplex (n : ℕ) :=
  (reduction l E X none n).mapHomologicalComplex (ComplexShape.up ℤ)

/-- Total tensor of the two ordinary finite reductions, over the finite ring. -/
def integralLineFiniteTensor (P : Cx l E X none) (T : Mod l E X none) (n : ℕ) :=
  (coefficientTotalTensor.{u, t + 1, t} (topology X none) (finite l E X none n)).obj
    ((integralLineFiniteComplex l E X n).obj P,
      (integralLineFiniteComplex l E X n).obj ((integralLineSingle l E X).obj T))

end WeilConjectures

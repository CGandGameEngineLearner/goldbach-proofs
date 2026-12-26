/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtale.Constant.ProEtaleConstantRingOperations
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtale.Constant.ProEtaleConstantRingPullbackComparison
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Stratum.StratumScalarExtension
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.AdicCoefficientDatum.FourCornersSupplement
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtale.ProEtaleAmbientRingedExchange

/-! # Constant-coefficient scalar operations

The canonical constructions used by scalar exchange and its pullback cube.

## References
* Stacks Project, Tags 03EL, 06YY, 07A5, 07A6, 07A7, 0D6D, 0E47
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
universe u
open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme
namespace AlgebraicGeometry.ProEtale

/-- The universal derived extension along the actual map of constant ring sheaves.
The defining functor carries its universal counit and K-flat tensor computation. -/
abbrev directImageScalarExtension {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) (T : Scheme.{u}) :
    Scheme.proEtaleDerivedCategory T A ⥤ Scheme.proEtaleDerivedCategory T B :=
  Scheme.proEtaleRingDerivedExtension (Scheme.proEtaleConstantRingMap (T := T) φ)

/-- Canonical constant-coefficient derived direct image, using its normalized adjunction.
This is a specialization of the existing ordinary, uncompleted ringed direct image. -/
abbrev directImageConstantPush (A : Type u) [CommRing A]
    {T V : Scheme.{u}} (f : T ⟶ V) :
    Scheme.proEtaleDerivedCategory T A ⥤ Scheme.proEtaleDerivedCategory V A :=
  Scheme.proEtaleRingDerivedDirectImage f
    (Scheme.proEtaleConstantRing V A) (Scheme.proEtaleConstantRing T A)
    (Scheme.proEtaleConstantRingComparison f A)

/-- The actual canonical geometric adjunction, with its constant-coefficient
functors explicit in the interface. -/
def directImageConstantAdjunction (A : Type u) [CommRing A]
    {T V : Scheme.{u}} (f : T ⟶ V) :
    Scheme.proEtaleConstantRingDerivedPullback A f ⊣ directImageConstantPush A f :=
  Scheme.proEtaleRingDerivedAdjunction f
    (Scheme.proEtaleConstantRing V A) (Scheme.proEtaleConstantRing T A)
    (Scheme.proEtaleConstantRingComparison f A)

/-- The canonical scalar/inverse-image isomorphism: the inverse mate of the exact restriction
comparison, whose ordinary map is fixed by identity on sections. Its tensor-unit normalization
is the balancing map on flat K-flat representatives, sending the pullback of x tensor b to the
pullback of x tensor b. -/
def directImageScalarPullbackIso {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) {T V : Scheme.{u}} (f : T ⟶ V) :
    directImageScalarExtension φ V ⋙ Scheme.proEtaleConstantRingDerivedPullback B f ≅
      Scheme.proEtaleConstantRingDerivedPullback A f ⋙ directImageScalarExtension φ T :=
  Scheme.proEtaleReductionPullbackIso f
    (Scheme.proEtaleConstantRing V A) (Scheme.proEtaleConstantRing V B)
    (Scheme.proEtaleConstantRing T A) (Scheme.proEtaleConstantRing T B)
    (Scheme.proEtaleConstantRingMap (T := V) φ)
    (Scheme.proEtaleConstantRingMap (T := T) φ)
    (Scheme.proEtaleConstantRingComparison f A)
    (Scheme.proEtaleConstantRingComparison f B)
    (Scheme.proEtaleConstantInverseImageMap_naturality f
      (CommRingCat.ofHom (RingHom.ulift φ))).symm

/-- The direct-image scalar map chi is the mate of the specified tensor comparison,
under the canonical tensor-unit-normalized geometric adjunctions. -/
def directImageScalarComparison {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) {T V : Scheme.{u}} (f : T ⟶ V) :
    directImageConstantPush A f ⋙ directImageScalarExtension φ V ⟶
      directImageScalarExtension φ T ⋙ directImageConstantPush B f :=
  (mateEquiv
    (directImageConstantAdjunction A f)
    (directImageConstantAdjunction B f)
    (directImageScalarPullbackIso φ f).hom)

/-- The canonical geometric pullback-square comparison with constant coefficients. -/
def directImageConstantPullbackIso (A : Type u) [CommRing A]
    {X' X Y' Y : Scheme.{u}} {h : X' ⟶ X} {f' : X' ⟶ Y'}
    {f : X ⟶ Y} {g : Y' ⟶ Y} (sq : ChosenCartesianSquare h f' f g) :
    Scheme.proEtaleConstantRingDerivedPullback A g ⋙
      Scheme.proEtaleConstantRingDerivedPullback A f' ≅
        Scheme.proEtaleConstantRingDerivedPullback A f ⋙
          Scheme.proEtaleConstantRingDerivedPullback A h :=
  Scheme.proEtaleAmbientRingedPullbackComparison sq
    (Scheme.proEtaleConstantRing X A) (Scheme.proEtaleConstantRing Y A)
    (Scheme.proEtaleConstantRing X' A) (Scheme.proEtaleConstantRing Y' A)
    (Scheme.proEtaleConstantRingComparison f A)
    (Scheme.proEtaleConstantRingComparison g A)
    (Scheme.proEtaleConstantRingComparison h A)
    (Scheme.proEtaleConstantRingComparison f' A)
    ((heq_of_eq (Scheme.proEtaleConstantRingCompositeCoefficients_eq h f A)).trans
      ((congr_arg_heq (fun q : X' ⟶ Y ↦ Scheme.proEtaleConstantRingComparison q A)
        sq.w).trans
          (heq_of_eq (Scheme.proEtaleConstantRingCompositeCoefficients_eq f' g A)).symm))

/-- The ambient ringed exchange specialized to the canonical constant rings.
Its pullback square is built from the canonical composition comparisons; the two
composite coefficient identifications are the constant comparison for the same
scheme map. -/
def directImageConstantExchange (A : Type u) [CommRing A]
    {X' X Y' Y : Scheme.{u}} {h : X' ⟶ X} {f' : X' ⟶ Y'}
    {f : X ⟶ Y} {g : Y' ⟶ Y} (sq : ChosenCartesianSquare h f' f g) :
    directImageConstantPush A f ⋙ Scheme.proEtaleConstantRingDerivedPullback A g ⟶
      Scheme.proEtaleConstantRingDerivedPullback A h ⋙ directImageConstantPush A f' :=
  (mateEquiv
    (directImageConstantAdjunction A f)
    (directImageConstantAdjunction A f')
    (directImageConstantPullbackIso A sq).hom)

end AlgebraicGeometry.ProEtale

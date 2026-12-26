/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Etale.Origin.EtaleOriginOpenRestrictionTransport
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityNormalizedTowers
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtale.Finite.ProEtaleFiniteModuleIntrinsicComparison
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtale.Constant.ProEtaleConstantOpenSquareExchange
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Intrinsic.IntrinsicDerivedPullbackSquare
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ComparisonUpperStar
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Reduction.ReductionDirectImageComparison
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.LowerShriekToLowerStar
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Canonical.CanonicalCompactSupportSiteComparisonSplit
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtale.ProEtaleUnitLerayChainFormula
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Compactification.ProjectiveSpace
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.TorAmplitude
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Compact.CompactSupportUniformTorBound
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Finite.Ring.FiniteRingConstructibleDerivedOrigin
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityTowerLevelExtension
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.Finiteness.FlatModel
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.Stability.DirectImage

/-!
# Étale and pro-étale constructible complexes of finite Tor amplitude

Let `A` be a finite ring. The comparison from étale sheaves of `A`-modules to pro-étale sheaves
of modules over the constant ring `A` (`finiteCoefficientIntrinsicDerivedComparison`) restricts
to an equivalence from étale constructible complexes of finite Tor amplitude onto
`spFiniteConstructibleTor`, and on these it intertwines the étale derived direct image along a
quasi-compact quasi-separated morphism with pro-étale compact support along the trivial
compactification.

## Main definitions

* `AlgebraicGeometry.ProEtale.finiteTorComparison`: the comparison on constructible complexes of
  finite Tor amplitude, an equivalence
  (`AlgebraicGeometry.ProEtale.isEquivalence_finiteTorComparison`).
* `AlgebraicGeometry.ProEtale.finiteTorComparisonDirectImageIso`: the comparison intertwines the
  derived direct images.

## Implementation details

The local instance `proEtSmall` fixes the universe of the essential smallness of the small
pro-étale site; without it, some instances of the imported files leave this universe
undetermined.

The direct image comparison `AlgebraicGeometry.ProEtale.etaleOriginDirectImagePlusIso` is the
invertible direct-image mate `fixedComparisonDirectImageMateι`, transported by the realization.
It is the functor-level version of the objectwise comparison
`AlgebraicGeometry.Scheme.etaleOriginOpenDirectImageComparison`.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale

open Scheme

local instance (priority := 5000) proEtSmall (T : Scheme.{u}) :
    CategoryTheory.EssentiallySmall.{u + 1} T.ProEt :=
  CategoryTheory.essentiallySmallSelf.{0} _

/-- The two presentations of the comparison from étale to pro-étale constant coefficients agree:
termwise comparison followed by realization, and the composite of the two derived functors. -/
def finiteCoefficientIntrinsicDerivedComparisonIso (A : Type u) [CommRing A] [Finite A]
    (T : Scheme.{u}) :
    finiteCoefficientIntrinsicDerivedComparison T A ≅ etaleOriginOpenComparison A T :=
  (Functor.mapDerivedCategoryCompIso _ _).symm

/-- On bounded below étale complexes, the étale derived direct image followed by the comparison
to pro-étale constant coefficients is the comparison followed by the pro-étale constant derived
direct image, for a quasi-compact quasi-separated morphism. -/
def etaleOriginDirectImagePlusIso (A : Type u) [CommRing A] [Finite A] {X Y : Scheme.{u}}
    (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f] :
    DerivedCategory.Plus.ι ⋙
        (Etale.lowerStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) f).rightDerivedFunctor ⋙
          etaleOriginOpenComparison A Y ≅
      DerivedCategory.Plus.ι ⋙ etaleOriginOpenComparison A X ⋙
        proEtaleConstantDerivedDirectImage f A :=
  haveI := isIso_fixedComparisonDirectImageMatePlus (ULift.{u + 1, u} A) f
  Functor.isoWhiskerRight
      (Functor.isoWhiskerRight (Etale.lowerStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A))
          f).rightDerivedFunctorPlusCompatibility.symm _ ≪≫
        Functor.isoWhiskerRight (asIso (fixedComparisonDirectImageMatePlus (ULift.{u + 1, u} A) f))
          DerivedCategory.Plus.ι ≪≫
        Functor.isoWhiskerLeft
          (comparisonUpperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) X).mapDerivedCategoryPlus
          (lowerStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A))
            f).rightDerivedFunctorPlusCompatibility)
      (sfIntrinsicDerivedEquivalence Y A).functor ≪≫
    Functor.isoWhiskerLeft (DerivedCategory.Plus.ι ⋙
        (comparisonUpperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) X).mapDerivedCategory)
      (sfIntrinsicDerivedDirectImageComparison f A).symm

/-- Compact support along the trivial compactification `(𝟙, p)` is the pro-étale constant
derived direct image along `p`. -/
def reductionCompactSupportIdIso (A : Type u) [CommRing A] [Finite A] {X Y : Scheme.{u}}
    (p : X ⟶ Y) :
    reductionCompactSupport A (𝟙 X) p ≅ proEtaleConstantDerivedDirectImage p A :=
  Functor.isoWhiskerRight (sfIntrinsicDerivedOpenId A X) _ ≪≫ Functor.leftUnitor _ ≪≫
    Functor.rightDerivedFunctorNatIso (proEtaleUnitLerayDirectImageIso.{u} A p)

/-- The comparison from étale to pro-étale constant coefficients sends constructible complexes
of finite Tor amplitude to objects of `spFiniteConstructibleTor`. -/
theorem spFiniteConstructibleTor_finiteCoefficientIntrinsicDerivedComparison (X : Scheme.{u})
    (A : Type u) [CommRing A] [Finite A]
    {K : Etale.DerivedCategoryModule (ULift.{u + 1, u} A) X}
    (hK : Etale.DerivedCategory.constructibleFiniteTor
      (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) X K) :
    spFiniteConstructibleTor X A ((finiteCoefficientIntrinsicDerivedComparison X A).obj K) := by
  obtain ⟨hbc, a, b, ht⟩ := hK
  have hb := (etale_bounded_iff X (ULift.{u + 1, u} A) K).mpr hbc
  have hc :=
    ((finiteRing_constructibleDerived_origin X A).2.2.1 _).mp ⟨⟨K, hb⟩, ⟨Iso.refl _⟩⟩
  have ht' := Etale.DerivedCategory.hasTorAmplitudeIn_iff_torAmplitudeIn.mpr
    (_root_.DerivedCategory.torAmplitudeIn.mono (min_le_left a b) (le_max_right a b) ht)
  exact ⟨hc.2, hc.1, min a b, max a b,
    (comparison_tor X A (min a b) (max a b) min_le_max K hbc.1.1).mp ht'⟩

/-- Every object of `spFiniteConstructibleTor` is the comparison of an étale constructible
complex of finite Tor amplitude. -/
theorem exists_constructibleFiniteTor_iso (X : Scheme.{u}) (A : Type u) [CommRing A] [Finite A]
    {M : proEtaleDerivedCategory X A} (hM : spFiniteConstructibleTor X A M) :
    ∃ K, Etale.DerivedCategory.constructibleFiniteTor
        (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) X K ∧
      Nonempty ((finiteCoefficientIntrinsicDerivedComparison X A).obj K ≅ M) := by
  obtain ⟨K, ⟨e⟩⟩ :=
    ((finiteRing_constructibleDerived_origin X A).2.2.1 M).mpr ⟨hM.2.1, hM.1⟩
  obtain ⟨a, b, ht⟩ := hM.2.2
  have hKb := (etale_bounded_iff X (ULift.{u + 1, u} A) K.obj).mp K.property
  have hKt := (comparison_tor X A a b ht.1 K.obj hKb.1.1).mpr (tor_of_iso X A e.symm ht)
  exact ⟨K.obj,
    ⟨hKb, a, b, Etale.DerivedCategory.hasTorAmplitudeIn_iff_torAmplitudeIn.mp hKt⟩, ⟨e⟩⟩

/-- The comparison from étale to pro-étale constant coefficients, restricted to constructible
objects of finite Tor amplitude. -/
abbrev finiteTorComparison (X : Scheme.{u}) (A : Type u) [CommRing A] [Finite A] :
    (Etale.DerivedCategory.constructibleFiniteTor
        (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) X).FullSubcategory ⥤
      (spFiniteConstructibleTor X A).FullSubcategory :=
  (spFiniteConstructibleTor X A).lift
    ((Etale.DerivedCategory.constructibleFiniteTor
        (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) X).ι ⋙
      finiteCoefficientIntrinsicDerivedComparison X A)
    fun K ↦ spFiniteConstructibleTor_finiteCoefficientIntrinsicDerivedComparison X A K.property

/-- The comparison from étale `D_ctf` to `spFiniteConstructibleTor` is an equivalence. -/
instance isEquivalence_finiteTorComparison (X : Scheme.{u}) (A : Type u) [CommRing A]
    [Finite A] : (finiteTorComparison X A).IsEquivalence := by
  have := (finiteRing_constructibleDerived_origin X A).1
  have := (finiteRing_constructibleDerived_origin X A).2.1
  let P := Etale.DerivedCategory.isBoundedConstructible (ULift.{u + 1, u} A) X
  let i (K : (Etale.DerivedCategory.constructibleFiniteTor
      (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) X).FullSubcategory) : P.FullSubcategory :=
    ⟨K.obj, (etale_bounded_iff X (ULift.{u + 1, u} A) K.obj).mpr K.property.1⟩
  have : (finiteTorComparison X A).Full := ⟨fun {K M} f ↦ by
    obtain ⟨g, hg⟩ := (P.ι ⋙ finiteCoefficientIntrinsicDerivedComparison X A).map_surjective
      (X := i K) (Y := i M) f.hom
    exact ⟨ObjectProperty.homMk g.hom, (spFiniteConstructibleTor X A).hom_ext hg⟩⟩
  have : (finiteTorComparison X A).Faithful := ⟨fun {K M} f g h ↦
    ObjectProperty.hom_ext _ (congrArg (·.hom)
      ((P.ι ⋙ finiteCoefficientIntrinsicDerivedComparison X A).map_injective
        (X := i K) (Y := i M) (a₁ := ObjectProperty.homMk f.hom)
        (a₂ := ObjectProperty.homMk g.hom) (congrArg (·.hom) h)))⟩
  have : (finiteTorComparison X A).EssSurj := ⟨fun M ↦ by
    obtain ⟨K, hK, ⟨e⟩⟩ := exists_constructibleFiniteTor_iso X A M.property
    exact ⟨⟨K, hK⟩, ⟨(spFiniteConstructibleTor X A).isoMk e⟩⟩⟩
  exact { }

/-- On étale constructible complexes of finite Tor amplitude, the comparison to pro-étale constant
coefficients intertwines the étale derived direct image along a quasi-compact quasi-separated
morphism with compact support along its trivial compactification. -/
def finiteTorComparisonDirectImageIso (A : Type u) [CommRing A] [Finite A] {X Y : Scheme.{u}}
    (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f] :
    (Etale.DerivedCategory.constructibleFiniteTor (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) X).ι ⋙
      finiteCoefficientIntrinsicDerivedComparison X A ⋙ reductionCompactSupport A (𝟙 X) f ≅
    (Etale.DerivedCategory.constructibleFiniteTor (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) X).ι ⋙
      (Etale.lowerStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) f).rightDerivedFunctor ⋙
        finiteCoefficientIntrinsicDerivedComparison Y A :=
  Functor.isoWhiskerLeft
      (Etale.DerivedCategory.constructibleFiniteTor (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) X).ι
      (Functor.isoWhiskerRight (finiteCoefficientIntrinsicDerivedComparisonIso A X) _ ≪≫
        Functor.isoWhiskerLeft _ (reductionCompactSupportIdIso A f)) ≪≫
    Functor.isoWhiskerLeft
      ((DerivedCategory.TStructure.t (C := Sheaf X.smallEtaleTopology
          (ModuleCat.{u + 1} (ULift.{u + 1, u} A)))).plus.lift
        (Etale.DerivedCategory.constructibleFiniteTor (ModuleCat.{u + 1} (ULift.{u + 1, u} A))
          X).ι fun K ↦ K.property.1.1.1)
      (etaleOriginDirectImagePlusIso A f).symm ≪≫
    Functor.isoWhiskerLeft
      (Etale.DerivedCategory.constructibleFiniteTor (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) X).ι
      (Functor.isoWhiskerLeft _ (finiteCoefficientIntrinsicDerivedComparisonIso A Y).symm)

end AlgebraicGeometry.ProEtale

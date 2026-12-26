/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityNormalizedTowers
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Finite.Coefficient.FiniteCoefficientFlatModel
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtale.Intrinsic.ProEtaleIntrinsicExtensionByZeroExact
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtale.Open.ProEtaleOpenSquareExchange
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtale.Constant.ProEtaleConstantRingOperations
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.ProperBaseChange.KFlatResolutionGeneral
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Finite.FiniteImmersionConstructibilityInterval
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.SmoothPurity.KFlatSupplement
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.TensorColimitsIndependentCoefficients
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.KFlatIndependentCoefficients
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.KFlatCoefficientUniverse
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.TensorProductOfUniverses
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.TensorProduct
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.Monoidal
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FromJoel.CategoryTheory.Monoidal.KFlat
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Open.OpenExtensionFiniteTor
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Open.OpenClosedFlatness
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtale.ProEtaleTorAmplitudeSupport
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Integral.IntegralReductionDevissage

/-!
# Open immersions preserve finite-level constructible finite-Tor complexes

For an arbitrary commutative coefficient ring `A`, finite Tor amplitude on the small pro-étale
site is characterised by bounded flat models. For a quasi-compact open immersion `j : U ⟶ T`
and a finite coefficient ring `A`, extension by zero `j_!` preserves flatness, constructibility
and every cohomological interval. Hence it preserves `spFiniteConstructibleTor` and every Tor
interval. Restriction along an arbitrary morphism is treated in
`WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityConstructibleTowersPullback`.

## Main statements

* `AlgebraicGeometry.Scheme.hasProEtaleTorAmplitude_iff_exists_flat_model`
* `AlgebraicGeometry.Scheme.HasProEtaleTorAmplitude.sfIntrinsicDerivedOpen`
* `AlgebraicGeometry.ProEtale.spFiniteConstructibleTor_mapDerivedCategory`
* `AlgebraicGeometry.ProEtale.spFiniteConstructibleTor_sfIntrinsicDerivedOpen`
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Scheme

set_option synthInstance.maxSize 2048 in
/-- For any commutative coefficient ring, Tor amplitude in `[a, b]` on the small pro-étale
site is equivalent to the existence of a model by a complex of flat module sheaves
concentrated in degrees `[a, b]`. -/
theorem hasProEtaleTorAmplitude_iff_exists_flat_model (A : Type u) [CommRing A]
    (T : Scheme.{u}) (K : proEtaleDerivedCategory T A) (a b : ℤ) (hab : a ≤ b) :
    HasProEtaleTorAmplitude T A K a b ↔
      ∃ P : CochainComplex (proEtaleRingModules T (proEtaleConstantRing T A)) ℤ,
        (∀ q : ℤ, SheafOfModules.IsFlatOnSite (J := ProEt.topology T)
          (R := proEtaleConstantRing T A) (P.X q)) ∧
        (∀ q : ℤ, q < a ∨ b < q → IsZero (P.X q)) ∧
        Nonempty (K ≅ DerivedCategory.Q.obj P) := by
  let R := proEtaleConstantRing T A
  let C := proEtaleRingModules T R
  let := SheafOfModules.monoidalCategory R
  let := SheafOfModules.symmetricCategory R
  let := SheafOfModules.monoidalClosed_kfg (R := R)
  have := SheafOfModules.monoidalPreadditive_kfg R
  have := SheafOfModules.isGrothendieckAbelian_kfg R
  have := SheafOfModules.hasFunctorialFlatResolution_kfg R
  have : HasColimitsOfSize.{0, 0} C := hasColimitsOfSizeShrink.{0, 0, u + 1, u + 1} C
  let := HasDerivedCategory.standard C
  have := DerivedCategory.hasDerivedMonoidalCategory C
  let : MonoidalCategory (DerivedCategory C) := inferInstance
  have hflat (M : C) : SheafOfModules.IsFlatOnSite (R := R) M ↔
      ObjectProperty.flat M := by
    have e := SheafOfModules.siteSheafTensorRightIso R M
    change exactFunctor _ _ _ ↔ _
    constructor
    · intro h
      have hr := ObjectProperty.prop_of_iso (exactFunctor _ _) e h
      exact ⟨ObjectProperty.prop_of_iso (exactFunctor _ _)
        (BraidedCategory.tensorLeftIsoTensorRight M).symm hr, hr⟩
    · intro h
      exact ObjectProperty.prop_of_iso (exactFunctor _ _) e.symm h.2
  -- Fix the complex tensor structure before comparing the two K-flat predicates.
  let : MonoidalCategory (CochainComplex C ℤ) :=
    HomologicalComplex.monoidalCategory C (.up ℤ)
  have hk (P : CochainComplex C ℤ)
      (hP : CochainComplex.IsAcyclicTensorKFlat (R := R) P) :
      (HomologicalComplex.quasiIso C (.up ℤ)).kFlat P := by
    apply (HomotopyCategory.kFlat_quotient_obj_iff P).mp
    apply (HomotopyCategory.kFlat_iff_preserves_acyclic
      ((HomotopyCategory.quotient C (.up ℤ)).obj P)).mpr
    intro N hN
    obtain ⟨N, rfl⟩ := N.quotient_obj_surjective
    rw [HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic] at hN
    have hright : HomotopyCategory.subcategoryAcyclic C
        (MonoidalCategory.tensorObj ((HomotopyCategory.quotient C (.up ℤ)).obj N)
          ((HomotopyCategory.quotient C (.up ℤ)).obj P)) := by
      exact (HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic _).2 (hP N hN)
    exact ⟨(HomotopyCategory.subcategoryAcyclic C).prop_of_iso (β_ _ _) hright, hright⟩
  have heq (L P : CochainComplex C ℤ) (e : DerivedCategory.Q.obj L ≅ K)
      (f : P ⟶ L) (hf : QuasiIso f)
      (hP : CochainComplex.IsAcyclicTensorKFlat (R := R) P) (M : C) :
      Nonempty (MonoidalCategory.tensorObj K ((DerivedCategory.singleFunctor C 0).obj M) ≅
        derivedTensor T A L ((HomologicalComplex.single C (.up ℤ) 0).obj M) P f hf hP) := by
    have : IsIso (DerivedCategory.Q.map f) :=
      (DerivedCategory.isIso_Q_map_iff_quasiIso C f).2 hf
    exact ⟨(MonoidalCategory.tensorIso (e.symm ≪≫ (asIso (DerivedCategory.Q.map f)).symm)
        ((DerivedCategory.singleFunctorIsoCompQ C 0).app M)) ≪≫
      DerivedCategory.QObjTensorQObjIsoOfKFlatLeft P _ (hk P hP)⟩
  have hamp : HasProEtaleTorAmplitude T A K a b ↔
      DerivedCategory.torAmplitudeIn C a b K := by
    constructor
    · intro h M
      have : (DerivedCategory.Q (C := C)).EssSurj :=
        Localization.essSurj _ (HomologicalComplex.quasiIso _ (.up ℤ))
      let L := (DerivedCategory.Q (C := C)).objPreimage K
      let e := (DerivedCategory.Q (C := C)).objObjPreimageIso K
      obtain ⟨P, f, hP, _, hf, _⟩ := CochainComplex.exists_isKFlatResolutionGeneral L
      obtain ⟨eq⟩ := heq L P e f hf hP M
      rw [DerivedCategory.homologyConcentratedIn_iff]
      refine ⟨(DerivedCategory.isGE_iff _ a).2 ?_, (DerivedCategory.isLE_iff _ b).2 ?_⟩
      · intro i hi
        exact (h.2 L P ⟨e⟩ f hf hP M i (.inl hi)).of_iso
          ((DerivedCategory.homologyFunctor C i).mapIso eq)
      · intro i hi
        exact (h.2 L P ⟨e⟩ f hf hP M i (.inr hi)).of_iso
          ((DerivedCategory.homologyFunctor C i).mapIso eq)
    · intro h
      refine ⟨hab, ?_⟩
      rintro L P ⟨e⟩ f hf hP M i hi
      obtain ⟨eq⟩ := heq L P e f hf hP M
      have hz : IsZero ((DerivedCategory.homologyFunctor C i).obj
          (MonoidalCategory.tensorObj K ((DerivedCategory.singleFunctor C 0).obj M))) := by
        obtain ⟨hge, hle⟩ := (DerivedCategory.homologyConcentratedIn_iff _ _ _).1 (h M)
        rcases hi with hi | hi
        · exact (DerivedCategory.isGE_iff _ a).1 hge i hi
        · exact (DerivedCategory.isLE_iff _ b).1 hle i hi
      exact hz.of_iso ((DerivedCategory.homologyFunctor C i).mapIso eq.symm)
  rw [hamp]
  constructor
  · intro h
    obtain ⟨P, hge, hle, hf, ⟨e⟩⟩ :=
      (DerivedCategory.torAmplitudeIn_iff_exists_iso_Q_obj_flat a b K).1 h
    refine ⟨P, fun q ↦ (hflat _).2 (hf q), ?_, ⟨e.symm⟩⟩
    intro q hq
    rcases hq with hq | hq
    · exact P.isZero_of_isStrictlyGE a q hq
    · exact P.isZero_of_isStrictlyLE b q hq
  · rintro ⟨P, hf, hz, ⟨e⟩⟩
    exact (DerivedCategory.torAmplitudeIn_iff_exists_iso_Q_obj_flat a b K).2
      ⟨P, (P.isStrictlyGE_iff a).2 (fun q hq ↦ hz q (.inl hq)),
        (P.isStrictlyLE_iff b).2 (fun q hq ↦ hz q (.inr hq)),
        fun q ↦ (hflat _).1 (hf q), ⟨e.symm⟩⟩

/-- An exact functor between pro-étale module categories that preserves flatness preserves
every Tor interval of the termwise derived functor. -/
theorem HasProEtaleTorAmplitude.mapDerivedCategory {X Y : Scheme.{u}} {A : Type u}
    [CommRing A]
    (F : proEtaleRingModules X (proEtaleConstantRing X A) ⥤
      proEtaleRingModules Y (proEtaleConstantRing Y A))
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (hF : ∀ M : proEtaleRingModules X (proEtaleConstantRing X A),
      SheafOfModules.IsFlatOnSite (J := ProEt.topology X) (R := proEtaleConstantRing X A) M →
        SheafOfModules.IsFlatOnSite (J := ProEt.topology Y) (R := proEtaleConstantRing Y A)
          (F.obj M))
    {K : proEtaleDerivedCategory X A} {a b : ℤ} (h : HasProEtaleTorAmplitude X A K a b) :
    HasProEtaleTorAmplitude Y A (F.mapDerivedCategory.obj K) a b := by
  obtain ⟨P, hf, hz, ⟨e⟩⟩ :=
    (hasProEtaleTorAmplitude_iff_exists_flat_model A X K a b h.1).mp h
  refine (hasProEtaleTorAmplitude_iff_exists_flat_model A Y _ a b h.1).mpr
    ⟨(F.mapHomologicalComplex (.up ℤ)).obj P, fun q ↦ hF _ (hf q),
      fun q hq ↦ F.map_isZero (hz q hq), ⟨F.mapDerivedCategory.mapIso e ≪≫
        F.mapDerivedCategoryFactors.app P⟩⟩

/-- Extension by zero along a quasi-compact open immersion preserves every pro-étale Tor
interval, for any finite coefficient ring. -/
theorem HasProEtaleTorAmplitude.sfIntrinsicDerivedOpen {U Y : Scheme.{u}} (j : U ⟶ Y)
    [IsOpenImmersion j] [QuasiCompact j] {A : Type u} [CommRing A] [Finite A]
    {K : proEtaleDerivedCategory U A} {a b : ℤ} (h : HasProEtaleTorAmplitude U A K a b) :
    HasProEtaleTorAmplitude Y A ((sfIntrinsicDerivedOpen A j).obj K) a b :=
  h.mapDerivedCategory (sfIntrinsicExtensionByZero j A) fun M hM ↦
    (AlgebraicGeometry.openClosedFlatness_proEtale A j j.closedComplement
      j.range_closedComplement ((sfIntrinsicExtensionByZero j A).obj M)).2.1 M hM

/-- Inverse image of module sheaves over constant finite rings preserves constructibility. -/
theorem isConstructibleProEtaleModuleSheaf_constantRingPullback (A : Type u) [CommRing A]
    [Finite A] {X Y : Scheme.{u}} (g : Y ⟶ X)
    (M : proEtaleRingModules X (proEtaleConstantRing X A))
    (hM : IsConstructibleProEtaleModuleSheaf X A M) :
    IsConstructibleProEtaleModuleSheaf Y A ((proEtaleConstantRingPullback A g).obj M) :=
  pullback_constructible A g M hM

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.ProEtale

open AlgebraicGeometry.Scheme

/-- An exact functor between pro-étale module categories which preserves constructibility and
every Tor interval of derived objects preserves `spFiniteConstructibleTor`. -/
theorem spFiniteConstructibleTor_mapDerivedCategory {X Y : Scheme.{u}} {A : Type u}
    [CommRing A] [Finite A]
    (F : proEtaleRingModules X (proEtaleConstantRing X A) ⥤
      proEtaleRingModules Y (proEtaleConstantRing Y A))
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (hF : ∀ M : proEtaleRingModules X (proEtaleConstantRing X A),
      IsConstructibleProEtaleModuleSheaf X A M → IsConstructibleProEtaleModuleSheaf Y A (F.obj M))
    (hT : ∀ (K : proEtaleDerivedCategory X A) (c d : ℤ), HasProEtaleTorAmplitude X A K c d →
      HasProEtaleTorAmplitude Y A (F.mapDerivedCategory.obj K) c d)
    {K : proEtaleDerivedCategory X A} (hK : spFiniteConstructibleTor X A K) :
    spFiniteConstructibleTor Y A (F.mapDerivedCategory.obj K) := by
  obtain ⟨⟨a, b, hab, hz⟩, hc, c, d, ht⟩ := hK
  exact ⟨⟨a, b, hab, fun i hi ↦ F.isZero_homologyFunctor_mapDerivedCategory_obj (hz i hi)⟩,
    fun i ↦ WeilConjectures.isConstructibleProEtaleModuleSheaf_of_iso Y
      ((F.mapDerivedCategoryHomologyFunctorIso i).app K) (hF _ (hc i)),
    c, d, hT K c d ht⟩

/-- Extension by zero along a quasi-compact open immersion preserves `spFiniteConstructibleTor`
for any finite coefficient ring. -/
theorem spFiniteConstructibleTor_sfIntrinsicDerivedOpen {U Y : Scheme.{u}} (j : U ⟶ Y)
    [IsOpenImmersion j] [QuasiCompact j] {A : Type u} [CommRing A] [Finite A]
    {K : proEtaleDerivedCategory U A} (hK : spFiniteConstructibleTor U A K) :
    spFiniteConstructibleTor Y A ((sfIntrinsicDerivedOpen A j).obj K) :=
  spFiniteConstructibleTor_mapDerivedCategory (sfIntrinsicExtensionByZero j A)
    (extension_constructible j A) (fun _ _ _ h ↦ h.sfIntrinsicDerivedOpen j) hK

end AlgebraicGeometry.ProEtale

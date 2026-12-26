/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Reduction.ReductionCtfFunctors
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.InvertibleExponent
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.SpTowerShriek.SmoothPurityTowerShriekData
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Compact.CompactSupportUniformTorBound
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.FibreDimension
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityTowerLevelExtension
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtale.Open.ProEtaleOpenSquareExchange
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Proper.Etale.ProperEtaleOriginScalarData
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Finite.Ring.FiniteRingConstructibleDerivedOrigin
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Intrinsic.IntrinsicTorAmplitudeTransport
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Sf.SfOpenExceptionalBaseChange
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ConstructibleIntrinsic
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.Perfect
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.UpperShriekFiniteness
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.CompactSupportCandidate
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.CompactifFiniteTor

/-!
# Proper direct image on finite-level constructible objects is a left adjoint

Let `k` be a field, `A` a finite ring whose exponent is invertible in `k`, and `f : X ⟶ Y` a
proper morphism of schemes of finite type over `k`. The pro-étale derived direct image `Rf_*`
with coefficients `A` carries constructible objects of finite Tor dimension (`Dctf`) to `Dctf`,
and on `Dctf` it is a left adjoint.

## Main statements

* `AlgebraicGeometry.ProEtale.spFiniteConstructibleTor_reductionCompactSupport_of_isProper`:
  `Rf_*` preserves `Dctf`.
* `AlgebraicGeometry.ProEtale.isLeftAdjoint_reductionCtfCompactSupport_of_isProper`: `Rf_*`
  restricted to `Dctf` is a left adjoint.
* `AlgebraicGeometry.ProEtale.hasInvertibleExponent_spec_quotient`: the coefficient rings
  `O_E/ℓ^{n+1}` have invertible exponent over a field in which `ℓ` is invertible.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.ProEtale

/-- **Proper direct image preserves `Dctf`.** For a proper morphism `f : X ⟶ Y` of schemes of
finite type over a field `k` and a finite ring `A` whose exponent is invertible in `k`, the
pro-étale derived direct image `Rf_*` carries constructible objects of finite Tor dimension
to constructible objects of finite Tor dimension. -/
theorem spFiniteConstructibleTor_reductionCompactSupport_of_isProper (k : Type u) [Field k]
    (A : Type u) [CommRing A] [Finite A] [HasInvertibleExponent (ULift.{u + 1} A) (Spec (.of k))]
    {X Y : Scheme.{u}} [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [QuasiCompact (X ↘ Spec (.of k))]
    [LocallyOfFiniteType (Y ↘ Spec (.of k))] [QuasiCompact (Y ↘ Spec (.of k))]
    (f : X ⟶ Y) [f.IsOver (Spec (.of k))] [IsProper f]
    {M : proEtaleDerivedCategory X A} (hM : spFiniteConstructibleTor X A M) :
    spFiniteConstructibleTor Y A ((reductionCompactSupport A (𝟙 X) f).obj M) := by
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace (Y ↘ Spec (.of k))
  obtain ⟨r, hr⟩ := exists_topologicalKrullDim_le_of_isPullback_of_compactSpace f
  obtain ⟨a, b, ht⟩ := hM.2.2
  have : QuasiCompact (Compactification.ofIsProper f).i :=
    inferInstanceAs (QuasiCompact (𝟙 X))
  have hb := finite_bound k A X Y f (Compactification.ofIsProper f) r
    (fun y ↦ hr _ _ _ _ (IsPullback.of_hasPullback _ _)) a b ht.1 M hM ht
  exact spFiniteConstructibleTor_of_iso A
    ((compact_coordinates A (Compactification.ofIsProper f)).app M ≪≫
      (properOriginPushIso A f).symm.app _) hb.1

/-- Boundedness for the canonical t-structure, in terms of an interval outside of which all
cohomology objects vanish. -/
private theorem bounded_iff_exists_isZero_homology {C : Type*} [Category C] [Abelian C]
    [HasDerivedCategory C] (K : _root_.DerivedCategory C) :
    _root_.DerivedCategory.TStructure.t.bounded K ↔
      ∃ a b : ℤ, a ≤ b ∧ ∀ i : ℤ, (i < a ∨ b < i) →
        Limits.IsZero ((_root_.DerivedCategory.homologyFunctor C i).obj K) := by
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨min a b, b, min_le_right _ _, fun i hi ↦ ?_⟩
    rcases hi with hi | hi
    · exact (_root_.DerivedCategory.isGE_iff K a).1 ha i (lt_of_lt_of_le hi (min_le_left _ _))
    · exact (_root_.DerivedCategory.isLE_iff K b).1 hb i hi
  · rintro ⟨a, b, -, h⟩
    exact ⟨⟨a, (_root_.DerivedCategory.isGE_iff K a).2 fun i hi ↦ h i (.inl hi)⟩,
      ⟨b, (_root_.DerivedCategory.isLE_iff K b).2 fun i hi ↦ h i (.inr hi)⟩⟩

/-- The intrinsic coefficient realization identifies the pro-étale `Dctf` of sheaves of
`ULift A`-modules with the finite-level `Dctf` over the constant ring sheaf `A`. -/
private theorem constructibleFiniteTor_iff_spFiniteConstructibleTor (T : Scheme.{u})
    (A : Type u) [CommRing A] [Finite A]
    (K : _root_.DerivedCategory
      (Sheaf (ProEt.topology T) (ModuleCat.{u + 1} (ULift.{u + 1, u} A)))) :
    DerivedCategory.constructibleFiniteTor (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) T K ↔
      spFiniteConstructibleTor T A ((sfIntrinsicDerivedEquivalence T A).functor.obj K) := by
  let Λ := ULift.{u + 1, u} A
  let F := finiteCoefficientIntrinsicRealization T A
  have : F.IsEquivalence := (finiteCoefficientIntrinsicRealization_exact T A).1
  have hc (i : ℤ) :
      Scheme.IsConstructibleProEtaleModuleSheaf T A
        ((_root_.DerivedCategory.homologyFunctor _ i).obj (F.mapDerivedCategory.obj K)) ↔
      IsConstructible Λ ((_root_.DerivedCategory.homologyFunctor _ i).obj K) := by
    let e := (F.mapDerivedCategoryHomologyFunctorIso i).app K
    constructor
    · intro h
      exact (Scheme.intrinsicRealization_constructible_iff T A _).mp
        (Scheme.intrinsicConstructible_of_iso T A e.symm h)
    · intro h
      exact Scheme.intrinsicConstructible_of_iso T A e
        ((Scheme.intrinsicRealization_constructible_iff T A _).mpr h)
  constructor
  · rintro ⟨hbc, a, b, ht⟩
    have hbci := DerivedCategory.boundedConstructible_le_boundedConstructibleIntrinsic _ hbc
    refine ⟨(bounded_iff_exists_isZero_homology _).1 (F.bounded_mapDerivedCategory_obj hbci.1),
      fun i ↦ (hc i).2 (hbci.2 i), min a b, max a b, ?_⟩
    exact (intrinsic_hasProEtaleTorAmplitude_iff_torAmplitudeIn A T (min a b) (max a b)
      min_le_max K).2 (ht.mono (min_le_left _ _) (le_max_right _ _))
  · rintro ⟨hb, hcon, a, b, ht⟩
    have hbk := F.bounded_of_bounded_mapDerivedCategory_obj
      ((bounded_iff_exists_isZero_homology _).2 hb)
    exact ⟨DerivedCategory.boundedConstructible_of_homology Λ hbk
      (fun i ↦ exists_isConstructibleSheaf_iso_comparisonUpperStar_obj _ ((hc i).1 (hcon i))),
      a, b, (intrinsic_hasProEtaleTorAmplitude_iff_torAmplitudeIn A T a b ht.1 K).1 ht⟩

/-- For a proper `f`, the compact-support direct image `Rf_*` on the intrinsic presentation
corresponds to the compact-support direct image of the trivial compactification of `f` on
sheaves of `ULift A`-modules. -/
private noncomputable def reductionCompactSupportProperComparison (A : Type u) [CommRing A]
    [Finite A] {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f] :
    (sfIntrinsicDerivedEquivalence X A).functor ⋙ reductionCompactSupport A (𝟙 X) f ≅
      rightDerivedLowerShriekOfCompactification (ModuleCat.{u + 1} (ULift.{u + 1, u} A))
          (Compactification.ofIsProper f) ⋙
        (sfIntrinsicDerivedEquivalence Y A).functor :=
  Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _ (properOriginPushIso A f)) ≪≫
    sfIntrinsicCompactSupportComparison A (Compactification.ofIsProper f)

/-- The intrinsic realization, restricted to the full `Dctf` subcategories. -/
private noncomputable def dctfRealization (T : Scheme.{u}) (A : Type u) [CommRing A]
    [Finite A] :
    (DerivedCategory.constructibleFiniteTor (ModuleCat.{u + 1} (ULift.{u + 1, u} A))
        T).FullSubcategory ⥤ (spFiniteConstructibleTor T A).FullSubcategory :=
  (spFiniteConstructibleTor T A).lift
    ((DerivedCategory.constructibleFiniteTor _ T).ι ⋙
      (sfIntrinsicDerivedEquivalence T A).functor)
    fun K ↦ (constructibleFiniteTor_iff_spFiniteConstructibleTor T A K.obj).1 K.property

private instance (T : Scheme.{u}) (A : Type u) [CommRing A] [Finite A] :
    (dctfRealization T A).IsEquivalence where
  faithful := by
    unfold dctfRealization
    infer_instance
  full := by
    unfold dctfRealization
    infer_instance
  essSurj := ⟨fun M ↦
    let E := sfIntrinsicDerivedEquivalence T A
    ⟨⟨E.inverse.obj M.obj, (constructibleFiniteTor_iff_spFiniteConstructibleTor T A _).2
      (spFiniteConstructibleTor_of_iso A (E.counitIso.app M.obj).symm M.property)⟩,
      ⟨(spFiniteConstructibleTor T A).fullyFaithfulι.preimageIso (E.counitIso.app M.obj)⟩⟩⟩

/-- **Proper direct image is a left adjoint on `Dctf`.** For a proper morphism `f : X ⟶ Y` of
schemes of finite type over a field `k` and a finite ring `A` whose exponent is invertible in
`k`, the pro-étale derived direct image `Rf_*`, restricted to constructible objects of finite
Tor dimension, has a right adjoint. -/
theorem isLeftAdjoint_reductionCtfCompactSupport_of_isProper (k : Type u) [Field k]
    (A : Type u) [CommRing A] [Finite A] [HasInvertibleExponent (ULift.{u + 1} A) (Spec (.of k))]
    {X Y : Scheme.{u}} [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [QuasiCompact (X ↘ Spec (.of k))]
    [LocallyOfFiniteType (Y ↘ Spec (.of k))] [QuasiCompact (Y ↘ Spec (.of k))]
    (f : X ⟶ Y) [f.IsOver (Spec (.of k))] [IsProper f] :
    (reductionCtfCompactSupport A (𝟙 X) f fun M ↦
      spFiniteConstructibleTor_reductionCompactSupport_of_isProper k A f
        M.property).IsLeftAdjoint := by
  let Λ := ULift.{u + 1, u} A
  let c := Compactification.ofIsProper f
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace (Y ↘ Spec (.of k))
  have : HasInvertibleExponent Λ Y := .of_hom (Y ↘ Spec (.of k))
  have := c.hasCompactification
  let PX := DerivedCategory.constructibleFiniteTor (ModuleCat.{u + 1} Λ) X
  let PY := DerivedCategory.constructibleFiniteTor (ModuleCat.{u + 1} Λ) Y
  -- `Rf_!(c)` on `Dctf` of sheaves of `Λ`-modules is a left adjoint
  let Fb : PX.FullSubcategory ⥤ PY.FullSubcategory := PY.lift
    (PX.ι ⋙ rightDerivedLowerShriekOfCompactification (ModuleCat.{u + 1} Λ) c)
    fun K ↦ constructibleFiniteTor_rightDerivedLowerShriekOfCompactification Λ
      (Y ↘ Spec (.of k)) c K.property
  have := (DerivedCategoryFiniteTor.rightDerivedLowerShriekAdjunction Λ
    (Y ↘ Spec (.of k)) f).isLeftAdjoint
  let e : PX.ι ⋙ rightDerivedLowerShriek (ModuleCat.{u + 1} Λ) f ≅
      PX.ι ⋙ rightDerivedLowerShriekOfCompactification (ModuleCat.{u + 1} Λ) c :=
    Functor.isoWhiskerLeft (ObjectProperty.ιOfLE fun _ h ↦ h.plusEtaleOrigin)
      (rightDerivedLowerShriekOfCompactificationEtaleOriginIso Λ
        (HasCompactification.compactification f) c)
  have : Fb.IsLeftAdjoint := Functor.isLeftAdjoint_of_iso
    ((PY.fullyFaithfulι.whiskeringRight _).preimageIso
      (PY.liftCompιIso _ _ ≪≫ e ≪≫ (PY.liftCompιIso _ _).symm))
  -- transport along the realization equivalences of `Dctf`
  let ΦX := dctfRealization X A
  let ΦY := dctfRealization Y A
  let G := reductionCtfCompactSupport A (𝟙 X) f fun M ↦
    spFiniteConstructibleTor_reductionCompactSupport_of_isProper k A f M.property
  let eΦ : ΦX ⋙ G ≅ Fb ⋙ ΦY :=
    ((spFiniteConstructibleTor Y A).fullyFaithfulι.whiskeringRight _).preimageIso
      (Functor.isoWhiskerLeft PX.ι (reductionCompactSupportProperComparison A f))
  exact Functor.isLeftAdjoint_of_iso ((Functor.leftUnitor G).symm ≪≫
    Functor.isoWhiskerRight ΦX.asEquivalence.counitIso.symm G ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ eΦ).symm

/-- The coefficient ring `O_E/ℓ^{n+1}` has invertible exponent over a field in which `ℓ` is
invertible. -/
instance hasInvertibleExponent_spec_quotient (k : Type u) [Field k] (l : ℕ) [Fact l.Prime]
    (E : Type u) [Field E]
    [Algebra (Padic l) E] [FiniteDimensional (Padic l) E] [NeZero (l : k)] (n : ℕ) :
    HasInvertibleExponent (ULift.{u + 1} (SpTowerShriek.R l E n)) (Spec (.of k)) := by
  have hk : IsUnit (l : k) := (NeZero.ne (l : k)).isUnit
  refine ⟨l ^ (n + 1), pow_pos (Fact.out : l.Prime).pos _, ?_, ?_⟩
  · refine ULift.ext ?_
    rw [ULift.down_natCast, ULift.zero_down, ← map_natCast (Ideal.Quotient.mk _), Nat.cast_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow
      (Ideal.mem_span_singleton_self (l : Padic.coefficientExtensionIntegers l E)) (n + 1))
  · simpa only [map_pow, map_natCast, Nat.cast_pow] using
      (hk.pow (n + 1)).map (Scheme.ΓSpecIso (.of k)).inv.hom

end AlgebraicGeometry.ProEtale

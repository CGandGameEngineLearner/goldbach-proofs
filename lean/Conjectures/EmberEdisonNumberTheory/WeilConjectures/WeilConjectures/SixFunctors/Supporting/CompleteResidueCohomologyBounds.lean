/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.NumberTheory.Padics.CoefficientExtensionFinite
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.NumberTheory.Padics.CoefficientExtensionSupplement
public import Mathlib.RingTheory.Ideal.Quotient.Index
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Supporting.DerivedCompleteUnrestricted
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SmoothPurity.Derived.DerivedScalarExtensionRestrictionAdjunctionSupplement
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtale.ProEtaleTorAmplitude
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtale.ProEtaleTorAmplitudeSupport
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.StrictTower.StrictConstantTowerOperationsSupplement
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtaleDerivedCategory
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.RingedSiteModules
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Derived.DerivedTensor
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.DerivedChangeOfRingsIndependentCoefficients
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.TensorProduct
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.KFlatIndependentCoefficients
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.KFlatCoefficientUniverse
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.SmoothPurity.KFlatSupplement
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.Monoidal
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Homology.BifunctorShift
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
public import Mathlib.CategoryTheory.Limits.EssentiallySmall
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FromJoel.CategoryTheory.Monoidal.KFlat
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FromJoel.Algebra.Homology.BifunctorMappingCone
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FromJoel.Algebra.Homology.BifunctorSingle
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FromJoel.Algebra.Homology.ShortComplex.HomologicalComplex
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.KFlatResolutionIndependentCoefficients
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FromJoel.CategoryTheory.Abelian.Flat.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Abelian.Flat.Basic
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FromJoel.CategoryTheory.Abelian.Flat.KFlat
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Free
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Mathlib.RingTheory.Flat.CategoryTheory
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFromResolvingClass
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Triangulated.DerivedLimit
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.Topology.Defs.Filter
public import Mathlib.CategoryTheory.Limits.HasLimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.CochainTensorUniverses
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.Site.SiteTensorFunctorialitySupplement
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.KFlatCoefficientUniverse
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.SmoothPurity.KFlatSupplement
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Homology.BifunctorShift
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.CategoryTheory.Sites.Equivalence
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Limits.EssentiallySmall
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.Algebra.Homology.Monoidal
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.TensorSheafificationOfUniverses
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.TensorProductOfUniverses
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.TensorProduct
import Mathlib.CategoryTheory.Adjunction.FullyFaithfulLimits
import Mathlib.Algebra.Homology.DerivedCategory.Fractions
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Supporting.StrictDvrReductionTriangles
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtale.Bounded.ProEtaleBoundedEpimorphicTopDerivedLimit
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtale.Derived.ProEtaleDerivedPullbackIdentity
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.ProperBaseChange.KFlatResolutionGeneral
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.KFlatResolutionIndependentCoefficients
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FromJoel.CategoryTheory.Abelian.Flat.Basic
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.KFlatIndependentCoefficients
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FromJoel.CategoryTheory.Monoidal.KFlat
import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Abelian.Flat.Basic
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FromJoel.CategoryTheory.Abelian.Flat.KFlat
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.Algebra.Category.Grp.AB
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Free
import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
import Mathlib.RingTheory.Flat.CategoryTheory

/-! # Cohomological bounds from complete residue Tor amplitude

The completion is the inverse limit of constant quotient ring sheaves, not the
constant sheaf of the valuation ring. Level zero of the reduction API means the
positive exponent one, hence the residue field. No characteristic, constructibility,
or local constancy condition is imposed.

## References

* [Stacks, Tag 09C2](https://stacks.math.columbia.edu/tag/09C2)
* [Stacks, Tag 0942](https://stacks.math.columbia.edu/tag/0942)
* [Stacks, Tag 0947](https://stacks.math.columbia.edu/tag/0947)
* [Stacks, Tag 099I](https://stacks.math.columbia.edu/tag/099I)
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3



@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme

namespace WeilConjectures

private instance (priority := 4000) boundsCoefficientLocallyBijective (Y : Scheme.{u}) :
    (ProEt.topology Y).WEqualsLocallyBijective AddCommGrpCat.{u + 1} :=
  integralCoefficientAbLocallyBijective.{u, u} Y

private instance (priority := 4000) boundsSiteSmall (Y : Scheme.{u}) :
    EssentiallySmall.{u + 1} Y.ProEt :=
  essentiallySmallSelf.{u} _

private theorem tor_cohomology_bounds
    (Y : Scheme.{u}) (A : Type u) [CommRing A]
    (M : proEtaleDerivedCategory Y A) (a b : ℤ)
    (hM : HasProEtaleTorAmplitude Y A M a b) (j : ℤ) (hj : j < a ∨ b < j) :
    IsZero ((DerivedCategory.homologyFunctor _ j).obj M) := by
  by_contra hz
  have := proEtaleCohomologicalSupport_subset_of_hasProEtaleTorAmplitude Y A M a b hM hz
  simp only [Set.mem_Icc] at this
  omega

private theorem reduction_transition_eq
    (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
    [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]
    (X : Scheme.{u}) (D : FiniteFieldDatum) (hl : l ≠ D.p)
    (P : CochainComplex (scalarReductionSource l E X) ℤ) (n : ℕ) :
    integralTowerTransition l E X D hl P n = unrestrictedTowerTransition l E X P n := by
  have h := (integralTowerMaps_existUnique l E X D hl P).unique
    (integralTowerMaps_existUnique l E X D hl P).exists.choose_spec
    (y₂ := (unrestrictedTowerUnit l E X P, unrestrictedTowerTransition l E X P))
  apply congrArg (fun z ↦ z.2 n) (h ?_)
  constructor
  · exact unrestrictedTowerUnit_condition l E X P
  · intro m i U s x
    have ht := (unrestrictedIntegralTransition_existsUnique l E X m).exists.choose_spec
      P i U s x
    unfold unrestrictedIntegralTensorSection at ht
    unfold unrestrictedTowerTransition unrestrictedIntegralTransition integralTowerTensorSection
    exact ht

attribute [-instance] WeilConjectures.integralCoefficientAbLocallyBijective
  WeilConjectures.integralOperationsAbLocallyBijective in
/-- A derived-complete complex has the same cohomological bounds as a Tor interval
of its residue reduction, tested after restriction to every small-site object. -/
theorem complete_residue_cohomology_bounds
    (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
    [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]
    (X : Scheme.{u}) [CompactSpace X]
    (K : @DerivedCategory (integralTowerModules.{u, u} l E X) _
      (@SheafOfModules.instAbelian X.ProEt inferInstance (ProEt.topology X)
        (completedIntegralCoefficientSheafUnrestricted l E X)
        (integralCoefficientAbSheafify.{u, u} X)
        (integralCoefficientAbLocallyBijective.{u, u} X))
      (integralTowerHasDerivedCategory.{u, u} l E X))
    (_hcomplete : IsDerivedCompleteUnrestricted.{u, u} l E X K)
    (a b : ℤ) (_hab : a ≤ b)
    (_hTor : ∀ V : X.ProEt,
      HasProEtaleTorAmplitude.{u} V.left (Padic.coefficientExtensionRing l E 1)
        ((proEtaleRingDerivedPullback.{u} V.hom
          (proEtaleConstantRing X (Padic.coefficientExtensionRing l E 1))
          (proEtaleConstantRing V.left (Padic.coefficientExtensionRing l E 1))
          (AlgebraicGeometry.ProEtale.StrictTower.constantRingIso.{u}
            (ULift.{u + 1, u} (Padic.coefficientExtensionRing l E 1)) V.hom)).obj
            ((scalarReductionDerivedExtension.{u, u} l E X 0).obj K)) a b) :
    ∀ j : ℤ, j < a ∨ b < j →
      IsZero ((@DerivedCategory.homologyFunctor (integralTowerModules.{u, u} l E X) _
        (@SheafOfModules.instAbelian X.ProEt inferInstance (ProEt.topology X)
          (completedIntegralCoefficientSheafUnrestricted l E X)
          (integralCoefficientAbSheafify.{u, u} X)
          (integralCoefficientAbLocallyBijective.{u, u} X))
        (integralTowerHasDerivedCategory.{u, u} l E X) j).obj K) := by
  classical
  let : HasSheafify (ProEt.topology X) AddCommGrpCat.{u + 1} :=
    integralCoefficientAbSheafify.{u, u} X
  let : (ProEt.topology X).WEqualsLocallyBijective AddCommGrpCat.{u + 1} :=
    integralCoefficientAbLocallyBijective.{u, u} X
  obtain ⟨D, hl, P₀, G, q, hq, e₀, hprod, δ₀, hlim⟩ := _hcomplete
  obtain ⟨P, e, hP, hflat, c, hc, i, hi, htri⟩ := strictDvrReductionTriangles.{u, u} l E X K
  have hres : ∀ j : ℤ, j < a ∨ b < j →
      IsZero ((DerivedCategory.homologyFunctor (scalarReductionSource l E X) j).obj
        (strictDvrDerivedReduction l E X K 0)) := by
    let A := Padic.coefficientExtensionRing l E 1
    let : Finite A := Padic.finite_coefficientExtensionRing l E 1 (by omega)
    let M := (scalarReductionDerivedExtension l E X 0).obj K
    let V : X.ProEt := ProEt.mk (𝟙 X)
    obtain ⟨eR, _, _, eM, _, α, _, _, β, _, γ, _⟩ :=
      proEtaleDerivedPullback_identity X A
    let γ' : proEtaleRingDerivedPullback (𝟙 X)
        (proEtaleConstantRing X A) (proEtaleConstantRing X A)
        (AlgebraicGeometry.ProEtale.StrictTower.constantRingIso
          (ULift.{u + 1, u} A) (𝟙 X)) ≅ 𝟭 _ := γ
    intro j hj
    have hz := tor_cohomology_bounds V.left A _ a b (_hTor V) j hj
    have hzM : IsZero ((DerivedCategory.homologyFunctor _ j).obj M) :=
      ((DerivedCategory.homologyFunctor _ j).mapIso (γ'.app M)).isZero_iff.mp hz
    exact ((scalarReductionRestriction l E X 0).map_isZero hzM).of_iso
      (((scalarReductionRestriction l E X 0).mapDerivedCategoryHomologyFunctorIso j).symm.app M)
  have hbounds : ∀ (n : ℕ) (j : ℤ), j < a ∨ b < j →
      IsZero ((DerivedCategory.homologyFunctor (scalarReductionSource l E X) j).obj
        (strictDvrDerivedReduction l E X K n)) := by
    intro n
    induction n with
    | zero => exact hres
    | succ n hn =>
      obtain ⟨hz, hex, δ, hT⟩ := htri n
      intro j hj
      exact (DerivedCategory.HomologySequence.exact₂ _ hT j).isZero_of_both_isZero
        (hres j hj) (hn j hj)
  have htop : ∀ n : ℕ, Epi
      ((DerivedCategory.homologyFunctor (scalarReductionSource l E X) b).map
        (strictDvrDerivedQuotientTransition l E X P hP e n)) := by
    intro n
    obtain ⟨hz, hex, δ, hT⟩ := htri n
    exact (DerivedCategory.HomologySequence.exact₃ _ hT b (b + 1) rfl).epi_f
      ((hres (b + 1) (Or.inr (by omega))).eq_zero_of_tgt _)
  let C := scalarReductionSource l E X
  let Q := DerivedCategory.Q (C := C)
  let H := DerivedCategory.homologyFunctor C
  obtain ⟨T, s, hs, t, hst⟩ := DerivedCategory.right_fac (e.hom ≫ e₀.inv)
  let : IsIso (Q.map s) := hs
  have ht : Q.map t = Q.map s ≫ e.hom ≫ e₀.inv := by
    rw [hst, ← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
  have : IsIso (Q.map t) := by rw [ht]; infer_instance
  have : QuasiIso s := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp hs
  have : QuasiIso t := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp inferInstance
  obtain ⟨S, r, hS, _, hr, _⟩ :=
    CochainComplex.exists_isKFlatResolutionIndependentCoefficients.{u + 1, u + 1, u}
      (R := completedIntegralCommRingSheafUnrestricted l E X) T
  have : QuasiIso r := hr
  have hsr : CochainComplex.IsKFlatResolutionIndependentCoefficients.{u + 1, u, u + 1}
      (R := completedIntegralCommRingSheafUnrestricted l E X) (r ≫ s) :=
    ⟨inferInstance, hS⟩
  have htr : CochainComplex.IsKFlatResolutionIndependentCoefficients.{u + 1, u, u + 1}
      (R := completedIntegralCommRingSheafUnrestricted l E X) (r ≫ t) :=
    ⟨inferInstance, hS⟩
  let c (n : ℕ) :=
    (unrestrictedTowerComparison.{u, u} l E X n (r ≫ s) (𝟙 P) hsr
      ⟨inferInstance, hP⟩).symm ≪≫
      unrestrictedTowerComparison.{u, u} l E X n (r ≫ t) q htr hq
  have hct (n : ℕ) :
      Q.map (unrestrictedTowerTransition l E X P n) ≫ (c n).hom =
        (c (n + 1)).hom ≫ Q.map (integralTowerTransition l E X D hl P₀ n) := by
    have h₁ := (unrestrictedReductionTowerWellDefined.{u, u} l E X (r ≫ s) (𝟙 P)
      hsr ⟨inferInstance, hP⟩).2 n
    have h₂ := (unrestrictedReductionTowerWellDefined.{u, u} l E X (r ≫ t) q htr hq).2 n
    rw [reduction_transition_eq]
    dsimp only [c, Iso.trans_hom, Iso.symm_hom]
    apply (cancel_epi
      (unrestrictedTowerComparison.{u, u} l E X (n + 1) (r ≫ s) (𝟙 P)
        hsr ⟨inferInstance, hP⟩).hom).mp
    dsimp only [Q]
    simp only [← Category.assoc, ← h₁, Iso.hom_inv_id]
    simpa only [Category.assoc, Iso.hom_inv_id_assoc, Category.id_comp] using h₂
  have hzP (n : ℕ) (j : ℤ) (hj : j < a ∨ b < j) :
      IsZero ((H j).obj (Q.obj (unrestrictedTowerComplex l E X n P))) :=
    (hbounds n j hj).of_iso ((H j).mapIso (strictDvrReductionComparison l E X P hP e n))
  have heP (n : ℕ) : Epi ((H b).map
      (Q.map (unrestrictedTowerTransition l E X P n))) := by
    have := htop n
    have heq : (H b).map (Q.map (unrestrictedTowerTransition l E X P n)) =
        (H b).map (strictDvrReductionComparison l E X P hP e (n + 1)).hom ≫
          (H b).map (strictDvrDerivedQuotientTransition l E X P hP e n) ≫
            (H b).map (strictDvrReductionComparison l E X P hP e n).inv := by
      simp [strictDvrDerivedQuotientTransition, ← Functor.map_comp, Category.assoc, Q]
    rw [heq]
    infer_instance
  have hz₀ (n : ℕ) (j : ℤ) (hj : j < a ∨ b < j) :
      IsZero ((integralTowerComplex l E X D hl n P₀).homology j) :=
    (hzP n j hj).of_iso
      (((DerivedCategory.homologyFunctorFactors C j).app
          (integralTowerComplex l E X D hl n P₀)).symm ≪≫ ((H j).mapIso (c n)).symm)
  have he₀ (n : ℕ) :
      Epi (HomologicalComplex.homologyMap (integralTowerTransition l E X D hl P₀ n) b) := by
    have := heP n
    have heq := congrArg ((H b).map) (hct n)
    simp only [Functor.map_comp] at heq
    have : Epi ((H b).map (Q.map (integralTowerTransition l E X D hl P₀ n))) := by
      have : Epi ((H b).map (c (n + 1)).hom ≫
          (H b).map (Q.map (integralTowerTransition l E X D hl P₀ n))) := by
        rw [← heq]
        infer_instance
      exact epi_of_epi ((H b).map (c (n + 1)).hom) _
    have : Epi ((H b).map (Q.map (integralTowerTransition l E X D hl P₀ n)) ≫
        (DerivedCategory.homologyFunctorFactors C b).hom.app
          (integralTowerComplex l E X D hl n P₀)) := inferInstance
    rw [DerivedCategory.homologyFunctorFactors_hom_naturality] at this
    exact epi_of_epi
      ((DerivedCategory.homologyFunctorFactors C b).hom.app
        (integralTowerComplex l E X D hl (n + 1) P₀)) _
  let : HasProduct (fun n : ℕ ↦ Q.obj (integralTowerComplex l E X D hl n P₀)) := hprod
  have hL : IsDerivedLimit
      (K := fun n : ℕ ↦ Q.obj (integralTowerComplex l E X D hl n P₀))
      (fun n : ℕ ↦ Q.map (integralTowerTransition l E X D hl P₀ n)) K := by
    refine ⟨Pi.lift (fun n ↦
      ((integralReductionTowerCone l E X D hl q hq).extend e₀.inv).π.app
        (Opposite.op n)), δ₀, ?_⟩
    have htower :
        (fun n : ℕ ↦ (integralReductionTower l E X D hl P₀).map
          (homOfLE n.le_succ).op) =
        (fun n : ℕ ↦ Q.map (integralTowerTransition l E X D hl P₀ n)) := by
      funext n
      exact Functor.ofOpSequence_map_homOfLE_succ _ n
    rw [htower] at hlim
    exact hlim
  exact ProEt.bounded_epimorphic_top_derivedLimit.{u, u} X
    (completedIntegralCoefficientSheafUnrestricted l E X)
    (completedIntegralCoefficient_mul_commUnrestricted l E X)
    (fun n ↦ integralTowerComplex l E X D hl n P₀)
    (fun n ↦ integralTowerTransition l E X D hl P₀ n) K hL a b _hab hz₀ he₀

end WeilConjectures

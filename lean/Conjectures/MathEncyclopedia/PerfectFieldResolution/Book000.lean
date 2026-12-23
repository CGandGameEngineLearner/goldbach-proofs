import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Module.Rat
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.RelativeGluing
import Mathlib.AlgebraicGeometry.SpreadingOut
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.ReesAlgebra

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math (https://github.com/openai/math).
-- Modules combined and updated for version 4.36.0 and Mathlib.


-- >>> OAI.AlgebraicGeometry.Blowup.ReesAlgebra
section
open Polynomial DirectSum CategoryTheory AlgebraicGeometry
/-!
# The Rees algebra and the affine blowup

The degree-`n` piece consists of the monomials with coefficient in `I ^ n`.
Its Proj defines the affine blowup and the projection to the base.
-/

section

namespace OAI.AlgebraicGeometry.Blowup


universe u

variable {R : Type u} [CommRing R]

/-- The degree-`n` part of `R[It]` consists of polynomials supported in degree `n`. -/
def reesGrade (I : Ideal R) (n : ℕ) : Submodule R (reesAlgebra I) := {
  carrier := {p | ∀ m, m ≠ n → (p : R[X]).coeff m = 0}
  zero_mem' := by simp
, add_mem' := by
    intro p q hp hq m hm
    change (p.val + q.val).coeff m = 0
    simp [hp m hm, hq m hm]
  smul_mem' := by
    intro r p hp m hm
    change (r • p.val).coeff m = 0
    simp [hp m hm]
}

theorem reesGrade_eq_monomial (I : Ideal R) (n : ℕ)
    (p : reesAlgebra I) (hp : p ∈ reesGrade I n) :
    (p : R[X]) = monomial n ((p : R[X]).coeff n) := by
  ext m
  by_cases hm : m = n
  · subst m
    simp
  · simp [coeff_monomial, Ne.symm hm, hp m hm]

/-- The homogeneous polynomials of degree `n` are exactly the monomials of degree `n`. -/
theorem mem_reesGrade_iff {I : Ideal R} {n : ℕ} {x : reesAlgebra I} :
    x ∈ reesGrade I n ↔ ∃ a : R, monomial n a = x.val := by
  constructor
  · intro h
    exact ⟨_, (reesGrade_eq_monomial I n x h).symm⟩
  · rintro ⟨a, ha⟩ m hm
    rw [← ha, coeff_monomial, Finsupp.single_eq_of_ne hm]

theorem monomial_mem_reesGrade (I : Ideal R) (n : ℕ)
    (r : R) (hr : r ∈ I ^ n) :
    (⟨monomial n r, reesAlgebra.monomial_mem.mpr hr⟩ : reesAlgebra I)
      ∈ reesGrade I n := by
  intro m hm
  simp [coeff_monomial, Ne.symm hm]

instance reesGrade_gradedMonoid (I : Ideal R) : SetLike.GradedMonoid (reesGrade I) where
  one_mem := by
    intro m hm
    simp [coeff_one, hm]
  mul_mem := by
    intro i j p q hp hq m hm
    change (p.val * q.val).coeff m = 0
    rw [reesGrade_eq_monomial I i p hp, reesGrade_eq_monomial I j q hq]
    simp [monomial_mul_monomial, coeff_monomial, Ne.symm hm]

theorem rees_recompose_coeff (I : Ideal R)
    (p : ⨁ n, reesGrade I n) (n : ℕ) :
    (((DirectSum.coeAddMonoidHom (reesGrade I)) p : reesAlgebra I) : R[X]).coeff n =
      (((p n : reesGrade I n) : reesAlgebra I) : R[X]).coeff n := by
  induction p using DirectSum.induction_on with
  | zero => simp
  | of j p =>
    by_cases h : j = n
    · subst j
      simp
    · simp [DirectSum.of_eq_of_ne (β := fun n => reesGrade I n) j n p (Ne.symm h),
        p.property n (Ne.symm h)]
  | add p q hp hq => simp_all

theorem reesGrade_isInternal (I : Ideal R) : DirectSum.IsInternal (reesGrade I) := by
  classical
  constructor
  · intro p q hpq
    apply DFinsupp.ext
    intro n
    apply Subtype.ext
    apply Subtype.ext
    rw [reesGrade_eq_monomial I n (p n) (p n).property,
      reesGrade_eq_monomial I n (q n) (q n).property]
    congr 1
    rw [← rees_recompose_coeff I p n, ← rees_recompose_coeff I q n, hpq]
  · intro p
    let piece (n : ℕ) : reesGrade I n :=
      ⟨⟨monomial n (p.val.coeff n), reesAlgebra.monomial_mem.mpr (p.property n)⟩,
        monomial_mem_reesGrade I n _ (p.property n)⟩
    refine ⟨∑ n ∈ p.val.support, DirectSum.of (fun n => reesGrade I n) n (piece n), ?_⟩
    apply Subtype.ext
    simpa [piece] using p.val.as_sum_support.symm

noncomputable instance reesGrade_gradedAlgebra (I : Ideal R) :
    GradedAlgebra (reesGrade I) :=
  (reesGrade_isInternal I).gradedAlgebra

/-- The degree-zero part of the Rees algebra is exactly the original ring. -/
theorem reesGrade_zero_algebraMap_surjective (I : Ideal R) :
    Function.Surjective (algebraMap R (reesGrade I 0)) := by
  intro p
  refine ⟨((p : reesAlgebra I) : R[X]).coeff 0, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  simpa using (reesGrade_eq_monomial I 0 p.val p.property).symm

instance reesGrade_zero_scalarTower (I : Ideal R) :
    IsScalarTower R (reesGrade I 0) (reesAlgebra I) :=
  IsScalarTower.of_algebraMap_eq' (R := R) (S := reesGrade I 0) (A := reesAlgebra I) rfl

instance reesGrade_zero_finiteType (I : Ideal R) [IsNoetherianRing R] :
    Algebra.FiniteType (reesGrade I 0) (reesAlgebra I) :=
  Algebra.FiniteType.of_restrictScalars_finiteType R (reesGrade I 0) (reesAlgebra I)

/-- The affine blowup as the projective spectrum of the actual Rees algebra. -/
noncomputable abbrev affineBlowup (I : Ideal R) : Scheme := Proj (reesGrade I)

/-- The structural morphism of the affine blowup. -/
noncomputable def affineBlowupToSpec (I : Ideal R) : affineBlowup I ⟶ Spec (.of R) :=
  Proj.toSpecZero (reesGrade I) ≫
    Spec.map (CommRingCat.ofHom (algebraMap R (reesGrade I 0)))

/-- Blowup of an affine Noetherian scheme is proper over that scheme. -/
instance affineBlowupToSpec_isProper (I : Ideal R) [IsNoetherianRing R] :
    IsProper (affineBlowupToSpec I) := by
  let φ : R →+* reesGrade I 0 := algebraMap R (reesGrade I 0)
  have hφ : Function.Surjective φ := reesGrade_zero_algebraMap_surjective I
  let φcat : CommRingCat.of R ⟶ CommRingCat.of (reesGrade I 0) := CommRingCat.ofHom φ
  have hφcat : Function.Surjective φcat := hφ
  let : IsClosedImmersion (Spec.map φcat) :=
    IsClosedImmersion.spec_of_surjective φcat hφcat
  change IsProper (Proj.toSpecZero (reesGrade I) ≫ Spec.map (CommRingCat.ofHom φ))
  infer_instance

end OAI.AlgebraicGeometry.Blowup
end
-- <<< OAI.AlgebraicGeometry.Blowup.ReesAlgebra

-- >>> OAI.AlgebraicGeometry.Blowup
section
open AlgebraicGeometry CategoryTheory
/-!
# Blowup lifting and existence

We test lifts of dominant points with values in local domains. Such a lift exists
precisely when the extended ideal is principal.

* `Blowup.Charts` constructs the standard affine cover of the Rees blowup.
* `Blowup.AffineLift` proves the lifting criterion and properness over an affine base.
* `Blowup.Existence` uses `Blowup.Gluing` to construct a proper blowup of any nonzero
  ideal on an integral locally noetherian scheme.
* `Blowup.LocalRings` describes the local rings on the blowup inside a common field.
-/

section

universe u

open OAI.AlgebraicGeometry.Blowup

namespace OAI.AlgebraicGeometry

/-- A morphism is a blowup if over each nonempty affine open it is isomorphic
to the Proj of the Rees algebra of the restricted ideal. For an integral base
and nonzero ideal these identifications agree on overlaps by density of the
complement of the center. -/
def IsBlowup {X Y : Scheme.{u}} (I : X.IdealSheafData) (f : Y ⟶ X) : Prop :=
  ∀ (U : X.affineOpens), (U.val : Set X).Nonempty →
    ∃ g : affineBlowup (I.ideal U) ⟶ Y,
      IsPullback g (affineBlowupToSpec (I.ideal U)) f (IsAffineOpen.fromSpec U.property)

namespace Blowup

/-- There is a lift iff `P` holds, with at most one lift. -/
structure UniqueLiftWhen {X Y T : Scheme.{u}} (f : Y ⟶ X) (g : T ⟶ X) (P : Prop) : Prop where
  exists_iff : (∃ l : T ⟶ Y, l ≫ f = g) ↔ P
  unique : ∀ {l l' : T ⟶ Y}, l ≫ f = g → l' ≫ f = g → l = l'

/-- Lift criterion over an affine base. -/
def AffineLiftCriterion {A : Type u} [CommRing A] (I : Ideal A) {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of A)) : Prop :=
  ∀ {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R]
    (g : A →+* R), Function.Injective g →
    UniqueLiftWhen f (Spec.map (CommRingCat.ofHom g)) (I.map g).IsPrincipal

/-- Lift criterion tested via each nonempty affine open. -/
def LocalLiftCriterion {X Y : Scheme.{u}} (I : X.IdealSheafData) (f : Y ⟶ X) : Prop :=
  ∀ (U : X.affineOpens), (U.val : Set X).Nonempty →
    ∀ {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R]
      (g : Γ(X, U) →+* R), Function.Injective g →
      UniqueLiftWhen f (Spec.map (CommRingCat.ofHom g) ≫ IsAffineOpen.fromSpec U.property)
        ((I.ideal U).map g).IsPrincipal

/-- A proper integral model of the Rees blowup. It has the local lifting
property and restricts to an isomorphism over the dense complement of the center. -/
structure IsProperModel {X Y : Scheme.{u}} (I : X.IdealSheafData) (f : Y ⟶ X) : Prop where
  isBlowup : IsBlowup I f
  localLiftCriterion : LocalLiftCriterion I f
  integral : IsIntegral Y
  dominant : IsDominant f
  proper : IsProper f
  dense : Dense (I.support.compl : Set X)
  dense_preimage : Dense ((f ⁻¹ᵁ I.support.compl) : Set Y)
  iso : IsIso (f ∣_ I.support.compl)

end Blowup

end OAI.AlgebraicGeometry
end
-- <<< OAI.AlgebraicGeometry.Blowup

-- >>> OAI.AlgebraicGeometry.Blowup.Charts
section
open Polynomial CategoryTheory AlgebraicGeometry
/-!
# Standard affine charts of the Rees blowup

The coordinate ring of the chart for `a t` embeds in `R[1/a]` with image `R[I/a]`.
The basic opens for nonzero `a ∈ I` cover the blowup. For the associated lifting
criterion over a local domain, see `OAI.AlgebraicGeometry.Blowup.AffineLift`.
-/

section

namespace OAI.AlgebraicGeometry.Blowup

noncomputable section


universe u

variable {R : Type u} [CommRing R] (I : Ideal R)

/-- The Rees-algebra element `a t` associated to an element of the ideal. -/
def reesGenerator (a : I) : reesAlgebra I :=
  ⟨monomial 1 a.val, reesAlgebra.monomial_mem.mpr (by simp)⟩

theorem reesGenerator_mem (a : I) : reesGenerator I a ∈ reesGrade I 1 :=
  monomial_mem_reesGrade I 1 a.val (by simp)

/-- Evaluation at `t = 1` on the Rees algebra. -/
def reesEvalOne : reesAlgebra I →+* R :=
  (Polynomial.evalRingHom 1).comp (reesAlgebra I).val.toRingHom

@[simp]
theorem reesEvalOne_generator (a : I) : reesEvalOne I (reesGenerator I a) = a := by
  simp [reesEvalOne, reesGenerator]

theorem reesEvalOne_homogeneous (n : ℕ) (p : reesAlgebra I)
    (hp : p ∈ reesGrade I n) : reesEvalOne I p = p.val.coeff n := by
  change Polynomial.eval 1 p.val = _
  rw [reesGrade_eq_monomial I n p hp]
  simp

theorem reesEvalOne_powers_le (a : I) :
    Submonoid.powers (reesGenerator I a) ≤ (Submonoid.powers a.val).comap (reesEvalOne I) := by
  rintro _ ⟨n, rfl⟩
  change reesEvalOne I ((reesGenerator I a) ^ n) ∈ Submonoid.powers a.val
  simp only [map_pow, reesEvalOne_generator]
  exact ⟨n, rfl⟩

/-- The affine chart `D₊(a t)` in the Rees projective spectrum. -/
abbrev blowupChart (a : I) :=
  HomogeneousLocalization.Away (reesGrade I) (reesGenerator I a)

/-- The coefficient-fraction map from the chart to `R[1/a]`. -/
noncomputable def blowupChartToLocalization (a : I) :
    blowupChart I a →+* Localization.Away a.val :=
  (IsLocalization.map (Localization.Away a.val) (reesEvalOne I) (reesEvalOne_powers_le I a)).comp
    (algebraMap (blowupChart I a) (Localization.Away (reesGenerator I a)))

/-- A homogeneous fraction in the Rees chart maps to the corresponding
coefficient fraction in the localization of the base ring. -/
theorem blowupChartToLocalization_mk (a : I) (n : ℕ)
    (p : reesAlgebra I) (hp : p ∈ reesGrade I (n • 1)) :
    blowupChartToLocalization I a
      (HomogeneousLocalization.Away.mk (reesGrade I) (reesGenerator_mem I a) n p hp) =
      Localization.mk (p.val.coeff n) (⟨a.val ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers a.val) := by
  change IsLocalization.map (Localization.Away a.val) (reesEvalOne I)
    (reesEvalOne_powers_le I a)
    (Localization.mk p
      (⟨(reesGenerator I a) ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers (reesGenerator I a))) = _
  simp only [Localization.mk_eq_mk', IsLocalization.map_mk']
  congr 1
  · exact reesEvalOne_homogeneous I n p (by simpa using hp)
  · apply Subtype.ext
    simp

/-- The coefficient-fraction map identifies the chart with a subring of
`R[1/a]`; no domain assumption on `R` is needed. -/
theorem blowupChartToLocalization_injective (a : I) :
    Function.Injective (blowupChartToLocalization I a) := by
  intro x y hxy
  obtain ⟨n, p, hp, rfl⟩ :=
    HomogeneousLocalization.Away.mk_surjective (reesGrade I) (reesGenerator_mem I a) x
  obtain ⟨m, q, hq, rfl⟩ :=
    HomogeneousLocalization.Away.mk_surjective (reesGrade I) (reesGenerator_mem I a) y
  rw [blowupChartToLocalization_mk, blowupChartToLocalization_mk,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hxy
  obtain ⟨⟨_, ⟨k, rfl⟩⟩, hk⟩ := hxy
  change a.val ^ k * (a.val ^ m * p.val.coeff n) =
    a.val ^ k * (a.val ^ n * q.val.coeff m) at hk
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨⟨(reesGenerator I a) ^ k, ⟨k, rfl⟩⟩, ?_⟩
  apply Subtype.ext
  change (monomial 1 a.val) ^ k * ((monomial 1 a.val) ^ m * p.val) =
    (monomial 1 a.val) ^ k * ((monomial 1 a.val) ^ n * q.val)
  rw [reesGrade_eq_monomial I n p (by simpa using hp),
    reesGrade_eq_monomial I m q (by simpa using hq)]
  simp only [monomial_pow, one_mul, monomial_mul_monomial]
  rw [Nat.add_comm m n, hk]

/-- The fraction `b / aⁿ` in the localization of the base ring. -/
def baseFraction (a : R) (n : ℕ) (b : R) : Localization.Away a :=
  Localization.mk b (⟨a ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers a)

@[simp]
theorem baseFraction_zero (a b : R) :
    baseFraction a 0 b = algebraMap R (Localization.Away a) b := by
  have hden : (⟨a ^ 0, ⟨0, rfl⟩⟩ : Submonoid.powers a) = 1 :=
    Subtype.ext (pow_zero a)
  unfold baseFraction
  rw [hden]
  rfl

theorem baseFraction_add (a : R) (n : ℕ) (b c : R) :
    baseFraction a n (b + c) = baseFraction a n b + baseFraction a n c :=
  (Localization.add_mk_self b _ c).symm

theorem baseFraction_mul (a : R) (n m : ℕ) (b c : R) :
    baseFraction a n b * baseFraction a m c = baseFraction a (n + m) (b * c) := by
  simp only [baseFraction, Localization.mk_mul]
  congr 1
  apply Subtype.ext
  exact (pow_add a n m).symm

/-- The fractions represented by an affine blowup chart are precisely those
whose degree-`n` numerator lies in the `n`th power of the center ideal. -/
theorem mem_range_blowupChartToLocalization_iff (a : I) (z : Localization.Away a.val) :
    z ∈ Set.range (blowupChartToLocalization I a) ↔
      ∃ (n : ℕ) (b : R), b ∈ I ^ n ∧ baseFraction a.val n b = z := by
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨n, p, hp, rfl⟩ :=
      HomogeneousLocalization.Away.mk_surjective (reesGrade I) (reesGenerator_mem I a) x
    refine ⟨n, p.val.coeff n, p.property n, ?_⟩
    exact (blowupChartToLocalization_mk I a n p hp).symm
  · rintro ⟨n, b, hb, rfl⟩
    let p : reesAlgebra I := ⟨monomial n b, reesAlgebra.monomial_mem.mpr hb⟩
    have hp : p ∈ reesGrade I (n • 1) := by
      simpa using monomial_mem_reesGrade I n b hb
    refine ⟨HomogeneousLocalization.Away.mk (reesGrade I) (reesGenerator_mem I a) n p hp, ?_⟩
    rw [blowupChartToLocalization_mk]
    simp [p, baseFraction]

/-- The chart, viewed as a subalgebra of the localized base ring. -/
def blowupChartImage (a : I) : Subalgebra R (Localization.Away a.val) := {
  carrier := Set.range (blowupChartToLocalization I a)
  zero_mem' := ⟨0, map_zero _⟩
  one_mem' := ⟨1, map_one _⟩
, add_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, map_add _ x y⟩
  mul_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x * y, map_mul _ x y⟩
  algebraMap_mem' r := by
    apply (mem_range_blowupChartToLocalization_iff I a _).mpr
    exact ⟨0, r, by simp, baseFraction_zero a.val r⟩
}

/-- The usual affine-chart description `R[I/a]` follows from the
homogeneous localization, including for base rings with zero divisors. -/
theorem blowupChartImage_eq_adjoin (a : I) :
    blowupChartImage I a =
      Algebra.adjoin R (Set.range (fun b : I => baseFraction a.val 1 b.val)) := by
  apply le_antisymm
  · intro z hz
    obtain ⟨n, b, hb, rfl⟩ := (mem_range_blowupChartToLocalization_iff I a z).mp hz
    clear hz
    induction n generalizing b with
    | zero =>
      rw [baseFraction_zero]
      exact Subalgebra.algebraMap_mem _ b
    | succ n ih =>
      rw [pow_succ'] at hb
      refine Submodule.smul_induction_on hb ?_ ?_
      · intro r hr s hs
        change baseFraction a.val (n + 1) (r * s) ∈ _
        rw [Nat.add_comm n 1, ← baseFraction_mul]
        exact Subalgebra.mul_mem _ (Algebra.subset_adjoin ⟨⟨r, hr⟩, rfl⟩) (ih s hs)
      · intro r s hr hs
        rw [baseFraction_add]
        exact Subalgebra.add_mem _ hr hs
  · apply Algebra.adjoin_le
    rintro _ ⟨b, rfl⟩
    apply (mem_range_blowupChartToLocalization_iff I a _).mpr
    exact ⟨1, b.val, by simp, rfl⟩

/-- The elements `a t`, for `a ∈ I`, generate the Rees algebra over `R`. -/
theorem reesGenerators_adjoin :
    Algebra.adjoin R (Set.range (reesGenerator I)) = ⊤ := by
  apply Subalgebra.map_injective (f := (reesAlgebra I).val) Subtype.val_injective
  rw [AlgHom.map_adjoin, Algebra.map_top, Subalgebra.range_val]
  refine Eq.trans ?_ (adjoin_monomial_eq_reesAlgebra I)
  congr 1
  ext p
  constructor
  · rintro ⟨q, ⟨a, rfl⟩, rfl⟩
    exact ⟨a.val, a.property, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨reesGenerator I ⟨a, ha⟩, ⟨⟨a, ha⟩, rfl⟩, rfl⟩

/-- The same generators generate over the degree-zero coefficient ring. -/
theorem reesGenerators_adjoin_zero :
    Algebra.adjoin (reesGrade I 0) (Set.range (reesGenerator I)) = ⊤ := by
  have hle : Algebra.adjoin R (Set.range (reesGenerator I)) ≤
      (Algebra.adjoin (reesGrade I 0) (Set.range (reesGenerator I))).restrictScalars R :=
    Algebra.adjoin_le (fun _ hx => Algebra.subset_adjoin (R := reesGrade I 0) hx)
  rw [reesGenerators_adjoin] at hle
  apply top_le_iff.mp
  intro p _
  exact hle (by trivial)

/-- The degree-one affine charts cover the affine blowup. -/
theorem affineBlowup_chart_cover :
    (⨆ a : I, Proj.basicOpen (reesGrade I) (reesGenerator I a)) = ⊤ :=
  Proj.iSup_basicOpen_eq_top' (reesGrade I) (reesGenerator I)
    (fun a => ⟨1, reesGenerator_mem I a⟩) (reesGenerators_adjoin_zero I)

/-- Every point lies in a standard chart with nonzero denominator. -/
theorem exists_nonzero_chart (y : affineBlowup I) :
    ∃ a : I, a.val ≠ 0 ∧ y ∈ Proj.basicOpen (reesGrade I)
      (reesGenerator I a) := by
  obtain ⟨a, ha⟩ := TopologicalSpace.Opens.mem_iSup.mp
    ((affineBlowup_chart_cover I).ge (Set.mem_univ y))
  refine ⟨a, ?_, ha⟩
  intro h
  have hz : reesGenerator I a = 0 := by
    apply Subtype.ext
    change monomial 1 a.val = 0
    rw [h, map_zero]
  rw [Proj.mem_basicOpen, hz] at ha
  exact ha (Ideal.zero_mem _)

/-- The coefficient-ring morphism of a Rees blowup chart. -/
def blowupChartConstants (a : I) : R →+* blowupChart I a :=
  (HomogeneousLocalization.fromZeroRingHom (reesGrade I)
    (Submonoid.powers (reesGenerator I a))).comp (algebraMap R (reesGrade I 0))

@[simp]
theorem blowupChartToLocalization_constants (a : I) (r : R) :
    blowupChartToLocalization I a (blowupChartConstants I a r) =
      algebraMap R (Localization.Away a.val) r := by
  change IsLocalization.map (Localization.Away a.val) (reesEvalOne I)
    (reesEvalOne_powers_le I a)
    (Localization.mk (algebraMap R (reesAlgebra I) r)
      (1 : Submonoid.powers (reesGenerator I a))) = _
  rw [Localization.mk_one_eq_algebraMap, IsLocalization.map_eq]
  congr 1
  simp [reesEvalOne]

/-- A chart whose denominator is already a unit fills the whole localization. -/
theorem blowupChartToLocalization_surjective_of_isUnit (a : I) (ha : IsUnit a.val) :
    Function.Surjective (blowupChartToLocalization I a) := by
  intro z
  let e : R ≃ₐ[R] Localization.Away a.val :=
    IsLocalization.atUnit R (Localization.Away a.val) a.val ha
  obtain ⟨r, hr⟩ := e.surjective z
  have he : e r = algebraMap R (Localization.Away a.val) r := by
    simpa using e.commutes r
  change z ∈ Set.range (blowupChartToLocalization I a)
  apply (mem_range_blowupChartToLocalization_iff I a z).mpr
  exact ⟨0, r, by simp, (baseFraction_zero a.val r).trans (he.symm.trans hr)⟩

/-- When the denominator is a unit, the chart's coefficient map is bijective. -/
theorem blowupChartConstants_bijective_of_isUnit (a : I) (ha : IsUnit a.val) :
    Function.Bijective (blowupChartConstants I a) := by
  let e : R ≃ₐ[R] Localization.Away a.val :=
    IsLocalization.atUnit R (Localization.Away a.val) a.val ha
  have he (r : R) : e r = algebraMap R (Localization.Away a.val) r := by
    simpa using e.commutes r
  constructor
  · intro r s hrs
    apply e.injective
    rw [he, he, ← blowupChartToLocalization_constants, ← blowupChartToLocalization_constants, hrs]
  · intro x
    obtain ⟨r, hr⟩ := e.surjective (blowupChartToLocalization I a x)
    refine ⟨r, blowupChartToLocalization_injective I a ?_⟩
    rw [blowupChartToLocalization_constants, ← he, hr]

/-- A unit in the center ideal gives a degree-one element dividing every
other degree-one Rees generator. -/
theorem reesGenerator_dvd_of_isUnit (a : I) (ha : IsUnit a.val) (b : I) :
    reesGenerator I a ∣ reesGenerator I b := by
  obtain ⟨c, hc⟩ := (ha.dvd : a.val ∣ b.val)
  refine ⟨algebraMap R (reesAlgebra I) c, ?_⟩
  apply Subtype.ext
  change monomial 1 b.val = monomial 1 a.val * C c
  rw [monomial_mul_C, ← hc]

/-- The chart of a unit covers the whole Rees blowup. -/
theorem affineBlowup_unit_chart_eq_top (a : I) (ha : IsUnit a.val) :
    Proj.basicOpen (reesGrade I) (reesGenerator I a) = ⊤ := by
  apply top_le_iff.mp
  rw [← affineBlowup_chart_cover I]
  exact iSup_le (fun b => Proj.basicOpen_mono (reesGrade I) (reesGenerator I a) (reesGenerator I b)
    (reesGenerator_dvd_of_isUnit I a ha b))

/-- The structural morphism of a blowup on a standard chart is induced by
the coefficient-ring map already used to identify that chart. -/
theorem affineBlowup_chart_structureMap (a : I) :
    Proj.awayι (reesGrade I) (reesGenerator I a) (reesGenerator_mem I a) (by decide) ≫
      affineBlowupToSpec I = Spec.map (CommRingCat.ofHom (blowupChartConstants I a)) := by
  unfold affineBlowupToSpec
  rw [← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
  rfl

/-- Blowing up an ideal containing a unit is an isomorphism. -/
theorem affineBlowupToSpec_isIso_of_isUnit (a : I) (ha : IsUnit a.val) :
    IsIso (affineBlowupToSpec I) := by
  let j : Spec (.of (blowupChart I a)) ⟶ affineBlowup I :=
    Proj.awayι (reesGrade I) (reesGenerator I a) (reesGenerator_mem I a) (by decide)
  let : IsOpenImmersion j := by
    dsimp [j]
    infer_instance
  let : IsIso j := isIso_of_isOpenImmersion_of_opensRange_eq_top j (by
    dsimp only [j]
    rw [Proj.opensRange_awayι]
    exact affineBlowup_unit_chart_eq_top I a ha)
  let φ : CommRingCat.of R ⟶ CommRingCat.of (blowupChart I a) :=
    CommRingCat.ofHom (blowupChartConstants I a)
  let : IsIso φ := (ConcreteCategory.isIso_iff_bijective φ).mpr
    (blowupChartConstants_bijective_of_isUnit I a ha)
  have hj : j ≫ affineBlowupToSpec I = Spec.map φ := affineBlowup_chart_structureMap I a
  let : IsIso (j ≫ affineBlowupToSpec I) := by
    rw [hj]
    infer_instance
  exact IsIso.of_isIso_comp_left j (affineBlowupToSpec I)

end

end OAI.AlgebraicGeometry.Blowup
end
-- <<< OAI.AlgebraicGeometry.Blowup.Charts

-- >>> OAI.AlgebraicGeometry.Blowup.AffineLift
section
open CategoryTheory AlgebraicGeometry
/-!
# Lifting to the affine blowup

A dominant map from the spectrum of a local domain lifts to the Rees blowup
exactly when the extended ideal is principal. The lift is then unique.

We embed the standard charts of `Blowup.Charts` into the fraction field of
the local domain, where the ratios `b / a` determine the lift.
The theorem `affine_lifting_and_properness` combines this criterion with
integrality, dominance and properness of the affine model.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.Blowup
universe u

namespace Affine
variable {A : Type u} [CommRing A]

/-! ### The chart rings A[I/a] -/

variable {I : Ideal A}

abbrev Denominator (I : Ideal A) := {a : I // a.val ≠ 0}

lemma exists_denominator (hi : I ≠ ⊥) : Nonempty (Denominator I) := by
  obtain ⟨a, ha, ha'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hi
  exact ⟨⟨⟨a, ha⟩, ha'⟩⟩

open IsLocalRing in
lemma exists_image_generator (hi : I ≠ ⊥) {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R]
    (g : A →+* R) (hg : Function.Injective g) (hp : (I.map g).IsPrincipal) :
    ∃ a : Denominator I, I.map g ≤ Ideal.span {g a.val} := by
  obtain ⟨⟨d, hd⟩⟩ := hp
  change I.map g = Ideal.span {d} at hd
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hi <| (Ideal.map_eq_bot_iff_of_injective hg).mp (by simpa using hd)
  -- Some image does not lie in d times the maximal ideal.
  have h : ¬ I ≤ Ideal.comap g (Ideal.span {d} * maximalIdeal R) := by
    intro h
    replace h := Ideal.map_le_iff_le_comap.mpr h
    rw [hd, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton_mul] at h
    obtain ⟨z, hz, he⟩ := h
    have ez : z = 1 := mul_left_cancel₀ hd0 (he.trans (mul_one d).symm)
    simp [ez] at hz
  obtain ⟨a, ha, ha'⟩ := SetLike.not_le_iff_exists.mp h
  have ha0 : a ≠ 0 := fun e ↦ ha' (e ▸ Ideal.zero_mem _)
  refine ⟨⟨⟨a, ha⟩, ha0⟩, ?_⟩
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp (hd ▸ Ideal.mem_map_of_mem g ha)
  have hbu : IsUnit b := by
    by_contra hbu
    exact ha' <| Ideal.mem_span_singleton_mul.mpr ⟨b, hbu, hb.symm⟩
  rw [hd, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
  change g a ∣ d
  simpa [hb] using (mul_dvd_mul_left d (hbu.dvd (a := (1 : R))))

variable (K : Type u) [Field K] [Algebra A K]

def ratio (a : Denominator I) (b : I) : K :=
  algebraMap A K b.val / algebraMap A K a.val

/-- A[I/a] inside K. We assume injectivity of A → K only where needed. -/
def chart (a : Denominator I) : Subalgebra A K :=
  Algebra.adjoin A (Set.range (ratio K a))

variable {K}

lemma map_denominator_ne_zero (hinj : Function.Injective (algebraMap A K)) (a : Denominator I) :
    algebraMap A K a.val ≠ 0 := by simpa using hinj.ne a.property

lemma ratio_mul (hinj : Function.Injective (algebraMap A K))
    (a : Denominator I) (b : I) :
    ∃ x : chart K a, x.val = ratio K a b ∧
      x * algebraMap A _ a.val = algebraMap A _ b.val :=
  ⟨⟨ratio K a b, Algebra.subset_adjoin ⟨b, rfl⟩⟩, rfl,
    Subtype.ext <| div_mul_cancel₀ _ (map_denominator_ne_zero hinj a)⟩

-- Ratios force uniqueness.
lemma chart_ext (hinj : Function.Injective (algebraMap A K)) (a : Denominator I)
    (φ : chart K a →ₐ[A] K) :
    φ = (chart K a).val := by
  apply AlgHom.ext_of_eq_adjoin (S := chart K a) (s := Set.range (ratio K a)) rfl
  rintro _ ⟨b, rfl⟩
  obtain ⟨x, hx, hx'⟩ := ratio_mul hinj a b
  have h (f : chart K a →ₐ[A] K) := congrArg f hx'
  simp only [map_mul, AlgHom.commutes] at h
  rw [← show x = ⟨ratio K a b, _⟩ from Subtype.ext hx]
  exact mul_right_cancel₀ (map_denominator_ne_zero hinj a)
    ((h φ).trans (h (chart K a).val).symm)

variable {R : Type u} [CommRing R] [Algebra A R]

lemma principal_of_lift (hinj : Function.Injective (algebraMap A K))
    (a : Denominator I) (φ : chart K a →ₐ[A] R) :
    (I.map (algebraMap A R)).IsPrincipal := by
  refine ⟨algebraMap A R a.val, le_antisymm (Ideal.map_le_iff_le_comap.mpr ?_)
    ((Ideal.span_singleton_le_iff_mem _).mpr <| Ideal.mem_map_of_mem _ a.val.property)⟩
  intro b hb
  obtain ⟨x, -, hx⟩ := ratio_mul hinj a ⟨b, hb⟩
  exact Ideal.mem_span_singleton'.mpr ⟨φ x, by simpa using congrArg φ hx⟩

lemma exists_lift (hinj : Function.Injective (algebraMap A K))
    (ι : R →ₐ[A] K) (hι : Function.Injective ι) (a : Denominator I)
    (h : I.map (algebraMap A R) ≤ Ideal.span {algebraMap A R a.val}) :
    Nonempty (chart K a →ₐ[A] R) := by
  suffices hle : chart K a ≤ ι.range from
    ⟨(AlgEquiv.ofInjective _ hι).symm.toAlgHom.comp (Subalgebra.inclusion hle)⟩
  apply Algebra.adjoin_le
  rintro _ ⟨b, rfl⟩
  obtain ⟨x, hx⟩ := Ideal.mem_span_singleton'.mp (h <| Ideal.mem_map_of_mem _ b.property)
  exact ⟨x, (eq_div_iff (map_denominator_ne_zero hinj a)).mpr (by simpa using congrArg ι hx)⟩

/-! ### Maps into a scheme covered by these charts -/

def specAlg (A R : Type u) [CommRing A] [CommRing R] [Algebra A R] :
    Spec (.of R) ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A R))

lemma dominant_spec_map {B : Type u} [CommRing B] (g : A →+* B)
    (hg : Function.Injective g) :
    IsDominant (Spec.map (CommRingCat.ofHom g)) :=
  ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical g).mpr (by
    rw [(RingHom.injective_iff_ker_eq_bot g).mp hg]
    exact bot_le)⟩

variable {Y : Scheme.{u}} {f : Y ⟶ Spec (.of A)}

section
variable {B : Type u} [CommRing B] [Algebra A B]
  (j : Spec (.of B) ⟶ Y) (hj : j ≫ f = specAlg A B)
include hj

lemma spec_over (φ : B →ₐ[A] R) :
    (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ j) ≫ f = specAlg A R := by
  rw [Category.assoc, hj, specAlg, specAlg, ← Spec.map_comp]
  refine congrArg Spec.map (ConcreteCategory.hom_ext _ _ ?_)
  exact φ.commutes

lemma spec_factor [IsOpenImmersion j] [IsLocalRing R] (g : Spec (.of R) ⟶ Y)
    (hg : g ≫ f = specAlg A R)
    (h : g (IsLocalRing.closedPoint R) ∈ Set.range j) :
    ∃ φ : B →ₐ[A] R, Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ j = g := by
  have hj' : Set.range g ⊆ Set.range j := by
    rintro _ ⟨x, rfl⟩
    exact ((IsLocalRing.specializes_closedPoint x).map g.continuous).mem_open
      j.opensRange.isOpen h
  let φ := Spec.preimage (IsOpenImmersion.lift j g hj')
  have hφ : Spec.map φ ≫ j = g := (congrArg (· ≫ j) (Spec.map_preimage _)).trans
    (IsOpenImmersion.lift_fac j g hj')
  have : CommRingCat.ofHom (algebraMap A B) ≫ φ = CommRingCat.ofHom (algebraMap A R) := by
    apply Spec.map_injective
    rw [Spec.map_comp]
    change Spec.map φ ≫ specAlg A B = specAlg A R
    rw [← hj, ← Category.assoc, hφ, hg]
  exact ⟨{ φ.hom with commutes' := fun a ↦ ConcreteCategory.congr_hom this a }, hφ⟩

end

-- For every ambient field we have our open immersions, and these cover.
-- We don't need an explicit description of overlaps: irreducibility and
-- separatedness do the work when proving uniqueness.
def HasCharts (I : Ideal A) (f : Y ⟶ Spec (.of A)) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra A K], Function.Injective (algebraMap A K) →
    ∃ j : ∀ a : Denominator I, Spec (.of (chart K a)) ⟶ Y,
      (∀ a, j a ≫ f = specAlg A _) ∧
      (∀ a, IsOpenImmersion (j a)) ∧
      ∀ y : Y, ∃ a, y ∈ Set.range (j a)

section
variable (hc : HasCharts I f)
include hc

lemma field_unique [PreirreducibleSpace Y]
    (hinj : Function.Injective (algebraMap A K))
    (g g' : Spec (.of K) ⟶ Y) (hg : g ≫ f = specAlg A K) (hg' : g' ≫ f = specAlg A K) :
    g = g' := by
  obtain ⟨j, hj, hop, hcov⟩ := hc K hinj
  obtain ⟨a, ha⟩ := hcov (g (IsLocalRing.closedPoint K))
  -- In the a-chart the first point can only be induced by A[I/a] ↪ K,
  -- so its image is the generic point.
  have hgdom : IsDominant g := by
    obtain ⟨φ, rfl⟩ := spec_factor _ (hj a) g hg ha
    have : IsDominant (j a) := ⟨(j a).opensRange.isOpen.dense (Set.range_nonempty _)⟩
    have : IsDominant (Spec.map (CommRingCat.ofHom φ.toRingHom)) :=
      dominant_spec_map _ (by rw [chart_ext hinj a φ]; exact Subtype.val_injective)
    infer_instance
  -- Thus the image meets any other chart.
  obtain ⟨b, hb'⟩ := hcov (g' (IsLocalRing.closedPoint K))
  obtain ⟨x, hb⟩ := g.denseRange.exists_mem_open (j b).opensRange.isOpen (Set.range_nonempty _)
  obtain rfl : x = IsLocalRing.closedPoint K := Subsingleton.elim _ _
  obtain ⟨φ, rfl⟩ := spec_factor _ (hj b) g hg hb
  obtain ⟨φ', rfl⟩ := spec_factor _ (hj b) g' hg' hb'
  rw [chart_ext hinj b φ, chart_ext hinj b φ']

variable [IsDomain R]

lemma unique [PreirreducibleSpace Y] [IsSeparated f]
    (hinj : Function.Injective (algebraMap A R)) (g g' : Spec (.of R) ⟶ Y)
    (hg : g ≫ f = specAlg A R) (hg' : g' ≫ f = specAlg A R) :
    g = g' := by
  have hR := IsFractionRing.injective R (FractionRing R)
  have : IsDominant (specAlg R (FractionRing R)) := dominant_spec_map _ hR
  -- By separatedness, reduce to field-valued points.
  apply ext_of_isDominant_of_isSeparated f (hg.trans hg'.symm) (specAlg R (FractionRing R))
  have hcomp : specAlg R (FractionRing R) ≫ specAlg A R = specAlg A (FractionRing R) := by
    unfold specAlg
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  exact field_unique hc
    (by rw [IsScalarTower.algebraMap_eq A R _]; exact hR.comp hinj) _ _
    (by rw [Category.assoc, hg, hcomp]) (by rw [Category.assoc, hg', hcomp])

lemma exists_iff [IsLocalRing R] (hi : I ≠ ⊥) (hinj : Function.Injective (algebraMap A R)) :
    (∃ g : Spec (.of R) ⟶ Y, g ≫ f = specAlg A R) ↔
      (I.map (algebraMap A R)).IsPrincipal := by
  have hR := IsFractionRing.injective R (FractionRing R)
  have hK : Function.Injective (algebraMap A (FractionRing R)) := by
    rw [IsScalarTower.algebraMap_eq A R _]
    exact hR.comp hinj
  -- Use charts inside Frac R throughout.
  obtain ⟨j, hj, hop, hcov⟩ := hc (FractionRing R) hK
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨a, ha⟩ := hcov (g (IsLocalRing.closedPoint R))
    obtain ⟨φ, -⟩ := spec_factor _ (hj a) g hg ha
    exact principal_of_lift hK a φ
  · rintro hp
    obtain ⟨a, ha⟩ := exists_image_generator hi _ hinj hp
    obtain ⟨φ⟩ := exists_lift hK (IsScalarTower.toAlgHom A R _) hR a ha
    exact ⟨_, spec_over _ (hj a) φ⟩

lemma dominant [IsDomain A] (hi : I ≠ ⊥) : IsDominant f := by
  obtain ⟨g, hg⟩ := (exists_iff hc hi (IsFractionRing.injective A (FractionRing A))).mpr
    (by infer_instance)
  have : IsDominant (g ≫ f) := hg ▸ dominant_spec_map _ (IsFractionRing.injective _ _)
  exact IsDominant.of_comp g f

lemma reduced [IsDomain A] : AlgebraicGeometry.IsReduced Y := by
  obtain ⟨j, -, hop, hcov⟩ := hc (FractionRing A) (IsFractionRing.injective _ _)
  have (y : Y) : IsReduced (Y.presheaf.stalk y) := by
    obtain ⟨a, x, rfl⟩ := hcov y
    exact isReduced_of_injective _
      (asIso <| (j a).stalkMap x).commRingCatIsoToRingEquiv.injective
  exact isReduced_of_isReduced_stalk _

lemma nonempty [IsDomain A] (hi : I ≠ ⊥) : Nonempty Y := by
  obtain ⟨j, -⟩ := hc (FractionRing A) (IsFractionRing.injective _ _)
  obtain ⟨a⟩ := exists_denominator hi
  exact Nonempty.map (j a) inferInstance

end

/-! ### The standard Rees charts inside a field -/

-- Embedding A[1/a] in K carries the coefficient fractions to the ratios b/a.
lemma exists_chart_immersion (hinj : Function.Injective (algebraMap A K)) (a : Denominator I) :
    ∃ j : Spec (.of (chart K a)) ⟶ affineBlowup I,
      j ≫ affineBlowupToSpec I = specAlg A _ ∧ IsOpenImmersion j ∧
      ∀ y : affineBlowup I, y ∈ Proj.basicOpen (reesGrade I) (reesGenerator I a.val) →
        y ∈ Set.range j := by
  have ha := map_denominator_ne_zero hinj a
  have hu (d : Submonoid.powers a.val.val) : IsUnit (algebraMap A K d.val) := by
    obtain ⟨_, n, rfl⟩ := d
    rw [map_pow]
    exact (isUnit_iff_ne_zero.mpr ha).pow n
  let f : Localization.Away a.val.val →ₐ[A] K :=
    IsLocalization.liftAlgHom (f := Algebra.ofId A K) hu
  have hf : Function.Injective f := by
    apply (IsLocalization.lift_injective_iff hu).mpr
    intro x y
    constructor
    · intro h
      exact (f.commutes x).symm.trans ((congrArg f h).trans (f.commutes y))
    · intro h
      rw [hinj h]
  have hr (b : I) : f (baseFraction a.val.val 1 b.val) = ratio K a b := by
    change (IsLocalization.lift hu) (baseFraction a.val.val 1 b.val) = _
    rw [baseFraction, Localization.mk_eq_mk', IsLocalization.lift_mk'_spec]
    change algebraMap A K b.val = algebraMap A K (a.val.val ^ 1) * ratio K a b
    rw [pow_one, ratio, mul_comm, div_mul_cancel₀ _ ha]
  have him : (blowupChartImage I a.val).map f = chart K a := by
    rw [blowupChartImage_eq_adjoin, ← Algebra.adjoin_image, ← Set.range_comp, chart]
    exact congrArg (fun g : I → K ↦ Algebra.adjoin A (Set.range g)) (funext hr)
  let F : blowupChart I a.val →+* chart K a :=
    (f.toRingHom.comp (blowupChartToLocalization I a.val)).codRestrict
      (chart K a).toSubring (fun x ↦ by rw [← him]; exact ⟨_, ⟨x, rfl⟩, rfl⟩)
  have hb : Function.Bijective F := by
    constructor
    · intro x y h
      exact blowupChartToLocalization_injective I a.val (hf (congrArg Subtype.val h))
    · rintro ⟨z, hz⟩
      rw [← him] at hz
      obtain ⟨_, ⟨x, rfl⟩, rfl⟩ := hz
      exact ⟨x, rfl⟩
  have hc (r : A) : F (blowupChartConstants I a.val r) = algebraMap A _ r := by
    apply Subtype.ext
    change f (blowupChartToLocalization I a.val (blowupChartConstants I a.val r)) = algebraMap A K r
    rw [blowupChartToLocalization_constants, f.commutes]
  have : IsIso (CommRingCat.ofHom F) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hb
  refine ⟨Spec.map (CommRingCat.ofHom F) ≫
    Proj.awayι (reesGrade I) _ (reesGenerator_mem I a.val) one_pos, ?_, inferInstance, ?_⟩
  · unfold specAlg
    rw [Category.assoc, affineBlowup_chart_structureMap, ← Spec.map_comp]
    exact congrArg Spec.map (ConcreteCategory.hom_ext _ _ hc)
  · intro y hy
    rw [← Proj.opensRange_awayι _ _ (reesGenerator_mem I a.val) one_pos] at hy
    obtain ⟨x, rfl⟩ := hy
    obtain ⟨x, rfl⟩ := (Spec.map (CommRingCat.ofHom F)).homeomorph.surjective x
    exact ⟨x, rfl⟩

lemma hasCharts (I : Ideal A) : HasCharts I (affineBlowupToSpec I) := by
  intro K _ _ hinj
  choose j hj hop hcov using exists_chart_immersion (I := I) hinj
  refine ⟨j, hj, hop, fun y ↦ ?_⟩
  obtain ⟨a, ha, hy⟩ := exists_nonzero_chart I y
  exact ⟨⟨a, ha⟩, hcov ⟨a, ha⟩ y hy⟩

/-! ### Integrality and properness -/

variable {B : Type u} [CommRing B] [Algebra A B]
  (ℬ : ℕ → Submodule A B) [GradedRing ℬ]

lemma irreducible_proj [IsDomain B] (h : Nonempty (Proj ℬ)) :
    IrreducibleSpace (Proj ℬ) := by
  change IrreducibleSpace (ProjectiveSpectrum ℬ)
  obtain ⟨p⟩ : Nonempty (ProjectiveSpectrum ℬ) := h
  let η : ProjectiveSpectrum ℬ :=
    ⟨⊥, by rw [HomogeneousIdeal.toIdeal_bot]; infer_instance,
      fun h ↦ p.not_irrelevant_le (h.trans bot_le)⟩
  have hη : closure {η} = ⊤ := eq_top_iff.mpr fun q _ ↦
    (ProjectiveSpectrum.le_iff_mem_closure _ _ _).mp
      ((ProjectiveSpectrum.as_ideal_le_as_ideal _ _ _).mp bot_le)
  rw [irreducibleSpace_def, ← hη]
  exact isIrreducible_singleton.closure

end Affine

/-- The blowup over an affine base, with its lifting property. -/
theorem affine_lifting_and_properness {A : Type u} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] (I : Ideal A) (hi : I ≠ ⊥) :
    AffineLiftCriterion I (affineBlowupToSpec I) ∧ IsIntegral (affineBlowup I) ∧
      IsDominant (affineBlowupToSpec I) ∧ IsProper (affineBlowupToSpec I) := by
  have hc := Affine.hasCharts I
  have hir : IrreducibleSpace (affineBlowup I) :=
    Affine.irreducible_proj _ (Affine.nonempty hc hi)
  refine ⟨?_, (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr
    ⟨hir, Affine.reduced hc⟩, Affine.dominant hc hi, inferInstance⟩
  intro R _ _ _ g hg
  let := g.toAlgebra
  exact ⟨Affine.exists_iff hc hi hg, fun {_ _} ↦ Affine.unique hc hg _ _⟩

end OAI.AlgebraicGeometry.Blowup
end
-- <<< OAI.AlgebraicGeometry.Blowup.AffineLift

-- >>> OAI.AlgebraicGeometry.Blowup.Gluing
section
open AlgebraicGeometry CategoryTheory Limits
/-!
# Gluing proper models by a lifting criterion

A `LiftingModel` is a proper dominant morphism from an integral scheme.
Each dominant point with values in a local domain lifts at most once,
and a prescribed condition characterizes which points lift.

* `LiftingModel.exists_iso` compares any two models of the same condition.
* `LiftingModel.restrict` restricts a model to a dense open.
* `LiftingModel.glue_affine` constructs a model over an integral base from
  models over its nonempty affine opens.

We construct the comparison maps on stalks, spread them out to open
neighborhoods and glue them by uniqueness.
-/

section

universe u

namespace OAI.AlgebraicGeometry.Blowup


variable {X Y T : Scheme.{u}}

/-- A predicate on points with values in rings. -/
abbrev LiftCondition (X : Scheme.{u}) := ∀ R : CommRingCat, (Spec R ⟶ X) → Prop

/-- Restrict a point predicate along a morphism. -/
def LiftCondition.restrict (P : LiftCondition X) (i : T ⟶ X) : LiftCondition T :=
  fun R g => P R (g ≫ i)

/-- A proper integral model characterized by lifts of dominant points with values in local domains. -/
structure LiftingModel (P : LiftCondition X) (f : Y ⟶ X) : Prop where
  integral : IsIntegral Y
  dominant : IsDominant f
  proper : IsProper f
  lifts {R : CommRingCat} [IsDomain R] [IsLocalRing R]
    (g : Spec R ⟶ X) [IsDominant g] : UniqueLiftWhen f g (P R g)

lemma dominant_of_open (i : T ⟶ X) [IsOpenImmersion i]
    [PreirreducibleSpace X] [Nonempty T] : IsDominant i :=
  ⟨i.opensRange.isOpen.dense (Set.range_nonempty _)⟩

lemma dominant_fromSpecStalk [IrreducibleSpace T] (t : T) : IsDominant (T.fromSpecStalk t) := by
  rw [isDominant_iff, DenseRange, Scheme.range_fromSpecStalk]
  intro x
  exact (genericPoint_specializes x).mem_closed isClosed_closure
    (subset_closure (genericPoint_specializes t))

namespace LiftingModel

variable {P : LiftCondition X} {f : Y ⟶ X}

/-- Lifts of dominant maps are unique on integral test schemes. -/
lemma lift_unique (h : LiftingModel P f) [IsIntegral T] (g : T ⟶ X) [IsDominant g]
    {a b : T ⟶ Y} (ha : a ≫ f = g) (hb : b ≫ f = g) : a = b := by
  let t := genericPoint T
  have := dominant_fromSpecStalk t
  have := h.proper
  refine ext_of_isDominant_of_isSeparated f (ha.trans hb.symm) (T.fromSpecStalk t) ?_
  exact (h.lifts (T.fromSpecStalk t ≫ g)).unique
    (by rw [Category.assoc, ha]) (by rw [Category.assoc, hb])

private lemma lift_unique_open (h : LiftingModel P f) [IsIntegral T] (g : T ⟶ X)
    [IsDominant g] {U : Scheme.{u}} (i : U ⟶ T) [IsOpenImmersion i]
    {a b : U ⟶ Y} (ha : a ≫ f = i ≫ g) (hb : b ≫ f = i ≫ g) : a = b := by
  cases isEmpty_or_nonempty U with
  | inl _ => exact isInitialOfIsEmpty.hom_ext _ _
  | inr _ =>
    have := isIntegral_of_isOpenImmersion i
    have := dominant_of_open i
    exact h.lift_unique (i ≫ g) ha hb

/-- A dominant map from an integral scheme lifts if the predicate holds
on all stalks. -/
lemma exists_lift (h : LiftingModel P f) [IsIntegral T] (g : T ⟶ X) [IsDominant g]
    (hg : ∀ t : T, P _ (T.fromSpecStalk t ≫ g)) :
    ∃ a : T ⟶ Y, a ≫ f = g := by
  have localLift (t : T) :
      ∃ U : T.Opens, t ∈ U ∧ ∃ a : U.toScheme ⟶ Y, a ≫ f = U.ι ≫ g := by
    have := dominant_fromSpecStalk t
    have := h.proper
    obtain ⟨φ, hφ⟩ := (h.lifts _).exists_iff.mpr (hg t)
    obtain ⟨U, ht, a, -, ha⟩ := spread_out_of_isGermInjective' g f φ hφ
    exact ⟨U, ht, a, ha⟩
  choose U hU a ha using localLift
  let 𝒰 := T.openCoverOfIsOpenCover U (by
    refine top_unique fun t _ => ?_
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨t, hU t⟩)
  obtain ⟨a, ha⟩ : ∃ a : ∀ i, 𝒰.X i ⟶ Y, ∀ i, a i ≫ f = 𝒰.f i ≫ g :=
    ⟨a, ha⟩
  have compatible (i j : 𝒰.I₀) :
      pullback.fst (𝒰.f i) (𝒰.f j) ≫ a i = pullback.snd (𝒰.f i) (𝒰.f j) ≫ a j := by
    apply h.lift_unique_open g (pullback.fst _ _ ≫ 𝒰.f i)
    · rw [Category.assoc, ha, Category.assoc]
    · rw [Category.assoc, ha, pullback.condition, Category.assoc]
  refine ⟨𝒰.glueMorphisms a compatible, 𝒰.hom_ext _ _ fun i => ?_⟩
  rw [← Category.assoc, 𝒰.ι_glueMorphisms, ha]

private lemma exists_hom {g : T ⟶ X} (hg : LiftingModel P g) (hf : LiftingModel P f) :
    ∃ a : T ⟶ Y, a ≫ f = g := by
  have := hg.integral
  have := hg.dominant
  apply hf.exists_lift
  intro t
  have := dominant_fromSpecStalk t
  exact (hg.lifts _).exists_iff.mp ⟨T.fromSpecStalk t, rfl⟩

/-- Models are unique up to isomorphism (the isomorphism is unique too,
by `lift_unique`). -/
lemma exists_iso {g : T ⟶ X} (hg : LiftingModel P g) (hf : LiftingModel P f) :
    ∃ e : T ≅ Y, e.hom ≫ f = g := by
  obtain ⟨a, ha⟩ := hg.exists_hom hf
  obtain ⟨b, hb⟩ := hf.exists_hom hg
  have := hg.integral
  have := hg.dominant
  have := hf.integral
  have := hf.dominant
  refine ⟨⟨a, b, ?_, ?_⟩, ha⟩
  · exact hg.lift_unique g (by rw [Category.assoc, hb, ha]) (Category.id_comp g)
  · exact hf.lift_unique f (by rw [Category.assoc, ha, hb]) (Category.id_comp f)

private lemma liftIff_pullback {V W : Scheme.{u}}
    {i : V ⟶ X} {j : W ⟶ Y} {f' : W ⟶ V} (sq : IsPullback j f' f i)
    (g : T ⟶ V) (p : Prop) :
    UniqueLiftWhen f' g p ↔ UniqueLiftWhen f (g ≫ i) p := by
  have push a (ha : a ≫ f' = g) : (a ≫ j) ≫ f = g ≫ i := by
    rw [Category.assoc, sq.w, ← Category.assoc, ha]
  have hex : (∃ a, a ≫ f' = g) ↔ ∃ b, b ≫ f = g ≫ i :=
    ⟨fun ⟨a, ha⟩ => ⟨_, push a ha⟩, fun ⟨b, hb⟩ => ⟨_, sq.lift_snd b g hb⟩⟩
  constructor
  · intro h
    refine ⟨hex.symm.trans h.exists_iff, ?_⟩
    intro a b ha hb
    obtain ⟨a', rfl, ha'⟩ := sq.exists_lift a g ha
    obtain ⟨b', rfl, hb'⟩ := sq.exists_lift b g hb
    rw [h.unique ha' hb']
  · intro h
    refine ⟨hex.trans h.exists_iff, ?_⟩
    intro a b ha hb
    exact sq.hom_ext (h.unique (push a ha) (push b hb)) (ha.trans hb.symm)

section Restrict

variable {V W : Scheme.{u}} {i : V ⟶ X} [IsOpenImmersion i] [IsDominant i]
  {j : W ⟶ Y} {f' : W ⟶ V}

/-- The restriction of a model to a dense open is a model. -/
lemma restrict (h : LiftingModel P f) (sq : IsPullback j f' f i) :
    LiftingModel (P.restrict i) f' := by
  have := h.integral
  have : IsOpenImmersion j := MorphismProperty.of_isPullback sq.flip inferInstance
  have hd : IsDominant f' := IsZariskiLocalAtTarget.of_isPullback sq h.dominant
  have : Nonempty X := ⟨f (genericPoint Y)⟩
  have : Nonempty V := i.denseRange.nonempty
  have : Nonempty W := f'.denseRange.nonempty
  refine ⟨isIntegral_of_isOpenImmersion j, hd, ?_, ?_⟩
  · exact IsZariskiLocalAtTarget.of_isPullback sq h.proper
  · intro R _ _ g _
    exact (liftIff_pullback sq g _).mpr (h.lifts _)

/-- Cartesian comparison map to the global model. -/
lemma exists_isPullback (h : LiftingModel P f) (h' : LiftingModel (P.restrict i) f') :
    ∃ j : W ⟶ Y, IsPullback j f' f i := by
  obtain ⟨e, he⟩ := h'.exists_iso (h.restrict (IsPullback.of_hasPullback f i))
  refine ⟨e.hom ≫ pullback.fst f i, IsPullback.of_iso_pullback ?_ e rfl he⟩
  exact ⟨by rw [Category.assoc, pullback.condition, ← Category.assoc, he]⟩

end Restrict

private lemma integral_cover (𝒰 : Y.OpenCover) (h : ∀ i, IsIntegral (𝒰.X i))
    (y : Y) (hy : ∀ i, y ∈ (𝒰.f i).opensRange) : IsIntegral Y := by
  rw [isIntegral_iff_irreducibleSpace_and_isReduced]
  refine ⟨?_, IsReduced.of_openCover Y 𝒰⟩
  suffices PreirreducibleSpace Y from .mk ⟨y⟩
  refine PreirreducibleSpace.of_isOpenCover ?_ 𝒰.iSup_opensRange ?_
  · intro i j _ hd
    have hmem : y ∈ (𝒰.f i).opensRange ⊓ (𝒰.f j).opensRange := ⟨hy i, hy j⟩
    rw [hd.eq_bot] at hmem
    exact hmem
  · intro i
    have : Nonempty (𝒰.f i).opensRange.toScheme := ⟨⟨y, hy i⟩⟩
    have := isIntegral_of_isOpenImmersion (𝒰.f i).isoOpensRange.inv
    exact inferInstanceAs (PreirreducibleSpace (𝒰.f i).opensRange.toScheme)

lemma factor_local {R : CommRingCat} [IsLocalRing R] (g : Spec R ⟶ X)
    (i : T ⟶ X) [IsOpenImmersion i]
    (hi : g (IsLocalRing.closedPoint R) ∈ i.opensRange) :
    ∃ g' : Spec R ⟶ T, g' ≫ i = g := by
  refine ⟨_, IsOpenImmersion.lift_fac _ _ ?_⟩
  rintro _ ⟨x, rfl⟩
  have h : x ⤳ IsLocalRing.closedPoint R := IsLocalRing.specializes_closedPoint x
  exact (h.map g.continuous).mem_open i.opensRange.isOpen hi

/-- Being a model can be checked on an open cover. -/
lemma of_openCover [IsIntegral X] (𝒰 : X.OpenCover)
    (h : ∀ i, LiftingModel (P.restrict (𝒰.f i)) (pullback.snd f (𝒰.f i))) :
    LiftingModel P f := by
  have hd : IsDominant f := IsZariskiLocalAtTarget.of_openCover 𝒰 fun i => (h i).dominant
  have hp : IsProper f := IsZariskiLocalAtTarget.of_openCover 𝒰 fun i => (h i).proper
  refine ⟨?_, hd, hp, ?_⟩
  · have := surjective_of_isDominant_of_isClosed_range f f.isClosedMap.isClosed_range
    obtain ⟨y, hy⟩ := f.surjective (genericPoint X)
    refine integral_cover (𝒰.pullback₁ f) (fun i => (h i).integral) y fun i => ?_
    change y ∈ Set.range (pullback.fst f (𝒰.f i))
    rw [Scheme.Pullback.range_fst, Set.mem_preimage, hy]
    have := (h i).integral
    have : IsOpenImmersion (𝒰.f i) := 𝒰.map_prop i
    let z := pullback.snd f (𝒰.f i) (genericPoint _)
    exact (genericPoint_specializes (𝒰.f i z)).mem_open (𝒰.f i).opensRange.isOpen ⟨z, rfl⟩
  · intro R _ _ g hg
    obtain ⟨i, hi⟩ := 𝒰.exists_eq (g (IsLocalRing.closedPoint R))
    obtain ⟨g', rfl⟩ := factor_local g (𝒰.f i) hi
    have := IsDominant.of_comp_of_isOpenImmersion g' (𝒰.f i)
    exact (liftIff_pullback (.of_hasPullback _ _) g' _).mp ((h i).lifts g')

private lemma transport (h : LiftingModel P f) {g : T ⟶ X} (a : T ⟶ Y) (haIso : IsIso a)
    (ha : a ≫ f = g) : LiftingModel P g := by
  have sq : IsPullback a g f (𝟙 X) :=
    .of_horiz_isIso ⟨by rw [ha, Category.comp_id]⟩
  have hP : P.restrict (𝟙 X) = P := by
    funext R g
    exact congrArg (P R) (Category.comp_id g)
  exact hP ▸ h.restrict sq

/-- Any locally directed gluing data consisting of local models yields
a global model. -/
private lemma of_gluing [IsIntegral X] (𝒰 : X.OpenCover)
    [Category 𝒰.I₀] [𝒰.LocallyDirected] [Small.{u} 𝒰.I₀] [Quiver.IsThin 𝒰.I₀]
    (d : 𝒰.RelativeGluingData)
    (h : ∀ i, LiftingModel (P.restrict (𝒰.f i)) (d.natTrans.app i)) :
    LiftingModel P d.toBase := by
  refine of_openCover 𝒰 fun i => ?_
  have sq := (d.isPullback_natTrans_ι_toBase i).flip
  exact (h i).transport sq.isoPullback.inv sq.isoPullback.isIso_inv sq.isoPullback_inv_snd

/-- Existence of models can be checked on a locally directed dense open cover. -/
lemma glue [IsIntegral X] (𝒰 : X.OpenCover)
    [Category 𝒰.I₀] [𝒰.LocallyDirected] [Small.{u} 𝒰.I₀] [Quiver.IsThin 𝒰.I₀]
    (h : ∀ i, ∃ (Y : Scheme.{u}) (f : Y ⟶ 𝒰.X i), LiftingModel (P.restrict (𝒰.f i)) f) :
    ∃ (Y : Scheme.{u}) (f : Y ⟶ X), LiftingModel P f := by
  choose Y f hf using h
  have hint i := (hf i).integral
  have hdom i := (hf i).dominant
  have transDom (i j) (a : i ⟶ j) : IsDominant (𝒰.trans a) := by
    have : Nonempty (𝒰.X i) := ⟨f i (genericPoint _)⟩
    have : IsDominant (𝒰.trans a ≫ 𝒰.f j) := by
      rw [𝒰.trans_map]
      exact dominant_of_open _
    exact IsDominant.of_comp_of_isOpenImmersion _ (𝒰.f j)
  -- Obtain Cartesian transition maps.
  have hex (i j) (a : i ⟶ j) :
      ∃ b, IsPullback b (f i) (f j) (𝒰.trans a) := by
    have eq : (P.restrict (𝒰.f j)).restrict (𝒰.trans a) = P.restrict (𝒰.f i) := by
      funext R g
      change P R ((g ≫ _) ≫ _) = P R _
      rw [Category.assoc, 𝒰.trans_map]
    exact (hf j).exists_isPullback (by rw [eq]; exact hf i)
  choose b hb using hex
  -- Identities and composition follow by uniqueness.
  let F : 𝒰.I₀ ⥤ Scheme.{u} := {
    obj := Y
    map := fun {i j} a => b i j a
    map_id i := by
      apply (hf i).lift_unique _ (hb i i _).w
      rw [Category.id_comp, 𝒰.trans_id, Category.comp_id]
    map_comp {i j k} a a' := by
      apply (hf k).lift_unique _ (hb i k _).w
      rw [𝒰.trans_comp]
      exact ((hb i j a).paste_horiz (hb j k a')).w
  }
  let d : 𝒰.RelativeGluingData := {
    functor := F
    natTrans := {
      app := f
      naturality i j a := (hb i j a).w
    }
    equifibered := fun {i j} a => hb i j a
  }
  exact ⟨_, _, of_gluing 𝒰 d hf⟩

/-- Existence can be checked on all nonempty affine opens. -/
lemma glue_affine [IsIntegral X]
    (h : ∀ U : X.affineOpens, (U.val : Set X).Nonempty →
      ∃ (Y : Scheme.{u}) (f : Y ⟶ Spec Γ(X, U)),
        LiftingModel (P.restrict (IsAffineOpen.fromSpec U.property)) f) :
    ∃ (Y : Scheme.{u}) (f : Y ⟶ X), LiftingModel P f := by
  have basis := X.isBasis_affineOpens
  rw [TopologicalSpace.Opens.isBasis_iff_nbhd] at basis
  -- As in mathlib directedAffineCover, but omit empty opens and use fromSpec.
  let 𝒰 : X.OpenCover := {
    I₀ := {U : X.affineOpens // (U.val : Set X).Nonempty}
    X i := Spec Γ(X, i.val)
    f i := IsAffineOpen.fromSpec i.val.property
    mem₀ := by
      rw [Scheme.presieve₀_mem_precoverage_iff]
      refine ⟨fun x => ?_, fun i => IsAffineOpen.isOpenImmersion_fromSpec i.val.property⟩
      obtain ⟨U, hU, hx, -⟩ := basis (TopologicalSpace.Opens.mem_top x)
      refine ⟨⟨⟨U, hU⟩, x, hx⟩, ?_⟩
      exact (IsAffineOpen.range_fromSpec hU).ge hx
  }
  have (i : 𝒰.I₀) : IsOpenImmersion (𝒰.f i) := 𝒰.map_prop i
  let : Preorder 𝒰.I₀ := Preorder.lift (fun i => (𝒰.f i).opensRange)
  let : 𝒰.LocallyDirected := .ofIsBasisOpensRange (fun {_ _} => Iff.rfl) (by
    rw [TopologicalSpace.Opens.isBasis_iff_nbhd]
    intro V x hx
    obtain ⟨U, hU, hxU, hUV⟩ := basis hx
    exact ⟨U, ⟨⟨⟨U, hU⟩, x, hxU⟩, IsAffineOpen.opensRange_fromSpec hU⟩, hxU, hUV⟩)
  exact glue 𝒰 fun i => h i.val i.property

end LiftingModel

end OAI.AlgebraicGeometry.Blowup
end
-- <<< OAI.AlgebraicGeometry.Blowup.Gluing

-- >>> OAI.AlgebraicGeometry.Blowup.Existence
section
open AlgebraicGeometry CategoryTheory Limits
/-!
# Gluing affine blowups

Use `LiftingModel` with the predicate 'the extended ideal is principal'. Affine
blowups supply local models. By uniqueness of models the glued morphism
restricts to the blowup on every nonempty affine open.
-/

universe u

namespace OAI.AlgebraicGeometry.Blowup


variable {X Y : Scheme.{u}} {I : X.IdealSheafData} {f : Y ⟶ X}

-- Abbreviation to emphasize which affine open.
private noncomputable abbrev chartInclusion (U : X.affineOpens) : Spec Γ(X, U) ⟶ X :=
  IsAffineOpen.fromSpec U.property

local instance (U : X.affineOpens) : IsOpenImmersion (chartInclusion U) :=
  U.property.isOpenImmersion_fromSpec

/-- Principality test via some affine open. We show independence of this
choice in `principalPullback_iff` by passing to a common smaller affine open; we only need
this for local test rings. -/
private def principalPullback (I : X.IdealSheafData) : LiftCondition X := fun R g =>
  ∃ (U : X.affineOpens) (φ : Γ(X, U) ⟶ R),
    Spec.map φ ≫ chartInclusion U = g ∧ ((I.ideal U).map φ.hom).IsPrincipal

section Local

variable {R : CommRingCat}

private lemma agree {U V : X.affineOpens} (h : U ≤ V)
    (φ : Γ(X, U) ⟶ R) (ψ : Γ(X, V) ⟶ R)
    (eq : Spec.map φ ≫ chartInclusion U = Spec.map ψ ≫ chartInclusion V) :
    (I.ideal U).map φ.hom = (I.ideal V).map ψ.hom := by
  let r : Γ(X, V) ⟶ Γ(X, U) := X.presheaf.map (homOfLE h).op
  have : r ≫ φ = ψ := by
    apply Spec.map_injective
    have e : Spec.map r ≫ chartInclusion V = chartInclusion U := IsAffineOpen.map_fromSpec ..
    rw [← cancel_mono (chartInclusion V), Spec.map_comp, Category.assoc, e, eq]
  rw [← I.map_ideal h, Ideal.map_map, ← this]
  rfl

variable [IsLocalRing R]

private lemma factor (g : Spec R ⟶ X) (V : X.Opens)
    (hV : g (IsLocalRing.closedPoint R) ∈ V) :
    ∃ (U : X.affineOpens) (φ : Γ(X, U) ⟶ R),
      U.val ≤ V ∧ Spec.map φ ≫ chartInclusion U = g := by
  obtain ⟨U, hU, hx, hUV⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hV
  change IsAffineOpen U at hU
  obtain ⟨g', hg'⟩ := LiftingModel.factor_local g (IsAffineOpen.fromSpec hU)
    (by rw [IsAffineOpen.opensRange_fromSpec]; exact hx)
  exact ⟨⟨U, hU⟩, Spec.preimage g', hUV, by rw [Spec.map_preimage]; exact hg'⟩

private lemma lands (U : X.affineOpens) (φ : Γ(X, U) ⟶ R) :
    (Spec.map φ ≫ chartInclusion U) (IsLocalRing.closedPoint R) ∈ U.val := by
  have : (Spec.map φ ≫ chartInclusion U) (IsLocalRing.closedPoint R) ∈ (chartInclusion U).opensRange :=
    ⟨Spec.map φ (IsLocalRing.closedPoint R), rfl⟩
  have hr : (chartInclusion U).opensRange = U.val := IsAffineOpen.opensRange_fromSpec _
  rw [hr] at this
  exact this

private lemma principalPullback_iff (U : X.affineOpens) (φ : Γ(X, U) ⟶ R) :
    principalPullback I R (Spec.map φ ≫ chartInclusion U) ↔ ((I.ideal U).map φ.hom).IsPrincipal := by
  refine ⟨?_, fun h => ⟨U, φ, rfl, h⟩⟩
  rintro ⟨V, ψ, eq, hp⟩
  obtain ⟨W, χ, hW, e⟩ := factor (Spec.map φ ≫ chartInclusion U) (U.val ⊓ V.val)
    ⟨lands .., eq ▸ lands V ψ⟩
  rw [← agree (le_inf_iff.mp hW).1 χ φ e, agree (le_inf_iff.mp hW).2 χ ψ (e.trans eq.symm)]
  exact hp

private lemma principalPullback_of_mem (g : Spec R ⟶ X)
    (h : g (IsLocalRing.closedPoint R) ∈ I.support.compl) : principalPullback I R g := by
  obtain ⟨U, φ, hU, eq⟩ := factor g _ h
  have he : I.ideal U = ⊤ := by
    apply PrimeSpectrum.zeroLocus_empty_iff_eq_top.mp
    refine (Set.image_eq_empty (f := chartInclusion U)).mp ?_
    refine ((IsAffineOpen.fromSpec_image_zeroLocus U.property _).trans
      (I.coe_support_inter U).symm).trans ?_
    exact Set.eq_empty_iff_forall_notMem.mpr fun x hx => hU hx.2 hx.1
  refine ⟨U, φ, eq, ?_⟩
  rw [he, Ideal.map_top]
  infer_instance

end Local

private lemma dominant_spec_iff {A B : CommRingCat} [IsDomain A] (φ : A ⟶ B) :
    IsDominant (Spec.map φ) ↔ Function.Injective φ.hom := by
  rw [isDominant_iff]
  change DenseRange (PrimeSpectrum.comap φ.hom) ↔ _
  rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical, nilradical_eq_zero,
    nonpos_iff_eq_zero, RingHom.injective_iff_ker_eq_bot]
  rfl

variable [IsIntegral X]

private lemma dense_compl (hI : I ≠ ⊥) : Dense (I.support.compl : Set X) := by
  have hs : I.support ≠ ⊤ := mt Scheme.IdealSheafData.support_eq_top_iff.mp hI
  have hs' : (I.support : Set X) ≠ Set.univ := fun h => hs (SetLike.ext' h)
  exact I.support.compl.isOpen.dense (Set.nonempty_compl.mpr hs')

private lemma ideal_ne (hI : I ≠ ⊥) (U : X.affineOpens) (hU : (U.val : Set X).Nonempty) :
    I.ideal U ≠ ⊥ := by
  obtain ⟨x, hxU, hx⟩ := (dense_compl hI).inter_open_nonempty U.val U.val.isOpen hU
  intro he
  apply hx
  apply (Scheme.IdealSheafData.mem_support_iff_of_mem hxU).mpr
  simp [he]

private lemma dominant_chartInclusion (U : X.affineOpens) (hU : (U.val : Set X).Nonempty) :
    IsDominant (chartInclusion U) := by
  rw [isDominant_iff, DenseRange]
  have hr : Set.range (chartInclusion U) = (U.val : Set X) := IsAffineOpen.range_fromSpec _
  rw [hr]
  exact U.val.isOpen.dense hU

/-- Each affine blowup is indeed a model. -/
private lemma affine_model [IsLocallyNoetherian X]
    (hI : I ≠ ⊥) (U : X.affineOpens) (hU : (U.val : Set X).Nonempty) :
    LiftingModel ((principalPullback I).restrict (chartInclusion U)) (affineBlowupToSpec (I.ideal U)) := by
  have : Nonempty U.val := hU.to_subtype
  have : IsDomain Γ(X, U) := IsIntegral.component_integral U.val
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian U
  obtain ⟨up, hint, hd, hp⟩ := affine_lifting_and_properness _ (ideal_ne hI U hU)
  refine ⟨hint, hd, hp, ?_⟩
  intro R _ _ g hg
  obtain ⟨φ, rfl⟩ : ∃ φ, Spec.map φ = g := ⟨_, Spec.map_preimage g⟩
  change UniqueLiftWhen _ _ (principalPullback I R (Spec.map φ ≫ chartInclusion U))
  rw [principalPullback_iff]
  exact up φ.hom ((dominant_spec_iff φ).mp hg)

private lemma localLiftCriterion (h : LiftingModel (principalPullback I) f) : LocalLiftCriterion I f := by
  intro U hU R _ _ _ g hg
  have : Nonempty U.val := hU.to_subtype
  have : IsDomain Γ(X, U) := IsIntegral.component_integral U.val
  let φ := CommRingCat.ofHom g
  have : IsDominant (Spec.map φ) := (dominant_spec_iff φ).mpr hg
  have := dominant_chartInclusion U hU
  have hl := h.lifts (Spec.map φ ≫ chartInclusion U)
  rw [principalPullback_iff] at hl
  exact hl

/-- Off the center, compare with the identity model. -/
private lemma iso_away (hI : I ≠ ⊥) (h : LiftingModel (principalPullback I) f) :
    IsIso (f ∣_ I.support.compl) := by
  let V : X.Opens := I.support.compl
  have : Nonempty V.toScheme := (dense_compl hI).nonempty.to_subtype
  have := dominant_of_open V.ι
  have m : LiftingModel ((principalPullback I).restrict V.ι) (𝟙 V.toScheme) := by
    refine ⟨isIntegral_of_isOpenImmersion V.ι, inferInstance, inferInstance, ?_⟩
    intro R _ _ g _
    refine ⟨⟨fun _ => ?_, fun _ => ⟨g, Category.comp_id g⟩⟩,
      fun ha hb => (cancel_mono _).mp (ha.trans hb.symm)⟩
    apply principalPullback_of_mem
    exact (g _).property
  obtain ⟨e, he⟩ := (h.restrict (isPullback_morphismRestrict f V).flip).exists_iso m
  rw [Category.comp_id] at he
  change IsIso (f ∣_ V)
  rw [← he]
  infer_instance

/-- A nonzero ideal on an integral locally noetherian scheme has a proper
blowup satisfying the local lifting criterion. -/
theorem exists_blowup [IsLocallyNoetherian X] (I : X.IdealSheafData) (hI : I ≠ ⊥) :
    ∃ (Y : Scheme.{u}) (f : Y ⟶ X), IsProperModel I f := by
  obtain ⟨Y, f, h⟩ := LiftingModel.glue_affine fun U hU => ⟨_, _, affine_model hI U hU⟩
  have := h.integral
  have := h.dominant
  refine ⟨Y, f, ?_, localLiftCriterion h, h.integral, h.dominant, h.proper,
    dense_compl hI, ?_, iso_away hI h⟩
  · intro U hU
    have := dominant_chartInclusion U hU
    have : IsOpenImmersion U.property.fromSpec := U.property.isOpenImmersion_fromSpec
    exact h.exists_isPullback (affine_model hI U hU)
  · apply (f ⁻¹ᵁ I.support.compl).isOpen.dense
    exact f.denseRange.exists_mem_open I.support.compl.isOpen (dense_compl hI).nonempty

end OAI.AlgebraicGeometry.Blowup
end
-- <<< OAI.AlgebraicGeometry.Blowup.Existence

-- >>> OAI.AlgebraicGeometry.IdealSheaf.Stalk
section
open AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.IdealSheafData
/-!
# Stalks of ideals

For `I : X.IdealSheafData`, `stalk I x` is the extension of I evaluated on any affine
neighborhood of x. It detects support.
-/

section

universe u

open CategoryTheory TopologicalSpace


namespace OAI.AlgebraicGeometry.IdealSheaf

variable {X : Scheme.{u}}

lemma exists_mem_affineOpens (x : X) : ∃ U : X.affineOpens, x ∈ U.1 := by
  obtain ⟨_, ⟨U, hu, rfl⟩, hx, _⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  exact ⟨⟨U, hu⟩, hx⟩

variable (I J : X.IdealSheafData)

/-- The stalk of a quasi-coherent ideal is the extension from any affine neighborhood.
Independence of the neighborhood is proved in `stalk_eq`. -/
noncomputable def stalk (x : X) : Ideal (X.presheaf.stalk x) :=
  have h : ∃ U : X.affineOpens, x ∈ U.1 := by
    obtain ⟨_, ⟨U, hu, rfl⟩, hx, _⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    exact ⟨⟨U, hu⟩, hx⟩
  (I.ideal h.choose).map (X.presheaf.germ _ x h.choose_spec).hom

lemma stalk_eq {x : X} {U : X.affineOpens} (hx : x ∈ U.1) :
    stalk I x = (I.ideal U).map (X.presheaf.germ _ x hx).hom := by
  let V := (exists_mem_affineOpens x).choose
  have hxV : x ∈ V.1 := (exists_mem_affineOpens x).choose_spec
  obtain ⟨_, ⟨W₀, hw, rfl⟩, hxW, hW⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open
      (show x ∈ (U.1 ⊓ V.1 : X.Opens) from ⟨hx, hxV⟩)
      (U.1 ⊓ V.1).isOpen
  let W : X.affineOpens := ⟨W₀, hw⟩
  have eqn {Z : X.affineOpens} (hz : W ≤ Z) :
      (I.ideal W).map (X.presheaf.germ _ x hxW).hom =
        (I.ideal Z).map (X.presheaf.germ _ x (hz hxW)).hom := by
    rw [← I.map_ideal hz, Ideal.map_map, ← CommRingCat.hom_comp]
    erw [X.presheaf.germ_res]
  have hwu : W ≤ U := fun _ h ↦ (hW h).1
  have hwv : W ≤ V := fun _ h ↦ (hW h).2
  exact (eqn hwv).symm.trans (eqn hwu)

lemma stalk_mul (x : X) : stalk (I * J) x = stalk I x * stalk J x := by
  obtain ⟨U, hx⟩ := exists_mem_affineOpens x
  rw [stalk_eq _ hx, stalk_eq _ hx, stalk_eq _ hx, ideal_mul, Pi.mul_apply, Ideal.map_mul]

lemma stalk_one (x : X) : stalk (1 : X.IdealSheafData) x = 1 := by
  obtain ⟨U, hx⟩ := exists_mem_affineOpens x
  rw [stalk_eq _ hx]
  simp [Ideal.map_top]

lemma stalk_pow (n : ℕ) (x : X) : stalk (I ^ n) x = stalk I x ^ n := by
  induction n with
  | zero => rw [pow_zero, stalk_one, pow_zero]
  | succ n ih => rw [pow_succ, pow_succ, stalk_mul, ih]

lemma stalk_prod {ι : Type*} (t : Finset ι) (f : ι → X.IdealSheafData) (x : X) :
    stalk (∏ i ∈ t, f i) x = ∏ i ∈ t, stalk (f i) x := by
  classical
  induction t using Finset.induction with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, stalk_one]
  | @insert i s hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, stalk_mul, ih]

lemma mem_support_iff_stalk (x : X) : x ∈ I.support ↔ stalk I x ≠ ⊤ := by
  obtain ⟨U, hx⟩ := exists_mem_affineOpens x
  have h : stalk I x ≠ ⊤ ↔ stalk I x ≤ IsLocalRing.maximalIdeal _ :=
    ⟨IsLocalRing.le_maximalIdeal, fun h ↦ ne_top_of_le_ne_top
      (IsLocalRing.maximalIdeal.isMaximal _).ne_top h⟩
  rw [h, stalk_eq I hx, Ideal.map_le_iff_le_comap, mem_support_iff_of_mem hx, X.mem_zeroLocus_iff]
  simp_rw [X.mem_basicOpen _ _ hx]
  exact ⟨fun h _ ha ↦ h _ ha, fun h _ ha ↦ h ha⟩

lemma stalk_eq_top_iff (x : X) : stalk I x = ⊤ ↔ x ∉ I.support := by
  rw [mem_support_iff_stalk I, not_ne_iff]

lemma mem_support_iff_map_stalk {Y : Scheme.{u}} (f : Y ⟶ X) (y : Y) :
    f y ∈ I.support ↔ (stalk I (f y)).map (f.stalkMap y).hom ≠ ⊤ := by
  rw [mem_support_iff_stalk I]
  refine ⟨fun h ↦ ?_, fun h e ↦ h (by rw [e, Ideal.map_top])⟩
  refine ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal _).ne_top ?_
  rw [Ideal.map_le_iff_le_comap]
  intro a ha
  exact fun hu ↦ (show ¬ IsUnit a from IsLocalRing.le_maximalIdeal h ha)
    (IsLocalHom.map_nonunit (f := (f.stalkMap y).hom) a hu)

variable {I} [IsIntegral X]

lemma genericPoint_notMem_support (hI : I ≠ ⊥) :
    genericPoint X ∉ I.support := by
  intro h
  apply hI
  apply support_eq_top_iff.mp
  exact top_unique (((genericPoint_spec X).mem_closed_set_iff I.support.isClosed).mp h)

lemma ideal_ne_bot (hI : I ≠ ⊥) (U : X.affineOpens) [Nonempty U.1] : I.ideal U ≠ ⊥ := by
  intro h
  have hx : genericPoint X ∈ U.1 := by
    obtain ⟨x, hx⟩ := Classical.choice (inferInstance : Nonempty U.1)
    exact ((genericPoint_spec X).mem_open_set_iff U.1.isOpen).mpr ⟨x, trivial, hx⟩
  apply genericPoint_notMem_support hI
  rw [mem_support_iff_stalk I, stalk_eq I hx, h, Ideal.map_bot]
  exact bot_ne_top

lemma stalk_ne_bot (hI : I ≠ ⊥) (x : X) : stalk I x ≠ ⊥ := by
  obtain ⟨U, hx⟩ := exists_mem_affineOpens x
  have : Nonempty U.1 := ⟨⟨x, hx⟩⟩
  rw [stalk_eq I hx, Ne, Ideal.map_eq_bot_iff_of_injective (germ_injective_of_isIntegral X x hx)]
  exact ideal_ne_bot hI U

end OAI.AlgebraicGeometry.IdealSheaf
end
-- <<< OAI.AlgebraicGeometry.IdealSheaf.Stalk

-- >>> OAI.AlgebraicGeometry.IdealSheaf.Gluing
section
open CategoryTheory AlgebraicGeometry
/-!
# Gluing affine ideals from compatible stalks

On an affine open, take the sections whose germs lie in the prescribed stalk ideals.
Clearing denominators on a finite subcover shows that these ideals localize along
basic opens. This gives a quasi-coherent ideal with the required restrictions.
-/

noncomputable section

universe u

namespace OAI.AlgebraicGeometry.IdealSheaf

open scoped Topology

variable {X : Scheme.{u}}

private abbrev germ {U : X.Opens} {x : X} (hx : x ∈ U) : Γ(X, U) →+* X.presheaf.stalk x :=
  (X.presheaf.germ _ _ hx).hom

private abbrev res {V U : X.Opens} (h : V ≤ U) : Γ(X, U) →+* Γ(X, V) :=
  (X.presheaf.map (homOfLE h).op).hom

private lemma germ_res {V U : X.Opens} {x : X} (h : V ≤ U) (hx : x ∈ V) (s : Γ(X, U)) :
    germ hx (res h s) = germ (h hx) s :=
  X.presheaf.germ_res_apply (homOfLE h) x hx s

variable (J : ∀ x, Ideal (X.presheaf.stalk x))

private def sections (U : X.Opens) : Ideal Γ(X, U) :=
  ⨅ x, ⨅ hx : x ∈ U, (J x).comap (germ hx)

private lemma mem_sections {U : X.Opens} {s : Γ(X, U)} :
    s ∈ sections J U ↔ ∀ (x : X) (hx : x ∈ U), germ hx s ∈ J x := by
  simp only [sections, Ideal.mem_iInf, Ideal.mem_comap]

private def Realizes {U : X.Opens} (I : Ideal Γ(X, U)) : Prop :=
  ∀ (x : X) (hx : x ∈ U), I.map (germ hx) = J x

variable {J}

private lemma Realizes.map {U : X.Opens} {I : Ideal Γ(X, U)} (hI : Realizes J I)
    {V : X.Opens} (h : V ≤ U) : Realizes J (I.map (res h)) := by
  intro x hx
  have : (germ hx).comp (res h) = germ (h hx) := RingHom.ext (germ_res h hx)
  rw [Ideal.map_map, this, hI]

private lemma Realizes.sections_eq {U : X.Opens} {I : Ideal Γ(X, U)} (hI : Realizes J I)
    (hU : IsAffineOpen U) : sections J U = I := by
  ext s
  rw [mem_sections, hU.mem_ideal_iff]
  exact forall_congr' fun x ↦ forall_congr' fun hx ↦ by rw [← hI x hx]

/-- On an affine open where the family is realized: clear denominators. -/
private lemma Realizes.clear {U : X.Opens} {I : Ideal Γ(X, U)} (hI : Realizes J I)
    (hU : IsAffineOpen U) (f s : Γ(X, U))
    (h : ∀ (x : X) (hx : x ∈ X.basicOpen f), germ (X.basicOpen_le f hx) s ∈ J x) :
    ∃ n : ℕ, ∀ (x : X) (hx : x ∈ U), germ hx (f ^ n * s) ∈ J x := by
  have hs : res (X.basicOpen_le f) s ∈ I.map (res (X.basicOpen_le f)) := by
    rw [← (hI.map (X.basicOpen_le f)).sections_eq (hU.basicOpen f), mem_sections]
    intro x hx
    rw [germ_res]
    exact h x hx
  have := hU.isLocalization_basicOpen f
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff (.powers f) Γ(X, X.basicOpen f) I s).mp hs
  exact ⟨n, fun x hx ↦ (hI x hx).le (Ideal.mem_map_of_mem _ hn)⟩

private def Local (J : ∀ x, Ideal (X.presheaf.stalk x)) : Prop :=
  ∀ x : X, ∃ (U : X.Opens), x ∈ U ∧ ∃ I : Ideal Γ(X, U), Realizes J I

/-- Uniform denominator clearing by compactness. -/
private lemma Local.clear (hJ : Local J)
    {U : X.Opens} (hU : IsAffineOpen U) (f s : Γ(X, U))
    (h : ∀ (x : X) (hx : x ∈ X.basicOpen f), germ (X.basicOpen_le f hx) s ∈ J x) :
    ∃ n : ℕ, f ^ n * s ∈ sections J U := by
  suffices ∃ n : ℕ, ∀ x ∈ (U : Set X), ∀ hx : x ∈ U, germ hx (f ^ n * s) ∈ J x by
    obtain ⟨n, hn⟩ := this
    exact ⟨n, (mem_sections J).mpr (fun x hx ↦ hn x hx hx)⟩
  refine hU.isCompact.induction_on ⟨0, fun _ hx ↦ hx.elim⟩ ?_ ?_ ?_
  · rintro _ _ hle ⟨n, hn⟩
    exact ⟨n, fun x hx ↦ hn x (hle hx)⟩
  · rintro _ _ ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    rintro x (hx | hx) hx'
    · rw [add_comm, pow_add, mul_assoc, map_mul]
      exact Ideal.mul_mem_left _ _ (hn x hx hx')
    · rw [pow_add, mul_assoc, map_mul]
      exact Ideal.mul_mem_left _ _ (hm x hx hx')
  · intro x hx
    obtain ⟨W, hxW, I, hI⟩ := hJ x
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hle⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open
        (show x ∈ (U ⊓ W : X.Opens) from ⟨hx, hxW⟩) (U ⊓ W).isOpen
    have h₁ : V ≤ U := fun _ h' ↦ (hle h').1
    have h₂ : V ≤ W := fun _ h' ↦ (hle h').2
    refine ⟨V, mem_nhdsWithin_of_mem_nhds (V.isOpen.mem_nhds hxV), ?_⟩
    obtain ⟨n, hn⟩ := (hI.map h₂).clear hV (res h₁ f) (res h₁ s) fun y hy ↦ by
      rw [germ_res]
      exact h y (X.basicOpen_restrict (homOfLE h₁) f hy)
    refine ⟨n, fun y hy hy' ↦ ?_⟩
    rw [← germ_res h₁ hy, map_mul (res h₁), map_pow]
    exact hn y hy

private lemma Local.map_sections (hJ : Local J)
    {U : X.Opens} (hU : IsAffineOpen U) (f : Γ(X, U)) :
    (sections J U).map (res (X.basicOpen_le f)) = sections J (X.basicOpen f) := by
  apply le_antisymm
  · refine Ideal.map_le_iff_le_comap.mpr fun s hs ↦ ?_
    rw [Ideal.mem_comap, mem_sections]
    intro x hx
    rw [germ_res]
    exact (mem_sections J).mp hs x _
  · intro t ht
    have := hU.isLocalization_basicOpen f
    obtain ⟨s, d, rfl⟩ := IsLocalization.exists_mk'_eq (.powers f) t
    have hs : res (X.basicOpen_le f) s ∈ sections J (X.basicOpen f) := by
      change algebraMap _ _ s ∈ _
      rw [← IsLocalization.mk'_spec' _ s d]
      exact Ideal.mul_mem_left _ _ ht
    obtain ⟨n, hn⟩ := hJ.clear hU f s fun x hx ↦ by
      rw [← germ_res (X.basicOpen_le f) hx]
      exact (mem_sections J).mp hs x hx
    exact (IsLocalization.mk'_mem_map_algebraMap_iff _ _ _ _ _).mpr ⟨_, ⟨n, rfl⟩, hn⟩

/-- Compatible ideals on an affine cover glue. -/
theorem exists_of_stalks_agree {ι : Type*} (U : ι → X.affineOpens)
    (cov : ∀ x : X, ∃ i, x ∈ (U i).1)
    (I : ∀ i, Ideal Γ(X, U i))
    (compatible : ∀ i j (x : X) (hi : x ∈ (U i).1) (hj : x ∈ (U j).1),
      (I i).map (X.presheaf.germ _ _ hi).hom = (I j).map (X.presheaf.germ _ _ hj).hom) :
    ∃ J : X.IdealSheafData, ∀ i, J.ideal (U i) = I i := by
  choose idx hidx using cov
  let P (x : X) := (I (idx x)).map (germ (hidx x))
  have hI (i : ι) : Realizes P (I i) := fun x hx ↦ compatible i _ x hx _
  have hP : Local P := fun x ↦ ⟨_, hidx x, _, hI (idx x)⟩
  refine ⟨{
    ideal := fun V ↦ sections P V.1
    map_ideal_basicOpen := fun V ↦ hP.map_sections V.2
  }, fun i ↦ (hI i).sections_eq (U i).2⟩

end OAI.AlgebraicGeometry.IdealSheaf
end
-- <<< OAI.AlgebraicGeometry.IdealSheaf.Gluing

-- >>> OAI.AlgebraicGeometry.IdealSheaf.PrimeStalk
section
open AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.IdealSheafData
/-!
# Stalks of closed subschemes and their components

Pullback and radical commute with taking stalks. On an integral locally
noetherian scheme, a generator of an ideal stalk extends to a generator
on sufficiently small affine neighborhoods. Prime ideals in the stalk
correspond to irreducible closed subsets passing through the point.
-/

section

universe u

open CategoryTheory


namespace OAI.AlgebraicGeometry.IdealSheaf

variable {X Y : Scheme.{u}} (I : X.IdealSheafData)

/-- A point given on an affine chart factors through the closed subscheme
iff the defining ideal there maps to zero. -/
theorem ideal_le_ker_iff {R : CommRingCat.{u}} (U : X.affineOpens) (φ : Γ(X, U) ⟶ R) :
    I.ideal U ≤ RingHom.ker φ.hom ↔
      I ≤ (Spec.map φ ≫ U.property.fromSpec).ker := by
  let Q := CommRingCat.of (Γ(X, U) ⧸ I.ideal U)
  let q : Γ(X, U) ⟶ Q := CommRingCat.ofHom (Ideal.Quotient.mk _)
  let i : Spec Q ⟶ I.subscheme := I.subschemeCover.f U
  have hi : i ≫ I.subschemeι = Spec.map q ≫ U.property.fromSpec :=
    (subschemeCover_map_subschemeι _ _).trans (glueDataObjι_ι _ _)
  constructor
  · intro h
    let ψ : Q ⟶ R := CommRingCat.ofHom (Ideal.Quotient.lift _ φ.hom (fun _ hx => h hx))
    have he : q ≫ ψ = φ := by ext; rfl
    rw [← he, Spec.map_comp, Category.assoc, ← hi, ← Category.assoc]
    exact I.ker_subschemeι.ge.trans (Hom.le_ker_comp _ _)
  · intro h
    rw [← I.ker_subschemeι] at h
    obtain ⟨f, hf⟩ : ∃ f, f ≫ I.subschemeι = Spec.map φ ≫ U.property.fromSpec :=
      ⟨_, IsClosedImmersion.lift_fac _ _ h⟩
    have : IsOpenImmersion i := I.subschemeCover.map_prop U
    have hi' : i.opensRange = I.subschemeι ⁻¹ᵁ U.val :=
      opensRange_subschemeCover_map _ _
    have hf' : Set.range f ⊆ Set.range i := by
      rintro _ ⟨x, rfl⟩
      change f x ∈ i.opensRange
      rw [hi']
      change I.subschemeι (f x) ∈ U.val
      rw [← Hom.comp_apply, hf, Hom.comp_apply]
      exact U.property.range_fromSpec.le ⟨_, rfl⟩
    obtain ⟨ψ, hψ⟩ : ∃ ψ : Q ⟶ R, Spec.map ψ ≫ i = f := by
      obtain ⟨ψ, hψ⟩ := Spec.map_surjective (IsOpenImmersion.lift _ _ hf')
      exact ⟨ψ, by rw [hψ, IsOpenImmersion.lift_fac]⟩
    have : IsOpenImmersion U.property.fromSpec := U.property.isOpenImmersion_fromSpec
    have hφ : φ = q ≫ ψ := Spec.map_injective (by
      rw [← cancel_mono U.property.fromSpec, Spec.map_comp, Category.assoc,
        ← hi, ← Category.assoc, hψ, hf])
    rw [hφ, CommRingCat.hom_comp]
    intro x hx
    have hx' : q.hom x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
    exact RingHom.mem_ker.mpr (by rw [RingHom.comp_apply, hx', map_zero])

/-- A point given on a stalk factors through the closed subscheme
iff the defining ideal there maps to zero. -/
theorem stalk_le_ker_iff {R : CommRingCat.{u}} (x : X) (φ : X.presheaf.stalk x ⟶ R) :
    stalk I x ≤ RingHom.ker φ.hom ↔
      I ≤ (Spec.map φ ≫ X.fromSpecStalk x).ker := by
  obtain ⟨U, hx⟩ := exists_mem_affineOpens x
  rw [stalk_eq I hx, Ideal.map_le_iff_le_comap, RingHom.comap_ker, ← CommRingCat.hom_comp,
    ideal_le_ker_iff I, Spec.map_comp, Category.assoc,
    ← U.property.fromSpecStalk_eq_fromSpecStalk hx]
  rfl

/-- Pulling back an ideal extends its stalk along the morphism on stalks. -/
theorem stalk_comap (f : Y ⟶ X) (y : Y) :
    stalk (I.comap f) y = (stalk I (f y)).map (f.stalkMap y).hom := by
  apply eq_of_forall_ge_iff
  intro J
  let φ := CommRingCat.ofHom (Ideal.Quotient.mk J)
  have hj : RingHom.ker φ.hom = J := Ideal.mk_ker
  rw [← hj, Ideal.map_le_iff_le_comap, RingHom.comap_ker, ← CommRingCat.hom_comp,
    stalk_le_ker_iff, stalk_le_ker_iff, Spec.map_comp, Category.assoc,
    SpecMap_stalkMap_fromSpecStalk, ← Category.assoc, ← le_map_iff_comap_le, ← Hom.ker_comp]

theorem stalk_ker_of_isClosedImmersion (f : Y ⟶ X) [IsClosedImmersion f] (y : Y) :
    stalk f.ker (f y) = RingHom.ker (f.stalkMap y).hom := by
  have h₁ : stalk f.ker (f y) ≤ RingHom.ker (f.stalkMap y).hom := by
    rw [stalk_le_ker_iff, SpecMap_stalkMap_fromSpecStalk]
    exact Hom.le_ker_comp _ _
  refine h₁.antisymm ?_
  -- Lift the natural quotient at the stalk to a local point on Y.
  let R := CommRingCat.of (X.presheaf.stalk (f y) ⧸ stalk f.ker (f y))
  let φ : _ ⟶ R := CommRingCat.ofHom (Ideal.Quotient.mk (stalk f.ker (f y)))
  have kφ : RingHom.ker φ.hom = stalk f.ker (f y) := Ideal.mk_ker
  obtain ⟨g, hg⟩ : ∃ g, g ≫ f = Spec.map φ ≫ X.fromSpecStalk (f y) :=
    ⟨_, IsClosedImmersion.lift_fac _ _ ((stalk_le_ker_iff _ _ _).mp kφ.ge)⟩
  have : Nontrivial R :=
    Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (RingHom.ker_ne_top _) h₁)
  have hs : Function.Surjective φ.hom := Ideal.Quotient.mk_surjective
  have : IsLocalHom φ.hom := .of_surjective _ hs
  have : IsLocalRing R := .of_surjective _ hs
  have hy : g (IsLocalRing.closedPoint R) = y := by
    apply f.isClosedEmbedding.injective
    erw [← Hom.comp_apply, hg, Hom.comp_apply, Spec_closedPoint, fromSpecStalk_closedPoint]
  obtain ⟨ψ, hψ⟩ : ∃ ψ, Spec.map ψ ≫ Y.fromSpecStalk y = g := by
    exact (congrArg (fun z => ∃ ψ, Spec.map ψ ≫ Y.fromSpecStalk z = g) hy).mp
      ⟨_, Spec_stalkClosedPointTo_fromSpecStalk g⟩
  -- Hence the quotient map factors through the stalk on Y.
  have hφ : φ = f.stalkMap y ≫ ψ := by
    apply Spec.map_injective
    rw [← cancel_mono (X.fromSpecStalk (f y)), Spec.map_comp, Category.assoc,
      SpecMap_stalkMap_fromSpecStalk, ← Category.assoc, hψ, hg]
  refine le_trans ?_ kφ.le
  rw [hφ, CommRingCat.hom_comp]
  intro t ht
  simp only [RingHom.mem_ker, RingHom.comp_apply, RingHom.mem_ker.mp ht, map_zero]

/-- Stalk on the closed subscheme. -/
noncomputable def subschemeStalkEquiv (x : I.subscheme) :
    (X.presheaf.stalk (I.subschemeι x) ⧸ stalk I (I.subschemeι x))
      ≃+* I.subscheme.presheaf.stalk x :=
  let e := RingHom.quotientKerEquivOfSurjective (f := (I.subschemeι.stalkMap x).hom)
    (I.subschemeι.stalkMap_surjective x)
  have h := stalk_ker_of_isClosedImmersion I.subschemeι x
  (Ideal.quotEquivOfEq (by simpa only [ker_subschemeι] using h)).trans e

theorem stalk_radical (x : X) : stalk I.radical x = (stalk I x).radical := by
  obtain ⟨U, hx⟩ := exists_mem_affineOpens x
  rw [stalk_eq _ hx, stalk_eq _ hx, radical_ideal]
  let : Algebra Γ(X, U) (X.presheaf.stalk x) :=
    (X.presheaf.germ _ x hx).hom.toAlgebra
  have := U.property.isLocalization_stalk ⟨x, hx⟩
  exact IsLocalization.map_radical (U.property.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
    (X.presheaf.stalk x) (I.ideal U)

open Filter

/-- Affine neighborhoods, used to spread finitely many equations simultaneously. -/
abbrev AffineNeighborhood (x : X) := {U : X.affineOpens // x ∈ U.val}

namespace AffineNeighborhood

noncomputable abbrev germ {x : X} (U : AffineNeighborhood x) : Γ(X, U.val) →+* X.presheaf.stalk x :=
  (X.presheaf.germ _ x U.property).hom

theorem neBot (x : X) : (atBot (α := AffineNeighborhood x)).NeBot := by
  obtain ⟨U, hx⟩ := exists_mem_affineOpens x
  have : Nonempty (AffineNeighborhood x) := ⟨⟨U, hx⟩⟩
  have : IsCodirectedOrder (AffineNeighborhood x) := by
    constructor
    intro V W
    have hx : x ∈ V.val.val ⊓ W.val.val := ⟨V.property, W.property⟩
    obtain ⟨U, hU, hxU, h⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hx
    exact ⟨⟨⟨U, hU⟩, hxU⟩, h.trans inf_le_left, h.trans inf_le_right⟩
  exact atBot_neBot

theorem eventually_exists_germ {x : X} (t : X.presheaf.stalk x) :
    ∀ᶠ U : AffineNeighborhood x in atBot, ∃ s, U.germ s = t := by
  obtain ⟨V, hx, s, rfl⟩ := X.presheaf.exists_germ_eq t
  obtain ⟨W, hW, hxW, h⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hx
  filter_upwards [eventually_le_atBot (⟨⟨W, hW⟩, hxW⟩ : AffineNeighborhood x)] with U hU
  have hUW : U.val.val ≤ W := hU
  exact ⟨_, X.presheaf.germ_res_apply (homOfLE (hUW.trans h)) x U.property s⟩

theorem germ_injective [IsIntegral X] {x : X} (U : AffineNeighborhood x) :
    Function.Injective U.germ :=
  germ_injective_of_isIntegral X x U.property

end AffineNeighborhood

theorem eventually_exists_mem {x : X} {t : X.presheaf.stalk x} (ht : t ∈ stalk I x) :
    ∀ᶠ U : AffineNeighborhood x in atBot, ∃ s ∈ I.ideal U.val, U.germ s = t := by
  obtain ⟨V, hxV⟩ := exists_mem_affineOpens x
  rw [stalk_eq _ hxV, Ideal.map, Ideal.span] at ht
  induction ht using Submodule.span_induction with
  | zero => exact Eventually.of_forall fun U => ⟨0, Ideal.zero_mem _, map_zero _⟩
  | add a b _ _ ha hb =>
    filter_upwards [ha, hb] with U ⟨s, hs, hs'⟩ ⟨t, ht, ht'⟩
    exact ⟨s + t, Ideal.add_mem _ hs ht, by rw [map_add, hs', ht']⟩
  | smul a b _ hb =>
    filter_upwards [AffineNeighborhood.eventually_exists_germ a, hb] with U ⟨s, hs⟩ ⟨t, ht, ht'⟩
    exact ⟨s * t, Ideal.mul_mem_left _ s ht, by rw [map_mul, hs, ht', smul_eq_mul]⟩
  | mem _ h =>
    obtain ⟨a, ha, rfl⟩ := h
    filter_upwards [eventually_le_atBot (⟨V, hxV⟩ : AffineNeighborhood x)] with U hU
    exact ⟨_, I.ideal_le_comap_ideal hU ha, X.presheaf.germ_res_apply _ x U.property a⟩

/-- Spread generation by one element, on an integral locally noetherian scheme.

Every stalk element is represented by sections on sufficiently small
neighborhoods (`AffineNeighborhood.eventually_exists_germ`). If it's a generator of an ideal,
eventually every such section generates the ideal on that neighborhood.
-/
theorem eventually_span_singleton [IsIntegral X] [IsLocallyNoetherian X] {x : X}
    {t : X.presheaf.stalk x} (ht : stalk I x = Ideal.span {t}) :
    ∀ᶠ U : AffineNeighborhood x in atBot, ∀ s, U.germ s = t → I.ideal U.val = Ideal.span {s} := by
  have ht' : t ∈ stalk I x := ht.ge (Ideal.subset_span rfl)
  obtain ⟨V, hxV⟩ := exists_mem_affineOpens x
  have hV : (I.ideal V).map (X.presheaf.germ _ x hxV).hom = Ideal.span {t} :=
    (stalk_eq I hxV).symm.trans ht
  have : IsNoetherianRing Γ(X, V) := IsLocallyNoetherian.component_noetherian V
  obtain ⟨g, hg⟩ := IsNoetherian.noetherian (I.ideal V)
  change Ideal.span (g : Set _) = I.ideal V at hg
  -- Each generator on V is a multiple of t after shrinking.
  have hmul (a : g) : ∀ᶠ U : AffineNeighborhood x in atBot, ∃ b,
      (X.presheaf.germ _ x hxV).hom a.val = t * U.germ b := by
    have ha : a.val ∈ I.ideal V := hg.le (Ideal.subset_span a.property)
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp (hV.le (Ideal.mem_map_of_mem _ ha))
    filter_upwards [AffineNeighborhood.eventually_exists_germ b] with U ⟨c, hc⟩
    exact ⟨c, by rw [hc, hb]⟩
  filter_upwards [eventually_le_atBot (⟨V, hxV⟩ : AffineNeighborhood x),
    eventually_exists_mem I ht', eventually_all.mpr hmul] with U hU ⟨s', hs', hs''⟩ hmul'
  intro s hs
  apply le_antisymm
  · rw [← I.map_ideal (show U.val ≤ V from hU), ← hg,
      Ideal.map_le_iff_le_comap, Ideal.span_le]
    intro a ha
    obtain ⟨b, hb⟩ := hmul' ⟨a, ha⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, Ideal.mem_span_singleton]
    refine ⟨b, U.germ_injective ?_⟩
    rw [map_mul, hs, ← hb]
    exact X.presheaf.germ_res_apply _ x U.property a
  · rw [Ideal.span_singleton_le_iff_mem, U.germ_injective (hs.trans hs''.symm)]
    exact hs'

/-! ## Irreducible closed sets through a point -/

open TopologicalSpace
variable {x : X}

/-- The irreducible closed set through `x` corresponding to a prime in its stalk. -/
noncomputable def closureOfStalkPrime (p : PrimeSpectrum (X.presheaf.stalk x)) : Closeds X :=
  .closure {X.fromSpecStalk x p}

variable (p : PrimeSpectrum (X.presheaf.stalk x))

theorem mem_closureOfStalkPrime : x ∈ closureOfStalkPrime p :=
  specializes_iff_mem_closure.mp ((X.range_fromSpecStalk (x := x)).le ⟨p, rfl⟩)

theorem irreducible_closureOfStalkPrime : IsIrreducible (closureOfStalkPrime p : Set X) :=
  isIrreducible_singleton.closure

theorem exists_closureOfStalkPrime_eq {C : Closeds X} (hC : IsIrreducible (C : Set X)) (hx : x ∈ C) :
    ∃ p : PrimeSpectrum (X.presheaf.stalk x), closureOfStalkPrime p = C := by
  have he : closure {hC.genericPoint} = (C : Set X) := by
    rw [hC.genericPoint_closure_eq, C.isClosed.closure_eq]
  have hs : hC.genericPoint ⤳ x := specializes_iff_mem_closure.mpr (he.ge hx)
  obtain ⟨q, hq⟩ := (X.range_fromSpecStalk (x := x)).ge hs
  exact ⟨q, SetLike.ext' (by erw [closureOfStalkPrime, Closeds.coe_closure, hq, he])⟩

theorem closureOfStalkPrime_le_closureOfStalkPrime (q : PrimeSpectrum (X.presheaf.stalk x)) :
    closureOfStalkPrime p ≤ closureOfStalkPrime q ↔ q.asIdeal ≤ p.asIdeal := by
  unfold closureOfStalkPrime
  erw [Closeds.closure_le, Set.singleton_subset_iff, Closeds.coe_closure,
    ← specializes_iff_mem_closure,
    (X.fromSpecStalk x).isEmbedding.isInducing.specializes_iff]
  exact (PrimeSpectrum.le_iff_specializes q p).symm

theorem closureOfStalkPrime_le_support :
    closureOfStalkPrime p ≤ I.support ↔ stalk I x ≤ p.asIdeal := by
  obtain ⟨U, hx⟩ := exists_mem_affineOpens x
  erw [closureOfStalkPrime, Closeds.closure_le, Set.singleton_subset_iff,
    ← U.property.fromSpecStalk_eq_fromSpecStalk hx, IsAffineOpen.fromSpecStalk,
    Hom.comp_apply, stalk_eq I hx, Ideal.map_le_iff_le_comap]
  let q : PrimeSpectrum Γ(X, U) := Spec.map (X.presheaf.germ _ x hx) p
  have hU : U.property.fromSpec q ∈ U.val := U.property.range_fromSpec.le ⟨_, rfl⟩
  calc
    U.property.fromSpec q ∈ (I.support : Set X) ↔
        U.property.fromSpec q ∈ (I.support : Set X) ∩ U.val := (and_iff_left hU).symm
    _ ↔ q ∈ PrimeSpectrum.zeroLocus (I.ideal U) := by
      rw [coe_support_inter, ← U.property.fromSpec_image_zeroLocus]
      have : IsOpenImmersion U.property.fromSpec := U.property.isOpenImmersion_fromSpec
      exact U.property.fromSpec.isOpenEmbedding.injective.mem_set_image
    _ ↔ _ := PrimeSpectrum.mem_zeroLocus _ _

/-- The vanishing ideal of the irreducible closed set has stalk equal to the prime. -/
theorem stalk_vanishingIdeal_closureOfStalkPrime :
    stalk (vanishingIdeal (closureOfStalkPrime p)) x = p.asIdeal := by
  let J := vanishingIdeal (closureOfStalkPrime p)
  have hJ : J.support = closureOfStalkPrime p := SetLike.ext' (coe_support_vanishingIdeal _)
  have hr : J.radical = J := by
    rw [← vanishingIdeal_support, hJ]
  apply le_antisymm
  · exact (closureOfStalkPrime_le_support J p).mp hJ.ge
  · suffices p.asIdeal ≤ (stalk J x).radical by
      rwa [← stalk_radical J, hr] at this
    rw [Ideal.radical_eq_sInf]
    apply le_sInf
    rintro q ⟨hq, hq'⟩
    exact (closureOfStalkPrime_le_closureOfStalkPrime ⟨q, hq'⟩ p).mp
      (((closureOfStalkPrime_le_support J _).mpr hq).trans hJ.le)

end OAI.AlgebraicGeometry.IdealSheaf
end
-- <<< OAI.AlgebraicGeometry.IdealSheaf.PrimeStalk

-- >>> OAI.AlgebraicGeometry.Resolution.Graded.Cox.Dot
section
/-!
# Integral dot products

For exponents `a` and log values `x` in an additive commutative group, `dot a x`
is the log value of a Laurent monomial. When `x` is a family of integer vectors,
the same pairing computes the degree of the monomial. The associativity identity
`dot_assoc` relates these two computations.
-/

section

namespace OAI.AlgebraicGeometry.Resolution.Graded.Cox

/-- Dot product of an integer vector with an additive-group-valued vector.
In particular the second vector may be matrix-shaped. -/
def dot {I G : Type*} [Fintype I] [AddCommGroup G] (a : I → ℤ) (x : I → G) : G :=
  ∑ i, a i • x i

open Classical in
/-- Unit vector (integral). -/
noncomputable def unit {I : Type*} (i : I) : I → ℤ := Pi.single i 1

variable {I I' G : Type*}

lemma unit_apply [DecidableEq I] (i j : I) : unit i j = if j = i then 1 else 0 := by
  unfold unit
  convert Pi.single_apply i (1 : ℤ) j using 2

lemma unit_self (i : I) : unit i i = 1 := by
  classical
  simp [unit_apply]

lemma unit_of_ne {i j : I} (h : j ≠ i) : unit i j = 0 := by
  classical
  simp [unit_apply, h]

lemma unit_nonneg (i : I) : 0 ≤ unit i := by
  classical
  intro j
  rw [unit_apply, Pi.zero_apply]
  split <;> simp

variable [Fintype I] [AddCommGroup G]

lemma zero_dot (x : I → G) : dot 0 x = 0 := by
  simp [dot]

lemma dot_zero (a : I → ℤ) : dot a (0 : I → G) = 0 := by
  simp [dot]

lemma add_dot (a b : I → ℤ) (x : I → G) :
    dot (a + b) x = dot a x + dot b x := by
  simp [dot, add_smul, Finset.sum_add_distrib]

lemma sub_dot (a b : I → ℤ) (x : I → G) :
    dot (a - b) x = dot a x - dot b x := by
  simp [dot, sub_smul, Finset.sum_sub_distrib]

lemma dot_add (a : I → ℤ) (x y : I → G) :
    dot a (x + y) = dot a x + dot a y := by
  simp [dot, smul_add, Finset.sum_add_distrib]

lemma dot_sub (a : I → ℤ) (x y : I → G) :
    dot a (x - y) = dot a x - dot a y := by
  simp [dot, smul_sub, Finset.sum_sub_distrib]

lemma smul_dot (n : ℤ) (a : I → ℤ) (x : I → G) :
    dot (n • a) x = n • dot a x := by
  simp only [dot, Pi.smul_apply, smul_assoc, Finset.smul_sum]

lemma dot_smul (a : I → ℤ) (n : ℤ) (x : I → G) :
    dot a (n • x) = n • dot a x := by
  simp only [dot, Pi.smul_apply, Finset.smul_sum, smul_comm n]

lemma dot_apply (a : I → ℤ) (x : I → I' → G) (i : I') :
    dot a x i = dot a (fun j => x j i) := by
  simp [dot, Finset.sum_apply]

lemma dot_comm (a b : I → ℤ) : dot a b = dot b a := by
  simp [dot, mul_comm]

lemma unit_dot (i : I) (x : I → G) : dot (unit i) x = x i := by
  classical
  simp [dot, unit_apply, ite_smul]

lemma dot_unit (a : I → ℤ) (i : I) : dot a (unit i) = a i := by
  rw [dot_comm, unit_dot]

lemma dot_units (a : I → ℤ) : dot a unit = a := by
  classical
  ext i
  rw [dot_apply]
  simp [dot, unit_apply]

lemma map_dot {G' F : Type*} [AddCommGroup G'] [FunLike F G G'] [AddMonoidHomClass F G G']
    (f : F) (a : I → ℤ) (x : I → G) : f (dot a x) = dot a (fun i => f (x i)) := by
  simp [dot]

/-- Pairing with fixed entries in an additive commutative group is additive in the exponents. -/
def dotHom (x : I → G) : (I → ℤ) →+ G where
  toFun a := dot a x
  map_zero' := zero_dot x
  map_add' a b := add_dot a b x

lemma dot_assoc [Fintype I'] (a : I → ℤ) (b : I → I' → ℤ) (x : I' → G) :
    dot (dot a b) x = dot a (fun i => dot (b i) x) :=
  map_dot (dotHom x) a b

lemma dot_sum_type [Fintype I'] (a : I ⊕ I' → ℤ) (x : I ⊕ I' → G) :
    dot a x = dot (fun i => a (.inl i)) (fun i => x (.inl i))
      + dot (fun i => a (.inr i)) (fun i => x (.inr i)) :=
  Fintype.sum_sum_type _

lemma dot_congr {a : I → ℤ} {x y : I → G} (h : ∀ i, a i ≠ 0 → x i = y i) :
    dot a x = dot a y := by
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases ha : a i = 0
  · simp [ha]
  · rw [h i ha]

variable [PartialOrder G] [IsOrderedAddMonoid G]

lemma dot_mono {a : I → ℤ} (ha : 0 ≤ a) {x y : I → G} (h : x ≤ y) :
    dot a x ≤ dot a y :=
  Finset.sum_le_sum fun i _ => zsmul_le_zsmul_right (ha i) (h i)

lemma dot_nonneg {a : I → ℤ} (ha : 0 ≤ a) {x : I → G} (hx : 0 ≤ x) : 0 ≤ dot a x := by
  rw [← dot_zero a]
  exact dot_mono ha hx

end OAI.AlgebraicGeometry.Resolution.Graded.Cox
end
-- <<< OAI.AlgebraicGeometry.Resolution.Graded.Cox.Dot


-- >>> OAI.AlgebraicGeometry.Resolution.Graded.Cox.Frame
section
/-!
# Cox frames and character bounds

A Cox frame assigns a character (integer degree vector) to each coordinate and
a vector of radii to each valuation. Pairing the two gives a scalar weight. A
coordinate is active if its log value attains this weight. Auxiliary variables
have unit degrees and log value zero.

`Frame.exists_ample_refinement` in `Cox.Refinement` starts with an anchored frame.
At each test and for each axis, some active coordinate has degree `-m eᵢ` for
a common positive integer `m`. The refined frame admits an `AmpleMonomial`
of the same degree at every test. Its active characters generate the integer lattice.

Consider an expression `z j = ∑ cₐ z ^ a` in which only active variables have
negative exponents. Each difference `eⱼ - a` is an admissible comparison.
For a finite family of such comparisons, `Frame.RefinesComparisons` turns a
scalar weight inequality into a degree inequality on each axis where the
refined radius is nonzero.
-/

section

namespace OAI.AlgebraicGeometry.Resolution.Graded.Cox

/--
Linear weights on a tuple indexed by `J`, parameterized by a set `X` of tests.
The radii `radius x : T → Γ` are additive. The resulting boundary coordinates
will have log values given by their negatives.
-/
structure Frame (X J Γ T : Type*) where
  /-- Integer character for each coordinate. -/
  degree : J → T → ℤ
  /-- Radii, to be nonnegative. -/
  radius : X → T → Γ

variable {X J Γ T : Type*}

namespace Frame

section Characters

/-- Logarithmic weight of a coordinate at a test. -/
def weight [AddCommGroup Γ] [Fintype T] (F : Frame X J Γ T) (x : X) (j : J) : Γ :=
  dot (F.degree j) (F.radius x)

/-- Characters of both coordinate and auxiliary boundary variables.
Boundary variables are dummy coordinates 1 (log value 0), given the corresponding unit degrees. -/
noncomputable def character (F : Frame X J Γ T) : J ⊕ T → T → ℤ :=
  Sum.elim F.degree unit

variable [AddCommGroup Γ] [LinearOrder Γ] [Fintype T]

/-- Active coordinates, including auxiliaries, given log values `v`. -/
def active (F : Frame X J Γ T) (v : X → J → Γ) (x : X) : Set (J ⊕ T) :=
  {i | Sum.elim (fun j => v x j = F.weight x j) (fun t => F.radius x t = 0) i}

/-- Radii are nonnegative and every coordinate weight bounds its log value. -/
structure Bounds (F : Frame X J Γ T) (v : X → J → Γ) : Prop where
  radius_nonneg : 0 ≤ F.radius
  le_weight : v ≤ F.weight

/-- Initial anchoring condition. For each test and each boundary axis, there is a
coordinate attaining its bound with degree a fixed negative multiple of the unit vector. -/
def Anchored (F : Frame X J Γ T) (v : X → J → Γ) : Prop :=
  ∃ m : ℤ, 0 < m ∧ ∀ x t, ∃ j, F.degree j = (-m) • unit t ∧ v x j = F.weight x j

/-- Refinement can decrease weights but preserves coincident degrees, zero radii,
zero degrees and nonpositivity of degrees. -/
structure Refines {T' : Type*} [Fintype T']
    (G : Frame X J Γ T') (F : Frame X J Γ T) : Prop where
  weight_le : G.weight ≤ F.weight
  radius_zero : ∀ x, F.radius x = 0 → G.radius x = 0
  degree_eq : ∀ i j, F.degree i = F.degree j → G.degree i = G.degree j
  degree_zero : ∀ j, F.degree j = 0 → G.degree j = 0
  degree_nonpos : ∀ j, F.degree j ≤ 0 → G.degree j ≤ 0

variable [Fintype J]

/--
An effective monomial of degree `θ` supported on the active coordinates at `x`.
The exponent vectors `lift t` represent the standard basis characters. Multiplying
the pivot by any coordinate and dividing by the lift of its degree yields another
effective monomial of degree `θ`.
-/
structure AmpleMonomial (F : Frame X J Γ T) (v : X → J → Γ) (x : X) (θ : T → ℤ) where
  /-- Exponents of a monomial of degree `θ`. -/
  pivot : J ⊕ T → ℤ
  /-- Laurent monomials of the standard basis degrees, in active coordinates. -/
  lift : T → J ⊕ T → ℤ
  pivot_nonneg : 0 ≤ pivot
  pivot_supported : ∀ i, i ∉ F.active v x → pivot i = 0
  pivot_degree : dot pivot F.character = θ
  lift_supported : ∀ t i, i ∉ F.active v x → lift t i = 0
  lift_degree : ∀ t, dot (lift t) F.character = unit t
  shifted_nonneg : ∀ i, 0 ≤ pivot + (unit i - dot (F.character i) lift)

/-- Every test admits an ample monomial of the same strictly negative degree. -/
def HasAmpleDegree (F : Frame X J Γ T) (v : X → J → Γ) : Prop :=
  ∃ θ : T → ℤ, (∀ t, θ t < 0) ∧ ∀ x : X, Nonempty (F.AmpleMonomial v x θ)

/--
Difference vectors on which we can upgrade a scalar weight inequality.
The sum of the *positive* entries on inactive coordinates must be at most one.
-/
def AdmissibleComparison (F : Frame X J Γ T) (v : X → J → Γ) (x : X) (d : J → ℤ) : Prop :=
  ∃ j : J, ∀ i, v x i ≠ F.weight x i → d i ≤ unit j i

/--
Upgrade scalar inequalities on an input frame to componentwise character inequalities
(on the support of the output radii).
-/
def RefinesComparisons {T' : Type*}
    (G : Frame X J Γ T') (F : Frame X J Γ T) (v : X → J → Γ) (D : Set (J → ℤ)) : Prop :=
  ∀ x d, d ∈ D → F.AdmissibleComparison v x d → 0 ≤ dot d (F.weight x) →
    ∀ t, G.radius x t ≠ 0 → 0 ≤ dot d G.degree t

end Characters

section Pairings

variable (F : Frame X J Γ T)

lemma character_inl (j : J) : F.character (.inl j) = F.degree j := rfl
lemma character_inr (t : T) : F.character (.inr t) = unit t := rfl

variable [AddCommGroup Γ] [Fintype T]

lemma inl_mem_active {v : X → J → Γ} {x : X} {j : J} :
    Sum.inl j ∈ F.active v x ↔ v x j = F.weight x j := Iff.rfl

lemma inr_mem_active {v : X → J → Γ} {x : X} {t : T} :
    Sum.inr t ∈ F.active v x ↔ F.radius x t = 0 := Iff.rfl

lemma mem_active {v : X → J → Γ} {x : X} {i : J ⊕ T} :
    i ∈ F.active v x ↔ Sum.elim (v x) 0 i = dot (F.character i) (F.radius x) := by
  cases i with
  | inl j => exact Iff.rfl
  | inr t =>
    rw [inr_mem_active, character_inr, unit_dot]
    exact eq_comm

lemma dot_weight [Fintype J] (a : J → ℤ) (x : X) :
    dot a (F.weight x) = dot (dot a F.degree) (F.radius x) :=
  (dot_assoc ..).symm

variable {F} {v : X → J → Γ}

lemma Bounds.le_dot [LinearOrder Γ] (hb : F.Bounds v) (x : X) (i : J ⊕ T) :
    Sum.elim (v x) 0 i ≤ dot (F.character i) (F.radius x) := by
  cases i with
  | inl j => exact hb.le_weight x j
  | inr t => rw [character_inr, unit_dot]; exact hb.radius_nonneg x t

variable [Fintype J]

lemma Bounds.dot_le [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (hb : F.Bounds v) (x : X) {a : J ⊕ T → ℤ} (ha : 0 ≤ a) :
    dot a (Sum.elim (v x) 0) ≤ dot (dot a F.character) (F.radius x) := by
  rw [dot_assoc]
  exact dot_mono ha (hb.le_dot x)

lemma dot_active {x : X} {a : J ⊕ T → ℤ}
    (ha : ∀ i, i ∉ F.active v x → a i = 0) :
    dot a (Sum.elim (v x) 0) = dot (dot a F.character) (F.radius x) := by
  rw [dot_assoc]
  refine dot_congr fun i hi => F.mem_active.mp ?_
  exact not_not.mp (mt (ha i) hi)

namespace AmpleMonomial
variable {x : X} {θ : T → ℤ} (c : F.AmpleMonomial v x θ)

lemma dot_pivot : dot c.pivot (Sum.elim (v x) 0) = dot θ (F.radius x) := by
  rw [dot_active c.pivot_supported, c.pivot_degree]

lemma dot_lift (t : T) : dot (c.lift t) (Sum.elim (v x) 0) = F.radius x t := by
  rw [dot_active (c.lift_supported t), c.lift_degree, unit_dot]

lemma shifted_degree (i : J ⊕ T) :
    dot (c.pivot + (unit i - dot (F.character i) c.lift)) F.character = θ := by
  rw [add_dot, c.pivot_degree, sub_dot, unit_dot, dot_assoc, show
    (fun t => dot (c.lift t) F.character) = unit from funext c.lift_degree, dot_units,
    sub_self, add_zero]

end AmpleMonomial

end Pairings

/-! ## The lattice generated by active characters -/

variable [Fintype T] [AddCommGroup Γ]
variable (F : Frame X J Γ T) (v : X → J → Γ)

/-- Lattice spanned by active characters. -/
noncomputable def activeLattice (x : X) : AddSubgroup (T → ℤ) :=
  AddSubgroup.closure (F.character '' F.active v x)

lemma character_mem_activeLattice {x : X} {i : J ⊕ T} (hi : i ∈ F.active v x) :
    F.character i ∈ F.activeLattice v x :=
  AddSubgroup.subset_closure (Set.mem_image_of_mem _ hi)

/-- The active character lattice at each test has full rank over `ℚ`. -/
def FullRank : Prop := ∀ (x : X) (a : T → ℤ), ∃ n : ℤ, 0 < n ∧ n • a ∈ F.activeLattice v x

/-- Active characters span the whole lattice. -/
def GeneratesLattice : Prop := ∀ x, F.activeLattice v x = ⊤

end Frame

end OAI.AlgebraicGeometry.Resolution.Graded.Cox
end
-- <<< OAI.AlgebraicGeometry.Resolution.Graded.Cox.Frame


-- >>> OAI.AlgebraicGeometry.Resolution.Graded.Cox.Ray
section
/-!
# Ray subdivisions of a Cox frame

Each modification adds one auxiliary boundary index. Regarding a new character as a pair
(old coordinates, signed distance from a graph), old variables retain their old degrees
in the first factor, and have nonnegative second coordinate given by the chosen ray.
The active-set properties in `Subdivision` suffice to track ampleness and lattice indices.
-/

section

namespace OAI.AlgebraicGeometry.Resolution.Graded.Cox

/-- A nonzero ray `r/q` in the nonnegative orthant. -/
structure Ray (T : Type*) where
  denominator : ℤ
  direction : T → ℤ
  denominator_pos : 0 < denominator
  direction_nonneg : 0 ≤ direction
  direction_ne_zero : direction ≠ 0

variable {X J Γ T : Type*}

/-- Projection of characters to old coordinates. -/
def proj : (Option T → ℤ) →+ (T → ℤ) where
  toFun a t := a (some t)
  map_zero' := rfl
  map_add' _ _ := rfl

lemma proj_apply (a : Option T → ℤ) (t : T) : proj a t = a (some t) := rfl

lemma proj_unit_none : proj (unit (.none : Option T)) = 0 := by
  ext t
  exact unit_of_ne (by simp)

lemma proj_unit_some (t : T) : proj (unit (some t)) = unit t := by
  classical
  ext u
  simp [proj_apply, unit_apply]

/-- Inclusion of old indices. -/
def embedIndex : J ⊕ T → J ⊕ Option T := Sum.map id some

namespace Ray

variable (R : Ray T)

/-- Each ray coordinate lies in `[0, 1)`. -/
def InUnitBox : Prop := ∀ t, R.direction t < R.denominator

variable [Fintype T]

/-- Residue pairing with the ray, using the raw pairing for auxiliaries. -/
def remainder (F : Frame X J Γ T) : J ⊕ T → ℤ :=
  Sum.elim (fun j => dot (F.degree j) R.direction % R.denominator) R.direction

lemma remainder_nonneg (F : Frame X J Γ T) (i : J ⊕ T) : 0 ≤ R.remainder F i := by
  cases i with
  | inl j => exact Int.emod_nonneg _ R.denominator_pos.ne'
  | inr t => exact R.direction_nonneg t

lemma remainder_eq (h : R.InUnitBox) (F : Frame X J Γ T) (i : J ⊕ T) :
    R.remainder F i = dot (F.character i) R.direction % R.denominator := by
  cases i with
  | inl j => rfl
  | inr t =>
    rw [F.character_inr, unit_dot, Int.emod_eq_of_lt (R.direction_nonneg t) (h t)]
    rfl

lemma remainder_lt (h : R.InUnitBox) (F : Frame X J Γ T) (i : J ⊕ T) :
    R.remainder F i < R.denominator := by
  rw [R.remainder_eq h]
  exact Int.emod_lt_of_pos _ R.denominator_pos

/-- Signed distance (below the graph is positive), scaled by the denominator. -/
def height : (Option T → ℤ) →+ ℤ :=
  AddMonoidHom.mk' (fun a => dot (proj a) R.direction - R.denominator * a none) (fun a b => by
    rw [map_add, add_dot, Pi.add_apply, mul_add]
    omega)

lemma height_apply (a : Option T → ℤ) :
    R.height a = dot (proj a) R.direction - R.denominator * a none := rfl

lemma height_unit_none : R.height (unit none) = -R.denominator := by
  rw [height_apply, proj_unit_none, zero_dot, unit_self, mul_one, zero_sub]

lemma height_unit_some (t : T) : R.height (unit (some t)) = R.direction t := by
  classical
  rw [height_apply, proj_unit_some, unit_dot]
  simp [unit_apply]

lemma eq_of_proj_height {a b : Option T → ℤ} (hp : proj a = proj b)
    (hd : R.height a = R.height b) : a = b := by
  funext i
  cases i with
  | some t => exact congrFun hp t
  | none =>
    rw [height_apply, height_apply, hp] at hd
    exact mul_left_cancel₀ R.denominator_pos.ne' (sub_right_inj.mp hd)

end Ray

variable [Fintype T] [AddCommGroup Γ]

/--
Subdivision along `R` preserves the old components of each character. Its height
is the corresponding remainder. Active indices stay active and one of positive
remainder becomes active. The new boundary variable has index `.inr none` (the star).
-/
structure Subdivision (F : Frame X J Γ T) (v : X → J → Γ) (R : Ray T)
    (G : Frame X J Γ (Option T)) : Prop where
  proj_character : ∀ i, proj (G.character (embedIndex i)) = F.character i
  height_character : ∀ i, R.height (G.character (embedIndex i)) = R.remainder F i
  embed_mem_active : ∀ x i, i ∈ F.active v x → embedIndex i ∈ G.active v x
  exists_active_pos_remainder : ∀ x, ∃ i, 0 < R.remainder F i ∧ embedIndex i ∈ G.active v x
  star_mem_active : ∀ x i, i ∈ F.active v x → 0 < R.remainder F i → .inr none ∈ G.active v x
  active_of_star_mem_active : ∀ x, .inr none ∈ G.active v x →
    ∀ i, embedIndex i ∈ G.active v x → i ∈ F.active v x

end OAI.AlgebraicGeometry.Resolution.Graded.Cox
end
-- <<< OAI.AlgebraicGeometry.Resolution.Graded.Cox.Ray


import Conjectures.Goldbach.GouFunctionFieldGoldbach.PolynomialGoldbachR7Part06
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.PolynomialGoldbachR7
section
section


open Polynomial UniqueFactorizationMonoid
open scoped Classical Polynomial BigOperators


















































namespace PolynomialGoldbach


open CategoryTheory AlgebraicGeometry Polynomial
open scoped BigOperators


noncomputable section
noncomputable local instance (pg : Prop) : Decidable pg := Classical.propDecidable pg
noncomputable local instance (Tg : Type*) : DecidableEq Tg := Classical.decEq Tg





section SchemeMorphisms


variable (F : Type) [Field F]



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
def polySpecStructureMap : Spec (.of (Polynomial F)) ⟶ Spec (.of F) :=
  Spec.map (CommRingCat.ofHom (algebraMap F (Polynomial F)))



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
def mvPolySpecStructureMap (m : ℕ) : Spec (.of (MvPolynomial (Fin m) F)) ⟶ Spec (.of F) :=
  Spec.map (CommRingCat.ofHom (algebraMap F (MvPolynomial (Fin m) F)))


set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
lemma polySpecStructureMap_eq_algebraMap :
    polySpecStructureMap F = Spec.algebraMap F (Polynomial F) :=
  rfl


set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
lemma mvPolySpecStructureMap_eq_algebraMap (m : ℕ) :
    mvPolySpecStructureMap F m = Spec.algebraMap F (MvPolynomial (Fin m) F) :=
  rfl


set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
lemma spec_algebraMap_self : Spec.algebraMap F F = 𝟙 (Spec (.of F)) := by
  change Spec.map (CommRingCat.ofHom (RingHom.id F)) = 𝟙 (Spec (.of F))
  rw [show CommRingCat.ofHom (RingHom.id F) = 𝟙 (CommRingCat.of F) from rfl, Spec.map_id]





set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
def affinePolySpecMap {m : ℕ} (P : MvPolynomial (Fin m) F) :
    Spec (.of (MvPolynomial (Fin m) F)) ⟶ Spec (.of (Polynomial F)) :=
  Spec.map (CommRingCat.ofHom (Polynomial.aeval P).toRingHom)





set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
def affineDiscrSpecMap (a b : Polynomial F) (m : ℕ) :
    Spec (.of (MvPolynomial (Fin m) F)) ⟶ Spec (.of (Polynomial F)) :=
  affinePolySpecMap F (affineDiscrMvPoly a b m)


set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem affinePolySpecMap_over {m : ℕ} (P : MvPolynomial (Fin m) F) :
    affinePolySpecMap F P ≫ polySpecStructureMap F = mvPolySpecStructureMap F m := by
  rw [affinePolySpecMap, polySpecStructureMap, mvPolySpecStructureMap,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 1
  ext r
  simp


set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem affineDiscrSpecMap_over (a b : Polynomial F) (m : ℕ) :
    affineDiscrSpecMap F a b m ≫ polySpecStructureMap F = mvPolySpecStructureMap F m :=
  affinePolySpecMap_over F (affineDiscrMvPoly a b m)




set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
def mvPolyAlgHomEquiv (m : ℕ) : (MvPolynomial (Fin m) F →ₐ[F] F) ≃ (Fin m → F) where
  toFun φ i := φ (MvPolynomial.X i)
  invFun x := MvPolynomial.aeval x
  left_inv φ := MvPolynomial.algHom_ext fun i => by simp
  right_inv x := by
    ext i
    simp





set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
def affinePointEquiv (m : ℕ) :
    {f : Spec (.of F) ⟶ Spec (.of (MvPolynomial (Fin m) F)) //
      f ≫ mvPolySpecStructureMap F m = 𝟙 (Spec (.of F))} ≃ (Fin m → F) :=
  (Equiv.subtypeEquivRight (fun f => by
      rw [mvPolySpecStructureMap_eq_algebraMap, spec_algebraMap_self])).trans
    (Spec.homEquivAlgHom.trans (mvPolyAlgHomEquiv F m))




set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
def affinePointSpecMap {m : ℕ} (x : Fin m → F) :
    Spec (.of F) ⟶ Spec (.of (MvPolynomial (Fin m) F)) :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.aeval x).toRingHom)


set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem affinePointEquiv_symm_val {m : ℕ} (x : Fin m → F) :
    ((affinePointEquiv F m).symm x).1 = affinePointSpecMap F x := by
  change (Spec.homEquivAlgHom.symm (MvPolynomial.aeval x)).1 = affinePointSpecMap F x
  rfl


set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem affinePointSpecMap_over {m : ℕ} (x : Fin m → F) :
    affinePointSpecMap F x ≫ mvPolySpecStructureMap F m = 𝟙 (Spec (.of F)) := by
  rw [← affinePointEquiv_symm_val]
  exact ((affinePointEquiv F m).symm x).2




set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem affinePoint_comp_affinePolySpecMap {m : ℕ} (P : MvPolynomial (Fin m) F) (x : Fin m → F) :
    affinePointSpecMap F x ≫ affinePolySpecMap F P =
      Spec.map (CommRingCat.ofHom (Polynomial.aeval (MvPolynomial.eval x P)).toRingHom) := by
  rw [affinePointSpecMap, affinePolySpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  change ((MvPolynomial.aeval x).comp (Polynomial.aeval P)).toRingHom =
    (Polynomial.aeval (MvPolynomial.eval x P)).toRingHom
  congr 1
  apply Polynomial.algHom_ext
  simp




set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem affinePoint_comp_affineDiscrSpecMap {a b : Polynomial F} {m : ℕ}
    (hb : b.Monic) (hdeg : a.natDegree + m ≤ b.natDegree) (x : Fin m → F) :
    affinePointSpecMap F x ≫ affineDiscrSpecMap F a b m =
      Spec.map (CommRingCat.ofHom
        (Polynomial.aeval (a * polyOfCoeffs x + b).discr).toRingHom) := by
  rw [affineDiscrSpecMap, affinePoint_comp_affinePolySpecMap, eval_affineDiscrMvPoly hb hdeg x]
  rfl





set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem affinePoint_comp_affineDiscrSpecMap_appTop {a b : Polynomial F} {m : ℕ}
    (hb : b.Monic) (hdeg : a.natDegree + m ≤ b.natDegree) (x : Fin m → F) :
    (affinePointSpecMap F x ≫ affineDiscrSpecMap F a b m).appTop
        ((Scheme.ΓSpecIso (.of (Polynomial F))).inv Polynomial.X) =
      (Scheme.ΓSpecIso (.of F)).inv ((a * polyOfCoeffs x + b).discr) := by
  rw [affinePoint_comp_affineDiscrSpecMap F hb hdeg x]
  rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
  simp


end SchemeMorphisms





section NonvanishingLocus


variable {F : Type} [Field F]




set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
def affineNonvanishingOpen {m : ℕ} (P : MvPolynomial (Fin m) F) :
    (Spec (.of (MvPolynomial (Fin m) F))).Opens :=
  PrimeSpectrum.basicOpen P


set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem affineNonvanishingOpen_eq_basicOpen {m : ℕ} (P : MvPolynomial (Fin m) F) :
    affineNonvanishingOpen P =
      (Spec (.of (MvPolynomial (Fin m) F))).basicOpen
        ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin m) F))).inv P) := by
  rw [basicOpen_eq_of_affine]
  rfl





set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem mem_affineNonvanishingOpen_iff {m : ℕ} (P : MvPolynomial (Fin m) F) (x : Fin m → F) :
    (affinePointSpecMap F x).base (⊥ : PrimeSpectrum F) ∈ affineNonvanishingOpen P ↔
      MvPolynomial.eval x P ≠ 0 := by
  change PrimeSpectrum.comap (MvPolynomial.aeval x).toRingHom (⊥ : PrimeSpectrum F) ∈
      PrimeSpectrum.basicOpen P ↔ MvPolynomial.eval x P ≠ 0
  rw [PrimeSpectrum.mem_basicOpen, PrimeSpectrum.comap_asIdeal]
  change MvPolynomial.eval x P ∉ (⊥ : Ideal F) ↔ MvPolynomial.eval x P ≠ 0
  rw [Ideal.mem_bot]





set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem mem_affineDiscrNonvanishingOpen_iff {a b : Polynomial F} {m : ℕ}
    (hb : b.Monic) (hdeg : a.natDegree + m ≤ b.natDegree) (x : Fin m → F) :
    (affinePointSpecMap F x).base (⊥ : PrimeSpectrum F) ∈
        affineNonvanishingOpen (affineDiscrMvPoly a b m) ↔
      (a * polyOfCoeffs x + b).discr ≠ 0 := by
  rw [mem_affineNonvanishingOpen_iff, eval_affineDiscrMvPoly hb hdeg x]
  rfl


end NonvanishingLocus





section SchemeCohomologyBridge













set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
structure SchemeDiscrLocusData {F : Type} [Field F] [Fintype F] {m : ℕ}
    (P : MvPolynomial (Fin m) F) (κ : ℕ) where

  specMap : Spec (.of (MvPolynomial (Fin m) F)) ⟶ Spec (.of (Polynomial F))

  specMap_eq : specMap = affinePolySpecMap F P

  nonvanishingOpen : (Spec (.of (MvPolynomial (Fin m) F))).Opens

  nonvanishingOpen_eq : nonvanishingOpen = affineNonvanishingOpen P

  trace : ℕ → ℝ

  betti : ℕ → ℕ

  trace_formula :
    (∑ c : Fin m → F, (quadraticChar F (MvPolynomial.eval c P) : ℝ)) =
      ∑ i ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ i * trace i

  weil_weight_bound : ∀ i ≤ 2 * m,
    |trace i| ≤ (betti i : ℝ) * (Fintype.card F : ℝ) ^ ((i : ℝ) / 2)

  top_vanishing : ∀ i, 2 * m - κ < i → i ≤ 2 * m → betti i = 0

  total_betti_bound :
    ∑ i ∈ Finset.range (2 * m + 1), betti i ≤ 10 ^ (m + P.totalDegree + 1)



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
def SchemeDiscrLocusData.toKummerCohomologyData {F : Type} [Field F] [Fintype F] {m : ℕ}
    {P : MvPolynomial (Fin m) F} {κ : ℕ} (d : SchemeDiscrLocusData P κ) :
    KummerCohomologyData P κ where
  trace := d.trace
  betti := d.betti
  trace_formula := d.trace_formula
  weil_weight_bound := d.weil_weight_bound
  top_vanishing := d.top_vanishing
  total_betti_bound := d.total_betti_bound




set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
def SchemeDiscrCohomologyHyp : Prop :=
  ∀ (F : Type) [Field F] [Fintype F], let q := Fintype.card F
  Odd q → 10^200 < q →
  ∀ (m : ℕ) (a₁ b₁ : Polynomial F),
    13 ≤ m → a₁ ≠ 0 → b₁.Monic →
    a₁.natDegree + m ≤ b₁.natDegree →
    Nonempty (SchemeDiscrLocusData (affineDiscrMvPoly a₁ b₁ m) (m / 2 - 1)) ∧
    (∀ (a₂ b₂ : Polynomial F),
      a₂ ≠ 0 → b₂.Monic →
      a₁ * b₂ - a₂ * b₁ ≠ 0 →
      a₂.natDegree + m ≤ b₂.natDegree →
      Nonempty (SchemeDiscrLocusData
        (affineDiscrMvPoly a₁ b₁ m * affineDiscrMvPoly a₂ b₂ m) (m / 2 - 1)))




set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem affineDiscrCohomologyBound_of_schemeLocus
    (hS : SchemeDiscrCohomologyHyp) :
    AffineDiscrCohomologyBound := by
  intro F _ _ q hodd hq m a₁ b₁ hm ha₁ hb₁ hdeg₁
  obtain ⟨⟨d₁⟩, hd₂⟩ := hS F hodd hq m a₁ b₁ hm ha₁ hb₁ hdeg₁
  refine ⟨⟨d₁.toKummerCohomologyData⟩, ?_⟩
  intro a₂ b₂ ha₂ hb₂ hdet hdeg₂
  obtain ⟨d₂⟩ := hd₂ a₂ b₂ ha₂ hb₂ hdet hdeg₂
  exact ⟨d₂.toKummerCohomologyData⟩



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem unrestrictedAffineDiscrCharSumBound_of_schemeLocus
    (hS : SchemeDiscrCohomologyHyp) :
    UnrestrictedAffineDiscrCharSumBound :=
  unrestrictedAffineDiscrCharSumBound_of_cohomology
    (affineDiscrCohomologyBound_of_schemeLocus hS)



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem discriminantCharSumEstimate_of_schemeLocus
    (hS : SchemeDiscrCohomologyHyp) :
    DiscriminantCharSumEstimate :=
  discriminantCharSumEstimate_of_cohomology
    (affineDiscrCohomologyBound_of_schemeLocus hS)


end SchemeCohomologyBridge


end


end PolynomialGoldbach







































open Polynomial ComplexConjugate
open scoped BigOperators


namespace PolynomialGoldbach


noncomputable section


noncomputable local instance (pg : Prop) : Decidable pg := Classical.propDecidable pg
noncomputable local instance (Tg : Type*) : DecidableEq Tg := Classical.decEq Tg





section AddCharTrace



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem exists_nontrivial_addChar_complex (F : Type*) [Field F] [Finite F] :
    ∃ ψ : AddChar F ℂ, ψ ≠ 1 := by
  have hchar : ringChar ℂ ≠ ringChar F := by
    rw [ringChar.eq_zero]
    exact (CharP.char_ne_zero_of_finite F (ringChar F)).symm
  let ψ := AddChar.FiniteField.primitiveChar F ℂ hchar
  have : Algebra.IsAlgebraic ℂ (CyclotomicField ψ.n ℂ) :=
    inferInstanceAs (Algebra.IsAlgebraic ℂ (Polynomial.cyclotomic ψ.n ℂ).SplittingField)
  let φ : CyclotomicField ψ.n ℂ →ₐ[ℂ] ℂ := IsAlgClosed.lift
  refine ⟨(φ : CyclotomicField ψ.n ℂ →* ℂ).compAddChar ψ.char, fun h1 => ?_⟩
  refine ψ.prim one_ne_zero ?_
  ext a
  apply φ.injective
  have hcongr := DFunLike.congr_fun h1 a
  simpa [AddChar.mulShift_apply] using hcongr



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
def compTrace {K : Type*} (L : Type*) {R : Type*} [Field K] [Field L] [CommRing R]
    [Algebra K L] (ψ : AddChar K R) : AddChar L R :=
  ψ.compAddMonoidHom (Algebra.trace K L).toAddMonoidHom


set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
@[simp]
lemma compTrace_apply {K L R : Type*} [Field K] [Field L] [CommRing R] [Algebra K L]
    (ψ : AddChar K R) (x : L) :
    compTrace L ψ x = ψ (Algebra.trace K L x) :=
  rfl




set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem compTrace_ne_one {K L R : Type*} [Field K] [Field L] [CommRing R] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] {ψ : AddChar K R} (hψ : ψ ≠ 1) :
    compTrace L ψ ≠ 1 := by
  obtain ⟨a, ha⟩ := AddChar.ne_one_iff.mp hψ
  obtain ⟨x, rfl⟩ := Algebra.trace_surjective K L a
  exact AddChar.ne_one_iff.mpr ⟨x, ha⟩



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem sum_compTrace_sub_mul {K L R : Type*} [Field K] [Field L] [CommRing R] [IsDomain R]
    [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L] [Fintype L]
    {ψ : AddChar K R} (hψ : ψ ≠ 1) (x x' : L) :
    ∑ y : L, compTrace L ψ ((x - x') * y) =
      if x = x' then (Fintype.card L : R) else 0 := by
  have hprim : (compTrace L ψ).IsPrimitive :=
    AddChar.IsPrimitive.of_ne_one (compTrace_ne_one hψ)
  simp_rw [mul_comm (x - x')]
  rw [AddChar.sum_mulShift _ hprim]
  simp [sub_eq_zero]


end AddCharTrace


section PolyQuotFourier


variable {F : Type} [Field F] [Fintype F]




set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
def polyQuotPairing {C : Polynomial F} (hCm : C.Monic)
    (x y : F[X] ⧸ Ideal.span ({C} : Set (Polynomial F))) : F :=
  ∑ i : Fin C.natDegree,
    (polyQuotEquivPolyDegLt hCm x).1.coeff i * (polyQuotEquivPolyDegLt hCm y).1.coeff i


set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
private lemma polyQuotEquivPolyDegLt_add {C : Polynomial F} (hCm : C.Monic)
    (x₁ x₂ : F[X] ⧸ Ideal.span ({C} : Set (Polynomial F))) :
    (polyQuotEquivPolyDegLt hCm (x₁ + x₂)).1 =
      (polyQuotEquivPolyDegLt hCm x₁).1 + (polyQuotEquivPolyDegLt hCm x₂).1 := by
  obtain ⟨f₁, rfl⟩ := Ideal.Quotient.mk_surjective x₁
  obtain ⟨f₂, rfl⟩ := Ideal.Quotient.mk_surjective x₂
  change (f₁ + f₂) %ₘ C = f₁ %ₘ C + f₂ %ₘ C
  exact Polynomial.add_modByMonic f₁ f₂


set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
private lemma polyQuotEquivPolyDegLt_zero {C : Polynomial F} (hCm : C.Monic) :
    (polyQuotEquivPolyDegLt hCm 0).1 = 0 := by
  change (0 : Polynomial F) %ₘ C = 0
  exact Polynomial.zero_modByMonic C


set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
lemma polyQuotPairing_add_left {C : Polynomial F} (hCm : C.Monic)
    (x₁ x₂ y : F[X] ⧸ Ideal.span ({C} : Set (Polynomial F))) :
    polyQuotPairing hCm (x₁ + x₂) y = polyQuotPairing hCm x₁ y + polyQuotPairing hCm x₂ y := by
  simp only [polyQuotPairing, polyQuotEquivPolyDegLt_add, Polynomial.coeff_add, add_mul,
    Finset.sum_add_distrib]


set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
lemma polyQuotPairing_zero_left {C : Polynomial F} (hCm : C.Monic)
    (y : F[X] ⧸ Ideal.span ({C} : Set (Polynomial F))) :
    polyQuotPairing hCm 0 y = 0 := by
  simp only [polyQuotPairing, polyQuotEquivPolyDegLt_zero, Polynomial.coeff_zero, zero_mul,
    Finset.sum_const_zero]



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
def polyQuotAddChar {C : Polynomial F} (hCm : C.Monic) (ψ : AddChar F ℂ)
    (y : F[X] ⧸ Ideal.span ({C} : Set (Polynomial F))) :
    AddChar (F[X] ⧸ Ideal.span ({C} : Set (Polynomial F))) ℂ where
  toFun x := ψ (polyQuotPairing hCm x y)
  map_zero_eq_one' := by
    rw [polyQuotPairing_zero_left, AddChar.map_zero_eq_one]
  map_add_eq_mul' x₁ x₂ := by
    rw [polyQuotPairing_add_left, AddChar.map_add_eq_mul]


set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
@[simp]
lemma polyQuotAddChar_apply {C : Polynomial F} (hCm : C.Monic) (ψ : AddChar F ℂ)
    (y x : F[X] ⧸ Ideal.span ({C} : Set (Polynomial F))) :
    polyQuotAddChar hCm ψ y x = ψ (polyQuotPairing hCm x y) :=
  rfl



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
def polyDegLtEquivFun (F : Type) [Field F] [Fintype F] (L : ℕ) :
    {r : Polynomial F // r ∈ polyDegLt F L} ≃ (Fin L → F) where
  toFun r i := r.1.coeff i
  invFun c := ⟨∑ i : Fin L, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ), by
    rw [mem_polyDegLt]
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe L)).mpr fun i _ => ?_
    calc (Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).degree
        ≤ (Polynomial.C (c i)).degree + (Polynomial.X ^ (i : ℕ)).degree :=
          Polynomial.degree_mul_le _ _
      _ ≤ 0 + (i : ℕ) := by
          gcongr
          · exact Polynomial.degree_C_le
          · exact Polynomial.degree_X_pow_le i
      _ = (i : ℕ) := zero_add _
      _ < L := WithBot.coe_lt_coe.mpr i.isLt⟩
  left_inv r := by
    apply Subtype.ext
    have hr : r.1.natDegree < L ∨ r.1 = 0 := by
      by_cases h0 : r.1 = 0
      · exact Or.inr h0
      · left
        have hdeg := (mem_polyDegLt r.1).mp r.2
        rw [Polynomial.degree_eq_natDegree h0] at hdeg
        exact_mod_cast hdeg
    ext k
    dsimp only
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    by_cases hk : k < L
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro j _ hjk
        have hne : k ≠ (j : ℕ) := fun h => hjk (Fin.ext h.symm)
        simp [hne]
      · intro hk'; exact absurd (Finset.mem_univ (⟨k, hk⟩ : Fin _)) hk'
    · rw [Finset.sum_eq_zero]
      · rcases hr with hr | h0
        · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
        · rw [h0, Polynomial.coeff_zero]
      · intro j _
        have hne : k ≠ (j : ℕ) := fun h => hk (h ▸ j.isLt)
        simp [hne]
  right_inv c := by
    ext i
    dsimp only
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hji (Fin.ext h.symm)
      simp [hne]
    · intro hi; exact absurd (Finset.mem_univ i) hi




set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem sum_polyQuotAddChar_sub_eq {C : Polynomial F} (hCm : C.Monic)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    (x x' : F[X] ⧸ Ideal.span ({C} : Set (Polynomial F))) :
    letI := fintypePolyQuot hCm
    ∑ y : F[X] ⧸ Ideal.span ({C} : Set (Polynomial F)),
      ψ (polyQuotPairing hCm (x - x') y) =
      if x = x' then (Fintype.card F : ℂ) ^ C.natDegree else 0 := by
  let _ := fintypePolyQuot hCm
  let e : (F[X] ⧸ Ideal.span ({C} : Set (Polynomial F))) ≃ (Fin C.natDegree → F) :=
    (polyQuotEquivPolyDegLt hCm).trans (polyDegLtEquivFun F C.natDegree)
  have hsum : ∑ y : F[X] ⧸ Ideal.span ({C} : Set (Polynomial F)),
      ψ (polyQuotPairing hCm (x - x') y) =
      ∑ v : Fin C.natDegree → F, ψ (∑ i : Fin C.natDegree, e (x - x') i * v i) := by
    refine Fintype.sum_equiv e _ _ fun y => ?_
    rfl
  rw [hsum]
  have hprod : ∀ v : Fin C.natDegree → F,
      ψ (∑ i : Fin C.natDegree, e (x - x') i * v i) =
        ∏ i : Fin C.natDegree, ψ (e (x - x') i * v i) := by
    intro v
    induction (Finset.univ : Finset (Fin C.natDegree)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun i (t : F) => ψ (e (x - x') i * t))]
  have hprim : ψ.IsPrimitive := AddChar.IsPrimitive.of_ne_one hψ
  have hcoord : ∀ i : Fin C.natDegree,
      ∑ t : F, ψ (e (x - x') i * t) = if e (x - x') i = 0 then (Fintype.card F : ℂ) else 0 := by
    intro i
    simp_rw [mul_comm (e (x - x') i)]
    rw [AddChar.sum_mulShift _ hprim]
    split_ifs <;> simp_all
  simp_rw [hcoord]
  by_cases hxx : x = x'
  · subst hxx
    rw [sub_self, if_pos (rfl : x = x)]
    have hz : ∀ i : Fin C.natDegree, e 0 i = 0 := fun i => by
      simp [e, polyQuotEquivPolyDegLt_zero, polyDegLtEquivFun]
    simp [hz]
  · have hne : e (x - x') ≠ 0 := by
      intro hz
      apply hxx
      rw [← sub_eq_zero]
      apply e.injective
      rw [hz]
      ext i
      simp [e, polyQuotEquivPolyDegLt_zero, polyDegLtEquivFun]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    rw [ite_eq_right (fun h => absurd h hxx)]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right (fun h => absurd h hi))





set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem indicator_dvd_sub_eq_sum_addChar {C : Polynomial F} (hCm : C.Monic)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (N f : Polynomial F) :
    letI := fintypePolyQuot hCm
    ((Fintype.card F : ℂ) ^ C.natDegree)⁻¹ *
      ∑ y : F[X] ⧸ Ideal.span ({C} : Set (Polynomial F)),
        ψ (polyQuotPairing hCm
          (Ideal.Quotient.mk (Ideal.span ({C} : Set (Polynomial F))) N -
           Ideal.Quotient.mk (Ideal.span ({C} : Set (Polynomial F))) f) y) =
      if C ∣ N - f then 1 else 0 := by
  let _ := fintypePolyQuot hCm
  rw [sum_polyQuotAddChar_sub_eq hCm hψ]
  have hiff : Ideal.Quotient.mk (Ideal.span ({C} : Set (Polynomial F))) N =
      Ideal.Quotient.mk (Ideal.span ({C} : Set (Polynomial F))) f ↔ C ∣ N - f := by
    rw [eq_comm]; exact quotient_mk_eq_iff_dvd_sub
  rw [if_congr hiff rfl rfl]
  have hq0 : ((Fintype.card F : ℂ) ^ C.natDegree) ≠ 0 := by
    apply pow_ne_zero
    exact_mod_cast Fintype.card_ne_zero
  split_ifs
  · exact inv_mul_cancel₀ hq0
  · ring





set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem indicator_monics_eq_sum_addChar {n : ℕ} {f : Polynomial F}
    (hf : f ∈ polyDegLt F (n + 1)) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) :
    (Fintype.card F : ℂ)⁻¹ * ∑ a : F, ψ (a * (f.coeff n - 1)) =
      if f ∈ monics F n then 1 else 0 := by
  have hprim : ψ.IsPrimitive := AddChar.IsPrimitive.of_ne_one hψ
  rw [AddChar.sum_mulShift _ hprim]
  have hdeg_le : f.natDegree ≤ n := by
    by_cases hf0 : f = 0
    · simp [hf0]
    · have hd := (mem_polyDegLt f).mp hf
      rw [Polynomial.degree_eq_natDegree hf0] at hd
      have hd' : f.natDegree < n + 1 := by exact_mod_cast hd
      omega
  have hiff : f.coeff n - 1 = 0 ↔ f ∈ monics F n := by
    rw [sub_eq_zero, mem_monics]
    constructor
    · intro hc
      have hnd : f.natDegree = n := by
        apply le_antisymm hdeg_le
        exact Polynomial.le_natDegree_of_ne_zero (by rw [hc]; exact one_ne_zero)
      refine ⟨?_, hnd⟩
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hnd, hc]
    · rintro ⟨hm, hnd⟩
      rw [← hnd]
      exact hm.leadingCoeff
  have hq0 : (Fintype.card F : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  split_ifs with h1 h2 h2
  · exact inv_mul_cancel₀ hq0
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · simp




set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem sum_monics_dvd_sub_eq_addChar {C N : Polynomial F} (hCm : C.Monic)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (n : ℕ) (w : Polynomial F → ℝ) :
    letI := fintypePolyQuot hCm
    ∑ f ∈ (monics F n).filter (fun f => C ∣ N - f), (w f : ℂ) =
      ((Fintype.card F : ℂ) ^ C.natDegree)⁻¹ *
        ∑ y : F[X] ⧸ Ideal.span ({C} : Set (Polynomial F)),
          ∑ f ∈ monics F n, (w f : ℂ) *
            ψ (polyQuotPairing hCm
              (Ideal.Quotient.mk (Ideal.span ({C} : Set (Polynomial F))) N -
               Ideal.Quotient.mk (Ideal.span ({C} : Set (Polynomial F))) f) y) := by
  let _ := fintypePolyQuot hCm
  rw [Finset.sum_filter]
  have hstep : ∑ f ∈ monics F n, (if C ∣ N - f then (w f : ℂ) else 0) =
      ∑ f ∈ monics F n, (w f : ℂ) *
        (((Fintype.card F : ℂ) ^ C.natDegree)⁻¹ *
          ∑ y : F[X] ⧸ Ideal.span ({C} : Set (Polynomial F)),
            ψ (polyQuotPairing hCm
              (Ideal.Quotient.mk (Ideal.span ({C} : Set (Polynomial F))) N -
               Ideal.Quotient.mk (Ideal.span ({C} : Set (Polynomial F))) f) y)) := by
    apply Finset.sum_congr rfl
    intro f _
    rw [indicator_dvd_sub_eq_sum_addChar hCm hψ N f]
    split_ifs <;> ring
  rw [hstep]
  simp_rw [← mul_assoc, mul_comm (w _ : ℂ) _, mul_assoc, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun f _ => by ring



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
def dirichletCharToPolyDegLt {C : Polynomial F} (hCm : C.Monic) (χ : PolyDirichletChar C) :
    {r : Polynomial F // r ∈ polyDegLt F C.natDegree} → ℂ :=
  fun r => χ ((polyQuotEquivPolyDegLt hCm).symm r)



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
def polyQuotFourier {C : Polynomial F} (hCm : C.Monic) (ψ : AddChar F ℂ)
    (g : (F[X] ⧸ Ideal.span ({C} : Set (Polynomial F))) → ℂ)
    (y : F[X] ⧸ Ideal.span ({C} : Set (Polynomial F))) : ℂ :=
  letI := fintypePolyQuot hCm
  ∑ x : F[X] ⧸ Ideal.span ({C} : Set (Polynomial F)), g x * ψ (polyQuotPairing hCm x y)





set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem sum_norm_sq_polyQuotFourier {C : Polynomial F} (hCm : C.Monic)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    (g : (F[X] ⧸ Ideal.span ({C} : Set (Polynomial F))) → ℂ) :
    letI := fintypePolyQuot hCm
    ∑ y : F[X] ⧸ Ideal.span ({C} : Set (Polynomial F)),
        ‖polyQuotFourier hCm ψ g y‖ ^ 2 =
      (Fintype.card F : ℝ) ^ C.natDegree *
        ∑ x : F[X] ⧸ Ideal.span ({C} : Set (Polynomial F)), ‖g x‖ ^ 2 := by
  let _ := fintypePolyQuot hCm
  have hchar : 0 < ringChar F := Nat.pos_of_ne_zero (CharP.char_ne_zero_of_finite F (ringChar F))
  have hconj (t : F) : conj (ψ t) = ψ (-t) := by
    have h1 := AddChar.starComp_apply hchar (φ := ψ) t
    simpa [AddChar.inv_apply] using h1
  have hy (y : F[X] ⧸ Ideal.span ({C} : Set (Polynomial F))) :
      polyQuotFourier hCm ψ g y * conj (polyQuotFourier hCm ψ g y) =
        ∑ x, ∑ x', g x * conj (g x') * ψ (polyQuotPairing hCm (x - x') y) := by
    rw [polyQuotFourier, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
    rw [map_mul, hconj]
    have hsub : polyQuotPairing hCm x y + (-polyQuotPairing hCm x' y) =
        polyQuotPairing hCm (x - x') y := by
      have h0 : polyQuotPairing hCm (x - x') y + polyQuotPairing hCm x' y =
          polyQuotPairing hCm x y := by
        rw [← polyQuotPairing_add_left, sub_add_cancel]
      linear_combination -h0
    calc (g x * ψ (polyQuotPairing hCm x y)) * (conj (g x') * ψ (-polyQuotPairing hCm x' y))
        = g x * conj (g x') * (ψ (polyQuotPairing hCm x y) * ψ (-polyQuotPairing hCm x' y)) := by ring
      _ = g x * conj (g x') * ψ (polyQuotPairing hCm (x - x') y) := by
          rw [← AddChar.map_add_eq_mul, hsub]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast,
    ← Complex.mul_conj', hy]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun x _ => Finset.sum_comm).trans ?_
  simp_rw [← Finset.mul_sum, sum_polyQuotAddChar_sub_eq hCm hψ, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring




set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem sum_norm_sq_polyDirichletChar {C : Polynomial F} (hCm : C.Monic) (hCsq : Squarefree C)
    (χ : PolyDirichletChar C) :
    letI := fintypePolyQuot hCm
    ∑ x : F[X] ⧸ Ideal.span ({C} : Set (Polynomial F)), ‖χ x‖ ^ 2 = polyPhi C := by
  let _ := fintypePolyQuot hCm
  have hunit (x : F[X] ⧸ Ideal.span ({C} : Set (Polynomial F))) :
      ‖χ x‖ ^ 2 = if IsUnit x then (1 : ℝ) else 0 := by
    by_cases hx : IsUnit x
    · obtain ⟨u, rfl⟩ := hx
      have hpow : χ (u : F[X] ⧸ Ideal.span ({C} : Set (Polynomial F))) ^
          Fintype.card (F[X] ⧸ Ideal.span ({C} : Set (Polynomial F)))ˣ = 1 := by
        rw [← map_pow]
        have hu : (u : F[X] ⧸ Ideal.span ({C} : Set (Polynomial F))) ^
            Fintype.card (F[X] ⧸ Ideal.span ({C} : Set (Polynomial F)))ˣ = 1 := by
          have h1 : u ^ Fintype.card (F[X] ⧸ Ideal.span ({C} : Set (Polynomial F)))ˣ = 1 :=
            pow_card_eq_one
          exact (Units.val_pow_eq_pow_val u _).symm.trans (congrArg Units.val h1)
        rw [hu, map_one]
      have hnorm : ‖χ (u : F[X] ⧸ Ideal.span ({C} : Set (Polynomial F)))‖ = 1 :=
        Complex.norm_eq_one_of_pow_eq_one hpow Fintype.card_ne_zero
      simp [Units.isUnit, hnorm]
    · simp [hx, MulChar.map_nonunit _ hx]
  simp_rw [hunit, Finset.sum_boole]
  have hcard : ((Finset.univ.filter (fun x : F[X] ⧸ Ideal.span ({C} : Set (Polynomial F)) => IsUnit x)).card : ℝ) =
      (Nat.card (F[X] ⧸ Ideal.span ({C} : Set (Polynomial F)))ˣ : ℝ) := by
    rw [Nat.card_eq_fintype_card]
    norm_cast
    let e : (F[X] ⧸ Ideal.span ({C} : Set (Polynomial F)))ˣ ≃
        {x : F[X] ⧸ Ideal.span ({C} : Set (Polynomial F)) // IsUnit x} :=
      { toFun := fun u => ⟨u.1, u.isUnit⟩
        invFun := fun x => x.2.unit
        left_inv := fun u => Units.ext rfl
        right_inv := fun x => Subtype.ext x.2.unit_spec }
    rw [Fintype.card_congr e, Fintype.card_subtype]
  rw [hcard, card_units_polyQuot_eq_polyPhi hCm hCsq]




set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem sum_norm_sq_polyQuotFourier_dirichletChar {C : Polynomial F} (hCm : C.Monic)
    (hCsq : Squarefree C) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (χ : PolyDirichletChar C) :
    letI := fintypePolyQuot hCm
    ∑ y : F[X] ⧸ Ideal.span ({C} : Set (Polynomial F)),
        ‖polyQuotFourier hCm ψ χ y‖ ^ 2 =
      (Fintype.card F : ℝ) ^ C.natDegree * polyPhi C := by
  let _ := fintypePolyQuot hCm
  rw [sum_norm_sq_polyQuotFourier hCm hψ, sum_norm_sq_polyDirichletChar hCm hCsq χ]




set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem normalized_l2_polyQuotFourier_dirichletChar_le {C : Polynomial F} (hCm : C.Monic)
    (hCsq : Squarefree C) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (χ : PolyDirichletChar C) :
    letI := fintypePolyQuot hCm
    (∑ y : F[X] ⧸ Ideal.span ({C} : Set (Polynomial F)),
        ‖polyQuotFourier hCm ψ χ y‖ ^ 2) / (Fintype.card F : ℝ) ^ C.natDegree ≤
      (Fintype.card F : ℝ) ^ C.natDegree := by
  let _ := fintypePolyQuot hCm
  have hq0 : (0 : ℝ) < (Fintype.card F : ℝ) ^ C.natDegree := by positivity
  rw [sum_norm_sq_polyQuotFourier_dirichletChar hCm hCsq hψ χ, mul_div_cancel_left₀ _ hq0.ne']
  exact polyPhi_le_pow_natDegree hCm.ne_zero


end PolyQuotFourier





section SchemeMonics


open AlgebraicGeometry CategoryTheory


variable (F : Type) [Field F] [Fintype F]



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
def monicOfCoeffs (n : ℕ) : (Fin n → F) ≃ {f : Polynomial F // f ∈ monics F n} where
  toFun c := ⟨Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ), by
    rw [mem_monics]
    have hlt : (∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).degree <
        (Polynomial.X ^ n : Polynomial F).degree := by
      rw [Polynomial.degree_X_pow]
      refine (Polynomial.degree_sum_le _ _).trans_lt ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun i _ => ?_
      calc (Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).degree
          ≤ (Polynomial.C (c i)).degree + (Polynomial.X ^ (i : ℕ)).degree :=
            Polynomial.degree_mul_le _ _
        _ ≤ 0 + (i : ℕ) := by
            gcongr
            · exact Polynomial.degree_C_le
            · exact Polynomial.degree_X_pow_le i
        _ = (i : ℕ) := zero_add _
        _ < n := WithBot.coe_lt_coe.mpr i.isLt
    have hm : (Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).Monic :=
      (Polynomial.monic_X_pow n).add_of_left hlt
    have hdeg : (Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).natDegree = n := by
      have hde := Polynomial.degree_add_eq_left_of_degree_lt hlt
      rw [Polynomial.degree_X_pow] at hde
      exact Polynomial.natDegree_eq_of_degree_eq_some hde
    exact ⟨hm, hdeg⟩⟩
  invFun f i := f.1.coeff i
  left_inv c := by
    ext i
    dsimp only
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    have hne : (i : ℕ) ≠ n := i.isLt.ne
    rw [if_neg hne, zero_add, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have hij : (i : ℕ) ≠ (j : ℕ) := fun h => hji (Fin.ext h.symm)
      simp [hij]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  right_inv f := by
    apply Subtype.ext
    obtain ⟨hm, hnd⟩ := (mem_monics f.1 n).mp f.2
    ext k
    dsimp only
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    rcases lt_trichotomy k n with hk | rfl | hk
    · rw [if_neg hk.ne, zero_add, Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro j _ hjk
        have hne : k ≠ (j : ℕ) := fun h => hjk (Fin.ext h.symm)
        simp [hne]
      · intro hk'; exact absurd (Finset.mem_univ (⟨k, hk⟩ : Fin _)) hk'
    · rw [if_pos rfl, Finset.sum_eq_zero, add_zero]
      · rw [Polynomial.Monic, Polynomial.leadingCoeff, hnd] at hm
        exact hm.symm
      · intro j _
        have hne : k ≠ (j : ℕ) := j.isLt.ne'
        simp [hne]
    · rw [if_neg hk.ne', zero_add, Finset.sum_eq_zero]
      · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
      · intro j _
        have hne : k ≠ (j : ℕ) := fun h => by omega
        simp [hne]



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem card_monics_eq_card_coeffs (n : ℕ) :
    (monics F n).card = Fintype.card (Fin n → F) := by
  rw [← Fintype.card_coe, Fintype.card_congr (monicOfCoeffs F n).symm]



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
abbrev specPointOverF (n : ℕ) :=
  {p : Spec (CommRingCat.of F) ⟶ Spec (CommRingCat.of (MvPolynomial (Fin n) F)) //
    p ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.C : F →+* MvPolynomial (Fin n) F)) = 𝟙 _}


set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
private lemma spec_hom_ext {R S : CommRingCat} {p q : Spec S ⟶ Spec R}
    (h : p.appTop = q.appTop) : p = q := by
  have h1 : p ≫ (Spec R).toSpecΓ = q ≫ (Spec R).toSpecΓ := by
    rw [Scheme.toSpecΓ_naturality p, Scheme.toSpecΓ_naturality q, h]
  have : IsIso (Spec R).toSpecΓ := by
    rw [← SpecMap_ΓSpecIso_hom R]
    infer_instance
  exact (cancel_mono (Spec R).toSpecΓ).mp h1



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
def specPointOverFEquivCoeffs (n : ℕ) : specPointOverF F n ≃ (Fin n → F) where
  toFun p i :=
    (Scheme.ΓSpecIso (CommRingCat.of F)).hom.hom
      (p.1.appTop ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin n) F))).inv.hom (MvPolynomial.X i)))
  invFun c := ⟨Spec.map (CommRingCat.ofHom (MvPolynomial.eval c)), by
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext1
    ext a
    simp⟩
  left_inv p := by
    apply Subtype.ext
    set c : Fin n → F := fun i =>
      (Scheme.ΓSpecIso (CommRingCat.of F)).hom.hom
        (p.1.appTop ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin n) F))).inv.hom
          (MvPolynomial.X i)))
    have hring : (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin n) F))).inv ≫ p.1.appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of F)).hom =
        CommRingCat.ofHom (MvPolynomial.eval c) := by
      apply CommRingCat.hom_ext
      apply MvPolynomial.ringHom_ext
      · intro a
        have hp := congrArg (fun f => (Scheme.ΓSpecIso (CommRingCat.of F)).hom.hom
          (f.appTop ((Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom a))) p.2
        simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply,
          Scheme.Hom.id_appTop, CommRingCat.hom_id, RingHom.id_apply] at hp
        have hfix : (Scheme.ΓSpecIso (CommRingCat.of F)).hom.hom
            ((Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom a) = a := by
          simpa [CommRingCat.hom_comp, RingHom.comp_apply] using
            congrArg (fun f => f.hom a) (Scheme.ΓSpecIso (CommRingCat.of F)).inv_hom_id
        rw [hfix] at hp
        have hnat := Scheme.ΓSpecIso_inv_naturality
          (CommRingCat.ofHom (MvPolynomial.C : F →+* MvPolynomial (Fin n) F))
        have hnat' := congrArg (fun f => p.1.appTop (f.hom a)) hnat
        simp only [CommRingCat.hom_comp, RingHom.comp_apply] at hnat'
        rw [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_comp, RingHom.comp_apply,
          CommRingCat.hom_ofHom, MvPolynomial.eval_C]
        exact (congrArg (Scheme.ΓSpecIso (CommRingCat.of F)).hom.hom hnat').trans hp
      · intro i
        simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom,
          MvPolynomial.eval_X]
        rfl
    apply spec_hom_ext
    have hnat := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (MvPolynomial.eval c))
    have h2 : (Spec.map (CommRingCat.ofHom (MvPolynomial.eval c))).appTop ≫
          (Scheme.ΓSpecIso (CommRingCat.of F)).hom =
        p.1.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of F)).hom := by
      rw [hnat, ← hring, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    exact (cancel_mono (Scheme.ΓSpecIso (CommRingCat.of F)).hom).mp h2
  right_inv c := by
    ext i
    have hnat := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (MvPolynomial.eval c))
    have h1 := congrArg (fun f => f.hom
      ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin n) F))).inv.hom (MvPolynomial.X i))) hnat
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h1
    have hfix : (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin n) F))).hom.hom
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin n) F))).inv.hom (MvPolynomial.X i)) =
        MvPolynomial.X i := by
      simpa [CommRingCat.hom_comp, RingHom.comp_apply] using
        congrArg (fun f => f.hom (MvPolynomial.X i))
          (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin n) F))).inv_hom_id
    rw [hfix] at h1
    simpa [CommRingCat.hom_ofHom] using h1




set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
def specPointOverFEquivMonics (n : ℕ) :
    specPointOverF F n ≃ {f : Polynomial F // f ∈ monics F n} :=
  (specPointOverFEquivCoeffs F n).trans (monicOfCoeffs F n)



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
def univMonicPoly (n : ℕ) : Polynomial (MvPolynomial (Fin n) F) :=
  Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (MvPolynomial.X i) * Polynomial.X ^ (i : ℕ)



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
lemma eval_univMonicPoly (n : ℕ) (c : Fin n → F) :
    (univMonicPoly F n).map (MvPolynomial.eval c) = (monicOfCoeffs F n c).1 := by
  simp [univMonicPoly, monicOfCoeffs, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_sum, Polynomial.map_mul]




set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
def divisibilityIdeal (d : Polynomial F) (n : ℕ) : Ideal (MvPolynomial (Fin n) F) :=
  Ideal.span (Set.range (fun k : ℕ =>
    ((univMonicPoly F n) %ₘ (d.map (MvPolynomial.C : F →+* MvPolynomial (Fin n) F))).coeff k))





set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem dvd_monicOfCoeffs_iff_eval_ideal {d : Polynomial F} (hd : d.Monic) (n : ℕ) (c : Fin n → F) :
    d ∣ (monicOfCoeffs F n c).1 ↔ divisibilityIdeal F d n ≤ RingHom.ker (MvPolynomial.eval c) := by
  have hd_R : (d.map (MvPolynomial.C : F →+* MvPolynomial (Fin n) F)).Monic :=
    hd.map (MvPolynomial.C : F →+* MvPolynomial (Fin n) F)
  have hd_eval : (d.map (MvPolynomial.C : F →+* MvPolynomial (Fin n) F)).map
      (MvPolynomial.eval c) = d := by
    rw [Polynomial.map_map]
    have hcomp : (MvPolynomial.eval c).comp (MvPolynomial.C : F →+* MvPolynomial (Fin n) F) =
        RingHom.id F := by
      ext a; simp
    rw [hcomp, Polynomial.map_id]
  have hmod : ((monicOfCoeffs F n c).1 %ₘ d) =
      ((univMonicPoly F n) %ₘ (d.map (MvPolynomial.C : F →+* MvPolynomial (Fin n) F))).map
        (MvPolynomial.eval c) := by
    rw [← eval_univMonicPoly F n c, Polynomial.map_modByMonic (MvPolynomial.eval c) hd_R, hd_eval]
  rw [← Polynomial.modByMonic_eq_zero_iff_dvd hd, hmod, Polynomial.ext_iff]
  simp only [Polynomial.coeff_map, Polynomial.coeff_zero, divisibilityIdeal, Ideal.span_le,
    Set.range_subset_iff, SetLike.mem_coe, RingHom.mem_ker]





set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem dvd_monicOfCoeffs_iff_factors_through_closedSubscheme {d : Polynomial F} (hd : d.Monic)
    (n : ℕ) (c : Fin n → F) :
    d ∣ (monicOfCoeffs F n c).1 ↔
      ∃ q : Spec (CommRingCat.of F) ⟶
          Spec (CommRingCat.of (MvPolynomial (Fin n) F ⧸ divisibilityIdeal F d n)),
        q ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (divisibilityIdeal F d n))) =
          Spec.map (CommRingCat.ofHom (MvPolynomial.eval c)) := by
  rw [dvd_monicOfCoeffs_iff_eval_ideal F hd n c]
  constructor
  · intro hle
    refine ⟨Spec.map (CommRingCat.ofHom (Ideal.Quotient.lift (divisibilityIdeal F d n)
      (MvPolynomial.eval c) hle)), ?_⟩
    rw [← Spec.map_comp]
    congr 1
  · rintro ⟨q, hq⟩
    intro x hx
    rw [RingHom.mem_ker]
    have hnat := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (MvPolynomial.eval c))
    have hnat' := congrArg (fun f => f.hom
      ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin n) F))).inv.hom x)) hnat
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at hnat'
    have hfix : (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin n) F))).hom.hom
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin n) F))).inv.hom x) = x := by
      simpa [CommRingCat.hom_comp, RingHom.comp_apply] using
        congrArg (fun f => f.hom x)
          (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin n) F))).inv_hom_id
    rw [hfix] at hnat'
    have hq_app := congrArg (fun f => (Scheme.ΓSpecIso (CommRingCat.of F)).hom.hom
      (f.appTop ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin n) F))).inv.hom x))) hq
    simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply] at hq_app
    rw [← hnat', ← hq_app]
    have hmk := Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (Ideal.Quotient.mk (divisibilityIdeal F d n)))
    have hmk' := congrArg (fun f => f.hom x) hmk
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at hmk'
    have h0 : Ideal.Quotient.mk (divisibilityIdeal F d n) x = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).mpr hx
    rw [h0, map_zero] at hmk'
    rw [← hmk', map_zero, map_zero]


end SchemeMonics





section FourierPerverseBridge






set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
def FourierPerverseTraceDataForSawin : Prop :=
  ∀ (F : Type) [Field F] [Fintype F], let q := Fintype.card F
  Odd q → 10^200 < q →
  ∀ d : ℕ, 25 ≤ d → ∀ N ∈ monics F d,
    let n := d - 1
    let K := 5 * n / 6
    ∀ j : ℕ, 1 ≤ j → j ≤ K → ∀ C : Polynomial F, ∀ (hC : C ∈ monics F j),
      ∀ (hcop : IsCoprime C N), Squarefree C →
      let L := n - j
      let hCm : C.Monic := ((mem_monics C j).mp hC).1
      letI := fintypePolyDirichletChar hCm
      let uN : (F[X] ⧸ Ideal.span ({C} : Set (Polynomial F)))ˣ :=
        (isUnit_quotient_mk_iff_isCoprime.mpr hcop.symm).unit
      ∃ (S_pos S_neg chi h : ℕ → ℕ) (B : ℕ → ℕ → ℝ) (b_bez n_sum e_rad degD : ℕ) (w : ℝ),

        (S_pos L ≤ chi L) ∧
        (∀ m < L, S_neg m ≤ S_pos (m + 1)) ∧
        (∀ m < L, S_pos m ≤ S_neg m + chi m) ∧

        (∀ a ≤ L, chi (L - a) ≤ ∑ r ∈ Finset.range (a + 1), h r) ∧

        (((∑ r ∈ Finset.range (L + 1), (2 * (L - r) + 1) * h r : ℕ) : ℝ) ≤ B L e_rad) ∧

        (∀ a r, 0 ≤ B a r) ∧
        (∀ r, B 0 r ≤ B 0 0) ∧
        (∀ a r, 1 ≤ a → 1 ≤ r → B a r ≤ B a (r - 1) + B (a - 1) (r - 1)) ∧
        (∀ a ≤ L, B a 0 ≤
          ((9 : ℝ) + (2 * (L : ℝ) - 1) * (b_bez : ℝ) + 3 * (L : ℝ) ^ 4) *
            ((7 : ℝ) / 5) ^ (2 * b_bez) / ((1 : ℝ) / 5) ^ a) ∧

        (2 ≤ n_sum ∧ b_bez ≤ 2 * n_sum ∧ e_rad ≤ degD ∧ 2 * n_sum + degD ≤ L + 4) ∧

        (w ≤ (L : ℝ)) ∧

        (‖(1 / (polyPhi C : ℂ)) *
          ∑ χ ∈ (Finset.univ : Finset (PolyDirichletChar C)).erase 1,
            χ (uN⁻¹ : (F[X] ⧸ Ideal.span ({C} : Set (Polynomial F)))ˣ) *
              ∑ f ∈ monics F n, (weight f : ℂ) *
                χ (Ideal.Quotient.mk (Ideal.span ({C} : Set (Polynomial F))) f)‖ ≤
          ((S_pos 0 + S_neg 0 : ℕ) : ℝ) * (q : ℝ) ^ (w / 2))



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem cohomologicalTraceBoundForSawin_of_fourierPerverse
    (hFP : FourierPerverseTraceDataForSawin) :
    CohomologicalTraceBoundForSawin := by
  intro F _ _ q hodd hq d hd N hN n K j hj1 hjK C hC hcop hCsq L hCm uN
  obtain ⟨S_pos, S_neg, chi, h, B, b_bez, n_sum, e_rad, degD, w,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hwL, hbound⟩ :=
    hFP F hodd hq d hd N hN j hj1 hjK C hC hcop hCsq
  refine ⟨S_pos, S_neg, chi, h, B, b_bez, n_sum, e_rad, degD,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ?_⟩
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
    have : 1 ≤ q := by omega
    exact_mod_cast this
  have hrpow : (q : ℝ) ^ (w / 2) ≤ (q : ℝ) ^ ((L : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
  exact hbound.trans (mul_le_mul_of_nonneg_left hrpow (Nat.cast_nonneg _))



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem sawinShortDivisorEstimate_of_fourierPerverse
    (hFP : FourierPerverseTraceDataForSawin) :
    SawinShortDivisorEstimate :=
  sawinShortDivisorEstimate_of_cohomological_trace
    (cohomologicalTraceBoundForSawin_of_fourierPerverse hFP)




set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem target_of_fourierPerverse_and_discr_char_sum
    (hFP : FourierPerverseTraceDataForSawin)
    (hDiscr : DiscriminantCharSumEstimate) :
    Target :=
  target_of_cohomological_trace_and_discr_char_sum
    (cohomologicalTraceBoundForSawin_of_fourierPerverse hFP) hDiscr


end FourierPerverseBridge


end


end PolynomialGoldbach


namespace PolynomialGoldbach






set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem target_of_scheme_and_fourier_perverse
    (hDiscr : SchemeDiscrCohomologyHyp)
    (hSawin : FourierPerverseTraceDataForSawin) : Target :=
  target_of_cohomological_interfaces
    (cohomologicalTraceBoundForSawin_of_fourierPerverse hSawin)
    (affineDiscrCohomologyBound_of_schemeLocus hDiscr)


end PolynomialGoldbach

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraLaneBase
section

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.R8_AffineMobiusBridge
section
section
namespace PolynomialGoldbach

open Polynomial
open scoped BigOperators Classical

noncomputable section




def gwxKappa (L : ℕ) : ℕ := L / 2 - 5




theorem gwx_vanishing_exponent_le (L : ℕ) :
    (L : ℝ) - (gwxKappa L : ℝ) / 2 ≤ (3 : ℝ) * L / 4 + 3 := by
  unfold gwxKappa
  by_cases hL : L < 12
  · have h0 : L / 2 - 5 = 0 := by omega
    rw [h0]
    have hLR : (L : ℝ) ≤ 11 := by exact_mod_cast (show L ≤ 11 by omega)
    linarith
  · have hge : 12 ≤ L := by omega
    have hnat : L - 11 ≤ 2 * (L / 2 - 5) := by omega
    have hreal : (L : ℝ) - 11 ≤ 2 * ((L / 2 - 5 : ℕ) : ℝ) := by
      have : ((L - 11 : ℕ) : ℝ) ≤ ((2 * (L / 2 - 5) : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_sub (by omega : 11 ≤ L), Nat.cast_mul] at this
      simpa using this
    linarith



theorem gwx_two_kappa_succ_le {L : ℕ} (hL : 12 ≤ L) :
    2 * (gwxKappa L + 1) ≤ L := by
  unfold gwxKappa
  omega



theorem gwx_betti_six_pow_le_ten_pow (L r s e : ℕ) :
    (6 : ℝ) ^ (L + 2 * r - s + e) ≤ (10 : ℝ) ^ (L + 2 * r + e + 1) := by
  have hexp : L + 2 * r - s + e ≤ L + 2 * r + e + 1 := by omega
  calc (6 : ℝ) ^ (L + 2 * r - s + e)
      ≤ (10 : ℝ) ^ (L + 2 * r - s + e) :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ ≤ (10 : ℝ) ^ (L + 2 * r + e + 1) :=
        pow_le_pow_right₀ (by norm_num) hexp



theorem gwx_small_L_trivial_bound {q : ℝ} (hq1 : 1 ≤ q) {L : ℕ} (hL : L ≤ 12) (r e : ℕ) :
    q ^ L ≤ (10 : ℝ) ^ (L + 2 * r + e + 1) * q ^ ((3 : ℝ) * L / 4 + 3) := by
  have hLR : (L : ℝ) ≤ 12 := by exact_mod_cast hL
  calc q ^ L
      = 1 * q ^ (L : ℝ) := by rw [one_mul, Real.rpow_natCast]
    _ ≤ (10 : ℝ) ^ (L + 2 * r + e + 1) * q ^ ((3 : ℝ) * L / 4 + 3) := by
        gcongr
        · exact one_le_pow₀ (by norm_num)
        · linarith





theorem affine_mobius_one_point_eq_zero_of_not_monic {F : Type} [Field F] [Fintype F]
    {D a₁ b₁ : Polynomial F} {L : ℕ}
    (hb₁ : ¬ b₁.Monic) (hdeg₁ : a₁.natDegree + L ≤ b₁.natDegree) :
    (∑ w ∈ polyDegLt F L,
      if IsCoprime (a₁ * w + b₁) D then polyMu (a₁ * w + b₁) else 0) = 0 := by
  apply Finset.sum_eq_zero
  intro w hw
  split_ifs
  · exact polyMu_eq_zero_of_not_monic (fun h => hb₁ ((monic_affine_iff hdeg₁ hw).mp h))
  · rfl



theorem affine_mobius_two_point_eq_zero_of_not_monic {F : Type} [Field F] [Fintype F]
    {D a₁ b₁ a₂ b₂ : Polynomial F} {L : ℕ}
    (hb : ¬ (b₁.Monic ∧ b₂.Monic))
    (hdeg₁ : a₁.natDegree + L ≤ b₁.natDegree)
    (hdeg₂ : a₂.natDegree + L ≤ b₂.natDegree) :
    (∑ w ∈ polyDegLt F L,
      if IsCoprime (a₁ * w + b₁) D ∧ IsCoprime (a₂ * w + b₂) D then
        polyMu (a₁ * w + b₁) * polyMu (a₂ * w + b₂) else 0) = 0 := by
  apply Finset.sum_eq_zero
  intro w hw
  split_ifs
  · rcases not_and_or.mp hb with hb₁ | hb₂
    · rw [polyMu_eq_zero_of_not_monic (fun h => hb₁ ((monic_affine_iff hdeg₁ hw).mp h)), zero_mul]
    · rw [polyMu_eq_zero_of_not_monic (fun h => hb₂ ((monic_affine_iff hdeg₂ hw).mp h)), mul_zero]
  · rfl






def GWXProp73MonicMobiusInput : Prop :=
  ∀ (F : Type) [Field F] [Fintype F], let q := Fintype.card F
  Odd q → 10^200 < q →
  ∀ (D : Polynomial F) (L : ℕ) (a₁ b₁ : Polynomial F),
    13 ≤ L → D ≠ 0 → a₁ ≠ 0 → b₁.Monic → IsCoprime a₁ b₁ →
    a₁.natDegree + L ≤ b₁.natDegree →
    (|∑ w ∈ polyDegLt F L,
        if IsCoprime (a₁ * w + b₁) D then polyMu (a₁ * w + b₁) else 0| ≤
      (10 : ℝ) ^ (L + 2 * b₁.natDegree + D.natDegree + 1) *
        (q : ℝ) ^ ((3 : ℝ) * L / 4 + 3)) ∧
    (∀ (a₂ b₂ : Polynomial F),
      a₂ ≠ 0 → b₂.Monic → IsCoprime a₁ a₂ → IsCoprime (a₁ * a₂) D →
      a₁ * b₂ - a₂ * b₁ = D →
      a₂.natDegree + L ≤ b₂.natDegree →
      |∑ w ∈ polyDegLt F L,
        if IsCoprime (a₁ * w + b₁) D ∧ IsCoprime (a₂ * w + b₂) D then
          polyMu (a₁ * w + b₁) * polyMu (a₂ * w + b₂) else 0| ≤
      (10 : ℝ) ^ (L + 2 * (b₁.natDegree + b₂.natDegree) + D.natDegree + 1) *
        (q : ℝ) ^ ((3 : ℝ) * L / 4 + 3))



theorem discrCharSumEstimate_of_gwxProp73_monicMobius (h73 : GWXProp73MonicMobiusInput) :
    DiscriminantCharSumEstimate := by
  intro F _ _ q hodd hq D L a₁ b₁ hL hD0 ha₁ hb₁ hcop₁ hdeg₁
  have hinst := h73 F hodd hq D L a₁ b₁ hL hD0 ha₁ hb₁ hcop₁ hdeg₁
  refine ⟨?_, ?_⟩
  · rw [← abs_sum_polyMu_affine_eq_discr hodd hb₁ hdeg₁]
    exact hinst.1
  · intro a₂ b₂ ha₂ hb₂ hcop12 hcopD hdet hdeg₂
    rw [← abs_sum_polyMu_affine_pair_eq_discr hodd hb₁ hb₂ hdeg₁ hdeg₂ hdet hcopD]
    exact hinst.2 a₂ b₂ ha₂ hb₂ hcop12 hcopD hdet hdeg₂




theorem affineMobiusEstimate_of_gwxProp73_monicMobius (h73 : GWXProp73MonicMobiusInput) :
    AffineMobiusEstimate :=
  affineMobiusEstimate_of_discrCharSum (discrCharSumEstimate_of_gwxProp73_monicMobius h73)




theorem affineMobiusEstimate_of_gwxProp73_discr (hD : DiscriminantCharSumEstimate) :
    AffineMobiusEstimate :=
  affineMobiusEstimate_of_discrCharSum hD

end
end PolynomialGoldbach

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.R8_DiscrIncidenceCodimPart01
section
section



open Polynomial MvPolynomial
open scoped BigOperators Classical

namespace GouDiscrIncidenceCodim

noncomputable section



section DimToolkit



set_option synthInstance.maxHeartbeats 200000 in
theorem ringKrullDim_le_of_isIntegral {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : f.IsIntegral) :
    ringKrullDim S ≤ ringKrullDim R := by
  let _ : Algebra R S := f.toAlgebra
  have _ : Algebra.IsIntegral R S := ⟨hf⟩
  apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap f)
  intro p q hpq
  exact Ideal.IsIntegral.under_lt_under (R := R) hpq



set_option synthInstance.maxHeartbeats 200000 in
theorem ringKrullDim_le_of_isIntegral_of_injective {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hinj : Function.Injective f) (hf : f.IsIntegral) :
    ringKrullDim R ≤ ringKrullDim S := by
  let _ : Algebra R S := f.toAlgebra
  have _ : Algebra.IsIntegral R S := ⟨hf⟩
  have _ : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).mpr hinj
  rw [ringKrullDim, ringKrullDim, Order.krullDim, Order.krullDim]
  refine iSup_le fun l => ?_
  have hex : ∀ (m : ℕ) (p : Fin (m + 1) → PrimeSpectrum R), StrictMono p →
      ∃ q : Fin (m + 1) → PrimeSpectrum S, StrictMono q ∧
        ∀ i, (q i).asIdeal.LiesOver (p i).asIdeal := by
    intro m
    induction m with
    | zero =>
      intro p _
      obtain ⟨Q, _, hQ, hQover⟩ :=
        Ideal.exists_ideal_over_prime_of_isIntegral (S := S) (p 0).asIdeal (⊥ : Ideal S) (by simp)
      refine ⟨fun _ => ⟨Q, hQ⟩, fun a b hab => absurd hab (by omega), fun i => ?_⟩
      fin_cases i
      exact ⟨hQover.symm⟩
    | succ m ih =>
      intro p hp
      obtain ⟨q, hq_mono, hq_over⟩ := ih (fun i => p i.castSucc) (fun a b hab => hp hab)
      have hle : (p (Fin.last m).castSucc).asIdeal ≤ (p (Fin.last (m + 1))).asIdeal :=
        (hp (by simp [Fin.lt_def])).le
      have hle' : (q (Fin.last m)).asIdeal.comap (algebraMap R S) ≤ (p (Fin.last (m + 1))).asIdeal := by
        change Ideal.under R (q (Fin.last m)).asIdeal ≤ _
        rwa [← (hq_over (Fin.last m)).over]
      obtain ⟨Qtop, hQge, hQprime, hQover⟩ :=
        Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime (S := S)
          (p (Fin.last (m + 1))).asIdeal (q (Fin.last m)).asIdeal hle'
      have hQgt : q (Fin.last m) < ⟨Qtop, hQprime⟩ := by
        refine lt_of_le_of_ne hQge ?_
        intro heq
        have hpeq : (p (Fin.last m).castSucc).asIdeal = (p (Fin.last (m + 1))).asIdeal := by
          rw [(hq_over (Fin.last m)).over, heq, ← hQover]
        have hlt := hp (show (Fin.last m).castSucc < Fin.last (m + 1) by simp [Fin.lt_def])
        exact hlt.ne (PrimeSpectrum.ext hpeq)
      refine ⟨Fin.snoc q ⟨Qtop, hQprime⟩, ?_, ?_⟩
      · intro a b hab
        revert hab
        refine Fin.lastCases ?_ (fun b' => ?_) b
        · refine Fin.lastCases (fun h => absurd h (lt_irrefl _)) (fun a' _ => ?_) a
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          exact lt_of_le_of_lt (hq_mono.monotone (Fin.le_last a')) hQgt
        · refine Fin.lastCases (fun h => absurd h (by simp [Fin.lt_def])) (fun a' h => ?_) a
          simp only [Fin.snoc_castSucc]
          exact hq_mono (Fin.castSucc_lt_castSucc_iff.mp h)
      · intro i
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · simp only [Fin.snoc_last]; exact ⟨hQover.symm⟩
        · simp only [Fin.snoc_castSucc]; exact hq_over i'
  obtain ⟨q, hq_mono, _⟩ := hex l.length l l.strictMono
  let lS : LTSeries (PrimeSpectrum S) := ⟨l.length, q, fun i => hq_mono (Fin.castSucc_lt_succ (i := i))⟩
  exact le_iSup (fun s : LTSeries (PrimeSpectrum S) => (s.length : WithBot ℕ∞)) lS

set_option synthInstance.maxHeartbeats 200000 in
theorem ringKrullDim_eq_of_isIntegral_of_injective {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hinj : Function.Injective f) (hf : f.IsIntegral) :
    ringKrullDim S = ringKrullDim R :=
  le_antisymm (ringKrullDim_le_of_isIntegral f hf)
    (ringKrullDim_le_of_isIntegral_of_injective f hinj hf)


set_option synthInstance.maxHeartbeats 200000 in
theorem ringKrullDim_localization_away_le {R : Type*} [CommRing R] (g : R) :
    ringKrullDim (Localization.Away g) ≤ ringKrullDim R := by
  apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R (Localization.Away g)))
  intro p q hpq
  exact (IsLocalization.orderEmbedding (Submonoid.powers g) (Localization.Away g)).strictMono hpq


set_option synthInstance.maxHeartbeats 200000 in
theorem ringKrullDim_le_of_surjective {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hsurj : Function.Surjective f) :
    ringKrullDim S ≤ ringKrullDim R := by
  rw [← ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hsurj)]
  exact ringKrullDim_quotient_le _


set_option synthInstance.maxHeartbeats 200000 in
theorem ringKrullDim_quotient_radical {R : Type*} [CommRing R] (I : Ideal R) :
    ringKrullDim (R ⧸ I.radical) = ringKrullDim (R ⧸ I) := by
  rw [ringKrullDim_quotient, ringKrullDim_quotient]
  have h : PrimeSpectrum.zeroLocus (I.radical : Set R) = PrimeSpectrum.zeroLocus (I : Set R) :=
    PrimeSpectrum.zeroLocus_radical I
  rw [h]



set_option synthInstance.maxHeartbeats 200000 in
theorem ringKrullDim_quotient_iInf_le {R : Type*} [CommRing R] {ι : Type*} [Finite ι]
    (I : ι → Ideal R) (d : WithBot ℕ∞) (h : ∀ i, ringKrullDim (R ⧸ I i) ≤ d) :
    ringKrullDim (R ⧸ ⨅ i, I i) ≤ d := by
  rw [ringKrullDim_quotient, Order.krullDim]
  refine iSup_le fun l => ?_
  have hmem0 : (⨅ i, I i) ≤ (l 0).1.asIdeal := (PrimeSpectrum.mem_zeroLocus _ _).mp (l 0).2
  have hex : ∃ i : ι, I i ≤ (l 0).1.asIdeal := by
    have _ : Fintype ι := Fintype.ofFinite ι
    have hfin : (Finset.univ.inf I) ≤ (l 0).1.asIdeal := by
      simpa [Finset.inf_eq_iInf] using hmem0
    obtain ⟨i, _, hi⟩ := (Ideal.IsPrime.inf_le' (l 0).1.isPrime).mp hfin
    exact ⟨i, hi⟩
  obtain ⟨i, hi⟩ := hex
  let l' : LTSeries (PrimeSpectrum.zeroLocus (I i : Set R)) :=
    { length := l.length
      toFun := fun k => ⟨(l k).1, (PrimeSpectrum.mem_zeroLocus _ _).mpr
        (hi.trans (l.strictMono.monotone (Fin.zero_le k)))⟩
      step := fun k => l.step k }
  calc (l.length : WithBot ℕ∞) = (l'.length : WithBot ℕ∞) := rfl
    _ ≤ Order.krullDim (PrimeSpectrum.zeroLocus (I i : Set R)) := by
        rw [Order.krullDim]
        exact le_iSup (fun s : LTSeries _ => (s.length : WithBot ℕ∞)) l'
    _ = ringKrullDim (R ⧸ I i) := (ringKrullDim_quotient (I i)).symm
    _ ≤ d := h i



set_option synthInstance.maxHeartbeats 200000 in
lemma ringKrullDim_eq_and_trdeg_eq_of_noether {k D : Type*} [Field k] [CommRing D] [IsDomain D]
    [Algebra k D] {s : ℕ} (g : MvPolynomial (Fin s) k →ₐ[k] D)
    (hinj : Function.Injective g) (hint : g.IsIntegral) :
    ringKrullDim D = (s : WithBot ℕ∞) ∧ Algebra.trdeg k D = (s : Cardinal) := by
  have hdim : ringKrullDim D = (s : WithBot ℕ∞) := by
    rw [ringKrullDim_eq_of_isIntegral_of_injective g.toRingHom hinj hint,
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
      zero_add, Nat.card_eq_fintype_card, Fintype.card_fin]
  have htr : Algebra.trdeg k D = (s : Cardinal) := by
    let x : Fin s → D := fun i => g (MvPolynomial.X i)
    have hind : AlgebraicIndependent k x :=
      (MvPolynomial.algebraicIndependent_X (Fin s) k).map' (f := g) hinj
    have hrange : Algebra.adjoin k (Set.range x) = g.range := by
      apply le_antisymm
      · rw [Algebra.adjoin_le_iff]
        rintro _ ⟨i, rfl⟩
        exact ⟨MvPolynomial.X i, rfl⟩
      · rintro _ ⟨p, rfl⟩
        induction p using MvPolynomial.induction_on with
        | C c =>
          change g (algebraMap k _ c) ∈ _
          rw [AlgHom.commutes]
          exact Subalgebra.algebraMap_mem _ c
        | add p q hp hq =>
          rw [g.map_add]
          exact Subalgebra.add_mem _ hp hq
        | mul_X p i hp =>
          rw [g.map_mul]
          exact Subalgebra.mul_mem _ hp (Algebra.subset_adjoin ⟨i, rfl⟩)
    have halg : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range x)) D := by
      have hint' : Algebra.IsIntegral (Algebra.adjoin k (Set.range x)) D := by
        constructor
        intro d
        obtain ⟨P, hPm, hPd⟩ := hint d
        refine ⟨P.map (RingHom.codRestrict g.toRingHom (Algebra.adjoin k (Set.range x))
          (fun a => hrange ▸ ⟨a, rfl⟩)), hPm.map _, ?_⟩
        rw [Polynomial.eval₂_map]
        exact hPd
      exact hint'.isAlgebraic
    have htb : IsTranscendenceBasis k x :=
      (isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic).mpr ⟨hind, halg⟩
    have hcard := htb.lift_cardinalMk_eq_trdeg
    simpa using hcard.symm
  exact ⟨hdim, htr⟩




set_option synthInstance.maxHeartbeats 200000 in
theorem ringKrullDim_le_of_injective_of_fg {k A B : Type*} [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra.FiniteType k A] [Algebra.FiniteType k B]
    (f : A →ₐ[k] B) (hinj : Function.Injective f) :
    ringKrullDim A ≤ ringKrullDim B := by
  by_cases hA : Subsingleton A
  · rw [ringKrullDim_eq_bot_of_subsingleton]
    exact bot_le
  have _ : Nontrivial A := not_subsingleton_iff_nontrivial.mp hA
  rw [ringKrullDim, Order.krullDim]
  refine iSup_le fun l => ?_

  have _ : (l 0).asIdeal.IsPrime := (l 0).isPrime
  obtain ⟨p₀, hp₀_min, hp₀_le⟩ := Ideal.exists_minimalPrimes_le (J := (l 0).asIdeal) bot_le
  have hp₀_prime : p₀.IsPrime := hp₀_min.1.1

  let S := p₀.primeCompl
  have hexQ : ∃ Q : Ideal B, Q.IsPrime ∧ Q.comap f.toRingHom = p₀ := by
    have hdisj : Disjoint (S.map f.toRingHom : Set B) ((⊥ : Ideal B) : Set B) := by
      rw [Set.disjoint_left]
      rintro _ ⟨a, ha, rfl⟩ h0
      have ha0 : a = 0 := hinj (by simpa using h0)
      exact ha (ha0 ▸ p₀.zero_mem)
    obtain ⟨Q, hQ_prime, _, hQ_disj⟩ := Ideal.exists_le_prime_disjoint (⊥ : Ideal B) (S.map f.toRingHom) hdisj.symm
    refine ⟨Q, hQ_prime, ?_⟩
    have hcomap_le : Q.comap f.toRingHom ≤ p₀ := by
      intro a ha
      by_contra hnot
      exact Set.disjoint_left.mp hQ_disj ha ⟨a, hnot, rfl⟩
    exact (hp₀_min.2 ⟨hQ_prime.comap f.toRingHom, bot_le⟩ hcomap_le).antisymm hcomap_le |>.symm
  obtain ⟨Q, hQ_prime, hQ_comap⟩ := hexQ
  have _ : Q.IsPrime := hQ_prime

  let fbar : (A ⧸ p₀) →ₐ[k] (B ⧸ Q) :=
    Ideal.Quotient.liftₐ p₀ ((Ideal.Quotient.mkₐ k Q).comp f) (fun a ha => by
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      rw [← hQ_comap] at ha
      exact ha)
  have hfbar_inj : Function.Injective fbar := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.eq_zero_iff_mem]
    have hfa : f a ∈ Q := (Ideal.Quotient.eq_zero_iff_mem).mp hx
    rw [← hQ_comap]
    exact hfa

  obtain ⟨s₁, g₁, hg₁_inj, hg₁_int⟩ := exists_integral_inj_algHom_of_fg k (A ⧸ p₀)
  obtain ⟨s₂, g₂, hg₂_inj, hg₂_int⟩ := exists_integral_inj_algHom_of_fg k (B ⧸ Q)
  obtain ⟨hdim₁, htr₁⟩ := ringKrullDim_eq_and_trdeg_eq_of_noether g₁ hg₁_inj hg₁_int
  obtain ⟨hdim₂, htr₂⟩ := ringKrullDim_eq_and_trdeg_eq_of_noether g₂ hg₂_inj hg₂_int
  have hs_le : s₁ ≤ s₂ := by
    have htr_le := lift_trdeg_le_of_injective fbar hfbar_inj
    rw [htr₁, htr₂] at htr_le
    simpa using htr_le

  let l0 : LTSeries (PrimeSpectrum.zeroLocus (p₀ : Set A)) :=
    { length := l.length
      toFun := fun i => ⟨l i, (PrimeSpectrum.mem_zeroLocus _ _).mpr
        (hp₀_le.trans (l.strictMono.monotone (Fin.zero_le i)))⟩
      step := fun i => l.step i }
  calc (l.length : WithBot ℕ∞)
      = (l0.length : WithBot ℕ∞) := rfl
    _ ≤ Order.krullDim (PrimeSpectrum.zeroLocus (p₀ : Set A)) := by
        rw [Order.krullDim]
        exact le_iSup (fun s : LTSeries _ => (s.length : WithBot ℕ∞)) l0
    _ = ringKrullDim (A ⧸ p₀) := (ringKrullDim_quotient p₀).symm
    _ = (s₁ : WithBot ℕ∞) := hdim₁
    _ ≤ (s₂ : WithBot ℕ∞) := by exact_mod_cast hs_le
    _ = ringKrullDim (B ⧸ Q) := hdim₂.symm
    _ ≤ ringKrullDim B := ringKrullDim_quotient_le Q




set_option synthInstance.maxHeartbeats 200000 in
theorem krullDim_closure_range_comap_le {k A B : Type*} [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra.FiniteType k A] [Algebra.FiniteType k B]
    (φ : A →ₐ[k] B) :
    Order.krullDim (closure (Set.range (PrimeSpectrum.comap φ.toRingHom))) ≤ ringKrullDim B := by
  have hcl : closure (Set.range (PrimeSpectrum.comap φ.toRingHom)) =
      PrimeSpectrum.zeroLocus (RingHom.ker φ.toRingHom : Set A) :=
    PrimeSpectrum.closure_range_comap φ.toRingHom
  rw [hcl, ← ringKrullDim_quotient]
  let φbar : (A ⧸ RingHom.ker φ.toRingHom) →ₐ[k] B :=
    Ideal.Quotient.liftₐ (RingHom.ker φ.toRingHom) φ (fun _ ha => ha)
  have hφbar_inj : Function.Injective φbar := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact hx
  exact ringKrullDim_le_of_injective_of_fg φbar hφbar_inj

end DimToolkit



section IncidenceSetup

variable (k : Type) [Field k]


set_option synthInstance.maxHeartbeats 200000 in
abbrev CoordX0 (L : ℕ) := MvPolynomial (Fin L) k


set_option synthInstance.maxHeartbeats 200000 in
abbrev CoordV (r : ℕ) := MvPolynomial (Fin r) k


set_option synthInstance.maxHeartbeats 200000 in
abbrev CoordX (L r : ℕ) := MvPolynomial (Fin L ⊕ Fin r) k


set_option synthInstance.maxHeartbeats 200000 in
abbrev AmbPoly0 (L j : ℕ) := MvPolynomial (Fin L ⊕ Fin j) k


set_option synthInstance.maxHeartbeats 200000 in
abbrev AmbPoly (L r j : ℕ) := MvPolynomial (Fin L ⊕ Fin r ⊕ Fin j) k


set_option synthInstance.maxHeartbeats 200000 in
def diagPairs (j : ℕ) : Finset (Fin j × Fin j) :=
  Finset.univ.filter (fun p : Fin j × Fin j => p.1 ≠ p.2)


set_option synthInstance.maxHeartbeats 200000 in
def diagProd0 (L j : ℕ) : AmbPoly0 k L j :=
  ∏ p ∈ diagPairs j, (MvPolynomial.X (Sum.inr p.1) - MvPolynomial.X (Sum.inr p.2))


set_option synthInstance.maxHeartbeats 200000 in
def diagProd (L r j : ℕ) : AmbPoly k L r j :=
  ∏ p ∈ diagPairs j,
    (MvPolynomial.X (Sum.inr (Sum.inr p.1)) - MvPolynomial.X (Sum.inr (Sum.inr p.2)))


set_option synthInstance.maxHeartbeats 200000 in
abbrev AmbRing0 (L j : ℕ) := Localization.Away (diagProd0 k L j)


set_option synthInstance.maxHeartbeats 200000 in
abbrev AmbRing (L r j : ℕ) := Localization.Away (diagProd k L r j)


set_option synthInstance.maxHeartbeats 200000 in
lemma finiteType_localization_away {R : Type*} [CommRing R] [Algebra k R]
    [hR : Algebra.FiniteType k R] (g : R) :
    Algebra.FiniteType k (Localization.Away g) :=
  Algebra.FiniteType.trans hR
    (IsLocalization.finiteType_of_monoid_fg (Submonoid.powers g) (Localization.Away g))

set_option synthInstance.maxHeartbeats 200000 in
instance instFiniteTypeAmbRing0 (L j : ℕ) : Algebra.FiniteType k (AmbRing0 k L j) :=
  finiteType_localization_away k (diagProd0 k L j)

set_option synthInstance.maxHeartbeats 200000 in
instance instFiniteTypeAmbRing (L r j : ℕ) : Algebra.FiniteType k (AmbRing k L r j) :=
  finiteType_localization_away k (diagProd k L r j)


set_option synthInstance.maxHeartbeats 200000 in
def wVar0 {L j : ℕ} (ℓ : Fin L) : AmbRing0 k L j :=
  algebraMap (AmbPoly0 k L j) (AmbRing0 k L j) (MvPolynomial.X (Sum.inl ℓ))

set_option synthInstance.maxHeartbeats 200000 in
def xVar0 {L j : ℕ} (ν : Fin j) : AmbRing0 k L j :=
  algebraMap (AmbPoly0 k L j) (AmbRing0 k L j) (MvPolynomial.X (Sum.inr ν))


set_option synthInstance.maxHeartbeats 200000 in
def wVar {L r j : ℕ} (ℓ : Fin L) : AmbRing k L r j :=
  algebraMap (AmbPoly k L r j) (AmbRing k L r j) (MvPolynomial.X (Sum.inl ℓ))

set_option synthInstance.maxHeartbeats 200000 in
def vVar {L r j : ℕ} (m : Fin r) : AmbRing k L r j :=
  algebraMap (AmbPoly k L r j) (AmbRing k L r j) (MvPolynomial.X (Sum.inr (Sum.inl m)))

set_option synthInstance.maxHeartbeats 200000 in
def xVar {L r j : ℕ} (ν : Fin j) : AmbRing k L r j :=
  algebraMap (AmbPoly k L r j) (AmbRing k L r j) (MvPolynomial.X (Sum.inr (Sum.inr ν)))


set_option synthInstance.maxHeartbeats 200000 in
def fromCoordV (L r j : ℕ) : CoordV k r →ₐ[k] AmbRing k L r j :=
  (IsScalarTower.toAlgHom k (AmbPoly k L r j) (AmbRing k L r j)).comp
    (MvPolynomial.rename (fun m => Sum.inr (Sum.inl m)))


set_option synthInstance.maxHeartbeats 200000 in
def fromCoordX0 (L j : ℕ) : CoordX0 k L →ₐ[k] AmbRing0 k L j :=
  (IsScalarTower.toAlgHom k (AmbPoly0 k L j) (AmbRing0 k L j)).comp
    (MvPolynomial.rename Sum.inl)


set_option synthInstance.maxHeartbeats 200000 in
def fromCoordX (L r j : ℕ) : CoordX k L r →ₐ[k] AmbRing k L r j :=
  (IsScalarTower.toAlgHom k (AmbPoly k L r j) (AmbRing k L r j)).comp
    (MvPolynomial.rename (Sum.elim Sum.inl (fun m => Sum.inr (Sum.inl m))))

set_option synthInstance.maxHeartbeats 200000 in
lemma isUnit_xVar0_sub {L j : ℕ} {a b : Fin j} (hab : a ≠ b) :
    IsUnit (xVar0 k (L := L) a - xVar0 k (L := L) b) := by
  have hmem : (a, b) ∈ diagPairs j := Finset.mem_filter.mpr ⟨Finset.mem_univ (a, b), hab⟩
  have hdvd : (MvPolynomial.X (Sum.inr a) - MvPolynomial.X (Sum.inr b) : AmbPoly0 k L j) ∣
      diagProd0 k L j := by
    unfold diagProd0
    rw [← Finset.mul_prod_erase _ _ hmem]
    exact dvd_mul_right _ _
  have hu : IsUnit (algebraMap (AmbPoly0 k L j) (AmbRing0 k L j) (diagProd0 k L j)) :=
    IsLocalization.Away.algebraMap_isUnit (diagProd0 k L j)
  rcases hdvd with ⟨c, hc⟩
  have hu' : IsUnit (algebraMap (AmbPoly0 k L j) (AmbRing0 k L j)
      (MvPolynomial.X (Sum.inr a) - MvPolynomial.X (Sum.inr b)) *
      algebraMap (AmbPoly0 k L j) (AmbRing0 k L j) c) := by
    rw [← map_mul, ← hc]; exact hu
  have hsub := isUnit_of_mul_isUnit_left hu'
  rwa [map_sub] at hsub

set_option synthInstance.maxHeartbeats 200000 in
lemma isUnit_xVar_sub {L r j : ℕ} {a b : Fin j} (hab : a ≠ b) :
    IsUnit (xVar k (L := L) (r := r) a - xVar k (L := L) (r := r) b) := by
  have hmem : (a, b) ∈ diagPairs j := Finset.mem_filter.mpr ⟨Finset.mem_univ (a, b), hab⟩
  have hdvd : (MvPolynomial.X (Sum.inr (Sum.inr a)) - MvPolynomial.X (Sum.inr (Sum.inr b)) :
      AmbPoly k L r j) ∣ diagProd k L r j := by
    unfold diagProd
    rw [← Finset.mul_prod_erase _ _ hmem]
    exact dvd_mul_right _ _
  have hu : IsUnit (algebraMap (AmbPoly k L r j) (AmbRing k L r j) (diagProd k L r j)) :=
    IsLocalization.Away.algebraMap_isUnit (diagProd k L r j)
  rcases hdvd with ⟨c, hc⟩
  have hu' : IsUnit (algebraMap (AmbPoly k L r j) (AmbRing k L r j)
      (MvPolynomial.X (Sum.inr (Sum.inr a)) - MvPolynomial.X (Sum.inr (Sum.inr b))) *
      algebraMap (AmbPoly k L r j) (AmbRing k L r j) c) := by
    rw [← map_mul, ← hc]; exact hu
  have hsub := isUnit_of_mul_isUnit_left hu'
  rwa [map_sub] at hsub


set_option synthInstance.maxHeartbeats 200000 in
def Wpoly0 (L j : ℕ) : (AmbRing0 k L j)[X] :=
  ∑ ℓ : Fin L, Polynomial.monomial ℓ.1 (wVar0 k ℓ)

set_option synthInstance.maxHeartbeats 200000 in
def Wpoly (L r j : ℕ) : (AmbRing k L r j)[X] :=
  ∑ ℓ : Fin L, Polynomial.monomial ℓ.1 (wVar k ℓ)

set_option synthInstance.maxHeartbeats 200000 in
def Vpoly (L r j : ℕ) : (AmbRing k L r j)[X] :=
  ∑ m : Fin r, Polynomial.monomial m.1 (vVar k m)

set_option synthInstance.maxHeartbeats 200000 in
def Fpoly0 {L j s : ℕ} (a b : Fin s → k[X]) (i : Fin s) : (AmbRing0 k L j)[X] :=
  (a i).map (algebraMap k (AmbRing0 k L j)) * Wpoly0 k L j +
    (b i).map (algebraMap k (AmbRing0 k L j))

set_option synthInstance.maxHeartbeats 200000 in
def Fpoly {L r j s : ℕ} (a b : Fin s → k[X]) (i : Fin s) : (AmbRing k L r j)[X] :=
  (a i).map (algebraMap k (AmbRing k L r j)) * Wpoly k L r j +
    (b i).map (algebraMap k (AmbRing k L r j))

set_option synthInstance.maxHeartbeats 200000 in
def Gpoly {L r j s : ℕ} (a b : Fin s → k[X]) (i : Fin s) : (AmbRing k L r j)[X] :=
  (Fpoly k a b i).derivative +
    (a i).map (algebraMap k (AmbRing k L r j)) * Vpoly k L r j


set_option synthInstance.maxHeartbeats 200000 in
def incidenceIdeal {L r j s : ℕ} (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s) :
    Ideal (AmbRing k L r j) :=
  ⨆ ν : Fin j,
    (⨅ i : Fin s, Ideal.span {(Fpoly k a b i).eval (xVar k ν), (Gpoly k a b i).eval (xVar k ν)}) ⊓
      Ideal.span {(D.map (algebraMap k _)).eval (xVar k ν),
        (Fpoly k a b ⟨0, hs⟩).eval (xVar k ν)}


set_option synthInstance.maxHeartbeats 200000 in
def incidenceIdealZeroProd {L r j s : ℕ} (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s) :
    Ideal (AmbRing k L r j) :=
  ⨆ ν : Fin j,
    (⨅ i : Fin s, Ideal.span {(Fpoly k a b i).eval (xVar k ν),
        (Fpoly k a b i).derivative.eval (xVar k ν)}) ⊓
      Ideal.span {(D.map (algebraMap k _)).eval (xVar k ν),
        (Fpoly k a b ⟨0, hs⟩).eval (xVar k ν)}


set_option synthInstance.maxHeartbeats 200000 in
def incidenceIdealSlice0 {L j s : ℕ} (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s) :
    Ideal (AmbRing0 k L j) :=
  ⨆ ν : Fin j,
    (⨅ i : Fin s, Ideal.span {(Fpoly0 k a b i).eval (xVar0 k ν),
        (Fpoly0 k a b i).derivative.eval (xVar0 k ν)}) ⊓
      Ideal.span {(D.map (algebraMap k _)).eval (xVar0 k ν),
        (Fpoly0 k a b ⟨0, hs⟩).eval (xVar0 k ν)}



set_option synthInstance.maxHeartbeats 200000 in
def permAmbPoly {L r j : ℕ} (σ : Equiv.Perm (Fin j)) : AmbPoly k L r j ≃ₐ[k] AmbPoly k L r j :=
  MvPolynomial.renameEquiv k (Equiv.sumCongr (Equiv.refl (Fin L))
    (Equiv.sumCongr (Equiv.refl (Fin r)) σ))

set_option synthInstance.maxHeartbeats 200000 in
lemma permAmbPoly_diagProd {L r j : ℕ} (σ : Equiv.Perm (Fin j)) :
    permAmbPoly k σ (diagProd k L r j) = diagProd k L r j := by
  simp only [permAmbPoly, diagProd, map_prod, map_sub, renameEquiv_apply, rename_X]
  refine Finset.prod_bij (fun p _ => (σ p.1, σ p.2)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [diagPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact fun h => hp (σ.injective h)
  · intro p₁ _ p₂ _ h
    exact Prod.ext (σ.injective (congrArg Prod.fst h)) (σ.injective (congrArg Prod.snd h))
  · intro q hq
    refine ⟨(σ⁻¹ q.1, σ⁻¹ q.2), ?_, by simp⟩
    simp only [diagPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    exact fun h => hq (σ⁻¹.injective h)
  · intro p _; rfl



set_option synthInstance.maxHeartbeats 200000 in
def liftAmbRingHom {L r j : ℕ} (f : AmbPoly k L r j →ₐ[k] AmbRing k L r j)
    (hf : IsUnit (f (diagProd k L r j))) : AmbRing k L r j →ₐ[k] AmbRing k L r j where
  toRingHom := IsLocalization.Away.lift (diagProd k L r j) hf
  commutes' c := by
    change IsLocalization.Away.lift (diagProd k L r j) hf
      (algebraMap (AmbPoly k L r j) (AmbRing k L r j) (MvPolynomial.C c)) = _
    rw [IsLocalization.Away.lift_eq]
    exact f.commutes c

set_option synthInstance.maxHeartbeats 200000 in
lemma liftAmbRingHom_algebraMap {L r j : ℕ} (f : AmbPoly k L r j →ₐ[k] AmbRing k L r j)
    (hf : IsUnit (f (diagProd k L r j))) (p : AmbPoly k L r j) :
    liftAmbRingHom k f hf (algebraMap (AmbPoly k L r j) (AmbRing k L r j) p) = f p :=
  IsLocalization.Away.lift_eq (x := diagProd k L r j) hf p


set_option synthInstance.maxHeartbeats 200000 in
def permAmbRing (L r j : ℕ) (σ : Equiv.Perm (Fin j)) : AmbRing k L r j ≃ₐ[k] AmbRing k L r j :=
  let toF (τ : Equiv.Perm (Fin j)) : AmbPoly k L r j →ₐ[k] AmbRing k L r j :=
    (IsScalarTower.toAlgHom k (AmbPoly k L r j) (AmbRing k L r j)).comp (permAmbPoly k τ).toAlgHom
  have hunit : ∀ τ : Equiv.Perm (Fin j), IsUnit (toF τ (diagProd k L r j)) := by
    intro τ
    change IsUnit (algebraMap _ _ (permAmbPoly k τ (diagProd k L r j)))
    rw [permAmbPoly_diagProd]
    exact IsLocalization.Away.algebraMap_isUnit (diagProd k L r j)
  have hcomp : ∀ (σ₁ σ₂ : Equiv.Perm (Fin j)), σ₁ * σ₂ = 1 →
      (liftAmbRingHom k (toF σ₁) (hunit σ₁)).comp (liftAmbRingHom k (toF σ₂) (hunit σ₂)) =
        AlgHom.id k (AmbRing k L r j) := by
    intro σ₁ σ₂ h12
    apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers (diagProd k L r j))
    apply MvPolynomial.ringHom_ext
    · intro c
      change liftAmbRingHom k (toF σ₁) (hunit σ₁) (liftAmbRingHom k (toF σ₂) (hunit σ₂)
        (algebraMap k (AmbRing k L r j) c)) = algebraMap k (AmbRing k L r j) c
      rw [AlgHom.commutes, AlgHom.commutes]
    · intro idx
      change liftAmbRingHom k (toF σ₁) (hunit σ₁) (liftAmbRingHom k (toF σ₂) (hunit σ₂)
        (algebraMap (AmbPoly k L r j) (AmbRing k L r j) (MvPolynomial.X idx))) =
        algebraMap (AmbPoly k L r j) (AmbRing k L r j) (MvPolynomial.X idx)
      rw [liftAmbRingHom_algebraMap]
      change liftAmbRingHom k (toF σ₁) (hunit σ₁)
        (algebraMap (AmbPoly k L r j) (AmbRing k L r j) (permAmbPoly k σ₂ (MvPolynomial.X idx))) = _
      rw [liftAmbRingHom_algebraMap]
      change algebraMap (AmbPoly k L r j) (AmbRing k L r j)
        (permAmbPoly k σ₁ (permAmbPoly k σ₂ (MvPolynomial.X idx))) = _
      rcases idx with ℓ | m | ν
      · simp [permAmbPoly]
      · simp [permAmbPoly]
      · have hν : σ₁ (σ₂ ν) = ν := by
          have := congrArg (fun τ : Equiv.Perm (Fin j) => τ ν) h12
          simpa [Equiv.Perm.mul_apply] using this
        simp [permAmbPoly, hν]
  AlgEquiv.ofAlgHom
    (liftAmbRingHom k (toF σ) (hunit σ))
    (liftAmbRingHom k (toF σ⁻¹) (hunit σ⁻¹))
    (hcomp σ σ⁻¹ (mul_inv_cancel σ))
    (hcomp σ⁻¹ σ (inv_mul_cancel σ))

set_option synthInstance.maxHeartbeats 200000 in
@[simp]
lemma permAmbRing_wVar {L r j : ℕ} (σ : Equiv.Perm (Fin j)) (ℓ : Fin L) :
    permAmbRing k L r j σ (wVar k (L := L) (r := r) (j := j) ℓ) = wVar k ℓ := by
  unfold permAmbRing wVar
  simp [AlgEquiv.ofAlgHom_apply, liftAmbRingHom_algebraMap, permAmbPoly]

set_option synthInstance.maxHeartbeats 200000 in
@[simp]
lemma permAmbRing_vVar {L r j : ℕ} (σ : Equiv.Perm (Fin j)) (m : Fin r) :
    permAmbRing k L r j σ (vVar k (L := L) (r := r) (j := j) m) = vVar k m := by
  unfold permAmbRing vVar
  simp [AlgEquiv.ofAlgHom_apply, liftAmbRingHom_algebraMap, permAmbPoly]

set_option synthInstance.maxHeartbeats 200000 in
@[simp]
lemma permAmbRing_xVar {L r j : ℕ} (σ : Equiv.Perm (Fin j)) (ν : Fin j) :
    permAmbRing k L r j σ (xVar k (L := L) (r := r) (j := j) ν) = xVar k (σ ν) := by
  unfold permAmbRing xVar
  simp [AlgEquiv.ofAlgHom_apply, liftAmbRingHom_algebraMap, permAmbPoly]



set_option synthInstance.maxHeartbeats 200000 in
lemma isUnit_hermiteDenom {L r j : ℕ} (ν : Fin j) :
    IsUnit (∏ μ ∈ Finset.univ.erase ν, (xVar k (L := L) (r := r) ν - xVar k μ) ^ 2) := by
  refine Finset.prod_induction _ IsUnit (fun _ _ ha hb => ha.mul hb) isUnit_one (fun μ hμ => ?_)
  exact (isUnit_xVar_sub k (Finset.ne_of_mem_erase hμ).symm).pow 2



set_option synthInstance.maxHeartbeats 200000 in
def hermitePoly (L r j : ℕ) : (AmbRing k L r j)[X] :=
  ∑ ν : Fin j,
    Polynomial.C ((Vpoly k L r j).eval (xVar k ν) * ↑(isUnit_hermiteDenom k (L := L) (r := r) ν).unit⁻¹) *
      (Polynomial.X - Polynomial.C (xVar k ν)) *
      ∏ μ ∈ Finset.univ.erase ν, (Polynomial.X - Polynomial.C (xVar k μ)) ^ 2

set_option synthInstance.maxHeartbeats 200000 in
lemma hermitePoly_eval_xVar {L r j : ℕ} (ν : Fin j) :
    (hermitePoly k L r j).eval (xVar k ν) = 0 := by
  unfold hermitePoly
  rw [← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_eq_zero fun μ _ => ?_
  by_cases hμν : μ = ν
  · subst hμν
    simp
  · have hmem : ν ∈ Finset.univ.erase μ := Finset.mem_erase.mpr ⟨Ne.symm hμν, Finset.mem_univ _⟩
    have hprod0 : (∏ τ ∈ Finset.univ.erase μ, (Polynomial.X - Polynomial.C (xVar k (L := L) (r := r) τ)) ^ 2).eval (xVar k ν) = 0 := by
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero hmem (by simp)
    simp [hprod0]

set_option synthInstance.maxHeartbeats 200000 in
lemma hermitePoly_deriv_eval_xVar {L r j : ℕ} (ν : Fin j) :
    (hermitePoly k L r j).derivative.eval (xVar k ν) = (Vpoly k L r j).eval (xVar k ν) := by
  unfold hermitePoly
  rw [map_sum, ← Polynomial.coe_evalRingHom, map_sum]
  rw [Finset.sum_eq_single ν]
  · simp only [Polynomial.coe_evalRingHom, Polynomial.derivative_mul, Polynomial.derivative_C,
      zero_mul, zero_add, Polynomial.derivative_sub, Polynomial.derivative_X, sub_zero,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X, sub_self, mul_zero, zero_mul, add_zero, Polynomial.eval_prod,
      Polynomial.eval_pow, mul_one]
    have hinv : (↑(isUnit_hermiteDenom k (L := L) (r := r) ν).unit⁻¹ : AmbRing k L r j) *
        (∏ μ ∈ Finset.univ.erase ν, (xVar k (L := L) (r := r) ν - xVar k μ) ^ 2) = 1 :=
      Units.inv_mul (isUnit_hermiteDenom k (L := L) (r := r) ν).unit
    rw [mul_assoc, hinv, mul_one]
  · intro μ _ hμν
    have hmem : ν ∈ Finset.univ.erase μ := Finset.mem_erase.mpr ⟨Ne.symm hμν, Finset.mem_univ _⟩
    have hdvd : (Polynomial.X - Polynomial.C (xVar k (L := L) (r := r) ν)) ^ 2 ∣
        ∏ τ ∈ Finset.univ.erase μ, (Polynomial.X - Polynomial.C (xVar k (L := L) (r := r) τ)) ^ 2 :=
      Finset.dvd_prod_of_mem _ hmem
    obtain ⟨Q, hQ⟩ := hdvd
    simp only [Polynomial.coe_evalRingHom]
    have hrew :
        Polynomial.C ((Vpoly k L r j).eval (xVar k μ) *
            ↑(isUnit_hermiteDenom k (L := L) (r := r) μ).unit⁻¹) *
          (Polynomial.X - Polynomial.C (xVar k μ)) *
          ∏ τ ∈ Finset.univ.erase μ, (Polynomial.X - Polynomial.C (xVar k (L := L) (r := r) τ)) ^ 2 =
        (Polynomial.X - Polynomial.C (xVar k ν)) ^ 2 *
          (Polynomial.C ((Vpoly k L r j).eval (xVar k μ) *
            ↑(isUnit_hermiteDenom k (L := L) (r := r) μ).unit⁻¹) *
          (Polynomial.X - Polynomial.C (xVar k μ)) * Q) := by
      rw [hQ]; ring
    rw [hrew, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero]
    simp
  · intro h; exact (h (Finset.mem_univ ν)).elim

set_option synthInstance.maxHeartbeats 200000 in
lemma hermitePoly_coeff_eq_zero_of_ge {L r j : ℕ} {d : ℕ} (hd : 2 * j ≤ d) :
    (hermitePoly k L r j).coeff d = 0 := by
  by_cases hj : j = 0
  · subst hj; simp [hermitePoly]
  have hlt : (hermitePoly k L r j).natDegree < d := by
    refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
    rw [Finset.fold_max_lt]
    refine ⟨by omega, fun ν _ => ?_⟩
    have h1 : (Polynomial.C ((Vpoly k L r j).eval (xVar k ν) *
        (↑(isUnit_hermiteDenom k (L := L) (r := r) ν).unit⁻¹ : AmbRing k L r j)) *
        (Polynomial.X - Polynomial.C (xVar k ν))).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_mul_le).trans ?_
      rw [Polynomial.natDegree_C, zero_add]
      exact Polynomial.natDegree_X_sub_C_le _
    have h2 : (∏ μ ∈ Finset.univ.erase ν,
        (Polynomial.X - Polynomial.C (xVar k (L := L) (r := r) μ)) ^ 2).natDegree ≤
        2 * (j - 1) := by
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      calc ∑ μ ∈ Finset.univ.erase ν,
            ((Polynomial.X - Polynomial.C (xVar k (L := L) (r := r) μ)) ^ 2).natDegree
          ≤ ∑ _μ ∈ Finset.univ.erase ν, 2 := by
            refine Finset.sum_le_sum fun μ _ => ?_
            refine (Polynomial.natDegree_pow_le).trans ?_
            have := Polynomial.natDegree_X_sub_C_le (xVar k (L := L) (r := r) μ)
            omega
        _ = 2 * (j - 1) := by
            simp [Finset.card_erase_of_mem, mul_comm]
    have h3 := Polynomial.natDegree_mul_le (p := Polynomial.C ((Vpoly k L r j).eval (xVar k ν) *
        ↑(isUnit_hermiteDenom k (L := L) (r := r) ν).unit⁻¹) *
        (Polynomial.X - Polynomial.C (xVar k ν)))
      (q := ∏ μ ∈ Finset.univ.erase ν, (Polynomial.X - Polynomial.C (xVar k (L := L) (r := r) μ)) ^ 2)
    dsimp only [Function.comp_apply]
    omega
  exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt

set_option synthInstance.maxHeartbeats 200000 in
lemma hermitePoly_eq_sum_fin {L r j : ℕ} (hjL : 2 * j ≤ L) :
    hermitePoly k L r j = ∑ ℓ : Fin L, Polynomial.monomial ℓ.1 ((hermitePoly k L r j).coeff ℓ.1) := by
  ext d
  have hrhs : (∑ ℓ : Fin L, Polynomial.monomial ℓ.1 ((hermitePoly k L r j).coeff ℓ.1)).coeff d =
      ∑ ℓ : Fin L, (Polynomial.monomial ℓ.1 ((hermitePoly k L r j).coeff ℓ.1)).coeff d := by
    rw [← Polynomial.lcoeff_apply, map_sum]
    rfl
  rw [hrhs]
  simp only [Polynomial.coeff_monomial]
  by_cases hd : d < L
  · rw [Finset.sum_eq_single ⟨d, hd⟩]
    · simp
    · intro ℓ _ hℓ
      have : ℓ.1 ≠ d := fun h => hℓ (Fin.ext h)
      simp [this]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [hermitePoly_coeff_eq_zero_of_ge k (by omega)]
    symm
    refine Finset.sum_eq_zero fun ℓ _ => ?_
    have : ℓ.1 ≠ d := by omega
    simp [this]


set_option synthInstance.maxHeartbeats 200000 in
def hermiteShiftPolyHom {L r j : ℕ} (sign : AmbRing k L r j) :
    AmbPoly k L r j →ₐ[k] AmbRing k L r j :=
  MvPolynomial.aeval
    (Sum.elim (fun ℓ => wVar k ℓ + sign * (hermitePoly k L r j).coeff ℓ.1)
      (Sum.elim (vVar k) (xVar k)))

set_option synthInstance.maxHeartbeats 200000 in
lemma hermiteShiftPolyHom_diagProd {L r j : ℕ} (sign : AmbRing k L r j) :
    hermiteShiftPolyHom k sign (diagProd k L r j) =
      algebraMap (AmbPoly k L r j) (AmbRing k L r j) (diagProd k L r j) := by
  simp [hermiteShiftPolyHom, diagProd, xVar, map_prod, map_sub]


set_option synthInstance.maxHeartbeats 200000 in
def hermiteShiftEnd {L r j : ℕ} (sign : AmbRing k L r j) :
    AmbRing k L r j →ₐ[k] AmbRing k L r j :=
  liftAmbRingHom k (hermiteShiftPolyHom k sign) (by
    rw [hermiteShiftPolyHom_diagProd]
    exact IsLocalization.Away.algebraMap_isUnit (diagProd k L r j))

set_option synthInstance.maxHeartbeats 200000 in
@[simp]
lemma hermiteShiftEnd_wVar {L r j : ℕ} (sign : AmbRing k L r j) (ℓ : Fin L) :
    hermiteShiftEnd k sign (wVar k ℓ) = wVar k ℓ + sign * (hermitePoly k L r j).coeff ℓ.1 := by
  change liftAmbRingHom k _ _ (algebraMap _ _ (MvPolynomial.X (Sum.inl ℓ))) = _
  rw [liftAmbRingHom_algebraMap]
  simp [hermiteShiftPolyHom]

set_option synthInstance.maxHeartbeats 200000 in
@[simp]
lemma hermiteShiftEnd_vVar {L r j : ℕ} (sign : AmbRing k L r j) (m : Fin r) :
    hermiteShiftEnd k sign (vVar k m) = vVar k m := by
  change liftAmbRingHom k _ _ (algebraMap _ _ (MvPolynomial.X (Sum.inr (Sum.inl m)))) = _
  rw [liftAmbRingHom_algebraMap]
  simp [hermiteShiftPolyHom]

set_option synthInstance.maxHeartbeats 200000 in
@[simp]
lemma hermiteShiftEnd_xVar {L r j : ℕ} (sign : AmbRing k L r j) (ν : Fin j) :
    hermiteShiftEnd k sign (xVar k ν) = xVar k ν := by
  change liftAmbRingHom k _ _ (algebraMap _ _ (MvPolynomial.X (Sum.inr (Sum.inr ν)))) = _
  rw [liftAmbRingHom_algebraMap]
  simp [hermiteShiftPolyHom]

set_option synthInstance.maxHeartbeats 200000 in
lemma map_hermitePoly_of_fix_vx {L r j : ℕ} (φ : AmbRing k L r j →ₐ[k] AmbRing k L r j)
    (hv : ∀ m, φ (vVar k m) = vVar k m) (hx : ∀ ν, φ (xVar k ν) = xVar k ν) :
    (hermitePoly k L r j).map φ.toRingHom = hermitePoly k L r j := by
  have hV : (Vpoly k L r j).map φ.toRingHom = Vpoly k L r j := by
    simp [Vpoly, Polynomial.map_sum, Polynomial.map_monomial, hv]
  unfold hermitePoly
  rw [Polynomial.map_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  have hden_fix : φ ↑(isUnit_hermiteDenom k (L := L) (r := r) ν).unit⁻¹ =
      ↑(isUnit_hermiteDenom k (L := L) (r := r) ν).unit⁻¹ := by
    have hu : φ ↑(isUnit_hermiteDenom k (L := L) (r := r) ν).unit =
        ↑(isUnit_hermiteDenom k (L := L) (r := r) ν).unit := by
      change φ (∏ μ ∈ Finset.univ.erase ν, (xVar k ν - xVar k μ) ^ 2) = _
      simp [map_prod, map_pow, map_sub, hx]
    have hmul : φ ↑(isUnit_hermiteDenom k (L := L) (r := r) ν).unit⁻¹ *
        ↑(isUnit_hermiteDenom k (L := L) (r := r) ν).unit = 1 := by
      rw [← hu, ← map_mul, Units.inv_mul, map_one]
    calc φ ↑(isUnit_hermiteDenom k (L := L) (r := r) ν).unit⁻¹
        = φ ↑(isUnit_hermiteDenom k (L := L) (r := r) ν).unit⁻¹ *
            (↑(isUnit_hermiteDenom k (L := L) (r := r) ν).unit *
             ↑(isUnit_hermiteDenom k (L := L) (r := r) ν).unit⁻¹) := by simp
      _ = (φ ↑(isUnit_hermiteDenom k (L := L) (r := r) ν).unit⁻¹ *
            ↑(isUnit_hermiteDenom k (L := L) (r := r) ν).unit) *
            ↑(isUnit_hermiteDenom k (L := L) (r := r) ν).unit⁻¹ := by ring
      _ = ↑(isUnit_hermiteDenom k (L := L) (r := r) ν).unit⁻¹ := by rw [hmul, one_mul]
  have hVeval : φ.toRingHom ((Vpoly k L r j).eval (xVar k ν)) = (Vpoly k L r j).eval (xVar k ν) := by
    rw [← Polynomial.eval_map_apply, hV]
    exact congrArg (fun x => (Vpoly k L r j).eval x) (hx ν)
  have hx' : ∀ τ, φ.toRingHom (xVar k (L := L) (r := r) τ) = xVar k τ := hx
  have hden' : φ.toRingHom ↑(isUnit_hermiteDenom k (L := L) (r := r) ν).unit⁻¹ =
      ↑(isUnit_hermiteDenom k (L := L) (r := r) ν).unit⁻¹ := hden_fix
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_prod, Polynomial.map_pow, map_mul, hVeval, hden', hx']

set_option synthInstance.maxHeartbeats 200000 in
lemma hermiteShiftEnd_hermitePoly_coeff {L r j : ℕ} (sign : AmbRing k L r j) (d : ℕ) :
    hermiteShiftEnd k sign ((hermitePoly k L r j).coeff d) = (hermitePoly k L r j).coeff d := by
  have h := congrArg (fun P => P.coeff d)
    (map_hermitePoly_of_fix_vx k (hermiteShiftEnd k sign)
      (hermiteShiftEnd_vVar k sign) (hermiteShiftEnd_xVar k sign))
  simpa [Polynomial.coeff_map] using h



set_option synthInstance.maxHeartbeats 200000 in
def hermiteShiftAlgEquiv (L r j : ℕ) : AmbRing k L r j ≃ₐ[k] AmbRing k L r j :=
  AlgEquiv.ofAlgHom
    (hermiteShiftEnd k (1 : AmbRing k L r j))
    (hermiteShiftEnd k (-1 : AmbRing k L r j))
    (by
      apply AlgHom.toRingHom_injective
      apply IsLocalization.ringHom_ext (Submonoid.powers (diagProd k L r j))
      apply MvPolynomial.ringHom_ext
      · intro c
        change hermiteShiftEnd k 1 (hermiteShiftEnd k (-1) (algebraMap k (AmbRing k L r j) c)) =
          algebraMap k (AmbRing k L r j) c
        rw [AlgHom.commutes, AlgHom.commutes]
      · intro idx
        rcases idx with ℓ | m | ν
        · change hermiteShiftEnd k 1 (hermiteShiftEnd k (-1) (wVar k ℓ)) = wVar k ℓ
          rw [hermiteShiftEnd_wVar, map_add, map_mul, map_neg, map_one,
            hermiteShiftEnd_wVar, hermiteShiftEnd_hermitePoly_coeff]
          ring
        · change hermiteShiftEnd k 1 (hermiteShiftEnd k (-1) (vVar k m)) = vVar k m
          rw [hermiteShiftEnd_vVar, hermiteShiftEnd_vVar]
        · change hermiteShiftEnd k 1 (hermiteShiftEnd k (-1) (xVar k ν)) = xVar k ν
          rw [hermiteShiftEnd_xVar, hermiteShiftEnd_xVar])
    (by
      apply AlgHom.toRingHom_injective
      apply IsLocalization.ringHom_ext (Submonoid.powers (diagProd k L r j))
      apply MvPolynomial.ringHom_ext
      · intro c
        change hermiteShiftEnd k (-1) (hermiteShiftEnd k 1 (algebraMap k (AmbRing k L r j) c)) =
          algebraMap k (AmbRing k L r j) c
        rw [AlgHom.commutes, AlgHom.commutes]
      · intro idx
        rcases idx with ℓ | m | ν
        · change hermiteShiftEnd k (-1) (hermiteShiftEnd k 1 (wVar k ℓ)) = wVar k ℓ
          rw [hermiteShiftEnd_wVar, map_add, map_mul, map_one,
            hermiteShiftEnd_wVar, hermiteShiftEnd_hermitePoly_coeff]
          ring
        · change hermiteShiftEnd k (-1) (hermiteShiftEnd k 1 (vVar k m)) = vVar k m
          rw [hermiteShiftEnd_vVar, hermiteShiftEnd_vVar]
        · change hermiteShiftEnd k (-1) (hermiteShiftEnd k 1 (xVar k ν)) = xVar k ν
          rw [hermiteShiftEnd_xVar, hermiteShiftEnd_xVar])


set_option synthInstance.maxHeartbeats 200000 in
theorem hermiteShiftAlgEquiv_over_V {L r j : ℕ} (p : CoordV k r) :
    hermiteShiftAlgEquiv k L r j (fromCoordV k L r j p) = fromCoordV k L r j p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hc : fromCoordV k L r j (MvPolynomial.C c) = algebraMap k (AmbRing k L r j) c :=
      AlgHom.commutes (fromCoordV k L r j) c
    rw [hc, AlgEquiv.commutes]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p m hp =>
    rw [map_mul, map_mul, hp]
    congr 1
    have hm : fromCoordV k L r j (MvPolynomial.X m) = vVar k m := by
      simp [fromCoordV, vVar]
    rw [hm]
    exact hermiteShiftEnd_vVar k 1 m


set_option synthInstance.maxHeartbeats 200000 in
lemma map_hermitePoly_permAmbRing {L r j : ℕ} (σ : Equiv.Perm (Fin j)) :
    (hermitePoly k L r j).map (permAmbRing k L r j σ).toRingHom = hermitePoly k L r j := by
  have hV : (Vpoly k L r j).map (permAmbRing k L r j σ).toRingHom = Vpoly k L r j := by
    simp [Vpoly, Polynomial.map_sum, Polynomial.map_monomial]
  unfold hermitePoly
  rw [Polynomial.map_sum]
  refine Finset.sum_bij (fun ν _ => σ ν) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => σ.injective h) (fun ν _ => ⟨σ⁻¹ ν, Finset.mem_univ _, by simp⟩) ?_
  intro ν _
  have hden_perm : (permAmbRing k L r j σ).toRingHom ↑(isUnit_hermiteDenom k (L := L) (r := r) ν).unit⁻¹ =
      ↑(isUnit_hermiteDenom k (L := L) (r := r) (σ ν)).unit⁻¹ := by
    have hu : (permAmbRing k L r j σ).toRingHom ↑(isUnit_hermiteDenom k (L := L) (r := r) ν).unit =
        ↑(isUnit_hermiteDenom k (L := L) (r := r) (σ ν)).unit := by
      change permAmbRing k L r j σ (∏ μ ∈ Finset.univ.erase ν, (xVar k ν - xVar k μ) ^ 2) =
        ∏ μ ∈ Finset.univ.erase (σ ν), (xVar k (σ ν) - xVar k μ) ^ 2
      rw [map_prod]
      refine Finset.prod_bij (fun μ _ => σ μ)
        (fun μ hμ => Finset.mem_erase.mpr ⟨fun h => (Finset.ne_of_mem_erase hμ) (σ.injective h), Finset.mem_univ _⟩)
        (fun _ _ _ _ h => σ.injective h)
        (fun μ hμ => ⟨σ⁻¹ μ, Finset.mem_erase.mpr ⟨fun h => (Finset.ne_of_mem_erase hμ) (by rw [← h]; simp), Finset.mem_univ _⟩, by simp⟩)
        (fun μ _ => by simp)
    have hmul : (permAmbRing k L r j σ).toRingHom ↑(isUnit_hermiteDenom k (L := L) (r := r) ν).unit⁻¹ *
        ↑(isUnit_hermiteDenom k (L := L) (r := r) (σ ν)).unit = 1 := by
      rw [← hu, ← map_mul, Units.inv_mul, map_one]
    calc (permAmbRing k L r j σ).toRingHom ↑(isUnit_hermiteDenom k (L := L) (r := r) ν).unit⁻¹
        = (permAmbRing k L r j σ).toRingHom ↑(isUnit_hermiteDenom k (L := L) (r := r) ν).unit⁻¹ *
            (↑(isUnit_hermiteDenom k (L := L) (r := r) (σ ν)).unit *
             ↑(isUnit_hermiteDenom k (L := L) (r := r) (σ ν)).unit⁻¹) := by simp
      _ = ((permAmbRing k L r j σ).toRingHom ↑(isUnit_hermiteDenom k (L := L) (r := r) ν).unit⁻¹ *
            ↑(isUnit_hermiteDenom k (L := L) (r := r) (σ ν)).unit) *
            ↑(isUnit_hermiteDenom k (L := L) (r := r) (σ ν)).unit⁻¹ := by ring
      _ = ↑(isUnit_hermiteDenom k (L := L) (r := r) (σ ν)).unit⁻¹ := by rw [hmul, one_mul]
  have hVeval : (permAmbRing k L r j σ).toRingHom ((Vpoly k L r j).eval (xVar k ν)) =
      (Vpoly k L r j).eval (xVar k (σ ν)) := by
    rw [← Polynomial.eval_map_apply, hV]
    exact congrArg (fun x => (Vpoly k L r j).eval x) (permAmbRing_xVar k σ ν)
  have hprod_eq :
      (∏ μ ∈ Finset.univ.erase ν, (Polynomial.X - Polynomial.C (xVar k (L := L) (r := r) μ)) ^ 2).map
          (permAmbRing k L r j σ).toRingHom =
        ∏ μ ∈ Finset.univ.erase (σ ν), (Polynomial.X - Polynomial.C (xVar k (L := L) (r := r) μ)) ^ 2 := by
    rw [Polynomial.map_prod]
    refine Finset.prod_bij (fun μ _ => σ μ)
      (fun μ hμ => Finset.mem_erase.mpr ⟨fun h => (Finset.ne_of_mem_erase hμ) (σ.injective h), Finset.mem_univ _⟩)
      (fun _ _ _ _ h => σ.injective h)
      (fun μ hμ => ⟨σ⁻¹ μ, Finset.mem_erase.mpr ⟨fun h => (Finset.ne_of_mem_erase hμ) (by rw [← h]; simp), Finset.mem_univ _⟩, by simp⟩)
      (fun μ _ => by simp)
  have hx' : (permAmbRing k L r j σ).toRingHom (xVar k (L := L) (r := r) ν) = xVar k (σ ν) :=
    permAmbRing_xVar k σ ν
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sub, Polynomial.map_X,
    map_mul, hVeval, hden_perm, hx', hprod_eq]


set_option synthInstance.maxHeartbeats 200000 in
theorem hermiteShiftAlgEquiv_equivariant {L r j : ℕ} (σ : Equiv.Perm (Fin j))
    (a : AmbRing k L r j) :
    hermiteShiftAlgEquiv k L r j (permAmbRing k L r j σ a) =
      permAmbRing k L r j σ (hermiteShiftAlgEquiv k L r j a) := by
  have hcoeff : ∀ d, permAmbRing k L r j σ ((hermitePoly k L r j).coeff d) =
      (hermitePoly k L r j).coeff d := by
    intro d
    have h := congrArg (fun P => P.coeff d) (map_hermitePoly_permAmbRing k (L := L) (r := r) σ)
    simpa [Polynomial.coeff_map] using h
  have hfun : (hermiteShiftAlgEquiv k L r j).toAlgHom.comp (permAmbRing k L r j σ).toAlgHom =
      (permAmbRing k L r j σ).toAlgHom.comp (hermiteShiftAlgEquiv k L r j).toAlgHom := by
    apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers (diagProd k L r j))
    apply MvPolynomial.ringHom_ext
    · intro c
      change hermiteShiftAlgEquiv k L r j (permAmbRing k L r j σ (algebraMap k _ c)) =
        permAmbRing k L r j σ (hermiteShiftAlgEquiv k L r j (algebraMap k _ c))
      simp only [AlgEquiv.commutes]
    · intro idx
      rcases idx with ℓ | m | ν
      · change hermiteShiftEnd k 1 (permAmbRing k L r j σ (wVar k ℓ)) =
          permAmbRing k L r j σ (hermiteShiftEnd k 1 (wVar k ℓ))
        simp [hcoeff]
      · change hermiteShiftEnd k 1 (permAmbRing k L r j σ (vVar k m)) =
          permAmbRing k L r j σ (hermiteShiftEnd k 1 (vVar k m))
        simp
      · change hermiteShiftEnd k 1 (permAmbRing k L r j σ (xVar k ν)) =
          permAmbRing k L r j σ (hermiteShiftEnd k 1 (xVar k ν))
        simp
  exact congrArg (fun f : AmbRing k L r j →ₐ[k] AmbRing k L r j => f a) hfun



set_option synthInstance.maxHeartbeats 200000 in
lemma hermiteShift_map_Wpoly {L r j : ℕ} (hjL : 2 * j ≤ L) :
    (Wpoly k L r j).map (hermiteShiftAlgEquiv k L r j).toRingHom =
      Wpoly k L r j + hermitePoly k L r j := by
  rw [hermitePoly_eq_sum_fin k hjL]
  unfold Wpoly
  rw [Polynomial.map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [Polynomial.map_monomial, ← map_add (Polynomial.monomial ℓ.1)]
  congr 1
  change hermiteShiftEnd k 1 (wVar k ℓ) = _
  simp

set_option synthInstance.maxHeartbeats 200000 in
lemma hermiteShift_eval_Fpoly {L r j s : ℕ} (hjL : 2 * j ≤ L) (a b : Fin s → k[X])
    (i : Fin s) (ν : Fin j) :
    hermiteShiftAlgEquiv k L r j ((Fpoly k a b i).eval (xVar k ν)) =
      (Fpoly k a b i).eval (xVar k ν) := by
  change (hermiteShiftAlgEquiv k L r j).toRingHom ((Fpoly k a b i).eval (xVar k ν)) = _
  rw [← Polynomial.eval_map_apply]
  have hx : (hermiteShiftAlgEquiv k L r j).toRingHom (xVar k ν) = xVar k ν :=
    hermiteShiftEnd_xVar k 1 ν
  rw [hx]
  have hcomp : (hermiteShiftAlgEquiv k L r j).toRingHom.comp (algebraMap k (AmbRing k L r j)) =
      algebraMap k (AmbRing k L r j) :=
    (hermiteShiftAlgEquiv k L r j).toAlgHom.comp_algebraMap
  have hF : (Fpoly k a b i).map (hermiteShiftAlgEquiv k L r j).toRingHom =
      Fpoly k a b i + (a i).map (algebraMap k _) * hermitePoly k L r j := by
    unfold Fpoly
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_map,
      hcomp, hermiteShift_map_Wpoly k hjL]
    ring
  rw [hF, Polynomial.eval_add, Polynomial.eval_mul, hermitePoly_eval_xVar, mul_zero, add_zero]

set_option synthInstance.maxHeartbeats 200000 in
lemma hermiteShift_eval_Fpoly_deriv {L r j s : ℕ} (hjL : 2 * j ≤ L) (a b : Fin s → k[X])
    (i : Fin s) (ν : Fin j) :
    hermiteShiftAlgEquiv k L r j ((Fpoly k a b i).derivative.eval (xVar k ν)) =
      (Gpoly k a b i).eval (xVar k ν) := by
  change (hermiteShiftAlgEquiv k L r j).toRingHom ((Fpoly k a b i).derivative.eval (xVar k ν)) = _
  rw [← Polynomial.eval_map_apply, ← Polynomial.derivative_map]
  have hx : (hermiteShiftAlgEquiv k L r j).toRingHom (xVar k ν) = xVar k ν :=
    hermiteShiftEnd_xVar k 1 ν
  rw [hx]
  have hcomp : (hermiteShiftAlgEquiv k L r j).toRingHom.comp (algebraMap k (AmbRing k L r j)) =
      algebraMap k (AmbRing k L r j) :=
    (hermiteShiftAlgEquiv k L r j).toAlgHom.comp_algebraMap
  have hF : (Fpoly k a b i).map (hermiteShiftAlgEquiv k L r j).toRingHom =
      Fpoly k a b i + (a i).map (algebraMap k _) * hermitePoly k L r j := by
    unfold Fpoly
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_map,
      hcomp, hermiteShift_map_Wpoly k hjL]
    ring
  rw [hF, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.eval_add,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
    hermitePoly_eval_xVar, hermitePoly_deriv_eval_xVar, mul_zero, zero_add]
  simp [Gpoly]

set_option synthInstance.maxHeartbeats 200000 in
lemma hermiteShift_eval_D {L r j : ℕ} (D : k[X]) (ν : Fin j) :
    hermiteShiftAlgEquiv k L r j ((D.map (algebraMap k _)).eval (xVar k ν)) =
      (D.map (algebraMap k _)).eval (xVar k ν) := by
  change (hermiteShiftAlgEquiv k L r j).toRingHom ((D.map (algebraMap k _)).eval (xVar k ν)) = _
  have hcomp : (hermiteShiftAlgEquiv k L r j).toRingHom.comp (algebraMap k (AmbRing k L r j)) =
      algebraMap k (AmbRing k L r j) :=
    (hermiteShiftAlgEquiv k L r j).toAlgHom.comp_algebraMap
  rw [← Polynomial.eval_map_apply, Polynomial.map_map, hcomp]
  have hx : (hermiteShiftAlgEquiv k L r j).toRingHom (xVar k ν) = xVar k ν :=
    hermiteShiftEnd_xVar k 1 ν
  rw [hx]


set_option synthInstance.maxHeartbeats 200000 in
lemma ideal_map_inf_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    (I J : Ideal R) : Ideal.map e.toRingHom (I ⊓ J) = Ideal.map e.toRingHom I ⊓ Ideal.map e.toRingHom J := by
  apply le_antisymm
  · exact le_inf (Ideal.map_mono inf_le_left) (Ideal.map_mono inf_le_right)
  · intro y ⟨hyI, hyJ⟩
    have hxI : e.symm y ∈ I := by
      change y ∈ Ideal.map e.toRingHom I at hyI
      rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective] at hyI
      obtain ⟨x, hx, hxy⟩ := hyI
      have : e.symm y = x := by rw [← hxy]; exact e.symm_apply_apply x
      rwa [this]
    have hxJ : e.symm y ∈ J := by
      change y ∈ Ideal.map e.toRingHom J at hyJ
      rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective] at hyJ
      obtain ⟨x, hx, hxy⟩ := hyJ
      have : e.symm y = x := by rw [← hxy]; exact e.symm_apply_apply x
      rwa [this]
    rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
    exact ⟨e.symm y, ⟨hxI, hxJ⟩, e.apply_symm_apply y⟩

set_option synthInstance.maxHeartbeats 200000 in
lemma ideal_map_iInf_of_ringEquiv {R S ι : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    (I : ι → Ideal R) : Ideal.map e.toRingHom (⨅ i, I i) = ⨅ i, Ideal.map e.toRingHom (I i) := by
  apply le_antisymm
  · exact le_iInf fun i => Ideal.map_mono (iInf_le I i)
  · intro y hy
    rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
    refine ⟨e.symm y, Ideal.mem_iInf.mpr fun i => ?_, e.apply_symm_apply y⟩
    have hyi := Ideal.mem_iInf.mp hy i
    rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective] at hyi
    obtain ⟨x, hx, hxy⟩ := hyi
    have : e.symm y = x := by rw [← hxy]; exact e.symm_apply_apply x
    rwa [this]



set_option synthInstance.maxHeartbeats 200000 in
theorem hermiteShift_map_incidenceIdealZeroProd {L r j s : ℕ} (hjL : 2 * j ≤ L)
    (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s) :
    Ideal.map (hermiteShiftAlgEquiv k L r j).toRingHom (incidenceIdealZeroProd k a b D hs) =
      incidenceIdeal k a b D hs := by
  let e := (hermiteShiftAlgEquiv k L r j).toRingEquiv
  unfold incidenceIdealZeroProd incidenceIdeal
  rw [Ideal.map_iSup]
  refine iSup_congr fun ν => ?_
  rw [ideal_map_inf_of_ringEquiv e, ideal_map_iInf_of_ringEquiv e]
  congr 1
  · refine iInf_congr fun i => ?_
    rw [Ideal.map_span]
    simp only [Set.image_pair]
    change Ideal.span {hermiteShiftAlgEquiv k L r j ((Fpoly k a b i).eval (xVar k ν)),
      hermiteShiftAlgEquiv k L r j ((Fpoly k a b i).derivative.eval (xVar k ν))} = _
    rw [hermiteShift_eval_Fpoly k hjL, hermiteShift_eval_Fpoly_deriv k hjL]
  · rw [Ideal.map_span]
    simp only [Set.image_pair]
    change Ideal.span {hermiteShiftAlgEquiv k L r j ((D.map (algebraMap k _)).eval (xVar k ν)),
      hermiteShiftAlgEquiv k L r j ((Fpoly k a b ⟨0, hs⟩).eval (xVar k ν))} = _
    rw [hermiteShift_eval_D k, hermiteShift_eval_Fpoly k hjL]





set_option synthInstance.maxHeartbeats 200000 in
def reducedIncidenceAlgEquiv {L r j s : ℕ} (hjL : 2 * j ≤ L)
    (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s) :
    (AmbRing k L r j ⧸ (incidenceIdealZeroProd k a b D hs).radical) ≃ₐ[k]
      (AmbRing k L r j ⧸ (incidenceIdeal k a b D hs).radical) :=
  Ideal.quotientEquivAlg _ _ (hermiteShiftAlgEquiv k L r j) (by
    have hmap := hermiteShift_map_incidenceIdealZeroProd k (r := r) hjL a b D hs
    have hhom : ((hermiteShiftAlgEquiv k L r j : AmbRing k L r j ≃ₐ[k] AmbRing k L r j) :
        AmbRing k L r j →+* AmbRing k L r j) = (hermiteShiftAlgEquiv k L r j).toRingHom := rfl
    rw [hhom, ← hmap]
    symm
    apply le_antisymm
    · intro y hy
      rw [Ideal.mem_map_iff_of_surjective (hermiteShiftAlgEquiv k L r j).toRingHom (hermiteShiftAlgEquiv k L r j).surjective] at hy
      obtain ⟨x, ⟨n, hxn⟩, rfl⟩ := hy
      refine ⟨n, ?_⟩
      rw [← map_pow]
      exact Ideal.mem_map_of_mem _ hxn
    · intro y ⟨n, hyn⟩
      rw [Ideal.mem_map_iff_of_surjective (hermiteShiftAlgEquiv k L r j).toRingHom (hermiteShiftAlgEquiv k L r j).surjective] at hyn ⊢
      obtain ⟨z, hz, hyz⟩ := hyn
      refine ⟨(hermiteShiftAlgEquiv k L r j).symm y, ⟨n, ?_⟩, by simp⟩
      have hpow : ((hermiteShiftAlgEquiv k L r j).symm y) ^ n = z := by
        apply (hermiteShiftAlgEquiv k L r j).injective
        rw [map_pow]
        simpa using hyz.symm
      rwa [hpow])


set_option synthInstance.maxHeartbeats 200000 in
theorem reducedIncidenceAlgEquiv_over_V {L r j s : ℕ} (hjL : 2 * j ≤ L)
    (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s) (p : CoordV k r) :
    reducedIncidenceAlgEquiv k hjL a b D hs
        (Ideal.Quotient.mk _ (fromCoordV k L r j p)) =
      Ideal.Quotient.mk _ (fromCoordV k L r j p) := by
  change Ideal.Quotient.mk _ (hermiteShiftAlgEquiv k L r j (fromCoordV k L r j p)) = _
  rw [hermiteShiftAlgEquiv_over_V]



set_option synthInstance.maxHeartbeats 200000 in
def gwx_reducedIncidenceAlgEquiv_kappa_succ {L r s : ℕ} (hL : 12 ≤ L)
    (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s) :
    (AmbRing k L r (PolynomialGoldbach.gwxKappa L + 1) ⧸
        (incidenceIdealZeroProd k a b D hs).radical) ≃ₐ[k]
      (AmbRing k L r (PolynomialGoldbach.gwxKappa L + 1) ⧸
        (incidenceIdeal k a b D hs).radical) :=
  reducedIncidenceAlgEquiv k (PolynomialGoldbach.gwx_two_kappa_succ_le hL) a b D hs

end IncidenceSetup

end
end GouDiscrIncidenceCodim

end
end

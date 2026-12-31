import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.Smooth.IntegralClosure
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.Tactic.Push
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Util.WithWeakNamespace
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import Mathlib.Tactic.Set
import Mathlib.Topology.Inseparable
import Mathlib.Topology.Irreducible
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Sober
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Mathlib.Topology.Connected.Clopen
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.ReesAlgebra
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Etale.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.AlgebraicGeometry.ResidueField

/-
Anthropic FLT upstream notice: Copyright 2026 Anthropic, PBC.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted Anthropic FLT source (pinned comparison revision):
https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b34692b16c70f699536de0d8e75b9a3e9ef/P2M/Sol/S_Algebra_Etale_isDomain_and_isIntegrallyClosed_of_isLocalization_atPrime.lean
Upstream NOTICE: https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b34692b16c70f699536de0d8e75b9a3e9ef/NOTICE
Upstream per-file ATTRIBUTION (earlier FLT and Mathlib notices): https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b34692b16c70f699536de0d8e75b9a3e9ef/ATTRIBUTION.md

Local adaptation and maintenance: Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
AI assistance in local adaptation and maintenance: OpenAI Codex.
-/

/-!
# Normality of etale algebras localized at primes

Integral elements in the generic fibre of a smooth algebra descend to the original
algebra. These comparisons yield the domain and integral-closure properties of an etale
algebra localized at a prime.
-/

-- Adapted from the verified NyllGeometry source EtaleAtPrimeNormality.
section ProofImplementation

namespace DrinfeldProduct
universe u v w
open scoped TensorProduct

namespace EtaleLocNormalAux

theorem isIntegral_of_isIdempotentElem {T B : Type*} [CommRing T] [CommRing B] [Algebra T B]
    {e : B} (he : IsIdempotentElem e) : IsIntegral T e := by
  refine ⟨Polynomial.X * (Polynomial.X - Polynomial.C 1),
    Polynomial.monic_X.mul (Polynomial.monic_X_sub_C 1), ?_⟩
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C,
    map_one, mul_sub, mul_one, he.eq, sub_self]

section Core
variable (R : Type u) (K : Type v) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
  [Field K] [Algebra R K] [IsFractionRing R K]
variable (S : Type w) [CommRing S] [Algebra R S]

omit [IsDomain R] in
theorem tensorMap_integralClosure_mem_bot (y : S ⊗[R] (integralClosure R K)) :
    (Algebra.TensorProduct.map (AlgHom.id S S) (integralClosure R K).val) y
      ∈ (⊥ : Subalgebra S (S ⊗[R] K)) := by
  induction y using TensorProduct.inductionOn with
  | tmul s k =>
    obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp
      ((mem_integralClosure_iff R K).mp k.2)
    rw [Algebra.TensorProduct.map_tmul, Algebra.mem_bot]
    refine ⟨r • s, ?_⟩
    calc algebraMap S (S ⊗[R] K) (r • s)
        = (r • s) ⊗ₜ[R] (1 : K) := by
          rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
            RingHom.id_apply]
      _ = s ⊗ₜ[R] (r • (1 : K)) := TensorProduct.smul_tmul r s 1
      _ = s ⊗ₜ[R] (algebraMap R K r) := by rw [Algebra.algebraMap_eq_smul_one]
      _ = (AlgHom.id S S) s ⊗ₜ[R] ((integralClosure R K).val k) :=
        congrArg (fun z : K ↦ s ⊗ₜ[R] z) hr
  | add a b ha hb =>
    rw [map_add]
    exact add_mem ha hb

omit [IsDomain R] in
theorem smooth_integrallyClosed_in_genericFibre [Algebra.Smooth R S] :
    integralClosure S (S ⊗[R] K) = ⊥ := by
  refine le_antisymm ?_ bot_le
  intro x hx
  obtain ⟨y, hy⟩ :=
    (TensorProduct.toIntegralClosure_bijective_of_smooth (R := R) (S := S) (B := K)).2 ⟨x, hx⟩
  have hy' : (Algebra.TensorProduct.map (AlgHom.id S S) (integralClosure R K).val) y = x := by
    have h := congrArg Subtype.val hy
    simpa only [TensorProduct.toIntegralClosure, AlgHom.coe_codRestrict] using h
  rw [← hy']
  exact tensorMap_integralClosure_mem_bot R K S y

omit [IsDomain R] in
theorem exists_algebraMap_eq_of_isIntegral_genericFibre [Algebra.Smooth R S]
    {x : S ⊗[R] K} (hx : IsIntegral S x) : ∃ s : S, algebraMap S (S ⊗[R] K) s = x := by
  have hmem : x ∈ integralClosure S (S ⊗[R] K) := (mem_integralClosure_iff S (S ⊗[R] K)).mpr hx
  rw [smooth_integrallyClosed_in_genericFibre R K S, Algebra.mem_bot] at hmem
  exact hmem

omit [IsDomain R] [IsIntegrallyClosed R] in
theorem algebraMap_genericFibre_injective [Module.Flat R S] :
    Function.Injective (algebraMap S (S ⊗[R] K)) := by
  have h := Algebra.TensorProduct.includeLeft_injective (S := S) (A := S) (B := K)
    (IsFractionRing.injective R K)
  intro a b hab
  apply h
  simpa [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.algebraMap_apply] using hab

end Core

theorem isIntegrallyClosed_of_integralClosure_eq_bot (T A : Type*) [CommRing T]
    [IsDomain T] [CommRing A] [IsDomain A] [Algebra T A] [FaithfulSMul T A]
    [IsIntegrallyClosed A] (h : integralClosure T A = ⊥) :
    IsIntegrallyClosed T := by
  have hg : Function.Injective (algebraMap T (FractionRing A)) := by
    rw [IsScalarTower.algebraMap_eq T A (FractionRing A)]
    exact (IsFractionRing.injective A (FractionRing A)).comp
      (FaithfulSMul.algebraMap_injective T A)
  have hg' : Function.Injective (Algebra.ofId T (FractionRing A)) := fun a b hab =>
    hg (by simpa [Algebra.ofId_apply] using hab)
  let φ : FractionRing T →ₐ[T] FractionRing A :=
    IsFractionRing.liftAlgHom (K := FractionRing T) hg'
  rw [isIntegrallyClosed_iff (FractionRing T)]
  intro x hx
  have h1 : IsIntegral T (φ x) := hx.map φ
  have h2 : IsIntegral A (φ x) := h1.tower_top
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp h2
  have h3 : IsIntegral T a := by
    refine IsIntegral.tower_bot (IsFractionRing.injective A (FractionRing A)) ?_
    rw [ha]
    exact h1
  have h4 : a ∈ (⊥ : Subalgebra T A) := by
    rw [← h]
    exact (mem_integralClosure_iff T A).mpr h3
  rw [Algebra.mem_bot] at h4
  obtain ⟨t, ht⟩ := h4
  refine ⟨t, ?_⟩
  have hφinj : Function.Injective φ := RingHom.injective (φ : FractionRing T →+* FractionRing A)
  apply hφinj
  rw [AlgHom.commutes, IsScalarTower.algebraMap_apply T A (FractionRing A), ht]
  exact ha

end EtaleLocNormalAux

open EtaleLocNormalAux in
theorem etale_local
    (P : Type u) [CommRing P] [IsDomain P] [IsIntegrallyClosed P]
    (A : Type v) [CommRing A] [Algebra P A] [Algebra.Etale P A]
    (q : Ideal A) [q.IsPrime] (A_q : Type w) [CommRing A_q]
    [Algebra A A_q] [IsLocalization.AtPrime A_q q] :
    IsDomain A_q ∧ IsIntegrallyClosed A_q := by
  classical
  have hq : q.IsPrime := inferInstance
  let L := FractionRing P
  let B₀ := A ⊗[P] L
  obtain ⟨I, hI, F, hF, hFalg, e, -⟩ :=
    (Algebra.FormallyEtale.iff_exists_algEquiv_prod L (L ⊗[P] A)).mp inferInstance
  have : Fintype I := Fintype.ofFinite I
  let e₀ : B₀ ≃+* (Π j, F j) := (Algebra.TensorProduct.comm P A L).toRingEquiv.trans e.toRingEquiv
  let θ : A →+* (Π j, F j) := e₀.toRingHom.comp (algebraMap A B₀)
  have hθ : ∀ a, θ a = e₀ (algebraMap A B₀ a) := fun a => rfl
  have hinj : Function.Injective (algebraMap A B₀) := algebraMap_genericFibre_injective P L A
  have hθinj : Function.Injective θ := e₀.injective.comp hinj
  have hIC : ∀ y : B₀, IsIntegral A y → ∃ a, algebraMap A B₀ a = y :=
    fun y hy => exists_algebraMap_eq_of_isIntegral_genericFibre P L A hy
  have hε : ∀ j : I, ∃ ε : A, θ ε = Pi.single j 1 := by
    intro j
    have hid : IsIdempotentElem (e₀.symm (Pi.single j 1) : B₀) := by
      have : IsIdempotentElem (Pi.single j (1 : F j) : Π j, F j) := by
        simp only [IsIdempotentElem, ← Pi.single_mul, mul_one]
      simpa [IsIdempotentElem, map_mul] using congrArg e₀.symm this.eq
    obtain ⟨a, ha⟩ := hIC _ (isIntegral_of_isIdempotentElem hid)
    exact ⟨a, by rw [hθ, ha, RingEquiv.apply_symm_apply]⟩
  choose ε hε using hε
  have hsum : ∑ j, ε j = 1 := by
    apply hθinj
    rw [map_sum, map_one]
    simp only [hε]
    exact Finset.univ_sum_single (1 : Π j, F j)
  obtain ⟨i, hi⟩ : ∃ i, ε i ∉ q := by
    by_contra h
    push Not at h
    have : (1 : A) ∈ q := hsum ▸ q.sum_mem fun j _ => h j
    exact hq.ne_top ((Ideal.eq_top_iff_one q).mpr this)
  let ρ : A →+* F i := (Pi.evalRingHom F i).comp θ
  have hρ : ∀ a, ρ a = θ a i := fun a => rfl
  have hρε : ∀ a, θ (a * ε i) = Pi.single i (ρ a) := by
    intro a
    rw [map_mul, hε]
    ext j
    by_cases hj : j = i
    · subst hj; simp only [Pi.mul_apply, Pi.single_eq_same, mul_one, hρ]
    · simp only [Pi.mul_apply, ne_eq, hj, not_false_eq_true, Pi.single_eq_of_ne, mul_zero]
  have hker : ∀ a, ρ a = 0 → a * ε i = 0 := by
    intro a ha
    apply hθinj
    rw [hρε, ha, Pi.single_zero, map_zero]
  have hunit : ∀ s : q.primeCompl, IsUnit (ρ s) := by
    intro s
    rw [isUnit_iff_ne_zero]
    intro h0
    have := hker s h0
    rcases hq.mem_or_mem (this ▸ q.zero_mem : (s : A) * ε i ∈ q) with h | h
    · exact s.2 h
    · exact hi h
  let ρ' : A_q →+* F i := IsLocalization.lift (M := q.primeCompl) hunit
  have hρ' : ∀ a, ρ' (algebraMap A A_q a) = ρ a := fun a => IsLocalization.lift_eq hunit a
  have hρ'inj : Function.Injective ρ' := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl x
    rw [IsLocalization.lift_mk'] at hx
    have ha : ρ a = 0 := by simpa using hx
    rw [IsLocalization.mk'_eq_zero_iff]
    exact ⟨⟨ε i, hi⟩, by simpa [mul_comm] using hker a ha⟩
  have hdom : IsDomain A_q := Function.Injective.isDomain ρ' hρ'inj
  refine ⟨hdom, ?_⟩
  let : Algebra A_q (F i) := ρ'.toAlgebra
  let : Algebra A (F i) := ρ.toAlgebra
  have : IsScalarTower A A_q (F i) := IsScalarTower.of_algebraMap_eq fun a => (hρ' a).symm
  have : FaithfulSMul A_q (F i) := (faithfulSMul_iff_algebraMap_injective A_q (F i)).mpr hρ'inj
  refine isIntegrallyClosed_of_integralClosure_eq_bot A_q (F i) ?_
  refine le_antisymm ?_ bot_le
  intro z hz
  rw [mem_integralClosure_iff] at hz
  obtain ⟨⟨m, hm⟩, hmz⟩ := IsIntegral.exists_multiple_integral_of_isLocalization q.primeCompl z hz
  set w : F i := (⟨m, hm⟩ : q.primeCompl) • z with hw
  obtain ⟨p, hpm, hpw⟩ := hmz
  let y : B₀ := e₀.symm (Pi.single i w)
  have hy : IsIntegral A y := by
    refine ⟨Polynomial.X * p, Polynomial.monic_X.mul hpm, ?_⟩
    apply e₀.injective
    rw [map_zero]
    change e₀.toRingHom (Polynomial.eval₂ (algebraMap A B₀) y (Polynomial.X * p)) = 0
    rw [Polynomial.hom_eval₂]
    have hy' : e₀.toRingHom y = Pi.single i w := e₀.apply_symm_apply _
    rw [hy']
    funext j
    change (Pi.evalRingHom F j)
      (Polynomial.eval₂ (e₀.toRingHom.comp (algebraMap A B₀)) (Pi.single i w)
      (Polynomial.X * p)) = 0
    rw [Polynomial.hom_eval₂, Polynomial.eval₂_mul, Polynomial.eval₂_X]
    by_cases hj : j = i
    · rw [hj]
      have : ((Pi.evalRingHom F i).comp (e₀.toRingHom.comp (algebraMap A B₀))) =
          algebraMap A (F i) := rfl
      rw [this, Pi.evalRingHom_apply, Pi.single_eq_same, hpw, mul_zero]
    · rw [Pi.evalRingHom_apply, Pi.single_eq_of_ne hj, zero_mul]
  obtain ⟨a₀, ha₀⟩ := hIC y hy
  have hρa₀ : ρ a₀ = w := by
    rw [hρ, hθ, ha₀]
    simp only [RingEquiv.apply_symm_apply, Pi.single_eq_same, y]
  rw [Algebra.mem_bot]
  refine ⟨IsLocalization.mk' A_q a₀ (⟨m, hm⟩ : q.primeCompl), ?_⟩
  change ρ' _ = z
  have hmu : w = ρ m * z := by rw [hw, Submonoid.smul_def, Algebra.smul_def]; rfl
  rw [IsLocalization.lift_mk'_spec]
  change ρ a₀ = ρ m * z
  rw [hρa₀, hmu]
end DrinfeldProduct
end ProofImplementation

/-
Anthropic FLT upstream notice: Copyright 2026 Anthropic, PBC.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted Anthropic FLT source (pinned comparison revision):
https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b34692b16c70f699536de0d8e75b9a3e9ef/P2M/Sol/S_Algebra_Smooth_isDomain_and_isIntegrallyClosed_of_isIntegrallyClosed_of_isLocalization_atPrime.lean
Upstream NOTICE: https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b34692b16c70f699536de0d8e75b9a3e9ef/NOTICE
Upstream per-file ATTRIBUTION (earlier FLT and Mathlib notices): https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b34692b16c70f699536de0d8e75b9a3e9ef/ATTRIBUTION.md

Local adaptation and maintenance: Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
AI assistance in local adaptation and maintenance: OpenAI Codex.
-/

/-!
# Normality of smooth algebras localized at primes

A smooth algebra localized at a prime over an integrally closed domain is a domain and
is integrally closed. The proof first treats polynomial algebras and then the etale
local presentation.
-/

-- Adapted from the verified NyllGeometry source SmoothAtPrimeNormality.
section ProofImplementation

namespace DrinfeldProduct
universe u v w

theorem isIntegrallyClosed_mvPolynomial_fin (R : Type u) [CommRing R]
    [IsDomain R] [IsIntegrallyClosed R] :
    ∀ n : ℕ, IsIntegrallyClosed (MvPolynomial (Fin n) R)
  | 0 => IsIntegrallyClosed.of_equiv (MvPolynomial.isEmptyAlgEquiv R (Fin 0)).symm.toRingEquiv
  | n + 1 => by
      have := isIntegrallyClosed_mvPolynomial_fin R n
      exact IsIntegrallyClosed.of_equiv (MvPolynomial.finSuccEquiv R n).symm.toRingEquiv

theorem smooth_local
    (R : Type u) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    (S : Type v) [CommRing S] [Algebra R S] [Algebra.Smooth R S]
    (p : Ideal S) [p.IsPrime] (Sₚ : Type w) [CommRing Sₚ]
    [Algebra S Sₚ] [IsLocalization.AtPrime Sₚ p] :
    IsDomain Sₚ ∧ IsIntegrallyClosed Sₚ := by
  classical
  have hp : p.IsPrime := inferInstance
  obtain ⟨f, hf, hstd⟩ := Algebra.IsSmoothAt.exists_notMem_isStandardSmooth R p
  set Sf := Localization.Away f with hSf
  have : Algebra.IsStandardSmooth R Sf := hstd
  obtain ⟨ι, σ, hσ, hι, ⟨Pr⟩⟩ := (inferInstance : Algebra.IsStandardSmooth R Sf).out
  have : Algebra.IsStandardSmoothOfRelativeDimension Pr.dimension R Sf := ⟨ι, σ, hσ, hι, Pr, rfl⟩
  obtain ⟨g, hg⟩ :=
    Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial Pr.dimension R Sf
  let : Algebra (MvPolynomial (Fin Pr.dimension) R) Sf := g.toRingHom.toAlgebra
  have : Algebra.Etale (MvPolynomial (Fin Pr.dimension) R) Sf := hg
  have hdisj : Disjoint (Submonoid.powers f : Set S) (p : Set S) :=
    (Ideal.disjoint_powers_iff_notMem_of_isPrime f).mpr hf
  set q : Ideal Sf := p.map (algebraMap S Sf) with hq
  have hqp : q.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers f) Sf p hp hdisj
  have hcomap : q.comap (algebraMap S Sf) = p :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers f) Sf hp hdisj
  have hunit : IsUnit (algebraMap S Sₚ f) := IsLocalization.map_units Sₚ (⟨f, hf⟩ : p.primeCompl)
  let : Algebra Sf Sₚ := (IsLocalization.Away.lift f hunit).toAlgebra
  have : IsScalarTower S Sf Sₚ := IsScalarTower.of_algebraMap_eq fun s => by
    exact (IsLocalization.Away.lift_eq f hunit s).symm
  have hle : Submonoid.powers f ≤ p.primeCompl := by
    rintro _ ⟨k, rfl⟩
    exact fun h => hf (hp.mem_of_pow_mem k h)
  have hloc : IsLocalization (p.primeCompl.map (algebraMap S Sf)) Sₚ :=
    IsLocalization.isLocalization_of_submonoid_le Sf Sₚ (Submonoid.powers f) p.primeCompl hle
  have : IsLocalization.AtPrime Sₚ q := by
    refine IsLocalization.of_le_of_exists_dvd
      (p.primeCompl.map (algebraMap S Sf)) q.primeCompl ?_ ?_
    · rintro _ ⟨s, hs, rfl⟩
      change algebraMap S Sf s ∉ q
      intro h
      exact hs (by rw [← hcomap]; exact h)
    · intro n hn
      obtain ⟨⟨s, m⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers f) n
      have hm : (m : S) ∉ p := Set.disjoint_left.mp hdisj m.2
      have hs : s ∉ p := by
        intro hs
        apply hn
        have hspec : IsLocalization.mk' Sf s m * algebraMap S Sf m = algebraMap S Sf s :=
          IsLocalization.mk'_spec Sf s m
        have hmem : algebraMap S Sf s ∈ q := Ideal.mem_map_of_mem _ hs
        rw [← hspec] at hmem
        rcases hqp.mem_or_mem hmem with h | h
        · exact h
        · exact absurd (show (m : S) ∈ p by rw [← hcomap]; exact h) hm
      exact ⟨algebraMap S Sf s, ⟨s, hs, rfl⟩, algebraMap S Sf m,
        (IsLocalization.mk'_spec Sf s m).symm⟩
  have : IsIntegrallyClosed (MvPolynomial (Fin Pr.dimension) R) :=
    isIntegrallyClosed_mvPolynomial_fin R Pr.dimension
  exact etale_local
    (MvPolynomial (Fin Pr.dimension) R) Sf q Sₚ
end DrinfeldProduct
end ProofImplementation

/-
Anthropic FLT upstream notice: Copyright 2026 Anthropic, PBC.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted Anthropic FLT source (pinned comparison revision):
https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b34692b16c70f699536de0d8e75b9a3e9ef/P2M/Sol/S_AlgebraicGeometry_isOpen_irreducibleComponent_of_isDomain_stalk.lean
Upstream NOTICE: https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b34692b16c70f699536de0d8e75b9a3e9ef/NOTICE
Upstream per-file ATTRIBUTION (earlier FLT and Mathlib notices): https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b34692b16c70f699536de0d8e75b9a3e9ef/ATTRIBUTION.md

Local adaptation and maintenance: Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
AI assistance in local adaptation and maintenance: OpenAI Codex.
-/

/-!
# is Open irreducible Component of is Domain stalk
-/

-- Adapted from the verified NyllGeometry source OpenIrreducibleComponents.
section ProofImplementation

namespace DrinfeldProduct

universe u

open CategoryTheory AlgebraicGeometry

namespace FltWs29
namespace C2
open CategoryTheory AlgebraicGeometry TopologicalSpace Topology

theorem eq_irreducibleComponent_of_mem {X : Scheme.{u}} {x : X} (hx : IsDomain (X.presheaf.stalk x))
    {Z : Set X} (hZ : Z ∈ irreducibleComponents X) (hxZ : x ∈ Z) : Z = irreducibleComponent x := by
  have hZ' := irreducibleComponent_mem_irreducibleComponents x
  obtain ⟨ξ, hξ⟩ := QuasiSober.sober hZ.1 (isClosed_of_mem_irreducibleComponents Z hZ)
  obtain ⟨ξ', hξ'⟩ := QuasiSober.sober hZ'.1 isClosed_irreducibleComponent
  have h1 : ξ ⤳ x := hξ.specializes hxZ
  have h2 : ξ' ⤳ x := hξ'.specializes mem_irreducibleComponent
  have hr : Set.range (X.fromSpecStalk x).base = {y | y ⤳ x} := Scheme.range_fromSpecStalk
  obtain ⟨p, hp⟩ : ξ ∈ Set.range (X.fromSpecStalk x).base := by rw [hr]; exact h1
  obtain ⟨p', hp'⟩ : ξ' ∈ Set.range (X.fromSpecStalk x).base := by rw [hr]; exact h2
  let _ : IsDomain (X.presheaf.stalk x) := hx
  set g : X := (X.fromSpecStalk x).base (genericPoint (Spec (X.presheaf.stalk x))) with hg
  have hc : Continuous (X.fromSpecStalk x).base := (X.fromSpecStalk x).continuous
  have hg1 : g ⤳ ξ := hp ▸ (genericPoint_specializes p).map hc
  have hg2 : g ⤳ ξ' := hp' ▸ (genericPoint_specializes p').map hc
  have hcl : IsIrreducible (closure ({g} : Set X)) := isIrreducible_singleton.closure
  have hsub : Z ⊆ closure {g} := by
    rw [← hξ.def]; exact specializes_iff_closure_subset.mp hg1
  have hsub' : irreducibleComponent x ⊆ closure {g} := by
    rw [← hξ'.def]; exact specializes_iff_closure_subset.mp hg2
  have e1 : closure {g} = Z := Set.Subset.antisymm (hZ.2 hcl hsub) hsub
  have e2 : closure {g} = irreducibleComponent x := Set.Subset.antisymm (hZ'.2 hcl hsub') hsub'
  exact e1.symm.trans e2

theorem exists_open_subset_irreducibleComponent {X : Scheme.{u}} [IsLocallyNoetherian X]
    (hX : ∀ x : X, IsDomain (X.presheaf.stalk x)) (z : X) :
    ∃ O : Set X, IsOpen O ∧ z ∈ O ∧ O ⊆ irreducibleComponent z := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hzU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ z) isOpen_univ
  let _ : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let φ : ↥(Spec Γ(X, U)) → (U : Set X) := fun q => ⟨hU.fromSpec.base q, by
    have : hU.fromSpec.base q ∈ Set.range hU.fromSpec.base := ⟨q, rfl⟩
    rwa [hU.range_fromSpec] at this⟩
  have hφc : Continuous φ := hU.fromSpec.continuous.subtype_mk _
  have hφs : Function.Surjective φ := by
    rintro ⟨y, hy⟩
    have : y ∈ Set.range hU.fromSpec.base := by rw [hU.range_fromSpec]; exact hy
    obtain ⟨q, rfl⟩ := this
    exact ⟨q, rfl⟩
  let _ : NoetherianSpace (U : Set X) := noetherianSpace_of_surjective φ hφc hφs
  set z' : (U : Set X) := ⟨z, hzU⟩
  set F : Set (U : Set X) := ⋃ C ∈ {C ∈ irreducibleComponents (U : Set X) | z' ∉ C}, C with hF
  have hFfin : {C ∈ irreducibleComponents (U : Set X) | z' ∉ C}.Finite :=
    NoetherianSpace.finite_irreducibleComponents.subset (Set.sep_subset _ _)
  have hFcl : IsClosed F := hFfin.isClosed_biUnion fun C hC =>
    isClosed_of_mem_irreducibleComponents C hC.1
  have hzF : z' ∉ F := by
    simp only [hF, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, and_imp]
    exact fun C _ hzC hzC' => hzC hzC'
  refine ⟨Subtype.val '' Fᶜ, U.isOpen.isOpenMap_subtype_val _ hFcl.isOpen_compl, ⟨z', hzF, rfl⟩, ?_⟩
  rintro _ ⟨y, hyF, rfl⟩
  have hC := irreducibleComponent_mem_irreducibleComponents y
  have hzC : z' ∈ irreducibleComponent y := by
    by_contra h
    exact hyF (Set.mem_biUnion (x := irreducibleComponent y) ⟨hC, h⟩ mem_irreducibleComponent)
  have hS : IsIrreducible (Subtype.val '' irreducibleComponent y : Set X) :=
    hC.1.image _ continuous_subtype_val.continuousOn
  obtain ⟨W, hWpre, hSW, hWmax⟩ := exists_preirreducible _ hS.2
  have hWirr : IsIrreducible W := ⟨⟨z, hSW ⟨z', hzC, rfl⟩⟩, hWpre⟩
  have hWcomp : W ∈ irreducibleComponents X :=
    ⟨hWirr, fun u hu hWu => (hWmax u hu.2 hWu).le⟩
  have hWeq : W = irreducibleComponent z := eq_irreducibleComponent_of_mem (hX z) hWcomp (hSW ⟨z',
    hzC, rfl⟩)
  rw [← hWeq]
  exact hSW ⟨y, mem_irreducibleComponent, rfl⟩

theorem main {X : Scheme.{u}} [IsLocallyNoetherian X] (hX : ∀ x : X, IsDomain (X.presheaf.stalk x))
  (x : X) :
    IsOpen (irreducibleComponent x) ∧ ∀ Z ∈ irreducibleComponents X, x ∈ Z → Z =
      irreducibleComponent x := by
  refine ⟨?_, fun Z hZ hxZ => eq_irreducibleComponent_of_mem (hX x) hZ hxZ⟩
  rw [isOpen_iff_forall_mem_open]
  intro z hz
  have hzx : irreducibleComponent x = irreducibleComponent z :=
    eq_irreducibleComponent_of_mem (hX z) (irreducibleComponent_mem_irreducibleComponents x) hz
  obtain ⟨O, hO, hzO, hOsub⟩ := exists_open_subset_irreducibleComponent hX z
  exact ⟨O, hzx ▸ hOsub, hO, hzO⟩

end FltWs29.C2

theorem open_component
    {X : Scheme.{u}} [IsLocallyNoetherian X] (hX : ∀ x : X, IsDomain (X.presheaf.stalk x)) (x : X) :
    IsOpen (irreducibleComponent x) ∧ ∀ Z ∈ irreducibleComponents X, x ∈ Z → Z =
      irreducibleComponent x :=
  FltWs29.C2.main hX x
end DrinfeldProduct
end ProofImplementation

namespace DrinfeldProduct
open CategoryTheory AlgebraicGeometry

variable {k : Type} [Field k] {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]

include p in
lemma stalk_domain (x : X) : IsDomain (X.presheaf.stalk x) := by
  obtain ⟨U,hU,hx,_⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) (by simp)
  let r := Spec.preimage (hU.fromSpec ≫ p)
  let := r.hom.toAlgebra
  have h : Smooth (Spec.map r) := by
    rw [show Spec.map r = _ from Spec.map_preimage (hU.fromSpec ≫ p)]
    infer_instance
  have : Algebra.Smooth k Γ(X,U) := (HasRingHomProperty.Spec_iff (P := @Smooth)).mp h
  let := X.presheaf.algebra_section_stalk ⟨x,hx⟩
  have := hU.isLocalization_stalk ⟨x,hx⟩
  exact (smooth_local k Γ(X,U) (hU.primeIdealOf ⟨x,hx⟩).asIdeal (X.presheaf.stalk x)).1

include p in
lemma smooth_component (x : X) : IsClopen (irreducibleComponent x) := by
  have := LocallyOfFiniteType.isLocallyNoetherian p
  exact ⟨isClosed_irreducibleComponent,(open_component (stalk_domain p) x).1⟩

include p in
lemma smooth_integral [ConnectedSpace X] : AlgebraicGeometry.IsIntegral X := by
  have : ∀ x : X, IsDomain (X.presheaf.stalk x) := stalk_domain p
  have : AlgebraicGeometry.IsReduced X := isReduced_of_isReduced_stalk X
  have : IrreducibleSpace X := by
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    have h : irreducibleComponent x = Set.univ :=
      (smooth_component p x).eq_univ ⟨x,mem_irreducibleComponent⟩
    apply (irreducibleSpace_def X).mpr
    change IsIrreducible (Set.univ : Set X)
    rw [← h]
    exact isIrreducible_irreducibleComponent
  exact isIntegral_of_irreducibleSpace_of_isReduced X
end DrinfeldProduct

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace DrinfeldProduct

variable {Z W X Y : Scheme.{0}}

lemma section_open (p : W ⟶ Z) [Etale p] (s : Z ⟶ W) (hs : s ≫ p = 𝟙 _) :
    IsOpenImmersion s := by
  have hp : MorphismProperty.HasOfPostcompProperty
      (@IsOpenImmersion : MorphismProperty Scheme.{0}) (@Etale) := by
    apply MorphismProperty.hasOfPostcompProperty_iff_le_diagonal.mpr
    intro A B g hg
    exact inferInstanceAs (IsOpenImmersion (pullback.diagonal g))
  have h : IsOpenImmersion (s ≫ p) := by rw [hs]; infer_instance
  exact MorphismProperty.of_postcomp (@IsOpenImmersion) s p (show Etale p by infer_instance) h

lemma section_clopen (p : W ⟶ Z) [Etale p] [IsFinite p] (s : Z ⟶ W) (hs : s ≫ p = 𝟙 _) :
    IsClopen (Set.range s) := by
  have := section_open p s hs
  have : IsClosedImmersion (s ≫ p) := by rw [hs]; infer_instance
  have := IsClosedImmersion.of_comp s p
  exact ⟨s.isClosedEmbedding.isClosed_range,s.isOpenEmbedding.isOpen_range⟩

def MeetsClopens (Z : Scheme.{0}) (D : Set Z) : Prop :=
  ∀ U : Set Z, IsClopen U → U.Nonempty → ∃ x ∈ D, x ∈ U

lemma one_test [PreconnectedSpace Z] (z : Z) : MeetsClopens Z {z} := by
  intro U hU hn
  exact ⟨z,rfl,by rw [hU.eq_univ hn]; trivial⟩

lemma from_sections (p : W ⟶ Z) [Etale p] [IsFinite p]
    (D : Set Z) (hd : MeetsClopens Z D) (d : ℕ)
    (s : Fin d → (Z ⟶ W)) (hs : ∀ i, s i ≫ p = 𝟙 Z)
    (hinj : ∀ x ∈ D, Function.Injective (fun i => s i x))
    (hcov : ∀ y : W, p y ∈ D → ∃ i, s i (p y) = y) :
    ∃ ψ : W ≅ ∐ fun _ : Fin d => Z, ψ.hom ≫ Sigma.desc (fun _ : Fin d => 𝟙 Z) = p := by
  have sec (i : Fin d) (x : Z) : p (s i x) = x := by rw [← Scheme.Hom.comp_apply, hs]; rfl
  have hcl (i : Fin d) := section_clopen p (s i) (hs i)
  have hop : ∀ i, IsOpenImmersion (s i) := fun i => section_open p (s i) (hs i)
  have hi : IsOpenImmersion (Sigma.desc s) := by
    apply isOpenImmersion_sigmaDesc (fun _ : Fin d => Z) s
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro y ⟨x,rfl⟩ h
    have hU := (hcl j).preimage (s i).continuous
    obtain ⟨z,hz,w,hw⟩ := hd _ hU ⟨x,h⟩
    have e : w = z := by simpa only [sec] using congrArg (fun a : W => p a) hw
    subst w
    exact hij (hinj z hz hw.symm)
  have hc : IsClopen (⋃ i, Set.range (s i))ᶜ :=
    (show IsClopen (⋃ i, Set.range (s i)) from
     ⟨isClosed_iUnion_of_finite fun i => (hcl i).1, isOpen_iUnion fun i => (hcl i).2⟩).compl
  have hv : Surjective (Sigma.desc s) := by
    constructor
    intro y
    by_cases hy : y ∈ ⋃ i, Set.range (s i)
    · obtain ⟨i,x,rfl⟩ := Set.mem_iUnion.mp hy
      refine ⟨Sigma.ι (fun _ : Fin d => Z) i x, ?_⟩
      rw [← Scheme.Hom.comp_apply, Sigma.ι_comp_desc]
    · have hV := show IsClopen (p '' (⋃ i, Set.range (s i))ᶜ) from
        ⟨p.isClosedMap _ hc.1,p.isOpenMap _ hc.2⟩
      obtain ⟨_,hz,w,hw,rfl⟩ := hd _ hV ⟨p y,y,hy,rfl⟩
      obtain ⟨i,he⟩ := hcov w hz
      exact (hw (Set.mem_iUnion.mpr ⟨i,p w,he⟩)).elim
  have : IsIso (Sigma.desc s) :=
    (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨hi,hv⟩
  refine ⟨(asIso (Sigma.desc s)).symm,?_⟩
  apply (cancel_epi (Sigma.desc s)).mp
  simp only [Iso.symm_hom,asIso_inv,IsIso.hom_inv_id_assoc]
  apply Sigma.hom_ext
  intro i
  simp only [Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc,hs]

lemma product_sections (f : Y ⟶ X) [Etale f] [IsFinite f] (π : Z ⟶ X)
    (D : Set Z) (hd : MeetsClopens Z D) (d : ℕ)
    (s : Fin d → (Z ⟶ Y)) (hs : ∀ i, s i ≫ f = π)
    (hinj : ∀ x ∈ D, Function.Injective (fun i => (pullback.lift (s i) (𝟙 Z)
      (show s i ≫ f = 𝟙 Z ≫ π by rw [hs,Category.id_comp])) x))
    (hcov : ∀ y : (pullback f π : Scheme.{0}), pullback.snd f π y ∈ D →
      ∃ i, pullback.lift (s i) (𝟙 Z) (show s i ≫ f = 𝟙 Z ≫ π by rw [hs,Category.id_comp])
        (pullback.snd f π y) = y) :
    ∃ ψ : pullback f π ≅ ∐ fun _ : Fin d => Z,
      ψ.hom ≫ Sigma.desc (fun _ : Fin d => 𝟙 Z) = pullback.snd f π := by
  exact from_sections (pullback.snd f π) D hd d
    (fun i => pullback.lift (s i) (𝟙 Z) (by rw [hs, Category.id_comp]))
    (fun _ => pullback.lift_snd _ _ _) hinj hcov

end DrinfeldProduct

namespace DrinfeldProduct
variable {U V E X Y S P : Scheme.{0}}

lemma onto_of_point [PreconnectedSpace U] (a : V ⟶ U) [IsFinite a] [Etale a]
    (v : V) : Surjective a := by
  have h : IsClopen (Set.range a) := ⟨a.isClosedMap.isClosed_range,a.isOpenMap.isOpen_range⟩
  exact ⟨Set.range_eq_univ.mp (h.eq_univ ⟨_,v,rfl⟩)⟩

lemma common_pointed {ι : Type} (p : P ⟶ U) (f : E ⟶ U)
    [IsFinite f] [Etale f] (y : ι → (P ⟶ E)) (h : ∀ i, y i ≫ f = p)
    (t : Finset ι) :
    ∃ (T : Scheme.{0}) (q : T ⟶ U) (b : P ⟶ T),
      IsFinite q ∧ Etale q ∧ b ≫ q = p ∧
      ∀ i ∈ t, ∃ s : T ⟶ E, s ≫ f = q ∧ b ≫ s = y i := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨U,𝟙 U,p,inferInstance,inferInstance,Category.comp_id p,by simp⟩
  | @insert i t _ ih =>
    obtain ⟨T,q,b,hf,he,hb,g⟩ := ih
    let b' : P ⟶ pullback q f := pullback.lift b (y i) (hb.trans (h i).symm)
    refine ⟨_,pullback.fst q f ≫ q,b',inferInstance,inferInstance,?_,?_⟩
    · simp [b',hb]
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ⟨pullback.snd q f,pullback.condition.symm,pullback.lift_snd _ _ _⟩
      · obtain ⟨s,hs,hs'⟩ := g j hj
        exact ⟨pullback.fst q f ≫ s,by rw [Category.assoc,hs],by simp [b',hs']⟩

lemma pointed_cover {ι : Type} [Finite ι] [PreconnectedSpace U] (p : P ⟶ U) (z : P)
    (f : E ⟶ U) [IsFinite f] [Etale f] (y : ι → (P ⟶ E)) (h : ∀ i, y i ≫ f = p) :
    ∃ (T : Scheme.{0}) (q : T ⟶ U) (b : P ⟶ T) (s : ι → (T ⟶ E)),
      IsFinite q ∧ Etale q ∧ Surjective q ∧ b ≫ q = p ∧
      ∀ i, s i ≫ f = q ∧ b ≫ s i = y i := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨T,q,b,hq,he,hb,g⟩ := common_pointed p f y h Finset.univ
  choose s hs using fun i => g i (Finset.mem_univ _)
  exact ⟨T,q,b,s,hq,he,onto_of_point q (b z),hb,hs⟩

lemma pointed_arm {ι : Type} [Finite ι] [PreconnectedSpace U]
    (p : P ⟶ U) (z : P) (r : U ⟶ X)
    (f : Y ⟶ X) [IsFinite f] [Etale f] (y : ι → (P ⟶ Y)) (h : ∀ i, y i ≫ f = p ≫ r) :
    ∃ (T : Scheme.{0}) (q : T ⟶ U) (b : P ⟶ T) (s : ι → (T ⟶ Y)),
      IsFinite q ∧ Etale q ∧ Surjective q ∧ b ≫ q = p ∧
      ∀ i, s i ≫ f = q ≫ r ∧ b ≫ s i = y i := by
  let y' := fun i => pullback.lift (y i) p (h i)
  obtain ⟨T,q,b,s,hf,he,ho,hb,hs⟩ := pointed_cover p z (pullback.snd f r) y'
    (fun _ => pullback.lift_snd _ _ _)
  refine ⟨T,q,b,fun i => s i ≫ pullback.fst f r,hf,he,ho,hb,fun i => ?_⟩
  obtain ⟨ha,hb'⟩ := hs i
  constructor
  · rw [Category.assoc,pullback.condition,← Category.assoc,ha]
  · rw [← Category.assoc,hb']
    exact pullback.lift_fst _ _ _

end DrinfeldProduct

open Polynomial
noncomputable section
namespace DrinfeldProduct
variable (k : Type) [Field k] [Fintype k] {A : Type} [CommRing A] [Algebra k A]

lemma ff_finite (R : Type) [CommRing R] [Algebra k R] [Algebra.FiniteType k R] :
    (FiniteField.frobeniusAlgHom k R).toRingHom.Finite := by
  let φ := (FiniteField.frobeniusAlgHom k R).toRingHom
  apply RingHom.IsIntegral.to_finite
  · intro x
    let := φ.toAlgebra
    change IsIntegral R x
    exact IsIntegral.of_pow (Fintype.card_pos (α := k)) (show IsIntegral R (φ x) from
      φ.isIntegralElem_map)
  · apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap k R)
    have e : φ.comp (algebraMap k R) = algebraMap k R := RingHom.ext
      (FiniteField.frobeniusAlgHom k R).commutes
    rw [e]
    exact RingHom.finiteType_algebraMap.mpr inferInstance

def roots (S : Subalgebra k A) : Submodule S A where
  toAddSubmonoid := (S.comap (FiniteField.frobeniusAlgHom k A)).toSubsemiring.toAddSubmonoid
  smul_mem' r x hx := by
    change ((r : A) * x) ^ Fintype.card k ∈ S
    rw [mul_pow]
    exact S.mul_mem (S.pow_mem r.2 _) hx

lemma via_frob {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] [IsNoetherianRing R]
    (φ : R →+* R) (hφ : φ.Finite) (f : M →+ R) (hi : Function.Injective f)
    (hf : ∀ r x, f (r • x) = φ r * f x) : Module.Finite R M := by
  let : Algebra R R := φ.toAlgebra
  let : Module R R := Algebra.toModule
  have : Module.Finite R R := hφ
  let g : M →ₗ[R] R := { toAddHom := f, map_smul' := hf }
  exact Module.Finite.of_injective g hi

lemma roots_fg [IsDomain A] (S : Subalgebra k A) [Algebra.FiniteType k S] :
    (roots k S).FG := by
  let f : roots k S →+ S :=
    { toFun x := ⟨(x : A) ^ Fintype.card k,x.property⟩
      map_zero' := Subtype.ext (map_zero (FiniteField.frobeniusAlgHom k A))
      map_add' x y := Subtype.ext (map_add (FiniteField.frobeniusAlgHom k A) (x : A) y) }
  have hi : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).mpr ?_
    intro x h
    exact Subtype.ext (eq_zero_of_pow_eq_zero
      (show (x : A) ^ Fintype.card k = 0 from congrArg Subtype.val h))
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing k _
  have := via_frob _ (ff_finite k S) f hi (fun r x => Subtype.ext
    (mul_pow (r : A) (x : A) (Fintype.card k)))
  exact Module.Finite.iff_fg.mp this

variable {k}
omit [Fintype k] in
lemma exhaustive (V : Submodule k A) (one : (1 : A) ∈ V) (full : Algebra.adjoin k (V : Set A) = ⊤)
    (x : A) : ∃ n : ℕ, x ∈ V ^ n := by
  have h : x ∈ Algebra.adjoin k (V : Set A) := by rw [full]; exact Algebra.mem_top
  have hm : Monotone (fun n : ℕ => V ^ n) := by
    apply monotone_nat_of_le_succ
    intro n a ha
    rw [pow_succ]
    simpa only [mul_one] using Submodule.mul_mem_mul ha one
  induction h using Algebra.adjoin_induction with
  | mem y hy => exact ⟨1, by rw [pow_one]; exact hy⟩
  | algebraMap r => exact ⟨0,by rw [pow_zero]; exact Submodule.mem_one.mpr ⟨r,rfl⟩⟩
  | mul x y _ _ hx hy =>
    obtain ⟨n,hn⟩ := hx
    obtain ⟨m,hm⟩ := hy
    exact ⟨n+m,by rw [pow_add]; exact Submodule.mul_mem_mul hn hm⟩
  | add x y _ _ hx hy =>
    obtain ⟨n,hn⟩ := hx
    obtain ⟨m,hm'⟩ := hy
    exact ⟨max n m,Submodule.add_mem _ (hm (le_max_left _ _) hn) (hm (le_max_right _ _) hm')⟩
end DrinfeldProduct

namespace DrinfeldProduct
open Polynomial
variable {k : Type} [Field k] {A : Type} [CommRing A] [Algebra k A]

def graded (V : Submodule k A) : Subalgebra k A[X] :=
  Algebra.adjoin k (monomial 1 '' (V : Set A))

lemma graded_mem (V : Submodule k A) {x : A} {n : ℕ} (h : x ∈ V ^ n) :
    monomial n x ∈ graded V := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero,Submodule.mem_one] at h
    obtain ⟨r,rfl⟩ := h
    exact (graded V).algebraMap_mem r
  | succ n ih =>
    rw [pow_succ] at h
    refine Submodule.mul_induction_on h ?_ ?_
    · intro a ha b hb
      rw [← monomial_mul_monomial]
      exact (graded V).mul_mem (ih ha) (Algebra.subset_adjoin ⟨b,hb,rfl⟩)
    · intro x y hx hy
      rw [map_add]
      exact (graded V).add_mem hx hy

lemma graded_coeff (V : Submodule k A) {p : A[X]} (h : p ∈ graded V) (i : ℕ) :
    p.coeff i ∈ V ^ i := by
  induction h using Algebra.adjoin_induction generalizing i with
  | mem p hp =>
    obtain ⟨a,ha,rfl⟩ := hp
    by_cases h : 1 = i
    · subst i
      simpa using (show a ∈ V from ha)
    · simp [coeff_monomial,h]
  | algebraMap r =>
    change (C (algebraMap k A r)).coeff i ∈ V ^ i
    rw [coeff_C]
    split_ifs with hi
    · subst i
      rw [pow_zero]
      exact Submodule.mem_one.mpr ⟨r,rfl⟩
    · exact Submodule.zero_mem _
  | add p q _ _ hp hq =>
    rw [coeff_add]; exact Submodule.add_mem _ (hp i) (hq i)
  | mul p q _ _ hp hq =>
    rw [coeff_mul]
    apply Submodule.sum_mem
    rintro ⟨j,l⟩ h
    rw [← Finset.mem_antidiagonal.mp h,pow_add]
    exact Submodule.mul_mem_mul (hp j) (hq l)

lemma increasing (V : Submodule k A) (one : (1 : A) ∈ V) :
    Monotone (fun n : ℕ => V ^ n) := by
  apply monotone_nat_of_le_succ
  intro n x hx
  rw [pow_succ]
  simpa only [mul_one] using Submodule.mul_mem_mul hx one

lemma exhaust_finite (V : Submodule k A) (one : (1 : A) ∈ V)
    (full : Algebra.adjoin k (V : Set A) = ⊤) (s : Set A) (hs : s.Finite) :
    ∃ n : ℕ, ∀ x ∈ s, x ∈ V ^ n := by
  classical
  choose d hd using exhaustive V one full
  exact ⟨hs.toFinset.sup d,fun x hx =>
    increasing V one (Finset.le_sup (hs.mem_toFinset.mpr hx)) (hd x)⟩

lemma shift_bound [Fintype k] [IsDomain A] (V : Submodule k A) (one : (1 : A) ∈ V)
    (full : Algebra.adjoin k (V : Set A) = ⊤) (fg : V.FG) :
    ∃ d : ℕ, ∀ n : ℕ, ∀ x : A, x ^ Fintype.card k ∈ V ^ (n * Fintype.card k) →
      x ∈ V ^ (n+d) := by
  classical
  let S := graded V
  have : Module.Finite k V := Module.Finite.iff_fg.mpr fg
  have : Finite V := Module.finite_of_finite k
  have : Algebra.FiniteType k S :=
    Algebra.FiniteType.adjoin_of_finite ((Set.finite_coe_iff.mp
      (show Finite (V : Set A) from inferInstance)).image (monomial 1))
  obtain ⟨t,ht⟩ := roots_fg k S
  let c (p : A[X]) := p.coeff '' (p.support : Set ℕ)
  have hc : (⋃ p ∈ (t : Set A[X]), c p).Finite :=
    t.finite_toSet.biUnion fun p _ => p.support.finite_toSet.image _
  obtain ⟨d,hd⟩ := exhaust_finite V one full _ hc
  have bound (p : A[X]) (hp : p ∈ roots k S) (i : ℕ) : p.coeff i ∈ V ^ (i + d) := by
    rw [← ht] at hp
    induction hp using Submodule.span_induction generalizing i with
    | mem p hp =>
      by_cases h : i ∈ p.support
      · exact increasing V one (Nat.le_add_left d i)
          (hd _ (Set.mem_iUnion₂.mpr ⟨p,hp,i,h,rfl⟩))
      · rw [notMem_support_iff.mp h]
        exact Submodule.zero_mem _
    | zero => simp
    | add p q _ _ hp hq => rw [coeff_add]; exact Submodule.add_mem _ (hp i) (hq i)
    | smul r p _ hp =>
      change ((r : A[X]) * p).coeff i ∈ _
      rw [coeff_mul]
      apply Submodule.sum_mem
      rintro ⟨j,l⟩ h
      rw [← Finset.mem_antidiagonal.mp h,add_assoc,pow_add]
      exact Submodule.mul_mem_mul (graded_coeff V r.property j) (hp l)
  refine ⟨d,fun n x hx => ?_⟩
  have hp : monomial n x ∈ roots k S := by
    change (monomial n x) ^ Fintype.card k ∈ S
    rw [monomial_pow]
    exact graded_mem V hx
  simpa using bound _ hp n
end DrinfeldProduct

open scoped TensorProduct
open TensorProduct
noncomputable section
namespace DrinfeldProduct
variable {k A B C D : Type} [Field k]
  [CommRing A] [CommRing B] [CommRing C] [CommRing D]
  [Algebra k A] [Algebra k B] [Algebra k C] [Algebra k D]

variable (k)
def cut (l : B →ₗ[k] k) : A ⊗[k] B →ₗ[k] A :=
  (TensorProduct.rid k A).toLinearMap.comp (l.lTensor A)

@[simp] lemma cut_apply (l : B →ₗ[k] k) (x : A) (y : B) :
    cut k l (x ⊗ₜ[k] y) = l y • x := by simp [cut]

lemma cut_ext {x y : A ⊗[k] B}
    (h : ∀ l : B →ₗ[k] k, cut k l x = cut k l y) : x = y := by
  classical
  let b := Module.Free.chooseBasis k B
  apply (equivFinsuppOfBasisRight b).injective
  ext i
  rw [equivFinsuppOfBasisRight_apply, equivFinsuppOfBasisRight_apply]
  exact h (b.coord i)

lemma cut_map (l : D →ₗ[k] k) (p : A →ₗ[k] C) (q : B →ₗ[k] D) (x : A ⊗[k] B) :
    cut k l (TensorProduct.map p q x) = p (cut k (l.comp q) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b => simp
  | add x y hx hy => simp only [map_add, hx, hy]

lemma cut_mul (l : B →ₗ[k] k) (a : A) (x : A ⊗[k] B) :
    cut k l ((a ⊗ₜ[k] (1 : B)) * x) = a * cut k l x := by
  induction x using TensorProduct.inductionOn with
  | tmul b c => simp [Algebra.TensorProduct.tmul_mul_tmul]
  | add x y hx hy => simp only [mul_add, map_add, hx, hy]

def projL (I : Ideal A) (n : ℕ) :
    A ⊗[k] B →ₐ[k] (A ⧸ I ^ (n+1)) ⊗[k] B :=
  Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k (I ^ (n+1))) (AlgHom.id k B)

def projR (J : Ideal B) (n : ℕ) :
    A ⊗[k] B →ₐ[k] A ⊗[k] (B ⧸ J ^ (n+1)) :=
  Algebra.TensorProduct.map (AlgHom.id k A) (Ideal.Quotient.mkₐ k (J ^ (n+1)))

lemma cut_projL (I : Ideal A) (n : ℕ) (l : B →ₗ[k] k) (x : A ⊗[k] B) :
    cut k l (projL k I n x) = Ideal.Quotient.mk (I ^ (n+1)) (cut k l x) := by
  exact cut_map k l (Ideal.Quotient.mkₐ k (I ^ (n+1))).toLinearMap LinearMap.id x

lemma projL_ext [IsNoetherianRing A] [IsDomain A] (I : Ideal A) (hi : I ≠ ⊤)
    {x y : A ⊗[k] B} (h : ∀ n, projL k I n x = projL k I n y) : x = y := by
  apply cut_ext k
  intro l
  apply sub_eq_zero.mp
  change cut k l x - cut k l y ∈ (⊥ : Ideal A)
  rw [← I.iInf_pow_eq_bot_of_isDomain hi, Ideal.mem_iInf]
  intro n
  refine Ideal.pow_le_pow_right (Nat.le_succ n) ?_
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero, ← cut_projL, ← cut_projL, h]

lemma projR_ext [IsNoetherianRing B] [IsDomain B] (J : Ideal B) (hj : J ≠ ⊤)
    {x y : A ⊗[k] B} (h : ∀ n, projR k J n x = projR k J n y) : x = y := by
  apply (TensorProduct.comm k A B).injective
  apply projL_ext k J hj
  intro n
  have e (z : A ⊗[k] B) :
      projL k J n ((TensorProduct.comm k _ _) z) =
        (TensorProduct.comm k _ _) (projR k J n z) := by
    induction z using TensorProduct.inductionOn with
    | tmul a b => simp [projL, projR]
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [e, e, h]

lemma finite_recovery [Fintype k] [IsNoetherianRing A] [IsDomain A]
    (I : Ideal A) (hi : I ≠ ⊤) (S : Set A) (hS : S.Finite) :
    ∃ n : ℕ, ∃ g : (A ⧸ I ^ (n+1)) →ₗ[k] A,
      ∀ x ∈ S, g (Ideal.Quotient.mk (I ^ (n+1)) x) = x := by
  classical
  let W := Submodule.span k S
  have : Module.Finite k W := Module.Finite.span_of_finite k hS
  have : Finite W := Module.finite_of_finite k
  let : Fintype W := Fintype.ofFinite W
  have pick (x : W) : ∃ n : ℕ, (x : A) ∈ I ^ (n+1) → x = 0 := by
    by_contra! H
    have hx : (x : A) ∈ ⨅ i : ℕ, I ^ i := Ideal.mem_iInf.mpr fun i =>
      Ideal.pow_le_pow_right (Nat.le_succ i) (H i).1
    rw [I.iInf_pow_eq_bot_of_isDomain hi] at hx
    exact (H 0).2 (Subtype.ext hx)
  choose m hm using pick
  let n := Finset.univ.sup m
  let f := (Ideal.Quotient.mkₐ k (I ^ (n+1))).toLinearMap.comp W.subtype
  have hf : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    exact hm x (Ideal.pow_le_pow_right (Nat.succ_le_succ (Finset.le_sup (Finset.mem_univ x)))
      (Ideal.Quotient.eq_zero_iff_mem.mp hx))
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective hf
  refine ⟨n,W.subtype.comp g,fun x hx => ?_⟩
  let z : W := ⟨x, Submodule.subset_span hx⟩
  exact congrArg W.subtype (LinearMap.congr_fun hg z)

lemma reconstruct [Fintype k] [IsNoetherianRing A] [IsDomain A]
    (I : Ideal A) (hi : I ≠ ⊤) (J : Ideal B)
    (v : ∀ n : ℕ, A ⊗[k] (B ⧸ J ^ (n+1)))
    (w : ∀ m : ℕ, (A ⧸ I ^ (m+1)) ⊗[k] B)
    (cross : ∀ m n, projL k I m (v n) = projR k J n (w m))
    (S : Set A) (hS : S.Finite)
    (hs : ∀ n (l : (B ⧸ J ^ (n+1)) →ₗ[k] k), cut k l (v n) ∈ S) :
    ∃ z : A ⊗[k] B, ∀ n, projR k J n z = v n := by
  obtain ⟨m,g,hg⟩ := finite_recovery k I hi S hS
  refine ⟨TensorProduct.map g LinearMap.id (w m),fun n => ?_⟩
  have he (u : (A ⧸ I ^ (m+1)) ⊗[k] B) :
      projR k J n (TensorProduct.map g LinearMap.id u) =
        TensorProduct.map g LinearMap.id (projR k J n u) := by
    induction u using TensorProduct.inductionOn with
    | tmul a b => simp [projR]
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [he, ← cross]
  apply cut_ext k
  intro l
  rw [cut_map, LinearMap.comp_id, cut_projL]
  exact hg _ (hs n l)

variable [Fintype k]
def FrobL : A ⊗[k] B →ₐ[k] A ⊗[k] B :=
  Algebra.TensorProduct.map (FiniteField.frobeniusAlgHom k A) (AlgHom.id k B)

lemma frob_cut (l : B →ₗ[k] k) (x : A ⊗[k] B) :
    cut k l (FrobL k x) = (cut k l x) ^ Fintype.card k :=
  cut_map k l (FiniteField.frobeniusAlgHom k A).toLinearMap LinearMap.id x

variable [Algebra (A ⊗[k] B) C]

end DrinfeldProduct

namespace DrinfeldProduct
open scoped TensorProduct
variable (k : Type) [Field k] {A B D C : Type}
  [CommRing A] [CommRing B] [CommRing C] [CommRing D]
  [Algebra k A] [Algebra k B] [Algebra k D]

def Low (V : Submodule k A) (n : ℕ) (x : A ⊗[k] D) : Prop :=
  ∀ l : D →ₗ[k] k, cut k l x ∈ V ^ n

lemma Low.add {V : Submodule k A} {n : ℕ} {x y : A ⊗[k] D}
    (hx : Low k V n x) (hy : Low k V n y) : Low k V n (x + y) :=
  fun l => by rw [map_add]; exact Submodule.add_mem _ (hx l) (hy l)

lemma Low.raise {V : Submodule k A} (h1 : (1 : A) ∈ V) {m n : ℕ} (hle : m ≤ n)
    {x : A ⊗[k] D} (hx : Low k V m x) : Low k V n x :=
  fun l => increasing V h1 hle (hx l)

lemma low_exists (V : Submodule k A) (h1 : (1 : A) ∈ V)
    (haf : Algebra.adjoin k (V : Set A) = ⊤) (x : A ⊗[k] D) :
    ∃ n : ℕ, Low k V n x := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    obtain ⟨n,h⟩ := exhaustive V h1 haf a
    exact ⟨n,fun l => by rw [cut_apply]; exact Submodule.smul_mem _ _ h⟩
  | add x y hx hy =>
    obtain ⟨n,hn⟩ := hx
    obtain ⟨m,hm⟩ := hy
    exact ⟨max n m,Low.add k (Low.raise k h1 (le_max_left _ _) hn)
      (Low.raise k h1 (le_max_right _ _) hm)⟩

lemma cut_pair (a : A) (b : D) (x : A ⊗[k] D) (l : D →ₗ[k] k) :
    cut k l ((a ⊗ₜ[k] b) * x) = a * cut k (l.comp (LinearMap.mul k D b)) x := by
  induction x using TensorProduct.inductionOn with
  | tmul y z => simp [Algebra.TensorProduct.tmul_mul_tmul]
  | add x y hx hy => simp only [mul_add,map_add,hx,hy]

lemma cost_mul (V : Submodule k A) (h1 : (1 : A) ∈ V)
    (haf : Algebra.adjoin k (V : Set A) = ⊤) (J : Ideal B) (r : A ⊗[k] B) :
    ∃ d : ℕ, ∀ n m : ℕ, ∀ x : A ⊗[k] (B ⧸ J ^ (n+1)), Low k V m x →
      Low k V (m+d) (projR k J n r * x) := by
  induction r using TensorProduct.inductionOn with
  | tmul a b =>
    obtain ⟨d,h⟩ := exhaustive V h1 haf a
    refine ⟨d,fun n m x hx l => ?_⟩
    simp only [projR,Algebra.TensorProduct.map_tmul,AlgHom.id_apply,cut_pair]
    rw [add_comm,pow_add]
    exact Submodule.mul_mem_mul h (hx _)
  | add x y hx hy =>
    obtain ⟨d,hd⟩ := hx
    obtain ⟨e,he⟩ := hy
    refine ⟨max d e,fun n m a ha => ?_⟩
    rw [map_add,add_mul]
    exact Low.add k (Low.raise k h1 (Nat.add_le_add_left (le_max_left d e) m) (hd n m a ha))
      (Low.raise k h1 (Nat.add_le_add_left (le_max_right d e) m) (he n m a ha))

variable [Algebra (A ⊗[k] B) C]
lemma cost_span (V : Submodule k A) (h1 : (1 : A) ∈ V)
    (haf : Algebra.adjoin k (V : Set A) = ⊤) (J : Ideal B)
    (v : ∀ n : ℕ, C →+* A ⊗[k] (B ⧸ J ^ (n+1)))
    (hv : ∀ n x, v n (algebraMap (A ⊗[k] B) C x) = projR k J n x)
    (s : Finset C) (hs : Submodule.span (A ⊗[k] B) (s : Set C) = ⊤) (x : C) :
    ∃ d : ℕ, ∀ n m : ℕ, (∀ a ∈ s, Low k V m (v n a)) → Low k V (m+d) (v n x) := by
  have h : x ∈ Submodule.span (A ⊗[k] B) (s : Set C) := by rw [hs]; exact Submodule.mem_top
  induction h using Submodule.span_induction with
  | mem a ha => exact ⟨0,fun n m hh => hh a ha⟩
  | zero => exact ⟨0,fun n m _ l => by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨d,hd⟩ := ha
    obtain ⟨e,he⟩ := hb
    refine ⟨max d e,fun n m hh => ?_⟩
    rw [map_add]
    exact Low.add k (Low.raise k h1 (Nat.add_le_add_left (le_max_left d e) m) (hd n m hh))
      (Low.raise k h1 (Nat.add_le_add_left (le_max_right d e) m) (he n m hh))
  | smul r a _ ha =>
    obtain ⟨d,hd⟩ := ha
    obtain ⟨e,he⟩ := cost_mul k V h1 haf J r
    refine ⟨d+e,fun n m hh => ?_⟩
    rw [Algebra.smul_def,map_mul,hv,← add_assoc]
    exact he n _ _ (hd n m hh)
end DrinfeldProduct

namespace DrinfeldProduct
open scoped TensorProduct
variable (k : Type) [Field k] [Fintype k] {A B C : Type}
  [CommRing A] [CommRing B] [CommRing C] [Algebra k A] [Algebra k B]
  [Algebra (A ⊗[k] B) C]

lemma cuts_finite [IsDomain A] [Algebra.FiniteType k A] [Module.Finite (A ⊗[k] B) C]
    (J : Ideal B)
    (v : ∀ n : ℕ, C →+* A ⊗[k] (B ⧸ J ^ (n+1)))
    (hv : ∀ n x, v n (algebraMap (A ⊗[k] B) C x) = projR k J n x)
    (T : C →+* C) (fr : ∀ n x, v n (T x) = FrobL k (v n x)) (x : C) :
    ∃ S : Set A, S.Finite ∧ ∀ n (l : (B ⧸ J ^ (n+1)) →ₗ[k] k), cut k l (v n x) ∈ S := by
  classical
  obtain ⟨u,hu⟩ := Algebra.FiniteType.out (R := k) (A := A)
  let V := Submodule.span k (↑(insert 1 u) : Set A)
  have h1 : (1 : A) ∈ V := Submodule.subset_span (Finset.mem_insert_self _ _)
  have fg : V.FG := ⟨_,rfl⟩
  have haf : Algebra.adjoin k (V : Set A) = ⊤ := by
    apply top_unique
    rw [← hu]
    exact Algebra.adjoin_mono fun a ha => Submodule.subset_span (Finset.mem_insert_of_mem ha)
  obtain ⟨c,hc⟩ := shift_bound V h1 haf fg
  obtain ⟨s,hs⟩ := (inferInstance : Module.Finite (A ⊗[k] B) C).1
  choose d hd using cost_span k V h1 haf J v hv s hs
  let D := s.sup (fun y => d (T y))
  let M := D+2*c+2
  have all (n : ℕ) : ∀ a ∈ s, Low k V M (v n a) := by
    choose N hN using fun a => low_exists k V h1 haf (v n a)
    have ht : ∃ m, ∀ a ∈ s, Low k V m (v n a) :=
      ⟨s.sup N,fun a ha => Low.raise k h1 (Finset.le_sup ha) (hN a)⟩
    let m := Nat.find ht
    have hm : ∀ a ∈ s, Low k V m (v n a) := Nat.find_spec ht
    suffices h : m ≤ M from fun a ha => Low.raise k h1 h (hm a ha)
    by_contra! h
    have hm0 : 0 < m := lt_of_le_of_lt (Nat.zero_le _) h
    apply (Nat.find_min ht (Nat.sub_lt hm0 Nat.one_pos))
    intro a ha l
    have h' := hd (T a) n m hm l
    rw [fr,frob_cut] at h'
    have le : d (T a) ≤ D := Finset.le_sup (f := fun y => d (T y)) ha
    have hq : 2 ≤ Fintype.card k := Fintype.one_lt_card
    have hdeg : m + d (T a) ≤ (m-1-c) * Fintype.card k := by
      apply le_trans _ (Nat.mul_le_mul_left (m-1-c) hq)
      unfold M at h
      omega
    have hx := hc (m-1-c) _ (increasing V h1 hdeg h')
    have he : m-1-c+c = m-1 := by unfold M at h; omega
    rw [he] at hx
    exact hx
  have : Module.Finite k ↥(V ^ (M+d x)) := Module.Finite.iff_fg.mpr (fg.pow _)
  have : Finite ↥(V ^ (M+d x)) := Module.finite_of_finite k
  exact ⟨↑(V ^ (M+d x)), Set.finite_coe_iff.mp inferInstance,fun n => hd x n M (all n)⟩
end DrinfeldProduct

namespace DrinfeldProduct
variable {k A B C D : Type} [Field k]
  [CommRing A] [CommRing B] [CommRing C] [CommRing D]
  [Algebra k A] [Algebra k B] [Algebra k C] [Algebra k D]

variable (k)

variable [Fintype k] [Algebra (A ⊗[k] B) C]

omit [Algebra k C] in
theorem axis_section [IsDomain A] [IsDomain B] [IsNoetherianRing A] [IsNoetherianRing B]
    (I : Ideal A) (hi : I ≠ ⊤) (J : Ideal B) (hj : J ≠ ⊤)
    (T : C →+* C) [Algebra.FiniteType k A] [Module.Finite (A ⊗[k] B) C]
    (v : ∀ n : ℕ, C →+* A ⊗[k] (B ⧸ J ^ (n+1)))
    (w : ∀ m : ℕ, C →+* (A ⧸ I ^ (m+1)) ⊗[k] B)
    (hv : ∀ n x, v n (algebraMap (A ⊗[k] B) C x) = projR k J n x)
    (cross : ∀ m n x, projL k I m (v n x) = projR k J n (w m x))
    (fr : ∀ n x, v n (T x) = FrobL k (v n x)) :
    ∃ z : C →ₐ[A ⊗[k] B] A ⊗[k] B, ∀ n x, projR k J n (z x) = v n x := by
  classical
  have lift (x : C) : ∃ z : A ⊗[k] B, ∀ n, projR k J n z = v n x := by
    obtain ⟨S,hS,hs⟩ := cuts_finite k J v hv T fr x
    exact reconstruct k I hi J (fun n => v n x) (fun m => w m x)
      (fun m n => cross m n x) S hS hs
  choose z hz using lift
  let u : C →ₐ[A ⊗[k] B] A ⊗[k] B :=
    { toFun := z
      map_zero' := projR_ext k J hj fun n => by rw [hz, map_zero, map_zero]
      map_one' := projR_ext k J hj fun n => by rw [hz, map_one, map_one]
      map_add' := fun x y => projR_ext k J hj fun n => by rw [hz, map_add, map_add, hz, hz]
      map_mul' := fun x y => projR_ext k J hj fun n => by rw [hz, map_mul, map_mul, hz, hz]
      commutes' := fun r => projR_ext k J hj fun n => by rw [hz, hv]; rfl }
  exact ⟨u,fun n x => hz x n⟩

section Lifts
variable {R E H S : Type} [CommRing R] [CommRing E] [CommRing H] [CommRing S]
    [Algebra R E] [Algebra.FormallyEtale R E]

lemma lift_through (p : R →+* H) (r : H →+* S) (hr : Function.Surjective r)
    (hn : IsNilpotent (RingHom.ker r)) (s : E →+* S)
    (hs : ∀ y, s (algebraMap R E y) = r (p y)) :
    ∃ t : E →+* H, (∀ y, t (algebraMap R E y) = p y) ∧ ∀ x, r (t x) = s x := by
  let := p.toAlgebra
  let := (r.comp p).toAlgebra
  let a : E →ₐ[R] S := { toRingHom := s, commutes' := hs }
  let b : H →ₐ[R] S := { toRingHom := r, commutes' := fun _ => rfl }
  let t := Algebra.FormallySmooth.liftOfSurjective a b hr hn
  exact ⟨t.toRingHom, t.commutes, Algebra.FormallySmooth.liftOfSurjective_apply a b hr hn⟩

lemma only_lift (p : R →+* H) (r : H →+* S) (hn : IsNilpotent (RingHom.ker r))
    (s t : E →+* H) (hs : ∀ y, s (algebraMap R E y) = p y)
    (ht : ∀ y, t (algebraMap R E y) = p y) (h : ∀ x, r (s x) = r (t x)) :
    ∀ x, s x = t x := by
  let := p.toAlgebra
  let a : E →ₐ[R] H := { toRingHom := s, commutes' := hs }
  let b : E →ₐ[R] H := { toRingHom := t, commutes' := ht }
  exact AlgHom.congr_fun (Algebra.FormallyUnramified.ext' r hn a b h)

end Lifts
section Reductions
omit [Fintype k]
variable (e : A →ₐ[k] k)
abbrev center (e : A →ₐ[k] k) := RingHom.ker e

lemma proper_center : center k e ≠ ⊤ := by
  intro h
  have hx : (1 : A) ∈ center k e := by rw [h]; exact Submodule.mem_top
  exact one_ne_zero ((map_one e).symm.trans (RingHom.mem_ker.mp hx))

def residue (n : ℕ) : (A ⧸ (center k e) ^ (n+1)) →ₐ[k] k :=
  Ideal.Quotient.liftₐ _ e (fun _ hx => RingHom.mem_ker.mp
    (Ideal.pow_le_self (Nat.succ_ne_zero n) hx))

@[simp] lemma residue_mk (n : ℕ) (x : A) :
    residue k e n (Ideal.Quotient.mk _ x) = e x := rfl

lemma residue_nil (n : ℕ) : IsNilpotent (RingHom.ker (residue k e n)) := by
  let I := center k e
  let q := Ideal.Quotient.mk (I ^ (n+1))
  have he : RingHom.ker (residue k e n) = I.map q := by
    apply le_antisymm
    · intro x hx
      obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
      exact Ideal.mem_map_of_mem q (show y ∈ I from hx)
    · refine Ideal.map_le_iff_le_comap.mpr ?_
      intro x hx
      exact hx
  refine ⟨n+1,?_⟩
  rw [he, ← Ideal.map_pow]
  exact bot_unique (Ideal.map_le_iff_le_comap.mpr fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr hx)

lemma onto (a : A →ₐ[k] k) : Function.Surjective a :=
  fun x => ⟨algebraMap k A x,a.commutes x⟩

lemma nilmap (J : Ideal A)
    (h : IsNilpotent J) (f : A →ₐ[k] B) : IsNilpotent (J.map f) := by
  obtain ⟨n,hn⟩ := h
  refine ⟨n,?_⟩
  rw [← Ideal.map_pow, hn]
  exact Ideal.map_bot
end Reductions

section Tensors
omit [Fintype k]
def redL (e : A →ₐ[k] k) : A ⊗[k] B →ₐ[k] k ⊗[k] B :=
  Algebra.TensorProduct.map e (AlgHom.id k B)

def redR (f : B →ₐ[k] k) : A ⊗[k] B →ₐ[k] A ⊗[k] k :=
  Algebra.TensorProduct.map (AlgHom.id k A) f

def redBoth (e : A →ₐ[k] k) (f : B →ₐ[k] k) : A ⊗[k] B →ₐ[k] k ⊗[k] k :=
  Algebra.TensorProduct.map e f

lemma redL_nil (e : A →ₐ[k] k) (h : IsNilpotent (RingHom.ker e)) :
    IsNilpotent (RingHom.ker (redL k (B := B) e)) := by
  unfold redL
  rw [Algebra.TensorProduct.rTensor_ker e (onto k e)]
  exact nilmap k _ h _

lemma redR_nil (f : B →ₐ[k] k) (h : IsNilpotent (RingHom.ker f)) :
    IsNilpotent (RingHom.ker (redR k (A := A) f)) := by
  unfold redR
  rw [Algebra.TensorProduct.lTensor_ker f (onto k f)]
  exact nilmap k _ h _

lemma redBoth_nil (e : A →ₐ[k] k) (f : B →ₐ[k] k)
    (h : IsNilpotent (RingHom.ker e)) (j : IsNilpotent (RingHom.ker f)) :
    IsNilpotent (RingHom.ker (redBoth k e f)) := by
  unfold redBoth
  rw [Algebra.TensorProduct.map_ker e f (onto k e) (onto k f)]
  obtain ⟨n,hn⟩ := nilmap k _ h
    (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] B)
  obtain ⟨m,hm⟩ := nilmap k _ j
    (Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B)
  refine ⟨n+m,bot_unique (le_trans (Ideal.sup_pow_add_le_pow_sup_pow (n := n) (m := m)) ?_)⟩
  rw [hn,hm,sup_idem]
  exact le_rfl

lemma redL_surj (e : A →ₐ[k] k) : Function.Surjective (redL k (B := B) e) :=
  Algebra.TensorProduct.map_surjective _ _ (onto k e) Function.surjective_id

lemma redR_surj (f : B →ₐ[k] k) : Function.Surjective (redR k (A := A) f) :=
  Algebra.TensorProduct.map_surjective _ _ Function.surjective_id (onto k f)

lemma redL_proj (e : A →ₐ[k] k) (n : ℕ) (x : A ⊗[k] B) :
    redL k (residue k e n) (projL k (center k e) n x) = redL k e x := by
  induction x using TensorProduct.inductionOn with
  | tmul a b => simp [redL,projL]
  | add x y hx hy => simp only [map_add,hx,hy]

lemma redR_proj (f : B →ₐ[k] k) (n : ℕ) (x : A ⊗[k] B) :
    redR k (residue k f n) (projR k (center k f) n x) = redR k f x := by
  induction x using TensorProduct.inductionOn with
  | tmul a b => simp [redR,projR]
  | add x y hx hy => simp only [map_add,hx,hy]

lemma redBoth_projL (e : A →ₐ[k] k) (f : B →ₐ[k] k) (n : ℕ) (x : A ⊗[k] B) :
    redBoth k (residue k e n) f (projL k (center k e) n x) = redL k e (redR k f x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b => simp [redL,redR,redBoth,projL]
  | add x y hx hy => simp only [map_add,hx,hy]

lemma redBoth_projR (e : A →ₐ[k] k) (f : B →ₐ[k] k) (n : ℕ) (x : A ⊗[k] B) :
    redBoth k e (residue k f n) (projR k (center k f) n x) = redR k f (redL k e x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b => simp [redL,redR,redBoth,projR]
  | add x y hx hy => simp only [map_add,hx,hy]

lemma proj_comm (I : Ideal A) (J : Ideal B) (m n : ℕ) (x : A ⊗[k] B) :
    projL k I m (projR k J n x) = projR k J n (projL k I m x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b => simp [projL,projR]
  | add x y hx hy => simp only [map_add,hx,hy]

end Tensors

lemma frob_projR (J : Ideal B) (n : ℕ) (x : A ⊗[k] B) :
    FrobL k (projR k J n x) = projR k J n (FrobL k x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b => simp [FrobL,projR]
  | add x y hx hy => simp only [map_add,hx,hy]

lemma frob_redR (f : B →ₐ[k] k) (x : A ⊗[k] B) :
    redR k f (FrobL k x) = FrobL k (redR k f x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b => simp [FrobL,redR]
  | add x y hx hy => simp only [map_add,hx,hy]

omit [Algebra k C] in
theorem affine_axes [IsDomain A] [IsDomain B] [IsNoetherianRing A] [IsNoetherianRing B]
    [Algebra.FormallyEtale (A ⊗[k] B) C] (e : A →ₐ[k] k) (f : B →ₐ[k] k)
    (T : C →+* C) [Algebra.FiniteType k A] [Module.Finite (A ⊗[k] B) C]
    (hT : ∀ y, T (algebraMap (A ⊗[k] B) C y) = algebraMap (A ⊗[k] B) C (FrobL k y))
    (s : C →+* A ⊗[k] k) (t : C →+* k ⊗[k] B)
    (hs : ∀ y, s (algebraMap (A ⊗[k] B) C y) = redR k f y)
    (ht : ∀ y, t (algebraMap (A ⊗[k] B) C y) = redL k e y)
    (h0 : ∀ x, redL k e (s x) = redR k f (t x))
    (hF : ∀ x, s (T x) = FrobL k (s x)) :
    ∃ z : C →ₐ[A ⊗[k] B] A ⊗[k] B,
      (∀ x, redR k f (z x) = s x) ∧ (∀ x, redL k e (z x) = t x) ∧
      ∀ x, z (T x) = FrobL k (z x) := by
  let I := center k e
  let J := center k f
  have hr (n : ℕ) := lift_through (projR k (A := A) J n).toRingHom
    (redR k (residue k f n)).toRingHom (redR_surj k _) (redR_nil k _ (residue_nil k f n))
    s (fun y => (hs y).trans (redR_proj k f n y).symm)
  have hl (m : ℕ) := lift_through (projL k (B := B) I m).toRingHom
    (redL k (residue k e m)).toRingHom (redL_surj k _) (redL_nil k _ (residue_nil k e m))
    t (fun y => (ht y).trans (redL_proj k e m y).symm)
  choose v hv hv' using hr
  choose w hw hw' using hl
  have cross (m n : ℕ) : ∀ x, projL k I m (v n x) = projR k J n (w m x) := by
    refine only_lift ((projL k I m).toRingHom.comp (projR k J n).toRingHom)
      (redBoth k (residue k e m) (residue k f n)).toRingHom
      (redBoth_nil k _ _ (residue_nil k e m) (residue_nil k f n))
      ((projL k I m).toRingHom.comp (v n)) ((projR k J n).toRingHom.comp (w m))
      (fun y => congrArg (projL k I m) (hv n y))
      (fun y => (congrArg (projR k J n) (hw m y)).trans (proj_comm k I J m n y).symm) ?_
    intro x
    exact (redBoth_projL k e (residue k f n) m (v n x)).trans
      ((congrArg (redL k e) (hv' n x)).trans ((h0 x).trans
        ((congrArg (redR k f) (hw' m x)).symm.trans
          (redBoth_projR k (residue k e m) f n (w m x)).symm)))
  have fr (n : ℕ) : ∀ x, v n (T x) = FrobL k (v n x) := by
    refine only_lift ((projR k J n).toRingHom.comp (FrobL k).toRingHom)
      (redR k (residue k f n)).toRingHom (redR_nil k _ (residue_nil k f n))
      ((v n).comp T) ((FrobL k).toRingHom.comp (v n)) ?_ ?_ ?_
    · intro y
      exact (congrArg (v n) (hT y)).trans (hv n (FrobL k y))
    · intro y
      exact (congrArg (FrobL k) (hv n y)).trans (frob_projR k J n y)
    · intro x
      exact (hv' n (T x)).trans ((hF x).trans
        ((congrArg (FrobL k) (hv' n x)).symm.trans (frob_redR k (residue k f n) (v n x)).symm))
  obtain ⟨z,hz⟩ := axis_section k I (proper_center k e) J (proper_center k f) T v w hv cross fr
  refine ⟨z,fun x => ?_,fun x => ?_,fun x => ?_⟩
  · exact (redR_proj k f 0 (z x)).symm.trans
      ((congrArg (redR k (residue k f 0)) (hz 0 x)).trans (hv' 0 x))
  · have h (m : ℕ) : projL k I m (z x) = w m x := by
      apply projR_ext k J (proper_center k f)
      intro n
      rw [← proj_comm, hz, cross]
    exact (redL_proj k e 0 (z x)).symm.trans
      ((congrArg (redL k (residue k e 0)) (h 0)).trans (hw' 0 x))
  · apply projR_ext k J (proper_center k f)
    intro n
    rw [hz, fr, ← frob_projR, hz]

end DrinfeldProduct
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
noncomputable section
namespace DrinfeldProduct

abbrev sp (A : Type) [CommRing A] := Spec (CommRingCat.of A)
abbrev sm {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) : sp B ⟶ sp A :=
  Spec.map (CommRingCat.ofHom f)

lemma sm_eq {A B : Type} [CommRing A] [CommRing B] (f g : A →+* B) :
    sm f = sm g ↔ ∀ a, f a = g a := by
  exact ⟨fun h a => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (Spec.map_injective h)) a,fun h => congrArg sm (RingHom.ext h)⟩

lemma sm_comp {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C) : sm g ≫ sm f = sm (g.comp f) :=
  (Spec.map_comp (CommRingCat.ofHom f) (CommRingCat.ofHom g)).symm

lemma sm_surj {A B : Type} [CommRing A] [CommRing B] (p : sp B ⟶ sp A) :
    ∃ f : A →+* B, sm f = p := ⟨(Spec.preimage p).hom,Spec.map_preimage p⟩

variable (k : Type) [Field k] [Fintype k] {A B : Type} [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B]
    [IsDomain A] [IsDomain B] [Algebra.FiniteType k A] [Algebra.FiniteType k B]

set_option maxHeartbeats 800000 in
lemma on_spec {C : Type} [CommRing C] (e : A →ₐ[k] k) (b : B →ₐ[k] k)
    (p : sp C ⟶ sp (A ⊗[k] B)) [IsFinite p] [Etale p]
    (T : sp C ⟶ sp C)
    (hT : T ≫ p = p ≫ sm (FrobL k).toRingHom)
    (s : sp (A ⊗[k] k) ⟶ sp C) (t : sp (k ⊗[k] B) ⟶ sp C)
    (hs : s ≫ p = sm (redR k b).toRingHom)
    (ht : t ≫ p = sm (redL k e).toRingHom)
    (h0 : sm (redL k e).toRingHom ≫ s = sm (redR k b).toRingHom ≫ t)
    (hF : s ≫ T = sm (FrobL k).toRingHom ≫ s) :
    ∃ z : sp (A ⊗[k] B) ⟶ sp C, z ≫ p = 𝟙 _ ∧
      sm (redR k b).toRingHom ≫ z = s ∧ sm (redL k e).toRingHom ≫ z = t ∧
      z ≫ T = sm (FrobL k).toRingHom ≫ z := by
  obtain ⟨r,rfl⟩ := sm_surj p
  obtain ⟨u,rfl⟩ := sm_surj T
  obtain ⟨v,rfl⟩ := sm_surj s
  obtain ⟨w,rfl⟩ := sm_surj t
  let := r.toAlgebra
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  have : Module.Finite (A ⊗[k] B) C :=
    (IsFinite.SpecMap_iff (CommRingCat.ofHom r)).mp inferInstance
  have : Algebra.Etale (A ⊗[k] B) C :=
    (HasRingHomProperty.Spec_iff (P := @Etale) (φ := CommRingCat.ofHom r)).mp inferInstance
  simp only [sm_comp,sm_eq] at hT hs ht h0 hF
  obtain ⟨z,hz,hz',hzF⟩ := affine_axes k e b u hT v w hs ht h0 hF
  refine ⟨sm z.toRingHom,?_,?_,?_,?_⟩
  · rw [sm_comp]
    have h : z.toRingHom.comp r = RingHom.id _ := RingHom.ext z.commutes
    rw [h]
    exact Spec.map_id _
  · rw [sm_comp,sm_eq]; exact hz
  · rw [sm_comp,sm_eq]; exact hz'
  · rw [sm_comp,sm_comp,sm_eq]; exact hzF

set_option maxHeartbeats 800000 in
lemma on_affine {E : Scheme.{0}} (e : A →ₐ[k] k) (b : B →ₐ[k] k)
    (p : E ⟶ sp (A ⊗[k] B)) [IsFinite p] [Etale p]
    (T : E ⟶ E)
    (hT : T ≫ p = p ≫ sm (FrobL k).toRingHom)
    (s : sp (A ⊗[k] k) ⟶ E) (t : sp (k ⊗[k] B) ⟶ E)
    (hs : s ≫ p = sm (redR k b).toRingHom)
    (ht : t ≫ p = sm (redL k e).toRingHom)
    (h0 : sm (redL k e).toRingHom ≫ s = sm (redR k b).toRingHom ≫ t)
    (hF : s ≫ T = sm (FrobL k).toRingHom ≫ s) :
    ∃ z : sp (A ⊗[k] B) ⟶ E, z ≫ p = 𝟙 _ ∧
      sm (redR k b).toRingHom ≫ z = s ∧ sm (redL k e).toRingHom ≫ z = t ∧
      z ≫ T = sm (FrobL k).toRingHom ≫ z := by
  have : IsAffine E := isAffine_of_isAffineHom p
  let j := E.isoSpec
  obtain ⟨z,hz,hz₁,hz₂,hzF⟩ := on_spec k (C := Γ(E,⊤)) e b
    (j.inv ≫ p) (j.inv ≫ T ≫ j.hom) (by simp only [Category.assoc,Iso.hom_inv_id_assoc,hT])
    (s ≫ j.hom) (t ≫ j.hom)
    (by rw [Category.assoc,Iso.hom_inv_id_assoc,hs])
    (by rw [Category.assoc,Iso.hom_inv_id_assoc,ht])
    (by rw [← Category.assoc,h0,Category.assoc])
    (by rw [Category.assoc,Iso.hom_inv_id_assoc,← Category.assoc,hF,Category.assoc])
  refine ⟨z ≫ j.inv,by rw [Category.assoc,hz],?_,?_,?_⟩
  · rw [← Category.assoc,hz₁,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  · rw [← Category.assoc,hz₂,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  · apply (cancel_mono j.hom).mp
    simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id] at hzF ⊢
    exact hzF

set_option maxHeartbeats 900000 in
lemma local_section {X Y : Scheme.{0}} (e : A →ₐ[k] k) (b : B →ₐ[k] k)
    (f : Y ⟶ X) [IsFinite f] [Etale f] (m : sp (A ⊗[k] B) ⟶ X)
    (F : X ⟶ X) (T : Y ⟶ Y) (hT : T ≫ f = f ≫ F)
    (hm : sm (FrobL k).toRingHom ≫ m = m ≫ F)
    (s : sp (A ⊗[k] k) ⟶ Y) (t : sp (k ⊗[k] B) ⟶ Y)
    (hs : s ≫ f = sm (redR k b).toRingHom ≫ m)
    (ht : t ≫ f = sm (redL k e).toRingHom ≫ m)
    (h0 : sm (redL k e).toRingHom ≫ s = sm (redR k b).toRingHom ≫ t)
    (hF : s ≫ T = sm (FrobL k).toRingHom ≫ s) :
    ∃ z : sp (A ⊗[k] B) ⟶ Y, z ≫ f = m ∧
      sm (redR k b).toRingHom ≫ z = s ∧ sm (redL k e).toRingHom ≫ z = t ∧
      z ≫ T = sm (FrobL k).toRingHom ≫ z := by
  let P := pullback.fst f m
  let Q := pullback.snd f m
  let u := sm (FrobL k (A := A) (B := B)).toRingHom
  let i := sm (redR k (A := A) b).toRingHom
  let j := sm (redL k (B := B) e).toRingHom
  let v := sm (FrobL k (A := A) (B := k)).toRingHom
  let i₀ := sm (redR k (A := k) b).toRingHom
  let j₀ := sm (redL k (B := k) e).toRingHom
  have hij : j₀ ≫ i = i₀ ≫ j := by
    rw [sm_comp,sm_comp,sm_eq]
    intro x
    change redL k e (redR k b x) = redR k b (redL k e x)
    induction x using TensorProduct.inductionOn with
    | tmul a z => simp [redR,redL]
    | add x y hx hy => simp only [map_add,hx,hy]
  have hvi : v ≫ i = i ≫ u := by
    rw [sm_comp,sm_comp,sm_eq]
    exact fun x => (frob_redR k b x).symm
  let T' := pullback.lift (P ≫ T) (Q ≫ u) (show (P ≫ T) ≫ f = (Q ≫ u) ≫ m by
    rw [Category.assoc,hT,Category.assoc,show u ≫ m = m ≫ F from hm,← Category.assoc,
      show P ≫ f = Q ≫ m from pullback.condition,Category.assoc])
  let s' := pullback.lift s i hs
  let t' := pullback.lift t j ht
  have ho : j₀ ≫ s' = i₀ ≫ t' := by
    apply pullback.hom_ext
    · simp only [s',t',Category.assoc,pullback.lift_fst]; exact h0
    · simp only [s',t',Category.assoc,pullback.lift_snd]; exact hij
  have hφ : s' ≫ T' = v ≫ s' := by
    apply pullback.hom_ext
    · simp only [s',T',P,Category.assoc,pullback.lift_fst,
        pullback.lift_fst_assoc]; exact hF
    · simp only [s',T',Q,Category.assoc,pullback.lift_snd,
        pullback.lift_snd_assoc]; exact hvi.symm
  obtain ⟨z,hz,ha,hb,hc⟩ := on_affine k e b Q T' (pullback.lift_snd ..)
    s' t' (pullback.lift_snd ..) (pullback.lift_snd ..) ho hφ
  refine ⟨z ≫ P,?_,?_,?_,?_⟩
  · rw [Category.assoc, show P ≫ f = Q ≫ m from pullback.condition,
      ← Category.assoc,hz,Category.id_comp]
  · rw [← Category.assoc,ha]; exact pullback.lift_fst ..
  · rw [← Category.assoc,hb]; exact pullback.lift_fst ..
  · rw [Category.assoc,← show T' ≫ P = P ≫ T from pullback.lift_fst ..,
      ← Category.assoc,hc,Category.assoc]

end DrinfeldProduct
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace DrinfeldProduct

variable {W Z R : Scheme.{0}}

def Branch (p : W ⟶ Z) (w : W) : Prop :=
  ∃ (U : Scheme.{0}) (j : U ⟶ W), IsOpenImmersion j ∧ Mono (j ≫ p) ∧ w ∈ Set.range j

def SplitAt (p : W ⟶ Z) (d : ℕ) (z : Z) : Prop :=
  ∃ y : Fin d → W, (∀ i, p (y i) = z) ∧ Function.Injective y ∧
    (∀ w, p w = z → ∃ i, y i = w) ∧ ∀ i, Branch p (y i)

lemma branch_eq {U : Scheme.{0}} (p : W ⟶ Z) (j : U ⟶ W)
    [IsOpenImmersion j] [Mono (j ≫ p)] (a b : R ⟶ W) (h : a ≫ p = b ≫ p)
    {r : R} (ha : a r ∈ Set.range j) (hb : b r ∈ Set.range j) :
    pullback.lift a b h r ∈ Set.range (pullback.diagonal p) := by
  let t := R.fromSpecResidueField r
  have inc (c : R ⟶ W) (hc : c r ∈ Set.range j) : Set.range (t ≫ c) ⊆ Set.range j := by
    rintro _ ⟨u,rfl⟩
    simpa only [t,Scheme.Hom.comp_apply,Scheme.fromSpecResidueField_apply] using hc
  have eq : IsOpenImmersion.lift j (t ≫ a) (inc a ha) =
      IsOpenImmersion.lift j (t ≫ b) (inc b hb) := by
    apply (cancel_mono (j ≫ p)).mp
    rw [IsOpenImmersion.lift_fac_assoc,IsOpenImmersion.lift_fac_assoc,
      Category.assoc,Category.assoc,h]
  have e : t ≫ a = t ≫ b := by
    rw [← IsOpenImmersion.lift_fac j (t ≫ a) (inc a ha),eq,IsOpenImmersion.lift_fac]
  have g : (t ≫ a) ≫ pullback.diagonal p = t ≫ pullback.lift a b h := by
    apply pullback.hom_ext
    · simp
    · simpa using e
  obtain ⟨u⟩ := (inferInstance : Nonempty (Spec (R.residueField r)))
  exact ⟨a r,by simpa only [t, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
    using congrArg (fun f : Spec (R.residueField r) ⟶ pullback p p => f u) g⟩

lemma agree (p : W ⟶ Z) [Etale p] [IsFinite p] (a b : R ⟶ W)
    (ha : IsOpenMap a) (hb : IsOpenMap b) (h : a ≫ p = b ≫ p)
    (hW : ∀ w : W, IsPreirreducible (connectedComponent w))
    (same : ∀ x, connectedComponent (a x) = connectedComponent (b x))
    (hit : ∀ x, ∃ w ∈ connectedComponent (a x), Branch p w) :
    a = b := by
  let t := pullback.lift a b h
  let D := (Set.range (pullback.diagonal p))ᶜ
  have hD : IsOpen D := (pullback.diagonal p).isClosedEmbedding.isClosed_range.isOpen_compl
  have ht : Set.range t ⊆ Set.range (pullback.diagonal p) := by
    rintro _ ⟨x,rfl⟩
    by_contra hx
    obtain ⟨w,hw,U,j,hj,hm,hjw⟩ := hit x
    let H := t ⁻¹' D
    have ho : IsOpen H := hD.preimage t.continuous
    have hJ := j.isOpenEmbedding.isOpen_range
    obtain ⟨_,ha',⟨y,hy,rfl⟩,hjy⟩ := hW (a x) _ _ (ha _ ho) hJ
      ⟨a x,mem_connectedComponent,x,hx,rfl⟩ ⟨w,hw,hjw⟩
    have hy' : b y ∈ connectedComponent (a x) := by
      rw [connectedComponent_eq ha',same]
      exact mem_connectedComponent
    obtain ⟨_,_,⟨z,⟨hz,haz⟩,rfl⟩,hbz⟩ := hW (a x) _ _
      (hb _ (ho.inter (hJ.preimage a.continuous))) hJ
      ⟨b y,hy',y,⟨hy,hjy⟩,rfl⟩ ⟨w,hw,hjw⟩
    exact hz (branch_eq p j a b h haz hbz)
  have g := IsOpenImmersion.lift_fac (pullback.diagonal p) t ht
  have e (c : pullback p p ⟶ W) (hc : pullback.diagonal p ≫ c = 𝟙 W) :
      t ≫ c = IsOpenImmersion.lift (pullback.diagonal p) t ht := by
    exact (congrArg (fun u => u ≫ c) g).symm.trans (by rw [Category.assoc,hc,Category.comp_id])
  exact (pullback.lift_fst a b h).symm.trans ((e _ (pullback.diagonal_fst p)).trans
    ((e _ (pullback.diagonal_snd p)).symm.trans (pullback.lift_snd a b h)))

lemma branch_section (p : W ⟶ Z) [Etale p] [IsFinite p]
    (hW : ∀ w : W, IsPreirreducible (connectedComponent w))
    (oW : ∀ w : W, IsOpen (connectedComponent w))
    (s : Z → W) (hs : ∀ z, p (s z) ∈ connectedComponent z)
    (he : ∀ z y, connectedComponent z = connectedComponent y → s z = s y)
    (hb : ∀ z, Branch p (s z)) :
    ∃ v : Z ⟶ W, v ≫ p = 𝟙 Z ∧ ∀ z, v (p (s z)) = s z := by
  let A := {w : W | w ∈ connectedComponent (s (p w))}
  have heq {w w' : W} (hw : w' ∈ connectedComponent w) : w' ∈ A ↔ w ∈ A := by
    have hs' := he _ _ (connectedComponent_eq (p.continuous.mapsTo_connectedComponent w hw))
    simp only [A,Set.mem_ofPred_eq,← hs',← connectedComponent_eq_iff_mem,← connectedComponent_eq hw]
  have ho : IsClopen A := by
    constructor
    · apply isOpen_compl_iff.mp
      rw [isOpen_iff_forall_mem_open]
      exact fun w h => ⟨connectedComponent w, fun _ h' ha => h ((heq h').mp ha),oW w,
        mem_connectedComponent⟩
    · rw [isOpen_iff_forall_mem_open]
      exact fun w h => ⟨connectedComponent w,fun _ h' => (heq h').mpr h,oW w,mem_connectedComponent⟩
  let U : W.Opens := ⟨A,ho.2⟩
  have hi : IsClosedImmersion U.ι :=
    IsClosedImmersion.of_isPreimmersion _ (by rw [Scheme.Opens.range_ι]; exact ho.1)
  let g := U.ι ≫ p
  have incl (z : Z) : s z ∈ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    change s z ∈ connectedComponent (s (p (s z)))
    rw [← he z _ (connectedComponent_eq (hs z))]
    exact mem_connectedComponent
  have hg : IsClopen (Set.range g) := ⟨g.isClosedMap.isClosed_range,g.isOpenMap.isOpen_range⟩
  have : Surjective g := by
    refine ⟨fun z => ?_⟩
    have h : p (s z) ∈ Set.range g := by
      obtain ⟨w,hw⟩ := incl z
      exact ⟨w,by rw [← hw];rfl⟩
    exact hg.connectedComponent_subset h (connectedComponent_eq_iff_mem.mp (connectedComponent_eq (hs z)))
  have : Mono g := by
    apply (pullback.diagonal_isKernelPair g).mono_of_eq_fst_snd
    apply (cancel_mono U.ι).mp
    let a := pullback.fst g g ≫ U.ι
    let b := pullback.snd g g ≫ U.ι
    have h : a ≫ p = b ≫ p := by
      simp only [a,b,Category.assoc]
      exact pullback.condition (f := g) (g := g)
    have hit (u : (U : Scheme)) : connectedComponent (U.ι u) =
        connectedComponent (s (p (U.ι u))) := connectedComponent_eq_iff_mem.mpr u.property
    apply agree p a b a.isOpenMap b.isOpenMap h hW
    · intro x
      change connectedComponent (U.ι _) = connectedComponent (U.ι _)
      rw [hit,hit]
      exact congrArg (fun z => connectedComponent (s z))
        (show p (a x) = p (b x) by rw [← Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply,h])
    · intro x
      refine ⟨s (p (a x)),?_,hb _⟩
      rw [← connectedComponent_eq_iff_mem]
      exact (hit _).symm
  have : IsIso g := Flat.isIso_of_surjective_of_mono g
  refine ⟨inv g ≫ U.ι, by rw [Category.assoc]; exact IsIso.inv_hom_id g,fun z => ?_⟩
  obtain ⟨u,hu⟩ := incl z
  rw [← hu]
  change U.ι (inv g (g u)) = U.ι u
  apply congrArg U.ι
  rw [← Scheme.Hom.comp_apply,IsIso.hom_inv_id]
  rfl

lemma split_global (p : W ⟶ Z) [Etale p] [IsFinite p]
    (hW : ∀ w : W, IsPreirreducible (connectedComponent w))
    (oW : ∀ w : W, IsOpen (connectedComponent w))
    (oZ : ∀ z : Z, IsOpen (connectedComponent z))
    (d : ℕ) (h : MeetsClopens Z {z | SplitAt p d z}) :
    ∃ ψ : W ≅ ∐ fun _ : Fin d => Z, ψ.hom ≫ Sigma.desc (fun _ : Fin d => 𝟙 Z) = p := by
  classical
  have H (c : Set Z) (hc : ∃ x, c = connectedComponent x) : ∃ z ∈ c, SplitAt p d z := by
    obtain ⟨x,rfl⟩ := hc
    obtain ⟨z,hz,hz'⟩ := h _ ⟨isClosed_connectedComponent,oZ x⟩ ⟨x,mem_connectedComponent⟩
    exact ⟨z,hz',hz⟩
  let I := {c : Set Z // ∃ x, c = connectedComponent x}
  let c : Z → I := fun z => ⟨connectedComponent z,z,rfl⟩
  choose u hu hh using fun i : I => H i.1 i.2
  choose y hy hiy hcy hby using hh
  have hv (i : Fin d) := branch_section p hW oW (fun z => y (c z) i)
    (fun z => by rw [hy]; exact hu (c z))
    (fun z w he => by rw [show c z = c w from Subtype.ext he])
    (fun z => hby _ i)
  choose v hsec he using hv
  have ev (z : Z) (i : Fin d) : v i (u (c z)) = y (c z) i := by
    simpa only [hy] using he i z
  have hd : MeetsClopens Z (Set.range fun z => u (c z)) := by
    rintro D hD ⟨z,hz⟩
    exact ⟨_,⟨z,rfl⟩,hD.connectedComponent_subset hz (hu (c z))⟩
  apply from_sections p _ hd d v hsec
  · rintro _ ⟨z,rfl⟩ i j hij
    apply hiy (c z)
    simpa only [ev] using hij
  · rintro w ⟨z,hz⟩
    obtain ⟨i,hi⟩ := hcy (c z) w hz.symm
    exact ⟨i,by rw [← hz,ev,hi]⟩
end DrinfeldProduct

namespace DrinfeldProduct
variable {W W' Z Z' : Scheme.{0}} {p : W ⟶ Z} {q : W' ⟶ Z'}
    {a : W' ⟶ W} {m : Z' ⟶ Z} {d : ℕ}

lemma split_pull [Etale q] (sq : IsPullback a q p m) (z : Z')
    (h : SplitAt p d (m z)) : SplitAt q d z := by
  classical
  obtain ⟨y,hy,hi,hc,hb⟩ := h
  choose v hv hv' using fun i => Scheme.exists_preimage_of_isPullback sq (y i) z (hy i)
  have branch (i : Fin d) : Branch q (v i) ∧
      ∀ x, q x = z → a x = y i → v i = x := by
    obtain ⟨U,j,hj,hm,h⟩ := hb i
    let j' := pullback.fst a j
    let r := pullback.snd a j
    have mon : Mono (j' ≫ q) := by
      constructor
      intro R l t ht
      have ha : l ≫ j' ≫ a = t ≫ j' ≫ a := by
        rw [show j' ≫ a = r ≫ j from pullback.condition,← Category.assoc,← Category.assoc]
        have e : l ≫ r = t ≫ r := by
          apply (cancel_mono (j ≫ p)).mp
          rw [Category.assoc,Category.assoc,show r ≫ j ≫ p = j' ≫ q ≫ m by
            rw [← Category.assoc,← show j' ≫ a = r ≫ j from pullback.condition,
              Category.assoc,sq.w]]
          simpa only [Category.assoc] using (congrArg (fun v => v ≫ m) ht)
        rw [e]
      apply pullback.hom_ext
      · apply sq.hom_ext
        · simpa only [Category.assoc] using ha
        · simpa only [Category.assoc] using ht
      · apply (cancel_mono j).mp
        rw [Category.assoc,Category.assoc,← pullback.condition]
        exact ha
    have op : IsOpenImmersion (j' ≫ q) := IsOpenImmersion.of_flat_of_mono _
    have inc (x : W') (hx : a x = y i) : x ∈ Set.range j' := by
      rw [show Set.range j' = _ from Scheme.Pullback.range_fst a j]
      exact show a x ∈ Set.range j by rw [hx]; exact h
    refine ⟨⟨_,j',inferInstance,mon,inc _ (hv i)⟩,fun x hx hx' => ?_⟩
    obtain ⟨r,hr⟩ := inc _ (hv i)
    obtain ⟨t,ht⟩ := inc x hx'
    have : r = t := (j' ≫ q).injective (by rw [Scheme.Hom.comp_apply,Scheme.Hom.comp_apply,
      hr,ht,hv',hx])
    exact hr.symm.trans ((congrArg j' this).trans ht)
  refine ⟨v,hv',fun i j h => hi ?_,fun x hx => ?_,fun i => (branch i).1⟩
  · rw [← hv,← hv,h]
  · have hp : p (a x) = m z := by
      rw [← Scheme.Hom.comp_apply,sq.w,Scheme.Hom.comp_apply,hx]
    obtain ⟨i,he⟩ := hc _ hp
    exact ⟨i,(branch i).2 x hx he.symm⟩

lemma split_open [IsOpenImmersion m] (sq : IsPullback a q p m) (z : Z')
    (h : SplitAt q d z) : SplitAt p d (m z) := by
  have : IsOpenImmersion a := MorphismProperty.of_isPullback sq.flip inferInstance
  obtain ⟨y,hy,hi,hc,hb⟩ := h
  refine ⟨fun i => a (y i),fun i => ?_,a.injective.comp hi,fun w hw => ?_,fun i => ?_⟩
  · rw [← Scheme.Hom.comp_apply,sq.w,Scheme.Hom.comp_apply,hy]
  · obtain ⟨v,rfl,hv⟩ := Scheme.exists_preimage_of_isPullback sq w z hw
    obtain ⟨i,rfl⟩ := hc v hv
    exact ⟨i,rfl⟩
  · obtain ⟨U,j,hj,hm,v,hv⟩ := hb i
    refine ⟨U,j ≫ a,inferInstance,?_,v,by rw [Scheme.Hom.comp_apply,hv]⟩
    rw [Category.assoc,sq.w,← Category.assoc]
    infer_instance
end DrinfeldProduct

namespace DrinfeldProduct
variable {X Y Z U S : Scheme.{0}}
lemma lift_frob (f : Y ⟶ X) (F : X ⟶ X)
    (φ : pullback f F ≅ Y) (hφ : φ.hom ≫ f = pullback.snd f F) :
    ∃ T : Y ⟶ Y, IsPullback T f f F := by
  have e : φ.inv ≫ pullback.snd f F = f := by rw [← hφ,Iso.inv_hom_id_assoc]
  exact ⟨φ.inv ≫ pullback.fst f F,IsPullback.of_iso_pullback
    ⟨by rw [Category.assoc,pullback.condition,← Category.assoc,e]⟩ φ.symm rfl e⟩

lemma factor_square {P : Scheme.{0}} {f : Y ⟶ X} {π : Z ⟶ X} {u : U ⟶ Z}
    {l : P ⟶ Y} {p : P ⟶ U} (h : IsPullback l p f (u ≫ π)) :
    ∃ a : P ⟶ pullback f π, IsPullback a p (pullback.snd f π) u := by
  let a := pullback.lift l (p ≫ u) (h.w.trans (Category.assoc p u π).symm)
  refine ⟨a,IsPullback.of_right ?_ (pullback.lift_snd ..) (IsPullback.of_hasPullback f π)⟩
  rw [show a ≫ pullback.fst f π = l from pullback.lift_fst ..]
  exact h

lemma backward {f : Y ⟶ X} [Etale f] {F : X ⟶ X} {T : Y ⟶ Y}
    (ht : IsPullback T f f F) (π : Z ⟶ X) (u : U ⟶ Z) [IsOpenImmersion u]
    (v : U ⟶ Z) (hv : v ≫ π = (u ≫ π) ≫ F) (x : U) (d : ℕ)
    (h : SplitAt (pullback.snd f π) d (v x)) :
    SplitAt (pullback.snd f π) d (u x) := by
  have sq := IsPullback.of_hasPullback f (u ≫ π)
  obtain ⟨a,ha⟩ := factor_square sq
  have aux := sq.paste_horiz ht
  rw [← hv] at aux
  obtain ⟨b,hb⟩ := factor_square aux
  exact split_open ha x (split_pull hb x h)

lemma forward_power {f : Y ⟶ X} {F : X ⟶ X} {T : Y ⟶ Y}
    (ht : IsPullback T f f F) (n : ℕ) :
    ∃ (t : Y ⟶ Y) (g : X ⟶ X), IsPullback t f f g ∧
      (∀ (a : S ⟶ Y), a ≫ t = (fun b : S ⟶ Y => b ≫ T)^[n] a) ∧
      (∀ (a : S ⟶ X), a ≫ g = (fun b : S ⟶ X => b ≫ F)^[n] a) := by
  induction n with
  | zero => exact ⟨𝟙 _,𝟙 _,IsPullback.of_id_fst,fun _ => Category.comp_id _,
      fun _ => Category.comp_id _⟩
  | succ n ih =>
    obtain ⟨t,g,h,h₁,h₂⟩ := ih
    exact ⟨t ≫ T,g ≫ F,h.paste_horiz ht,fun a => by
      rw [← Category.assoc,h₁,Function.iterate_succ_apply'],
      fun a => by rw [← Category.assoc,h₂,Function.iterate_succ_apply']⟩
end DrinfeldProduct

namespace DrinfeldProduct
variable {k L : Type} [Field k] [Field L] {U V : Scheme.{0}}

lemma meet_finite {S T : Scheme.{0}} [PreconnectedSpace S] (f : T ⟶ S)
    [IsFinite f] [UniversallyOpen f] (D : Set T) (hD : IsClopen D) (hn : D.Nonempty) (s : S) :
    ∃ t ∈ D, f t = s := by
  have h : IsClopen (f '' D) := ⟨f.isClosedMap _ hD.1,f.isOpenMap _ hD.2⟩
  exact show s ∈ f '' D by rw [h.eq_univ (hn.image f)]; trivial

lemma product_test [PreconnectedSpace U] [PreconnectedSpace V]
    (p : U ⟶ Spec (CommRingCat.of k)) (q : V ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType p] [LocallyOfFiniteType q]
    (a : Spec (CommRingCat.of L) ⟶ U) (b : Spec (CommRingCat.of L) ⟶ V)
    [IsFinite (a ≫ p)] [IsFinite (b ≫ q)] :
    MeetsClopens (pullback p q) (Set.range (pullback.lift
      (pullback.fst (a ≫ p) (b ≫ q) ≫ a) (pullback.snd (a ≫ p) (b ≫ q) ≫ b)
      (by rw [Category.assoc,Category.assoc,pullback.condition]))) := by
  let Z := pullback p q
  let P := pullback.fst p q
  let Q := pullback.snd p q
  intro D hD hn
  have : JacobsonSpace Z := LocallyOfFiniteType.jacobsonSpace (P ≫ p)
  obtain ⟨z,hz,hzc⟩ := nonempty_inter_closedPoints hn hD.2.isLocallyClosed
  let t := Z.fromSpecResidueField z
  have : IsClosedImmersion t := isClosed_singleton_iff_isClosedImmersion.mp hzc
  let r := t ≫ Q
  have : IsFinite (r ≫ q) :=
    isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance
  let J := pullback.fst p (r ≫ q)
  let v : pullback p (r ≫ q) ⟶ Z := pullback.lift J (pullback.snd p (r ≫ q) ≫ r)
    (pullback.condition.trans (Category.assoc _ _ _).symm)
  let c := pullback.lift (t ≫ P) (𝟙 _) (show (t ≫ P) ≫ p = 𝟙 _ ≫ r ≫ q by
    rw [Category.assoc,Category.id_comp,show P ≫ p = Q ≫ q from pullback.condition]
    exact (Category.assoc t Q q).symm)
  have ec : c ≫ v = t := by
    apply pullback.hom_ext
    · simp [v,c,J,P]
    · simp [v,c,r,Q]
  have hv : (v ⁻¹' D).Nonempty := by
    obtain ⟨x⟩ := (inferInstance : Nonempty (Spec (Z.residueField z)))
    refine ⟨c x,show v (c x) ∈ D from ?_⟩
    rw [← Scheme.Hom.comp_apply,ec,Scheme.fromSpecResidueField_apply]
    exact hz
  obtain ⟨o⟩ := (inferInstance : Nonempty (Spec (CommRingCat.of L)))
  obtain ⟨u,hu,hu'⟩ := meet_finite J _ (hD.preimage v.continuous) hv (a o)
  have eq : P (v u) = a o := by rw [← Scheme.Hom.comp_apply]; simpa [v,P] using hu'
  let R := pullback.fst P a
  let S := pullback.snd P a
  have hpa : IsPullback S (R ≫ Q) (a ≫ p) q := by
    have h := (IsPullback.of_hasPullback P a).flip
    exact h.paste_vert (IsPullback.of_hasPullback p q)
  have : IsFinite (R ≫ Q) := MorphismProperty.of_isPullback hpa inferInstance
  have : UniversallyOpen (R ≫ Q) := MorphismProperty.of_isPullback hpa inferInstance
  obtain ⟨u',hu₁,hu₂⟩ := Scheme.Pullback.exists_preimage_pullback _ _ eq
  have hr : (R ⁻¹' D).Nonempty := ⟨u',by change R u' ∈ D; rw [show R u' = _ from hu₁]; exact hu⟩
  obtain ⟨w,hw,hw'⟩ := meet_finite (R ≫ Q) _ (hD.preimage R.continuous) hr (b o)
  let i : pullback (a ≫ p) (b ≫ q) ⟶ Z := pullback.lift (pullback.fst (a ≫ p) (b ≫ q) ≫ a)
    (pullback.snd (a ≫ p) (b ≫ q) ≫ b)
    (by rw [Category.assoc,Category.assoc,pullback.condition])
  let j : pullback (a ≫ p) (b ≫ q) ⟶ pullback P a := pullback.lift i
    (pullback.fst (a ≫ p) (b ≫ q)) (pullback.lift_fst ..)
  have hj : IsPullback j (pullback.snd (a ≫ p) (b ≫ q)) (R ≫ Q) b := by
    apply IsPullback.of_right _ _ hpa
    · rw [show j ≫ S = _ from pullback.lift_snd ..]
      exact IsPullback.of_hasPullback _ _
    · rw [← Category.assoc,show j ≫ R = i from pullback.lift_fst ..]
      exact pullback.lift_snd ..
  obtain ⟨x,hx,_⟩ := Scheme.exists_preimage_of_isPullback hj w o hw'
  refine ⟨R w,⟨x,?_⟩,hw⟩
  change i x = R w
  rw [← hx,← Scheme.Hom.comp_apply,show j ≫ R = i from pullback.lift_fst ..]
end DrinfeldProduct

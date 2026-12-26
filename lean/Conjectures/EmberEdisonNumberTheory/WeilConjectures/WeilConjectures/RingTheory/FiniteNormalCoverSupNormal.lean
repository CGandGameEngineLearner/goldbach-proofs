/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Localization.AtPrime.Basic

import Mathlib.RingTheory.Localization.AsSubring

/-!
# Normality of a finite supremum from a normal-fiber cover

The supremum of finitely many intermediate algebras in the integral closure is normal when
every prime of the base has a member of the family that is normal over it.

## References

* [Stacks, Tag 0333]
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

universe u v

/-- If a finite family of intermediate algebras in the integral closure covers every prime of
`A` by a member that is normal at all primes over it, then the supremum of the family has
integrally closed localizations at all primes. -/
theorem finite_normal_cover_sup_normal (A : Type u) (K : Type v)
    [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
    (s : Finset (Subalgebra A K))
    (hs : ∀ C ∈ s, C ≤ integralClosure A K)
    (hcover : ∀ (p : Ideal A) [p.IsPrime], ∃ C ∈ s,
      ∀ (q : Ideal C) [q.IsPrime], Ideal.comap (algebraMap A C) q = p →
        IsIntegrallyClosed (Localization.AtPrime q)) :
    ∀ (q : Ideal (s.sup (fun C : Subalgebra A K => C) : Subalgebra A K)) [q.IsPrime],
      IsIntegrallyClosed (Localization.AtPrime q) := by
  classical
  let B : Subalgebra A K := s.sup (fun C : Subalgebra A K => C)
  have hB : B ≤ integralClosure A K := Finset.sup_le hs
  have : Algebra.IsIntegral A B := le_integralClosure_iff_isIntegral.mp hB
  intro q _
  let p := Ideal.comap (algebraMap A B) q
  have : p.IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨C, hCs, hC⟩ := hcover p
  have hCB : C ≤ B := Finset.le_sup (f := fun C : Subalgebra A K => C) hCs
  let i : C →ₐ[A] B := Subalgebra.inclusion hCB
  let r := Ideal.comap i.toRingHom q
  have : r.IsPrime := Ideal.comap_isPrime _ _
  have hrp : Ideal.comap (algebraMap A C) r = p := by
    rw [Ideal.comap_comap]
    rfl
  have : IsIntegrallyClosed (Localization.AtPrime r) := hC r hrp
  let g := Localization.mapToFractionRing K r.primeCompl (Localization.AtPrime r)
    r.primeCompl_le_nonZeroDivisors
  let : Algebra (Localization.AtPrime r) K := g.toRingHom.toAlgebra
  have : IsScalarTower C (Localization.AtPrime r) K :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (g.commutes c).symm
  have : IsFractionRing (Localization.AtPrime r) K :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization r.primeCompl
      (Localization.AtPrime r) K
  -- Integral elements have a denominator outside r with numerator in C.
  have hden (z : K) (hz : IsIntegral A z) : ∃ t : r.primeCompl, t • z ∈ C := by
    have hzC : IsIntegral C z := hz.tower_top
    have hzR : IsIntegral (Localization.AtPrime r) z := hzC.tower_top
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hzR
    obtain ⟨c, t, ht⟩ := IsLocalization.exists_mk'_eq r.primeCompl y
    have hzt : z * algebraMap C K t = algebraMap C K c := by
      have he := congrArg (algebraMap (Localization.AtPrime r) K)
        (IsLocalization.mk'_spec (Localization.AtPrime r) c t)
      simpa only [map_mul, ← IsScalarTower.algebraMap_apply, ht, hy] using he
    refine ⟨t, ?_⟩
    rw [Submonoid.smul_def, Algebra.smul_def, mul_comm, hzt]
    exact c.property
  let f := Localization.mapToFractionRing K q.primeCompl (Localization.AtPrime q)
    q.primeCompl_le_nonZeroDivisors
  let : Algebra (Localization.AtPrime q) K := f.toRingHom.toAlgebra
  have : IsScalarTower B (Localization.AtPrime q) K :=
    IsScalarTower.of_algebraMap_eq fun b ↦ (f.commutes b).symm
  have : IsFractionRing (Localization.AtPrime q) K :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization q.primeCompl
      (Localization.AtPrime q) K
  -- Clear a q-denominator, then an r-denominator; their product still avoids q.
  apply (isIntegrallyClosed_iff K).mpr
  intro x hx
  obtain ⟨d, hd⟩ :=
    IsIntegral.exists_multiple_integral_of_isLocalization q.primeCompl x hx
  have hxA : IsIntegral A (d • x) := isIntegral_trans (d • x) hd
  obtain ⟨t, ht⟩ := hden (d • x) hxA
  have htQ : i t ∈ q.primeCompl := t.property
  let e : q.primeCompl := ⟨i t, htQ⟩ * d
  refine ⟨IsLocalization.mk' (Localization.AtPrime q) ⟨_, hCB ht⟩ e, ?_⟩
  apply (IsLocalization.lift_mk'_spec _ _ _ _).mpr
  change t • (d • x) = algebraMap B K (e : B) * x
  simp only [e, Submonoid.smul_def, Algebra.smul_def, Submonoid.coe_mul, map_mul]
  rw [mul_assoc]
  rfl

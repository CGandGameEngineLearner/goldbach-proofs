/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.Tactic.Ring

/-!
# Transfer an integral idempotent factor through a localization isomorphism

The factor of a finite subalgebra cut out by an idempotent is integral over `A` and its
closed fibre is `A/I`.

## References

* [Stacks, Tag 09XI]
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

universe u v w

namespace Algebra

/-- A finite subalgebra controls the idempotent factor on which the localization
parameter becomes a unit: localizing at the idempotent `d` gives an integral `A`-algebra
whose reduction modulo `I` is identified with `A/I`. -/
theorem finite_idempotent_factor_transfer
    {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    (I : Ideal A) (D : Subalgebra A B) [Module.Finite A D]
    (C : Type w) [CommRing C] [Algebra (A ⧸ I) C]
    (Φ : (D ⧸ I.map (algebraMap A D)) ≃+* ((A ⧸ I) × C))
    (hΦ : ∀ a : A, Φ (Ideal.Quotient.mk _ (algebraMap A D a)) =
      (algebraMap (A ⧸ I) (A ⧸ I) (Ideal.Quotient.mk I a),
        algebraMap (A ⧸ I) C (Ideal.Quotient.mk I a)))
    (b d : D) (hd : IsIdempotentElem d)
    (α : A) (hα : IsUnit α) (hbd : b * d = algebraMap A D α * d)
    (hloc : Function.Bijective (Localization.awayMap D.val.toRingHom b))
    (hΦd : Φ (Ideal.Quotient.mk _ d) = (1, 0)) :
    (algebraMap A (Localization.Away d.1)).IsIntegral ∧
      Function.Bijective
        (Ideal.quotientMap (I.map (algebraMap A (Localization.Away d.1)))
          (algebraMap A (Localization.Away d.1)) Ideal.le_comap_map) := by
  classical
  obtain ⟨v, hv⟩ := hα
  have hdiv : b ∣ d := by
    refine ⟨algebraMap A D (↑v⁻¹ : A) * d, ?_⟩
    calc
      d = algebraMap A D (↑v⁻¹ : A) * (algebraMap A D α * d) := by
        rw [← hv, ← mul_assoc, ← map_mul]
        simp
      _ = b * (algebraMap A D (↑v⁻¹ : A) * d) := by rw [← hbd]; ring
  have hkd := Localization.awayMap_bijective_of_dvd D.val.toRingHom hdiv hloc
  let S := Localization.Away d.1
  let F : D →ₐ[A] S := (IsScalarTower.toAlgHom A B S).comp D.val
  have hFsurj : Function.Surjective F := by
    intro y
    obtain ⟨z, rfl⟩ := hkd.2 y
    obtain ⟨x, rfl⟩ := IsLocalization.Away.algebraMap_surjective_of_isIdempotentElem
      (S := Localization.Away d) d hd z
    refine ⟨x, ?_⟩
    simp [F, S, Localization.awayMap, IsLocalization.Away.map]
  have he : IsIdempotentElem d.1 := congrArg (fun x : D ↦ x.1) hd
  have hFd : F d = 1 :=
    (IsIdempotentElem.iff_eq_one_of_isUnit
      (IsLocalization.Away.algebraMap_isUnit (S := S) d.1)).mp
        (he.map (algebraMap B S))
  have hint : (algebraMap A S).IsIntegral := by
    have : Algebra.IsIntegral A S := Algebra.IsIntegral.of_surjective F hFsurj
    exact fun x ↦ Algebra.IsIntegral.isIntegral x
  let J := I.map (algebraMap A D)
  let K := I.map (algebraMap A S)
  let π := Ideal.Quotient.mk J
  let τ := Ideal.Quotient.mk K
  let q := Ideal.Quotient.mk I
  let t := Ideal.quotientMap K (algebraMap A S) Ideal.le_comap_map
  let s : D →+* A ⧸ I := (RingHom.fst _ _).comp (Φ.toRingHom.comp π)
  have hsA : ∀ a : A, s (algebraMap A D a) = q a := by
    intro a
    change (Φ (Ideal.Quotient.mk _ (algebraMap A D a))).1 = _
    rw [hΦ]
    rfl
  have hsd : s d = 1 := congrArg Prod.fst hΦd
  let sₐ : D →ₐ[A] A ⧸ I := { s with commutes' := hsA }
  let sd : Localization.Away d →ₐ[A] A ⧸ I :=
    IsLocalization.Away.liftAlgHom d (f := sₐ) (hsd.symm ▸ isUnit_one)
  let kd : Localization.Away d ≃ₐ[A] S :=
    AlgEquiv.ofBijective (Localization.awayMapₐ D.val d) hkd
  let ρ : S →ₐ[A] A ⧸ I := sd.comp kd.symm.toAlgHom
  have hK : K ≤ RingHom.ker ρ.toRingHom := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    change ρ (algebraMap A S a) = 0
    rw [ρ.commutes]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ha
  let ρbar := Ideal.Quotient.lift K ρ.toRingHom (fun x hx ↦ hK hx)
  have htleft : Function.LeftInverse ρbar t := by
    intro a
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    change ρ (algebraMap A S a) = q a
    exact ρ.commutes a
  refine ⟨hint, htleft.injective, ?_⟩
  intro y
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨x, rfl⟩ := hFsurj y
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective ((Φ (π x)).1)
  refine ⟨q a, ?_⟩
  have hmem : d * (x - algebraMap A D a) ∈ J := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply Φ.injective
    rw [map_zero]
    simp only [map_mul, map_sub]
    change Φ (π d) * (Φ (π x) - Φ (π (algebraMap A D a))) = 0
    rw [hΦd, hΦ]
    apply Prod.ext
    · simp [ha]
    · simp
  have hmapmem : F (d * (x - algebraMap A D a)) ∈ K := by
    have hmap : J.map F.toRingHom = K := by
      dsimp only [J]
      rw [Ideal.map_map]
      congr 1
    rw [← hmap]
    exact Ideal.mem_map_of_mem _ hmem
  have heq : τ (F x) = τ (algebraMap A S a) := by
    apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
    simpa [hFd] using hmapmem
  exact heq.symm

end Algebra

import Conjectures.CenterManuscripts.PlaneHighDecision.Overlap
import Mathlib.RingTheory.DedekindDomain.Ideal.Basic
import Mathlib.RingTheory.Jacobson.Ring

namespace Conjectures.CenterManuscripts.PlaneHighAux

open Polynomial IntermediateField FractionalIdeal
open scoped nonZeroDivisors algebraAdjoinAdjoin

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem inverse_witness (A : Type*) [CommRing A] [IsDedekindDomain A]
    (F : Type*) [Field F] [Algebra A F] [IsFractionRing A F]
    (I : Ideal A) (h₀ : I ≠ ⊥) (h₁ : I ≠ ⊤) :
    ∃ h : F, h ∉ (algebraMap A F).range ∧
      ∀ a ∈ I, algebraMap A F a * h ∈ (algebraMap A F).range := by
  let J : FractionalIdeal A⁰ F := I
  have hj : J ≠ 0 := coeIdeal_ne_zero.mpr h₀
  have hle : J ≤ 1 := coeIdeal_le_one
  have hlt : ¬J⁻¹ ≤ 1 := by
    intro he
    have hl : 1 ≤ J⁻¹ := by simpa using inv_anti_mono hj hle
    have hm : J⁻¹ = 1 := le_antisymm he hl
    have hu : J = 1 := by simpa using congrArg Inv.inv hm
    exact h₁ ((coeIdeal_eq_one.mp hu).trans Ideal.one_eq_top)
  obtain ⟨h, hh, hn⟩ := Set.not_subset.mp
    (show ¬(↑(J⁻¹) : Set F) ⊆ ((1 : FractionalIdeal A⁰ F) : Set F) from hlt)
  refine ⟨h, fun hr => hn ((mem_one_iff A⁰).mpr hr), ?_⟩
  intro a ha
  rw [mul_comm]
  exact (mem_one_iff A⁰).mp ((mem_inv_iff hj).mp hh _ (mem_coeIdeal_of_mem A⁰ ha))

theorem residue_exists (K : Type*) [Field K] [IsAlgClosed K] {A : Type*} [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A] (I : Ideal A) [I.IsMaximal] (a : A) :
    ∃ c : K, a - algebraMap K A c ∈ I := by
  let := Ideal.Quotient.field I
  have := finite_of_finite_type_of_isJacobsonRing K (A ⧸ I)
  obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K)
    (K := A ⧸ I)).2 (Ideal.Quotient.mk I a)
  exact ⟨c, Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub]; exact sub_eq_zero.mpr hc.symm)⟩

theorem pole_from_ring [IsAlgClosed K] (hd : dimensionOne K F) {t : F}
    (ht : Transcendental K t) (A : Type*) [CommRing A] [IsDedekindDomain A]
    [Algebra K A] [Algebra.FiniteType K A] [Algebra A F] [IsFractionRing A F]
    [IsScalarTower K A F] (a : A) (ha : algebraMap A F a = t) (hu : ¬IsUnit a)
    (hr : ∀ z : F, z ∈ (algebraMap A F).range ↔ regular K t z) :
    Nonempty (SimplePole K F) := by
  obtain ⟨I, hi, hle⟩ := Ideal.exists_le_maximal (Ideal.span {a}) (by
    exact fun he => hu (Ideal.span_singleton_eq_top.mp he))
  have hai : a ∈ I := hle (Ideal.subset_span rfl)
  have h₀ : I ≠ ⊥ := by
    intro he
    rw [he, Ideal.mem_bot] at hai
    exact ht.ne_zero (ha.symm.trans (by rw [hai, map_zero]))
  obtain ⟨h, hn, hm⟩ := inverse_witness A F I h₀ hi.ne_top
  have hb := (hr _).mp (hm a hai)
  rw [ha] at hb
  refine ⟨⟨t, h, ht, fun he => hn ((hr _).mpr he), simple_overlap hd ht hb, ?_⟩⟩
  intro b hh
  obtain ⟨r, rfl⟩ := (hr b).mpr hh
  obtain ⟨c, hc⟩ := residue_exists K I r
  refine ⟨c, (hr _).mp ?_⟩
  rw [IsScalarTower.algebraMap_apply K A F, ← map_sub]
  exact hm _ hc

set_option maxHeartbeats 1200000 in
theorem pole_exists [IsAlgClosed K] [CharZero K] (hd : dimensionOne K F)
    {t : F} (ht : Transcendental K t) [FiniteDimensional K⟮t⟯ F] :
    Nonempty (SimplePole K F) := by
  let B := Algebra.adjoin K ({t} : Set F)
  let A := integralClosure B F
  let f := Polynomial.algEquivOfTranscendental K t ht
  have : IsPrincipalIdealRing B := IsPrincipalIdealRing.of_surjective f f.surjective
  have : Module.Finite B A := IsIntegralClosure.finite B K⟮t⟯ F A
  have : Algebra.FiniteType K A := Algebra.FiniteType.trans
    (inferInstance : Algebra.FiniteType K B) (inferInstance : Algebra.FiniteType B A)
  have : IsDedekindDomain A := integralClosure.isDedekindDomain B K⟮t⟯ F
  have : IsFractionRing A F := integralClosure.isFractionRing_of_finite_extension K⟮t⟯ F
  have : FaithfulSMul B A := (faithfulSMul_iff_algebraMap_injective B A).mpr
    (fun _ _ he => Subtype.ext (congrArg (fun a : A => (a : F)) he))
  refine pole_from_ring hd ht A (algebraMap B A (f X)) ?_ ?_ ?_
  · change (f X : F) = t
    rw [show f X = (⟨t, Algebra.subset_adjoin rfl⟩ : B) from
      Polynomial.algEquivOfTranscendental_apply_X t ht]
  · intro hu
    have hx := isUnit_of_map_unit (algebraMap B A) (f X) hu
    exact not_isUnit_X (by simpa using hx.map f.symm)
  · intro z
    rw [regular_adjoin]
    constructor
    · rintro ⟨a, rfl⟩
      exact a.prop
    · intro hz
      exact ⟨⟨z, hz⟩, rfl⟩

end Conjectures.CenterManuscripts.PlaneHighAux

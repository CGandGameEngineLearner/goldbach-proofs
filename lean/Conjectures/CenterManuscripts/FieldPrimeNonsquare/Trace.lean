import Mathlib

namespace FieldBound
open Algebra NumberField Module

theorem integral_frac {p : ℕ} (hp : p.Prime) {t : ℚ}
    (h : IsIntegral ℤ ((p:ℚ)*t^2)) : IsIntegral ℤ t := by
  have hpi : IsIntegral ℤ (p:ℚ) := by
    exact IsIntegrallyClosed.isIntegral_iff.mpr ⟨p,by simp⟩
  have hpt : IsIntegral ℤ ((p:ℚ)*t) := by
    apply IsIntegral.of_pow (by decide : 0 < 2)
    convert hpi.mul h using 1
    ring
  obtain ⟨u,hu⟩ := IsIntegrallyClosed.isIntegral_iff.mp hpt
  obtain ⟨v,hv⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  simp only [algebraMap_int_eq,Int.coe_castRingHom] at hu hv
  have he : u^2 = (p:ℤ)*v := by
    have hh : (u:ℚ)^2 = (p:ℚ)*v := by rw [hu,hv];ring
    exact_mod_cast hh
  have hpz : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
  obtain ⟨m,hm⟩ := hpz.dvd_of_dvd_pow (show (p:ℤ) ∣ u^2 from ⟨v,he⟩)
  refine IsIntegrallyClosed.isIntegral_iff.mpr ⟨m,?_⟩
  rw [hm,Int.cast_mul,Int.cast_natCast] at hu
  exact mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p:ℚ) ≠ 0) hu

variable {K : Type} [Field K] [NumberField K] {p : ℕ} {x : K}

theorem integral_trace_inv (hp : p.Prime) (hx : x^2 = (p:K))
    (a : K) (ha : IsIntegral ℤ a) : IsIntegral ℤ (Algebra.trace ℚ K (x⁻¹*a)) := by
  classical
  apply integral_frac hp
  apply IsIntegral.tower_bot (algebraMap ℚ ℂ).injective
  rw [map_mul,map_natCast,map_pow,trace_eq_sum_embeddings]
  let φ : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have hh (σ : K →ₐ[ℚ] ℂ) : (σ x)^2 = (p:ℂ) := by rw [← map_pow,hx,map_natCast]
  rw [← hh φ,← mul_pow,Finset.mul_sum]
  apply IsIntegral.pow
  apply IsIntegral.sum
  intro σ _
  apply IsIntegral.of_pow (by decide : 0 < 2)
  have hn : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [map_mul,map_inv₀,mul_pow,hh,mul_pow,inv_pow,hh,← mul_assoc,mul_inv_cancel₀ hn,one_mul]
  exact (ha.map σ).pow _

theorem no_square (pb : PowerBasis ℚ K) (hi : IsIntegral ℤ pb.gen)
    (hp : p.Prime) (hl : ‖algebraMap ℚ ℂ (Algebra.discr ℚ pb.basis)‖ < (p:ℝ)) :
    ¬ IsSquare (p:K) := by
  classical
  rintro ⟨x,hx⟩
  have hx2 : x^2 = (p:K) := (pow_two _).trans hx.symm
  have hb (i) : IsIntegral ℤ (pb.basis i) := by rw [pb.basis_eq_pow];exact hi.pow _
  have ht : x⁻¹ ∈ Submodule.traceDual ℤ ℚ (1 : Submodule (𝓞 K) K) := by
    rw [Submodule.mem_traceDual_iff_isIntegral]
    intro a ha
    rw [Algebra.traceForm_apply]
    apply integral_trace_inv hp hx2
    rw [Submodule.mem_one] at ha
    exact (IsIntegralClosure.isIntegral_iff (A:=𝓞 K)).mpr ha
  have hd := isIntegral_discr_mul_of_mem_traceDual (1 : Submodule (𝓞 K) K) hb
    (show (1:K) ∈ (1 : Submodule (𝓞 K) K) from Submodule.one_le.mp le_rfl) ht
  obtain ⟨d,hdq⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.discr_isIntegral ℚ hb)
  have dn : d ≠ 0 := by
    intro he
    apply Algebra.discr_not_zero_of_basis ℚ pb.basis
    rw [← hdq,he,map_zero]
  rw [Algebra.smul_def,mul_one,← hdq,← IsScalarTower.algebraMap_apply] at hd
  have h2 := hd.pow 2
  rw [mul_pow,inv_pow,hx2] at h2
  have hq : IsIntegral ℤ ((d:ℚ)^2*(p:ℚ)⁻¹) := by
    apply IsIntegral.tower_bot (algebraMap ℚ K).injective
    simpa only [map_mul,map_pow,map_intCast,map_inv₀,map_natCast,algebraMap_int_eq,
      Int.coe_castRingHom] using h2
  obtain ⟨v,hv⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq
  have he : d^2 = (p:ℤ)*v := by
    have hh : (d:ℚ)^2 = (p:ℚ)*v := by
      change (v:ℚ) = _ at hv
      rw [hv]
      have pn : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
      field_simp
    exact_mod_cast hh
  have hpz : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
  have dvd := hpz.dvd_of_dvd_pow (show (p:ℤ) ∣ d^2 from ⟨v,he⟩)
  have hle : p ≤ d.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr dn)
    (by simpa using Int.natAbs_dvd_natAbs.mpr dvd)
  rw [← hdq,← IsScalarTower.algebraMap_apply] at hl
  change ‖(d:ℂ)‖ < (p:ℝ) at hl
  rw [Complex.norm_intCast,← Int.cast_abs,← Nat.cast_natAbs] at hl
  exact hl.not_ge (by exact_mod_cast hle)
end FieldBound

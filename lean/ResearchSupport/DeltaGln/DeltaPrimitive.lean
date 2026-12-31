import ResearchSupport.DeltaGln.DeltaCoefficients
import Mathlib.Data.Nat.Factorization.Basic

/-! Passing from the primitive character to an arbitrary level only costs the
sum of log p over the prime divisors of the level. -/
set_option autoImplicit false
noncomputable section

namespace GoldbachGL.DeltaEuler
open Finset Polynomial.Chebyshev

theorem log_primeFactors_le {h : ℕ} (hh : 0 < h) :
    (∑ p ∈ h.primeFactors, Real.log p) ≤ Real.log h := by
  have hp : 0 < ∏ p ∈ h.primeFactors, p := prod_pos fun _ hp =>
    (Nat.mem_primeFactors.mp hp).1.pos
  rw [← Real.log_prod (f := fun p : ℕ => (p:ℝ)) (fun p hp =>
    Nat.cast_ne_zero.mpr (Nat.mem_primeFactors.mp hp).1.ne_zero), ← Nat.cast_prod]
  exact Real.log_le_log (by exact_mod_cast hp)
    (by exact_mod_cast Nat.le_of_dvd hh h.prod_primeFactors_dvd)

variable (θ : ℕ → ℝ) (m : ℕ) {h : ℕ} (χ : DirichletCharacter ℂ h)

theorem coeff_prime_power {p b : ℕ} (hp : p.Prime) (hb : b ≠ 0) :
    coeff θ m χ (p^b) = χ p ^ b *
      (((U ℝ (m:ℤ)).eval (Real.cos ((b:ℝ) * θ p)) : ℝ) : ℂ) *
      (Real.log p : ℂ) := by
  have hphase (j : ℕ) : phase m j (θ p)^b = phase m j ((b:ℝ) * θ p) := by
    unfold phase
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  unfold coeff
  simp_rw [map_pow, rankOne_prime θ m χ _ hp, mul_pow, hphase,
    ArithmeticFunction.vonMangoldt_apply_pow hb, ArithmeticFunction.vonMangoldt_apply_prime hp]
  rw [← sum_mul, ← mul_sum, phase_trace]

theorem coeff_primitive_eq {p : ℕ} (hp : p.Prime) (hph : ¬ p ∣ h) :
    coeff θ m χ.primitiveCharacter p = coeff θ m χ p := by
  have hcp := (hp.coprime_iff_not_dvd.mpr hph)
  have hχ : χ.primitiveCharacter p = χ p := by
    simpa using χ.primitiveCharacter_apply_of_isCoprime
      (a := (p:ℤ)) (Nat.isCoprime_iff_coprime.mpr hcp)
  rw [coeff_prime θ m χ.primitiveCharacter hp, coeff_prime θ m χ hp, hχ]

theorem coeff_of_dvd {p : ℕ} (hp : p.Prime) (hph : p ∣ h) :
    coeff θ m χ p = 0 := by
  have hχ : χ p = 0 := χ.map_nonunit (fun hu =>
    hp.coprime_iff_not_dvd.mp ((ZMod.isUnit_iff_coprime p h).mp hu) hph)
  rw [coeff_prime θ m χ hp, hχ, zero_mul, zero_mul]

theorem sum_primitive_eq (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    (∑ p ∈ S, coeff θ m χ p) =
      (∑ p ∈ S, coeff θ m χ.primitiveCharacter p) -
      ∑ p ∈ S.filter (fun p => p ∣ h), coeff θ m χ.primitiveCharacter p := by
  rw [sum_filter, ← sum_sub_distrib]
  refine sum_congr rfl fun p hp => ?_
  by_cases hd : p ∣ h
  · rw [ite_eq_left hd, sub_self, coeff_of_dvd θ m χ (hS p hp) hd]
  · rw [ite_eq_right hd, sub_zero, coeff_primitive_eq θ m χ (hS p hp) hd]

theorem sum_le_primitive (hh : 0 < h) (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    ‖∑ p ∈ S, coeff θ m χ p‖ ≤ ‖∑ p ∈ S, coeff θ m χ.primitiveCharacter p‖ +
      ((m:ℝ)+1) * Real.log h := by
  have hsub : S.filter (fun p => p ∣ h) ⊆ h.primeFactors := by
    intro p hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hS p hp,hd,hh.ne'⟩
  rw [sum_primitive_eq θ m χ S hS]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum (fun p _ => coeff_norm_log θ m χ.primitiveCharacter p)).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg hsub
    (fun p _ _ => Real.log_natCast_nonneg p)).trans (log_primeFactors_le hh)) (by positivity)

end GoldbachGL.DeltaEuler

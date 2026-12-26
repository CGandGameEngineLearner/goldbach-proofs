import Conjectures.Goldbach.SurplusAffineHingeMove.HSGlobal
import Conjectures.Goldbach.SurplusAffineHingeMove.HSStandard
import Conjectures.Goldbach.CentralSieveUpper
import Conjectures.Goldbach.RoughTwoResidueProgressionUpperSieve

/- The sieve input and logarithmic Euler product estimates below are from
the two verified Goldbach modules imported above. -/
namespace NianAffineMove
open Finset Filter
noncomputable section
namespace HS
open CentralSelberg OAI.Problem337

private theorem raw_bound : Raw := by
  intro a B m y hB he hy
  have hr : 2 ≤ y^8 := hy.trans (le_self_pow₀ (by omega) (by decide))
  have hp : ∀ p ∈ y.primesLE, p.Prime ∧ ¬p ∣ 1 :=
    fun _ h => ⟨Nat.prime_of_mem_primesLE h,(Nat.prime_of_mem_primesLE h).not_dvd_one⟩
  have hM :
      (∑ p ∈ y.primesLE, (if p∣B then (1:ℝ) else 2) / p * Real.log p)
       ≤ Real.log ((y^8:ℕ):ℝ) / 2 := by
    calc
      _ ≤ ∑ p ∈ y.primesLE, 2*(Real.log p/p) := by
        refine sum_le_sum fun p _ => ?_
        rw [div_mul_eq_mul_div]
        exact (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (show (if p∣B then (1:ℝ) else 2) ≤ 2
            by split <;> norm_num) (Real.log_natCast_nonneg p)) (Nat.cast_nonneg p)).trans_eq (by ring)
      _ ≤ _ := by
        rw [← Finset.mul_sum,Nat.cast_pow,Real.log_pow]
        push_cast
        linarith [weighted_harmonic y (by omega)]
  have h := (Conjectures.Goldbach.RoughTwoResidueProgressionUpperSieve
    B a 1 m (y^8) hB he (by decide) hr y.primesLE hp).2 hM
  simpa only [one_mul,live,V] using h

private theorem dim_one : DimOne := by
  intro y _
  refine (mul_le_mul_of_nonneg_left (harmonic_product y) (V_nn y.factorial y)).trans_eq ?_
  unfold V
  rw [← prod_mul_distrib]
  apply prod_eq_one
  intro p hp
  obtain ⟨hpy,hp'⟩ := Nat.mem_primesLE.mp hp
  rw [if_pos (Nat.dvd_factorial hp'.pos hpy),one_div]
  exact mul_inv_cancel₀ (sub_pos.mpr
    (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr hp'.one_lt))).ne'

private theorem dim_two : DimTwo := by
  intro n y hn he
  have he' := even_iff_two_dvd.mp he
  have hV : V n y * (∏ p ∈ y.primesLE, (1+wgt n p)) = 1 := by
    unfold V
    rw [← prod_mul_distrib]
    apply prod_eq_one
    intro p hp
    have hpP := Nat.prime_of_mem_primesLE hp
    have hρ : (if p∣n then (1:ℝ) else 2)/p = rho n p := by
      unfold rho
      rw [goldbachSieveDensity_prime n p hpP]
      split <;> rfl
    have hpos := sub_pos.mpr (rho_bounds n he' p hpP).2
    rw [hρ]
    unfold wgt
    field_simp
    <;> ring
  have hc : singular n = oddEuler n := by
    unfold singular oddEuler
    refine prod_congr rfl fun p hp => ?_
    have h : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
    have h0 : 0 < (p:ℝ)-2 := by linarith
    field_simp
    <;> ring
  refine (mul_le_mul_of_nonneg_left (euler_mass n y he' hn) (V_nn n y)).trans_eq ?_
  rw [← mul_assoc,mul_comm (V n y),mul_assoc,hV,mul_one,hc]

theorem estimate : Estimate := globalSieve (standard CentralSelberg.scales raw_bound)
end HS

theorem sieve : ∃ C : ℝ, 0<C ∧ ∀ (N A : ℕ) (Q : ℝ) (T : Finset ℕ),
    2 ≤ N → Even N → 1 ≤ A → 1 ≤ Q → Q ≤ (N:ℝ) →
    (∀ q ∈ T, q.Prime ∧ (q:ℝ) ≤ Q ∧ ∀ p : ℕ, p.Prime → p ∣ N-A*q → N < p^3) →
    (T.card:ℝ) ≤ C * oddEuler N * oddEuler A * Q / (Real.log (2*Q))^2 :=
  HS.pairs HS.estimate HS.dim_two

theorem shortPrimes : ∃ C : ℝ, 0 < C ∧ ∀ (P H : ℝ) (T : Finset ℕ),
    0 ≤ P → 2 ≤ H → (∀ p ∈ T, p.Prime ∧ P ≤ (p:ℝ) ∧ (p:ℝ) ≤ P+H) →
      (T.card:ℝ) ≤ C * H / Real.log H :=
  HS.short HS.estimate HS.dim_one

end
end NianAffineMove

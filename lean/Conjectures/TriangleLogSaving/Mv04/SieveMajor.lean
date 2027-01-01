import Conjectures.TriangleLogSaving.Mv04.SieveEuler

open Finset Filter
open scoped Classical
noncomputable section
namespace MVFour.Sieve
open Mv01Sum1 ErdosStraus.PrimeEstimates.Mertens

variable {n q p z r : ℕ}

lemma reject_residue (hq : q ∈ Qset n) (hz : z^3 ≤ n) (hp : p ∈ primes n z) :
    q % p ≠ n % p := by
  intro he
  obtain ⟨h1,_,_,_,h2⟩ := mem_filter.mp hq
  have hqn := mem_range.mp h1
  have hd := (Nat.modEq_iff_dvd' hqn.le).mp he
  have hh := Nat.minFac_le_of_dvd (primes_valid n z p hp).1.two_le hd
  have hlo := (mem_primesUpTo.mp (primes_sub n z hp)).2
  exact (not_le.mpr h2) ((Nat.pow_le_pow_left (hh.trans hlo) 3).trans hz)

lemma mass_identity (hq : q ∈ Qset n) (hz : z^3 ≤ n) :
    mass n (primes n z) q = main ((primes n z).filter (· ∣ q)) := by
  unfold mass main
  rw [prod_filter]
  refine prod_congr rfl fun p hp => ?_
  rw [g,ite_eq_right (reject_residue hq hz hp),zero_add]
  by_cases hd : p ∣ q
  · rw [ite_eq_left (Nat.mod_eq_zero_of_dvd hd),ite_eq_left hd]
  · rw [ite_eq_right (mt Nat.dvd_of_mod_eq_zero hd), ite_eq_right hd,sub_zero]

lemma inverse_main {S : Finset ℕ} (h : Valid n S) :
    (main S)⁻¹ ≤ Real.exp (3 * ∑ p ∈ S, 1/(p:ℝ)) := by
  rw [main,← prod_inv_distrib,mul_sum,Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun p hp => (inv_pos.mpr (sub_pos.mpr (a_lt (h p hp).2.1))).le)
    (fun p hp => odd_exp (h p hp).2.1)

lemma major (hq : q ∈ Qset n) (hz : z^3 ≤ n)
    (hloss : ∀ d : ℕ, 0 < d → d ≤ n → ∀ S ⊆ d.primeFactors,
      2 * Real.exp (3 * ∑ p ∈ S, 1/(p:ℝ)) ≤ (r:ℝ)^4) :
    1 ≤ (r:ℝ)^4 * mass n (primes n z) q := by
  obtain ⟨h1,h2,_,_,_⟩ := mem_filter.mp hq
  have hqn := mem_range.mp h1
  have h0 : 0 < q := by omega
  let S := (primes n z).filter (· ∣ q)
  have hh : Valid n S := (primes_valid n z).sub (filter_subset _ _)
  have hu : S ⊆ q.primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨(hh p hp).1,(mem_filter.mp hp).2,h0.ne'⟩
  have he := hloss q h0 hqn.le S hu
  rw [mass_identity hq hz]
  exact (inv_le_iff_one_le_mul₀ (main_pos hh)).mp
    ((inverse_main hh).trans ((le_mul_of_one_le_left (Real.exp_pos _).le
      (by norm_num : (1:ℝ) ≤ 2)).trans he))

end MVFour.Sieve

import Conjectures.TriangleLogSaving.Mv04.SieveLoss

open Finset Filter
open scoped Classical
noncomputable section
namespace MVFour.Sieve
open ErdosStraus.PrimeEstimates.Mertens Mv01Sum1
open Conjectures.Goldbach.ShiftPairSieve.Foundation OAI.Problem337

variable {n q z p r : ℕ}

lemma prime_pos (hp : p.Prime) : 0 < 1 - (p:ℝ)⁻¹ :=
  sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))

lemma prime_exp (hp : p.Prime) :
    (1 - (p:ℝ)⁻¹)⁻¹ ≤ Real.exp (3 * (1 / (p:ℝ))) := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : (p:ℝ) - 1 ≠ 0 := by linarith
  have hp0 : 0 < (p:ℝ) := by linarith
  apply le_trans _ (Real.add_one_le_exp _)
  rw [inv_le_iff_one_le_mul₀ (prime_pos hp)]
  field_simp
  nlinarith

lemma odd_exp (hp : 2 < p) :
    (1 - a p)⁻¹ ≤ Real.exp (3 * (1 / (p:ℝ))) := by
  have h : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
  have hp1 : 0 < (p:ℝ) - 1 := by linarith
  have hp0 : 0 < (p:ℝ) := by linarith
  apply le_trans _ (Real.add_one_le_exp _)
  rw [inv_le_iff_one_le_mul₀ (sub_pos.mpr (a_lt hp)),a]
  field_simp
  nlinarith

lemma euler_good (n z : ℕ) :
    (∏ p ∈ primes n z, (1-(p:ℝ)⁻¹)⁻¹) * main (primes n z) ≤ 1 := by
  rw [main,← prod_mul_distrib]
  apply prod_le_one₀
  · intro p hp
    obtain ⟨h1,h2,_⟩ := primes_valid n z p hp
    exact mul_nonneg (inv_pos.mpr (prime_pos h1)).le (sub_nonneg.mpr (a_lt h2).le)
  · intro p hp
    obtain ⟨h1,h2,_⟩ := primes_valid n z p hp
    rw [inv_mul_le_iff₀ (prime_pos h1),mul_one]
    have h : (2:ℝ) < p := by exact_mod_cast h2
    rw [a,← one_div]
    exact sub_le_sub_left (one_div_le_one_div_of_le (by linarith) (by linarith)) _

lemma euler_bad (n z : ℕ) :
    (∏ p ∈ z.primesLE \ primes n z, (1-(p:ℝ)⁻¹)⁻¹) ≤
      Real.exp (3 * ∑ p ∈ z.primesLE \ primes n z, 1/(p:ℝ)) := by
  rw [mul_sum,Real.exp_sum]
  have hh : ∀ p ∈ z.primesLE \ primes n z, p.Prime :=
    fun _ h => Nat.prime_of_mem_primesLE (mem_sdiff.mp h).1
  exact Finset.prod_le_prod₀ (fun p hp => (inv_pos.mpr (prime_pos (hh p hp))).le)
    (fun p hp => prime_exp (hh p hp))

lemma bad_subset (hn : 1 ≤ n) (he : Even n) (z : ℕ) :
    z.primesLE \ primes n z ⊆ n.primeFactors := by
  intro p hp
  obtain ⟨hp,hp'⟩ := mem_sdiff.mp hp
  apply Nat.mem_primeFactors.mpr
  refine ⟨Nat.prime_of_mem_primesLE hp,?_,Nat.ne_of_gt hn⟩
  by_contra h
  have h2 : p ≠ 2 := fun hu => h (hu.symm ▸ even_iff_two_dvd.mp he)
  exact hp' (mem_filter.mpr ⟨mem_erase.mpr ⟨h2,hp⟩,h⟩)

lemma euler_total (n : ℕ) (hz : 2 ≤ z) :
    Real.log z * main (primes n z) ≤
      Real.exp (3 * ∑ p ∈ z.primesLE \ primes n z, 1/(p:ℝ)) := by
  have hz' : 0 < (z:ℝ) := by exact_mod_cast (show 0 < z by omega)
  have hl := (Real.log_le_log hz' (show (z:ℝ) ≤ z+1 by linarith)).trans
    (CentralSelberg.harmonic_product z)
  have hsub : primes n z ⊆ z.primesLE := primes_sub n z
  apply (mul_le_mul_of_nonneg_right hl (main_pos (primes_valid n z)).le).trans
  rw [← prod_sdiff hsub,mul_assoc]
  have he := euler_bad n z
  apply le_trans _ he
  exact mul_le_of_le_one_right
    (prod_nonneg fun _ h => (inv_pos.mpr (prime_pos
      (Nat.prime_of_mem_primesLE (mem_sdiff.mp h).1))).le) (euler_good n z)

lemma radius_log (r : ℕ) :
    (r:ℝ)^560 ≤ 2 * Real.log (Outer.radius r) ∧
    Real.log (Outer.radius r) ≤ (r:ℝ)^560 := by
  rw [Outer.radius,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_pow]
  have hlo : 1/2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hhi : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
  have he := mul_le_mul_of_nonneg_left hlo (show 0 ≤ (r:ℝ)^560 by positivity)
  exact ⟨by linarith only [he],mul_le_of_le_one_right (by positivity) hhi⟩

lemma main_bound (hn : 1 ≤ n) (hr : 1 ≤ r) (he : Even n)
    (hloss : ∀ d : ℕ, 0 < d → d ≤ n → ∀ S ⊆ d.primeFactors,
      2 * Real.exp (3 * ∑ p ∈ S, 1/(p:ℝ)) ≤ (r:ℝ)^4) :
    (n:ℝ) * main (primes n (Outer.radius r)) ≤ (n:ℝ)/r^556 := by
  let z := Outer.radius r
  have hz := Outer.radius_two hr
  have hm := main_pos (primes_valid n z)
  have h1 := mul_le_mul_of_nonneg_right (radius_log r).1 hm.le
  have h2 := euler_total n hz
  have h3 := hloss n hn le_rfl _ (bad_subset hn he z)
  have h4 : (r:ℝ)^560 * main (primes n z) ≤ (r:ℝ)^4 := by
    change (r:ℝ)^560 * _ ≤ 2 * Real.log z * _ at h1
    change Real.log z * _ ≤ Real.exp (3 * ∑ p ∈ z.primesLE \ primes n z, 1/(p:ℝ)) at h2
    linarith only [h1,h2,h3]
  rw [show 560 = 4 + 556 by decide,pow_add,mul_assoc] at h4
  have h5 : (r:ℝ)^556 * main (primes n z) ≤ 1 :=
    (mul_le_mul_iff_right₀ (by positivity : 0 < (r:ℝ)^4)).mp (by rw [mul_one]; exact h4)
  rw [le_div_iff₀ (by positivity : 0 < (r:ℝ)^556),mul_assoc,mul_comm (main _)]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) h5

end MVFour.Sieve

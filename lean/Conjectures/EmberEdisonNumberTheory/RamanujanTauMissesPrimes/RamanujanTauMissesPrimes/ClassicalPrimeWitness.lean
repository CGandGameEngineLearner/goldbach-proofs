import Conjectures.EmberEdisonNumberTheory.RamanujanTauMissesPrimes.RamanujanTauMissesPrimes.ClassicalPrimePowers

namespace RamanujanTauMissesPrimes

/-- A prime absolute value of the classical coefficient occurs at a
prime-power divisor of the original positive index. -/
theorem exists_prime_pow_dvd_of_tau_natAbs_eq_prime {ℓ : ℕ} (hℓ : ℓ.Prime) {n : ℕ}
    (hn : 0 < n) (hτ : (tau n).natAbs = ℓ) :
    ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ p ^ e ∣ n ∧ (tau (p ^ e)).natAbs = ℓ := by
  have reduce : ∀ n : ℕ, 0 < n → (tau n).natAbs = ℓ →
      ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ p ^ e ∣ n ∧ (tau (p ^ e)).natAbs = ℓ := by
    refine Nat.recOnPosPrimePosCoprime
      (motive := fun n => 0 < n → (tau n).natAbs = ℓ →
        ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ p ^ e ∣ n ∧ (tau (p ^ e)).natAbs = ℓ)
      ?_ (by intro h; omega) ?_ ?_
    · intro p e hp he _ h
      exact ⟨p, e, hp, he, dvd_rfl, h⟩
    · intro _ h
      have h1 : 1 = ℓ := by simpa only [tau_one, Int.natAbs_one] using h
      exact (hℓ.ne_one h1.symm).elim
    · intro a b ha hb hab iha ihb _ h
      rw [tau_mul_of_coprime (by omega : 0 < a) (by omega : 0 < b) hab, Int.natAbs_mul] at h
      rcases hℓ.eq_one_or_self_of_dvd _ ⟨_, h.symm⟩ with hleft | hleft
      · rw [hleft, one_mul] at h
        obtain ⟨p, e, hp, he, hd, hτp⟩ := ihb (by omega) h
        exact ⟨p, e, hp, he, hd.trans (dvd_mul_left _ _), hτp⟩
      · obtain ⟨p, e, hp, he, hd, hτp⟩ := iha (by omega) hleft
        exact ⟨p, e, hp, he, hd.trans (dvd_mul_right _ _), hτp⟩
  exact reduce n hn hτ

/-- For an odd prime absolute value, the prime-power witness has an odd base
and a positive even exponent. -/
theorem exists_odd_prime_even_pow_dvd_of_tau_natAbs_eq_prime {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hℓ₂ : ℓ ≠ 2) {n : ℕ} (hn : 0 < n) (hτ : (tau n).natAbs = ℓ) :
    ∃ p k : ℕ, p.Prime ∧ Odd p ∧ 0 < k ∧ p ^ (2 * k) ∣ n ∧
      (tau (p ^ (2 * k))).natAbs = ℓ := by
  obtain ⟨p, e, hp, he, hd, hτp⟩ := exists_prime_pow_dvd_of_tau_natAbs_eq_prime hℓ hn hτ
  have hnot : ¬ (2 : ℤ) ∣ tau (p ^ e) := by
    intro h2
    exact (hℓ.odd_of_ne_two hℓ₂).not_two_dvd_nat (hτp ▸ Int.natCast_dvd.mp h2)
  obtain ⟨ho, hs⟩ := (tau_parity (pow_pos hp.pos e)).mp hnot
  have heven : Even e := by
    simpa only [hp.factorization_pow, Finsupp.single_eq_same] using
      (Nat.isSquare_iff_even_factorization.mp hs) p hp
  obtain ⟨k, hk⟩ := heven
  have heq : e = 2 * k := by omega
  rw [heq] at hd hτp
  exact ⟨p, k, hp, (Nat.odd_pow_iff he.ne').mp ho, by omega, hd, hτp⟩

/-- The odd prime values of the absolute classical coefficient can be counted
using only its values at positive even powers of odd primes. -/
theorem exists_tau_natAbs_eq_odd_prime_iff {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ₂ : ℓ ≠ 2) :
    (∃ n : ℕ, 0 < n ∧ (tau n).natAbs = ℓ) ↔
      ∃ p k : ℕ, p.Prime ∧ Odd p ∧ 0 < k ∧ (tau (p ^ (2 * k))).natAbs = ℓ := by
  constructor
  · rintro ⟨n, hn, hτ⟩
    obtain ⟨p, k, hp, ho, hk, _, h⟩ :=
      exists_odd_prime_even_pow_dvd_of_tau_natAbs_eq_prime hℓ hℓ₂ hn hτ
    exact ⟨p, k, hp, ho, hk, h⟩
  · rintro ⟨p, k, hp, _, _, h⟩
    exact ⟨p ^ (2 * k), pow_pos hp.pos _, h⟩

end RamanujanTauMissesPrimes

#print axioms RamanujanTauMissesPrimes.exists_prime_pow_dvd_of_tau_natAbs_eq_prime
#print axioms RamanujanTauMissesPrimes.exists_odd_prime_even_pow_dvd_of_tau_natAbs_eq_prime
#print axioms RamanujanTauMissesPrimes.exists_tau_natAbs_eq_odd_prime_iff

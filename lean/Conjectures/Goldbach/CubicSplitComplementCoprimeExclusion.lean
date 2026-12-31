import Mathlib

theorem Conjectures.Goldbach.CubicSplitComplementCoprimeExclusion : (∀ N n : ℕ,
  60 ≤ N → Even N → 1 < n → N ≤ 3 * n → 3 * n ≤ 2 * N →
  Nat.Coprime n N →
  (∀ q ∈ n.primeFactors, Nat.Prime q ∧ (q % 7 = 1 ∨ q % 7 = 6)) →
  Odd n ∧ ¬ 2 ∣ n ∧ ¬ 3 ∣ n ∧ ¬ 5 ∣ n ∧ ¬ 7 ∣ n ∧
  20 ≤ n ∧ n < N ∧ N ≤ 3 * (N - n) ∧ 3 * (N - n) ≤ 2 * N ∧
  n + (N - n) = N ∧ Nat.Coprime n (N - n) ∧ Nat.Coprime (N - n) N ∧
  Nat.Prime n.minFac ∧ n.minFac ∣ n ∧
  (n.minFac % 7 = 1 ∨ n.minFac % 7 = 6)) := by
  intro N n hN hEven hn1 h1 h2 hcop hsplit
  have hn0 : n ≠ 0 := by omega
  have hnN : n ≤ N := by omega
  have hexcl : ∀ a : ℕ, Nat.Prime a → a % 7 ≠ 1 → a % 7 ≠ 6 → ¬ a ∣ n := by
    intro a ha h7a h7b hdvd
    have hmem : a ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨ha, hdvd, hn0⟩
    rcases (hsplit a hmem).2 with h | h
    · exact h7a h
    · exact h7b h
  have h2n : ¬ 2 ∣ n := hexcl 2 (by norm_num) (by norm_num) (by norm_num)
  have h3n : ¬ 3 ∣ n := hexcl 3 (by norm_num) (by norm_num) (by norm_num)
  have h5n : ¬ 5 ∣ n := hexcl 5 (by norm_num) (by norm_num) (by norm_num)
  have h7n : ¬ 7 ∣ n := hexcl 7 (by norm_num) (by norm_num) (by norm_num)
  have hodd : Odd n := ⟨n / 2, by omega⟩
  have hcop1 : Nat.Coprime n (N - n) := by
    apply Nat.coprime_of_dvd
    intro k hk hkn hkcomp
    have hkN : k ∣ N := by
      have hsum : k ∣ n + (N - n) := dvd_add hkn hkcomp
      rwa [Nat.add_sub_cancel' hnN] at hsum
    have : k ∣ Nat.gcd n N := Nat.dvd_gcd hkn hkN
    rw [hcop] at this
    exact hk.not_dvd_one this
  have hcop2 : Nat.Coprime (N - n) N := by
    apply Nat.coprime_of_dvd
    intro k hk hkcomp hkN
    have hkn : k ∣ n := by
      have hdiff : k ∣ N - (N - n) := Nat.dvd_sub hkN hkcomp
      rwa [Nat.sub_sub_self hnN] at hdiff
    have : k ∣ Nat.gcd n N := Nat.dvd_gcd hkn hkN
    rw [hcop] at this
    exact hk.not_dvd_one this
  have hminprime : Nat.Prime n.minFac := Nat.minFac_prime (by omega)
  have hmindiv : n.minFac ∣ n := Nat.minFac_dvd n
  have hminmem : n.minFac ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hminprime, hmindiv, hn0⟩
  have hmin7 : n.minFac % 7 = 1 ∨ n.minFac % 7 = 6 := (hsplit n.minFac hminmem).2
  refine ⟨hodd, h2n, h3n, h5n, h7n, by omega, by omega, by omega, by omega,
    by omega, hcop1, hcop2, hminprime, hmindiv, hmin7⟩

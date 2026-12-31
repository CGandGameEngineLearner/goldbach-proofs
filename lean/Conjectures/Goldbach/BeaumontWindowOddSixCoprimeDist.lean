import Mathlib

theorem Conjectures.Goldbach.BeaumontWindowOddSixCoprimeDist : (∀ n p q : ℕ, 18 ≤ n → Even n → Nat.Prime p → Nat.Prime q →
  3 * p ≤ 2 * n → 2 * n ≤ 6 * p →
  |(p : ℤ) + (q : ℤ) - (n : ℤ)| ≤ 2 →
  Odd p ∧ Odd q ∧ Nat.Coprime p 6 ∧ Nat.Coprime q 6 ∧
  3 * Nat.dist p q ≤ n + 6 ∧
  (p = q ∨ Nat.Coprime p q) ∧
  4 * p * q + (Nat.dist p q) ^ 2 = (p + q) ^ 2 ∧
  Nat.dist (p + q) n ≤ 2) := by
  intro n p q hn _hEven hp hq hp1 hp2 habs
  rw [abs_le] at habs
  have hp6 : 6 ≤ p := by omega
  have hq4 : 4 ≤ q := by omega
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  have hqodd : Odd q := hq.odd_of_ne_two (by omega)
  have hpcop : Nat.Coprime p 6 := by
    rw [hp.coprime_iff_not_dvd]
    intro hd
    have hle : p ≤ 6 := Nat.le_of_dvd (by norm_num) hd
    have : p = 6 := by omega
    subst this
    norm_num at hp
  have hqcop : Nat.Coprime q 6 := by
    rw [hq.coprime_iff_not_dvd]
    intro hd
    have hle : q ≤ 6 := Nat.le_of_dvd (by norm_num) hd
    interval_cases q <;> first | exact absurd hd (by decide) | norm_num at hq
  have hdist : 3 * Nat.dist p q ≤ n + 6 := by
    rcases le_total p q with h | h
    · rw [Nat.dist_eq_sub_of_le h]; omega
    · rw [Nat.dist_eq_sub_of_le_right h]; omega
  have hpq : p = q ∨ Nat.Coprime p q := by
    by_cases h : p = q
    · exact Or.inl h
    · exact Or.inr ((Nat.coprime_primes hp hq).mpr h)
  have hident : 4 * p * q + (Nat.dist p q) ^ 2 = (p + q) ^ 2 := by
    rcases le_total p q with h | h
    · obtain ⟨d, rfl⟩ := Nat.le.dest h
      have hd : Nat.dist p (p + d) = d := by rw [Nat.dist_eq_sub_of_le (by omega)]; omega
      rw [hd]
      ring
    · obtain ⟨d, rfl⟩ := Nat.le.dest h
      have hd : Nat.dist (q + d) q = d := by rw [Nat.dist_eq_sub_of_le_right (by omega)]; omega
      rw [hd]
      ring
  have hlast : Nat.dist (p + q) n ≤ 2 := by
    rcases le_total (p + q) n with h | h
    · rw [Nat.dist_eq_sub_of_le h]; omega
    · rw [Nat.dist_eq_sub_of_le_right h]; omega
  exact ⟨hpodd, hqodd, hpcop, hqcop, hdist, hpq, hident, hlast⟩

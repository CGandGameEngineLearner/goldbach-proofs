import Mathlib

theorem Conjectures.Goldbach.OddSquareCenterCoprimeModfourPair : (∀ m p : ℕ,
  3 ≤ m → Odd m → Nat.Prime p → Nat.Prime (2 * m ^ 2 - p) → p < 2 * m ^ 2 →
  ¬ (2 ^ 2 ∣ p * (2 * m ^ 2 - p) + 1) →
  Odd p ∧ Odd (2 * m ^ 2 - p) ∧ 3 ≤ p ∧ 3 ≤ 2 * m ^ 2 - p ∧
  p ≠ m ∧ 2 * m ^ 2 - p ≠ m ∧ p ≠ 2 * m ^ 2 - p ∧
  p + (2 * m ^ 2 - p) = 2 * m ^ 2 ∧
  Nat.Coprime p (2 * m ^ 2 - p) ∧ Nat.Coprime p m ∧ Nat.Coprime (2 * m ^ 2 - p) m ∧
  ¬ p ∣ (2 * m ^ 2 - p) ∧ ¬ (2 * m ^ 2 - p) ∣ p ∧
  (p * (2 * m ^ 2 - p)) % 4 = 1 ∧ p % 4 = (2 * m ^ 2 - p) % 4 ∧
  (p * (2 * m ^ 2 - p) + 1) % 4 = 2 ∧ Even (p + (2 * m ^ 2 - p))) := by
  intro m p hm hmodd hp hq hplt hnot
  have hm2 : 9 ≤ m ^ 2 := by nlinarith
  have hmlt : m < m ^ 2 := by nlinarith
  have hsum : p + (2 * m ^ 2 - p) = 2 * m ^ 2 := by omega
  have hpne2 : p ≠ 2 := by
    intro h
    have hdvd : 2 ∣ 2 * m ^ 2 - p := ⟨m ^ 2 - 1, by omega⟩
    rcases hq.eq_one_or_self_of_dvd 2 hdvd with h1 | h1
    · omega
    · omega
  have hqne2 : 2 * m ^ 2 - p ≠ 2 := by
    intro h
    have hdvd : 2 ∣ p := ⟨m ^ 2 - 1, by omega⟩
    rcases hp.eq_one_or_self_of_dvd 2 hdvd with h1 | h1
    · omega
    · omega
  have hpodd : Odd p := hp.odd_of_ne_two hpne2
  have hqodd : Odd (2 * m ^ 2 - p) := hq.odd_of_ne_two hqne2
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hq3 : 3 ≤ 2 * m ^ 2 - p := by
    have := hq.two_le
    omega
  have hpm : p ≠ m := by
    intro h
    have hdvd : m ∣ 2 * m ^ 2 - p := by rw [h]; exact Nat.dvd_sub ⟨2 * m, by ring⟩ (dvd_refl m)
    rcases hq.eq_one_or_self_of_dvd m hdvd with h1 | h1
    · omega
    · omega
  have hqm : 2 * m ^ 2 - p ≠ m := by
    intro h
    have hpeq : p = 2 * m ^ 2 - m := by omega
    have hdvd : m ∣ p := by rw [hpeq]; exact Nat.dvd_sub ⟨2 * m, by ring⟩ (dvd_refl m)
    rcases hp.eq_one_or_self_of_dvd m hdvd with h1 | h1
    · omega
    · omega
  have hpq : p ≠ 2 * m ^ 2 - p := by
    intro h
    have hpeq : p = m ^ 2 := by omega
    have hdvd : m ∣ p := ⟨m, by rw [hpeq]; ring⟩
    rcases hp.eq_one_or_self_of_dvd m hdvd with h1 | h1
    · omega
    · omega
  have hcop : Nat.Coprime p (2 * m ^ 2 - p) :=
    (Nat.coprime_primes hp hq).mpr hpq
  have hnpdvd : ¬ p ∣ 2 * m ^ 2 - p := by
    intro hdvd
    rcases hq.eq_one_or_self_of_dvd p hdvd with h1 | h1
    · omega
    · exact hpq h1
  have hnqdvd : ¬ (2 * m ^ 2 - p) ∣ p := by
    intro hdvd
    rcases hp.eq_one_or_self_of_dvd (2 * m ^ 2 - p) hdvd with h1 | h1
    · omega
    · exact hpq h1.symm
  have hcoppm : Nat.Coprime p m := by
    rw [hp.coprime_iff_not_dvd]
    intro hdvd
    have h1 : p ∣ 2 * m ^ 2 :=
      Dvd.dvd.mul_left (dvd_pow hdvd (by norm_num : 2 ≠ 0)) 2
    have h2 : p ∣ 2 * m ^ 2 - p := Nat.dvd_sub h1 (dvd_refl p)
    exact hnpdvd h2
  have hcopqm : Nat.Coprime (2 * m ^ 2 - p) m := by
    rw [hq.coprime_iff_not_dvd]
    intro hdvd
    have h1 : (2 * m ^ 2 - p) ∣ 2 * m ^ 2 :=
      Dvd.dvd.mul_left (dvd_pow hdvd (by norm_num : 2 ≠ 0)) 2
    have hpeq : p = 2 * m ^ 2 - (2 * m ^ 2 - p) := by omega
    have h2 : (2 * m ^ 2 - p) ∣ p := by
      have hsub : (2 * m ^ 2 - p) ∣ 2 * m ^ 2 - (2 * m ^ 2 - p) :=
        Nat.dvd_sub h1 (dvd_refl (2 * m ^ 2 - p))
      have heq : 2 * m ^ 2 - (2 * m ^ 2 - p) = p := by omega
      rwa [heq] at hsub
    exact hnqdvd h2
  obtain ⟨a, ha⟩ := hpodd
  obtain ⟨b, hb⟩ := hqodd
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  have hq4 : (2 * m ^ 2 - p) % 4 = 1 ∨ (2 * m ^ 2 - p) % 4 = 3 := by omega
  have hprodmod : (p * (2 * m ^ 2 - p)) % 4 =
      ((p % 4) * ((2 * m ^ 2 - p) % 4)) % 4 := Nat.mul_mod p (2 * m ^ 2 - p) 4
  have hprod1 : (p * (2 * m ^ 2 - p)) % 4 = 1 ∧
      p % 4 = (2 * m ^ 2 - p) % 4 := by
    rcases hp4 with h1 | h1 <;> rcases hq4 with h2 | h2
    · exact ⟨by rw [hprodmod, h1, h2], by rw [h1, h2]⟩
    · exfalso
      apply hnot
      have h3 : (p * (2 * m ^ 2 - p)) % 4 = 3 := by rw [hprodmod, h1, h2]
      rw [show (2 : ℕ) ^ 2 = 4 by norm_num, Nat.dvd_iff_mod_eq_zero]
      omega
    · exfalso
      apply hnot
      have h3 : (p * (2 * m ^ 2 - p)) % 4 = 3 := by rw [hprodmod, h1, h2]
      rw [show (2 : ℕ) ^ 2 = 4 by norm_num, Nat.dvd_iff_mod_eq_zero]
      omega
    · exact ⟨by rw [hprodmod, h1, h2], by rw [h1, h2]⟩
  refine ⟨⟨a, ha⟩, ⟨b, hb⟩, hp3, hq3, hpm, hqm, hpq, hsum, hcop, hcoppm, hcopqm,
    hnpdvd, hnqdvd, hprod1.1, hprod1.2, by rw [Nat.add_mod, hprod1.1],
    ⟨m ^ 2, by omega⟩⟩

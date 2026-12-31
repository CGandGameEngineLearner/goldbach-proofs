import Mathlib

theorem Conjectures.Goldbach.ChenTwoFactorChenCoprimeShift : (∀ p a b : ℕ, Nat.Prime p → Nat.Prime a → Nat.Prime b →
  a * b = p + 2 → a ^ 5 ≤ p + 2 → p + 2 ≤ a ^ 6 →
  Odd p ∧ Odd a ∧ Odd b ∧ 3 ≤ p ∧ 3 ≤ a ∧ 3 ≤ b ∧
  (p + 2).primeFactorsList.length = 2 ∧
  ArithmeticFunction.cardFactors (p + 2) = 2 ∧
  Nat.Coprime p (p + 2) ∧ Nat.Coprime a p ∧ Nat.Coprime b p ∧
  ¬ Nat.Prime (p + 2)) := by
  intro p a b hp ha hb hab h5 h6
  have ha2 : 2 ≤ a := ha.two_le
  have hb2 : 2 ≤ b := hb.two_le
  have hp2 : 2 ≤ p := hp.two_le
  have hge : 32 ≤ p + 2 := by
    calc 32 = 2 ^ 5 := by norm_num
    _ ≤ a ^ 5 := Nat.pow_le_pow_left ha2 5
    _ ≤ p + 2 := h5
  have hp3 : 3 ≤ p := by omega
  have hodd_p : Odd p := hp.odd_of_ne_two (by omega)
  have hodd_p2 : Odd (p + 2) := hodd_p.add_even (by decide)
  have hodd_ab : Odd (a * b) := hab ▸ hodd_p2
  obtain ⟨hodd_a, hodd_b⟩ := Nat.odd_mul.mp hodd_ab
  have ha3 : 3 ≤ a := by
    obtain ⟨k, hk⟩ := hodd_a
    omega
  have hb3 : 3 ≤ b := by
    obtain ⟨k, hk⟩ := hodd_b
    omega
  have hcard : ArithmeticFunction.cardFactors (p + 2) = 2 := by
    rw [← hab, ArithmeticFunction.cardFactors_mul ha.ne_zero hb.ne_zero,
      ArithmeticFunction.cardFactors_apply_prime ha,
      ArithmeticFunction.cardFactors_apply_prime hb]
  have hlen : (p + 2).primeFactorsList.length = 2 := by
    rw [← ArithmeticFunction.cardFactors_apply]
    exact hcard
  have hcop_p : Nat.Coprime p (p + 2) := by
    rw [hp.coprime_iff_not_dvd]
    intro hdvd
    obtain ⟨k, hk⟩ := hdvd
    rcases k with _ | _ | k
    · simp at hk
    · simp at hk
    · have hle : p * 2 ≤ p * (k + 2) :=
        Nat.mul_le_mul_left p (show 2 ≤ k + 2 by omega)
      have h2p : p * 2 = 2 * p := by ring
      nlinarith [hk, hle, h2p, hp3]
  have hap : a ≠ p := by
    intro h
    subst h
    nlinarith [hab, hb2, hp3]
  have hbp : b ≠ p := by
    intro h
    subst h
    nlinarith [hab, ha2, hp3]
  have hcop_a : Nat.Coprime a p := (Nat.coprime_primes ha hp).mpr hap
  have hcop_b : Nat.Coprime b p := (Nat.coprime_primes hb hp).mpr hbp
  have hnotprime : ¬ Nat.Prime (p + 2) := by
    intro hpr
    have hdvd : a ∣ p + 2 := hab ▸ Dvd.intro b rfl
    rcases hpr.eq_one_or_self_of_dvd a hdvd with h1 | h1
    · omega
    · nlinarith [hab, hb2, ha3]
  exact ⟨hodd_p, hodd_a, hodd_b, hp3, ha3, hb3, hlen, hcard,
    hcop_p, hcop_a, hcop_b, hnotprime⟩

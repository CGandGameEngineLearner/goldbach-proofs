import Mathlib

theorem Conjectures.Goldbach.CentralSmallfactorQuotientCubeBound : (∀ N p q : ℕ, Even N → 32 ≤ N → Nat.Prime p →
  N ≤ 4 * p → 4 * p ≤ 3 * N → (N - p).minFac = q →
  Nat.Prime q → Nat.Prime ((N - p) / q) →
  N < q ^ 6 → q ^ 4 ≤ N →
  q < p ∧ ¬ q ∣ p ∧ ¬ q ∣ N ∧ Nat.Coprime q p ∧
  Odd q ∧ Odd ((N - p) / q) ∧
  (N - p).primeFactorsList.length = 2 ∧
  ArithmeticFunction.cardFactors (N - p) = 2 ∧
  q ^ 3 ≤ 4 * ((N - p) / q) ∧ (N - p) / q < q ^ 5 ∧
  (q = (N - p) / q ∨ Nat.Coprime q ((N - p) / q))) := by
  intro N p q hEven h32 hp hN4p h4p3N hmin hq hr hNq6 hq4N
  set r := (N - p) / q with hr_def
  have hp8 : 8 ≤ p := by omega
  have hpN : p ≤ N := by omega
  have hodd_p : Odd p := hp.odd_of_ne_two (by omega)
  have hodd_Np : Odd (N - p) := by
    obtain ⟨a, ha⟩ := hEven
    obtain ⟨b, hb⟩ := hodd_p
    exact ⟨a - b - 1, by omega⟩
  have hdvd : q ∣ N - p := by
    have h := Nat.minFac_dvd (N - p)
    rw [hmin] at h
    exact h
  have hqr : q * r = N - p := by
    rw [hr_def, mul_comm]
    exact Nat.div_mul_cancel hdvd
  have hodd_qr : Odd (q * r) := hqr.symm ▸ hodd_Np
  obtain ⟨hodd_q, hodd_r⟩ := Nat.odd_mul.mp hodd_qr
  have hq2 : 2 ≤ q := hq.two_le
  have hr2 : 2 ≤ r := hr.two_le
  have hqp : q < p := by
    by_contra hcon
    push_neg at hcon
    have hq8 : 8 ≤ q := by omega
    have hcube : 512 ≤ q ^ 3 := by
      calc 512 = 8 ^ 3 := by norm_num
      _ ≤ q ^ 3 := Nat.pow_le_pow_left hq8 3
    have hmul : 512 * q ≤ q ^ 3 * q := Nat.mul_le_mul_right q hcube
    have hpow : q ^ 3 * q = q ^ 4 := by ring
    omega
  have hnot_qp : ¬ q ∣ p := by
    intro hd
    rcases hp.eq_one_or_self_of_dvd q hd with h1 | h1
    · omega
    · omega
  have hnot_qN : ¬ q ∣ N := by
    intro hd
    obtain ⟨u, hu⟩ := hd
    obtain ⟨v, hv⟩ := hdvd
    apply hnot_qp
    exact ⟨u - v, by rw [Nat.mul_sub, ← hu, ← hv]; omega⟩
  have hcop_qp : Nat.Coprime q p :=
    (Nat.coprime_primes hq hp).mpr (ne_of_lt hqp)
  have hcard : ArithmeticFunction.cardFactors (N - p) = 2 := by
    rw [← hqr, ArithmeticFunction.cardFactors_mul hq.ne_zero hr.ne_zero,
      ArithmeticFunction.cardFactors_apply_prime hq,
      ArithmeticFunction.cardFactors_apply_prime hr]
  have hlen : (N - p).primeFactorsList.length = 2 := by
    rw [← ArithmeticFunction.cardFactors_apply]
    exact hcard
  have hcube_bound : q ^ 3 ≤ 4 * r := by
    have h1 : q ^ 4 ≤ 4 * (N - p) := by omega
    rw [← hqr] at h1
    have h2 : q * q ^ 3 ≤ q * (4 * r) := by
      have e1 : q * q ^ 3 = q ^ 4 := by ring
      have e2 : q * (4 * r) = 4 * (q * r) := by ring
      rw [e1, e2]
      exact h1
    exact Nat.le_of_mul_le_mul_left h2 (by omega)
  have hr_bound : r < q ^ 5 := by
    have h1 : q * r < q ^ 6 := by
      rw [hqr]
      omega
    have h2 : q * r < q * q ^ 5 := by
      have e1 : q * q ^ 5 = q ^ 6 := by ring
      rw [e1]
      exact h1
    exact Nat.lt_of_mul_lt_mul_left h2
  have hqr_or : q = r ∨ Nat.Coprime q r := by
    by_cases h : q = r
    · exact Or.inl h
    · exact Or.inr ((Nat.coprime_primes hq hr).mpr h)
  exact ⟨hqp, hnot_qp, hnot_qN, hcop_qp, hodd_q, hodd_r, hlen, hcard,
    hcube_bound, hr_bound, hqr_or⟩

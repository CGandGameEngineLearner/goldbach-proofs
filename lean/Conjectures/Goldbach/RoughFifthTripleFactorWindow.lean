import Mathlib

theorem Conjectures.Goldbach.RoughFifthTripleFactorWindow : (∀ n p : ℕ, 4 ≤ n → Even n → Nat.Prime p → n < 3 * p →
  3 * p < 2 * n → 1 < n - p → n < (n - p).minFac ^ 5 →
  Squarefree (n - p) → ArithmeticFunction.cardFactors (n - p) = 3 →
  Odd p ∧ Odd (n - p) ∧ n < 3 * (n - p) ∧ 3 * (n - p) < 2 * n ∧
  n - p < n ∧ Nat.Coprime p (n - p) ∧ Nat.Coprime p n ∧
  3 ≤ (n - p).minFac ∧ Nat.Prime (n - p).minFac ∧
  (n - p).minFac ∣ (n - p) ∧ ¬ (n - p).minFac ^ 2 ∣ (n - p) ∧
  (n - p).minFac ^ 3 ≤ n - p ∧ n - p < (n - p).minFac ^ 5 ∧
  ArithmeticFunction.cardFactors ((n - p) / (n - p).minFac) = 2 ∧
  Squarefree ((n - p) / (n - p).minFac) ∧
  Nat.Coprime (n - p).minFac ((n - p) / (n - p).minFac) ∧
  (n - p).minFac * ((n - p) / (n - p).minFac) = n - p) := by
  intro n p hn4 hneven hp hnp hpn hm1 hnmin hSF hcard
  set m := n - p with hmdef
  have hpn' : p < n := by omega
  have hnm : n = p + m := by omega
  have hm2 : 2 ≤ m := by omega
  have hpodd : Odd p := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · exfalso
      have hn_eq : n = 4 := by
        obtain ⟨r, hr⟩ := hneven
        omega
      have hm_eq : m = 2 := by omega
      rw [hm_eq] at hcard
      rw [ArithmeticFunction.cardFactors_apply_prime Nat.prime_two] at hcard
      omega
    · exact Nat.odd_iff.mpr hodd
  have hmodd : Odd m := by
    obtain ⟨r, hr⟩ := hneven
    obtain ⟨s, hs⟩ := hpodd
    refine ⟨r - s - 1, ?_⟩
    omega
  have hwin1 : n < 3 * m := by omega
  have hwin2 : 3 * m < 2 * n := by omega
  have hm_lt_n : m < n := by omega
  have hnot_dvd_pm : ¬ p ∣ m := by
    intro hdvd
    obtain ⟨t, ht⟩ := hdvd
    have ht1 : t = 1 := by
      have hp2 : 2 ≤ p := hp.two_le
      nlinarith [hm2, hnp, hpn, hnm]
    have hm_eq_p : m = p := by rw [ht, ht1, mul_one]
    rw [hm_eq_p, ArithmeticFunction.cardFactors_apply_prime hp] at hcard
    omega
  have hcop_pm : Nat.Coprime p m :=
    (Nat.Prime.coprime_iff_not_dvd hp).mpr hnot_dvd_pm
  have hcop_pn : Nat.Coprime p n := by
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro hdvd
    apply hnot_dvd_pm
    have h1 : p ∣ n - p := Nat.dvd_sub hdvd (dvd_refl p)
    exact h1
  set q := m.minFac with hqdef
  have hqprime : Nat.Prime q := Nat.minFac_prime (by omega)
  have hqdvd : q ∣ m := Nat.minFac_dvd m
  have hq3 : 3 ≤ q := by
    have hq2 : 2 ≤ q := hqprime.two_le
    have hqne2 : q ≠ 2 := by
      intro hq_eq
      rw [hq_eq] at hqdvd
      obtain ⟨r, hr⟩ := hmodd
      obtain ⟨t, ht⟩ := hqdvd
      omega
    omega
  have hnot_q2 : ¬ q ^ 2 ∣ m := by
    intro hdvd
    have hdvd' : q * q ∣ m := by
      have h : q ^ 2 = q * q := by ring
      rwa [h] at hdvd
    have hunit : IsUnit q := hSF q hdvd'
    rw [Nat.isUnit_iff] at hunit
    have hq2 : 2 ≤ q := hqprime.two_le
    omega
  have hlen : m.primeFactorsList.length = 3 := by
    rw [← ArithmeticFunction.cardFactors_apply]
    exact hcard
  have hprod : m.primeFactorsList.prod = m :=
    Nat.prod_primeFactorsList (by omega)
  obtain ⟨a, b, c, hlist⟩ := List.length_eq_three.mp hlen
  have hmem : ∀ x ∈ m.primeFactorsList, q ≤ x := by
    intro x hx
    have hxprime : Nat.Prime x := Nat.prime_of_mem_primeFactorsList hx
    have hxdvd : x ∣ m := Nat.dvd_of_mem_primeFactorsList hx
    exact Nat.minFac_le_of_dvd hxprime.two_le hxdvd
  have hqa : q ≤ a := hmem a (by rw [hlist]; simp)
  have hqb : q ≤ b := hmem b (by rw [hlist]; simp)
  have hqc : q ≤ c := hmem c (by rw [hlist]; simp)
  have hmabc : m = a * b * c := by
    rw [hlist] at hprod
    simp only [List.prod_cons, List.prod_nil, mul_one] at hprod
    rw [← hprod, mul_assoc]
  have hq3le : q ^ 3 ≤ m := by
    rw [hmabc]
    calc q ^ 3 = q * q * q := by ring
      _ ≤ a * b * c := by
        apply Nat.mul_le_mul _ hqc
        exact Nat.mul_le_mul hqa hqb
  have hmlt : m < q ^ 5 := by omega
  set t := m / q with htdef
  have hqtm : q * t = m := Nat.mul_div_cancel' hqdvd
  have ht_ne : t ≠ 0 := by
    intro ht0
    rw [ht0, mul_zero] at hqtm
    omega
  have hq_ne : q ≠ 0 := by omega
  have hcard_t : ArithmeticFunction.cardFactors t = 2 := by
    have hperm := Nat.perm_primeFactorsList_mul hq_ne ht_ne
    have hlen_mul : (q * t).primeFactorsList.length =
        q.primeFactorsList.length + t.primeFactorsList.length := by
      rw [hperm.length_eq]
      simp
    rw [hqtm] at hlen_mul
    rw [hlen] at hlen_mul
    have hqlen : q.primeFactorsList.length = 1 := by
      rw [← ArithmeticFunction.cardFactors_apply]
      exact ArithmeticFunction.cardFactors_apply_prime hqprime
    rw [hqlen] at hlen_mul
    rw [ArithmeticFunction.cardFactors_apply]
    omega
  have hSF_t : Squarefree t := by
    intro x hx
    apply hSF x
    exact dvd_trans hx ⟨q, by rw [← hqtm]; ring⟩
  have hcop_qt : Nat.Coprime q t := by
    rw [Nat.Prime.coprime_iff_not_dvd hqprime]
    intro hdvd
    apply hnot_q2
    obtain ⟨s, hs⟩ := hdvd
    refine ⟨s, ?_⟩
    rw [← hqtm, hs]
    ring
  exact ⟨hpodd, hmodd, hwin1, hwin2, hm_lt_n, hcop_pm, hcop_pn, hq3,
    hqprime, hqdvd, hnot_q2, hq3le, hmlt, hcard_t, hSF_t, hcop_qt, hqtm⟩

import Mathlib

theorem Conjectures.Goldbach.RedTriplesResidueCoprimeQuotient : (∀ n l u q r p : ℕ, 12 ≤ n → Even n → n < 3 * l → l ≤ p → p ≤ u →
  3 * u < 2 * n → 1 ≤ q → q ≤ n → r < q → Nat.Coprime r q →
  Nat.Coprime (n - r) q → Nat.Prime p → p % q = r →
  Squarefree (n - p) → ArithmeticFunction.cardFactors (n - p) = 3 →
  n < (n - p).minFac ^ 4 →
  Odd p ∧ Odd (n - p) ∧ n < 3 * (n - p) ∧ 3 * (n - p) < 2 * n ∧
  Nat.Coprime p q ∧ Nat.Coprime (n - p) q ∧
  (n - p) ≡ (n - r) [MOD q] ∧
  Nat.Coprime p (n - p) ∧ Nat.Coprime p n ∧
  3 ≤ (n - p).minFac ∧ Nat.Prime (n - p).minFac ∧
  Nat.Coprime (n - p).minFac q ∧
  (n - p).minFac ^ 3 ≤ n - p ∧ n - p < (n - p).minFac ^ 4 ∧
  ArithmeticFunction.cardFactors ((n - p) / (n - p).minFac) = 2 ∧
  Squarefree ((n - p) / (n - p).minFac) ∧
  Nat.Coprime (n - p).minFac ((n - p) / (n - p).minFac) ∧
  Nat.Coprime ((n - p) / (n - p).minFac) q ∧
  (n - p).minFac * ((n - p) / (n - p).minFac) = n - p) := by
  intro n l u q r p hn12 hneven hnl hlp hpu hu hq1 hqn hrq hcop_rq
    hcop_nrq hp hpmod hSF hcard hnmin
  set m := n - p with hmdef
  have hnp : n < 3 * p := by omega
  have hpn : 3 * p < 2 * n := by omega
  have hpgt : 4 < p := by omega
  have hplt : p < n := by omega
  have hnm : n = p + m := by omega
  have hmgt : 4 < m := by omega
  have hpodd : Odd p := by
    rcases hp.eq_two_or_odd with h2 | hodd
    · omega
    · exact Nat.odd_iff.mpr hodd
  have hmodd : Odd m := by
    obtain ⟨a, ha⟩ := hneven
    obtain ⟨b, hb⟩ := hpodd
    refine ⟨a - b - 1, ?_⟩
    omega
  have hwin1 : n < 3 * m := by omega
  have hwin2 : 3 * m < 2 * n := by omega
  have hcop_of_modeq : ∀ a b : ℕ, a % q = b % q → Nat.Coprime b q →
      Nat.Coprime a q := by
    intro a b hab hcop
    have hdvd_a : Nat.gcd a q ∣ a := Nat.gcd_dvd_left a q
    have hdvd_q : Nat.gcd a q ∣ q := Nat.gcd_dvd_right a q
    have hrem : Nat.gcd a q ∣ a % q := by
      have h1 : Nat.gcd a q ∣ q * (a / q) := dvd_mul_of_dvd_left hdvd_q _
      have h2 : a % q = a - q * (a / q) := by
        have h := Nat.div_add_mod a q
        omega
      rw [h2]
      exact Nat.dvd_sub hdvd_a h1
    have hdvd_b : Nat.gcd a q ∣ b := by
      have h1 : Nat.gcd a q ∣ q * (b / q) := dvd_mul_of_dvd_left hdvd_q _
      have h2 : b = q * (b / q) + b % q := by
        have h := Nat.div_add_mod b q
        omega
      rw [h2, ← hab]
      exact dvd_add h1 hrem
    have hdvd_gcd : Nat.gcd a q ∣ Nat.gcd b q := Nat.dvd_gcd hdvd_b hdvd_q
    rw [hcop] at hdvd_gcd
    exact Nat.dvd_one.mp hdvd_gcd
  have hcop_pq : Nat.Coprime p q := by
    apply hcop_of_modeq p r _ hcop_rq
    rw [hpmod, Nat.mod_eq_of_lt hrq]
  have hmodeq : m ≡ (n - r) [MOD q] := by
    have hrp : r ≤ p := by
      rw [← hpmod]
      exact Nat.mod_le p q
    have hdecomp : n - r = m + q * (p / q) := by
      have h := Nat.div_add_mod p q
      rw [hpmod] at h
      omega
    show m % q = (n - r) % q
    rw [hdecomp, Nat.add_mul_mod_self_left]
  have hcop_mq : Nat.Coprime m q := hcop_of_modeq m (n - r) hmodeq hcop_nrq
  have hnot_dvd_pm : ¬ p ∣ m := by
    intro hdvd
    obtain ⟨t, ht⟩ := hdvd
    have ht1 : t = 1 := by
      have hp2 : 2 ≤ p := hp.two_le
      nlinarith [hmgt, hnp, hpn, hnm]
    have hm_eq_p : m = p := by rw [ht, ht1, mul_one]
    rw [hm_eq_p, ArithmeticFunction.cardFactors_apply_prime hp] at hcard
    omega
  have hcop_pm : Nat.Coprime p m :=
    (Nat.Prime.coprime_iff_not_dvd hp).mpr hnot_dvd_pm
  have hcop_pn : Nat.Coprime p n := by
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro hdvd
    apply hnot_dvd_pm
    exact Nat.dvd_sub hdvd (dvd_refl p)
  set f := m.minFac with hfdef
  have hfprime : Nat.Prime f := Nat.minFac_prime (by omega)
  have hfdvd : f ∣ m := Nat.minFac_dvd m
  have hf3 : 3 ≤ f := by
    have hf2 : 2 ≤ f := hfprime.two_le
    have hfne2 : f ≠ 2 := by
      intro hf_eq
      rw [hf_eq] at hfdvd
      obtain ⟨a, ha⟩ := hmodd
      obtain ⟨t, ht⟩ := hfdvd
      omega
    omega
  have hcop_fq : Nat.Coprime f q := hcop_mq.coprime_dvd_left hfdvd
  have hnot_f2 : ¬ f ^ 2 ∣ m := by
    intro hdvd
    have hdvd' : f * f ∣ m := by
      have h : f ^ 2 = f * f := by ring
      rwa [h] at hdvd
    have hunit : IsUnit f := hSF f hdvd'
    rw [Nat.isUnit_iff] at hunit
    have hf2 : 2 ≤ f := hfprime.two_le
    omega
  have hlen : m.primeFactorsList.length = 3 := by
    rw [← ArithmeticFunction.cardFactors_apply]
    exact hcard
  have hprod : m.primeFactorsList.prod = m :=
    Nat.prod_primeFactorsList (by omega)
  obtain ⟨a, b, c, hlist⟩ := List.length_eq_three.mp hlen
  have hmem : ∀ x ∈ m.primeFactorsList, f ≤ x := by
    intro x hx
    have hxprime : Nat.Prime x := Nat.prime_of_mem_primeFactorsList hx
    have hxdvd : x ∣ m := Nat.dvd_of_mem_primeFactorsList hx
    exact Nat.minFac_le_of_dvd hxprime.two_le hxdvd
  have hfa : f ≤ a := hmem a (by rw [hlist]; simp)
  have hfb : f ≤ b := hmem b (by rw [hlist]; simp)
  have hfc : f ≤ c := hmem c (by rw [hlist]; simp)
  have hmabc : m = a * b * c := by
    rw [hlist] at hprod
    simp only [List.prod_cons, List.prod_nil, mul_one] at hprod
    rw [← hprod, mul_assoc]
  have hf3le : f ^ 3 ≤ m := by
    rw [hmabc]
    calc f ^ 3 = f * f * f := by ring
      _ ≤ a * b * c := by
        apply Nat.mul_le_mul _ hfc
        exact Nat.mul_le_mul hfa hfb
  have hmlt : m < f ^ 4 := by omega
  set t := m / f with htdef
  have hftm : f * t = m := Nat.mul_div_cancel' hfdvd
  have ht_ne : t ≠ 0 := by
    intro ht0
    rw [ht0, mul_zero] at hftm
    omega
  have hf_ne : f ≠ 0 := by omega
  have hcard_t : ArithmeticFunction.cardFactors t = 2 := by
    have hperm := Nat.perm_primeFactorsList_mul hf_ne ht_ne
    have hlen_mul : (f * t).primeFactorsList.length =
        f.primeFactorsList.length + t.primeFactorsList.length := by
      rw [hperm.length_eq]
      simp
    rw [hftm] at hlen_mul
    rw [hlen] at hlen_mul
    have hflen : f.primeFactorsList.length = 1 := by
      rw [← ArithmeticFunction.cardFactors_apply]
      exact ArithmeticFunction.cardFactors_apply_prime hfprime
    rw [hflen] at hlen_mul
    rw [ArithmeticFunction.cardFactors_apply]
    omega
  have hSF_t : Squarefree t := by
    intro x hx
    apply hSF x
    exact dvd_trans hx ⟨f, by rw [← hftm]; ring⟩
  have hcop_ft : Nat.Coprime f t := by
    rw [Nat.Prime.coprime_iff_not_dvd hfprime]
    intro hdvd
    apply hnot_f2
    obtain ⟨s, hs⟩ := hdvd
    refine ⟨s, ?_⟩
    rw [← hftm, hs]
    ring
  have htdvd : t ∣ m := ⟨f, by rw [← hftm]; ring⟩
  have hcop_tq : Nat.Coprime t q := hcop_mq.coprime_dvd_left htdvd
  exact ⟨hpodd, hmodd, hwin1, hwin2, hcop_pq, hcop_mq, hmodeq, hcop_pm,
    hcop_pn, hf3, hfprime, hcop_fq, hf3le, hmlt, hcard_t, hSF_t, hcop_ft,
    hcop_tq, hftm⟩

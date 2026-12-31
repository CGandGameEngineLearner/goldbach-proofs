import Mathlib

theorem Conjectures.Goldbach.RoughBandQuotientCardfactorsLock : (∀ n u p : ℕ,
  4096 ≤ n → Even n → (n + 2) / 3 ≤ u → u ≤ (2 * n) / 3 →
  Nat.Coprime u n → Nat.Prime p → (u * (n - u)).minFac = p →
  n < p ^ 3 → p ^ 8 ≤ n ^ 3 →
  p ^ 2 < n ∧ p < n ∧ Odd p ∧ ¬ p ∣ n ∧
  4 * ((u * (n - u)) / p) < p ^ 5 ∧
  p * ((u * (n - u)) / p) = u * (n - u) ∧
  ArithmeticFunction.cardFactors (u * (n - u)) ≤ 5 ∧
  1 ≤ ArithmeticFunction.cardFactors (u * (n - u)) ∧
  (∀ t : ℕ, Nat.Prime t → t ∣ u * (n - u) → p ≤ t ∧ Odd t) ∧
  u + (n - u) = n ∧ n ≤ 3 * u ∧ n ≤ 3 * (n - u)) := by
  intro n u p hn hneven hu1 hu2 hcop hp hmin hnlt hp8
  have hp2 : 2 ≤ p := hp.two_le
  have hu_le : u ≤ n := by omega
  have hsum : u + (n - u) = n := by omega
  have hn3u : n ≤ 3 * u := by omega
  have hn3v : n ≤ 3 * (n - u) := by omega
  set m := u * (n - u) with hmdef
  have hm1 : 1 < m := by
    have h1 : 2 ≤ u := by omega
    have h2 : 2 ≤ n - u := by omega
    calc 1 < 2 * 2 := by norm_num
      _ ≤ u * (n - u) := Nat.mul_le_mul h1 h2
  have h2n : 2 ∣ n := hneven.two_dvd
  have huodd : Odd u := by
    rcases Nat.even_or_odd u with h | h
    · exfalso
      have hone : 2 = 1 := Nat.eq_one_of_dvd_coprimes hcop h.two_dvd h2n
      omega
    · exact h
  have hvodd : Odd (n - u) := by
    obtain ⟨a, ha⟩ := hneven
    obtain ⟨b, hb⟩ := huodd
    refine ⟨a - b - 1, ?_⟩
    omega
  have hmodd : Odd m := huodd.mul hvodd
  have hpdvd : p ∣ m := by
    have h := Nat.minFac_dvd m
    rwa [hmin] at h
  have hpodd : Odd p := by
    apply hp.odd_of_ne_two
    intro hpeq
    rw [hpeq] at hpdvd
    obtain ⟨a, ha⟩ := hmodd
    obtain ⟨b, hb⟩ := hpdvd
    omega
  have hnotpn : ¬ p ∣ n := by
    intro hpn
    rcases (hp.dvd_mul.mp hpdvd) with hpu | hpv
    · have hone : p = 1 := Nat.eq_one_of_dvd_coprimes hcop hpu hpn
      omega
    · have hpu : p ∣ u := by
        have h1 : p ∣ n - (n - u) := Nat.dvd_sub hpn hpv
        have h2 : n - (n - u) = u := by omega
        rwa [h2] at h1
      have hone : p = 1 := Nat.eq_one_of_dvd_coprimes hcop hpu hpn
      omega
  have hp2n : p ^ 2 < n := by
    by_contra hcon
    push_neg at hcon
    have hn3 : n ^ 3 ≤ p ^ 6 := by
      calc n ^ 3 ≤ (p ^ 2) ^ 3 := Nat.pow_le_pow_left hcon 3
        _ = p ^ 6 := by ring
    have hp6pos : 0 < p ^ 6 := by positivity
    have h4 : 4 * p ^ 6 ≤ p ^ 8 := by
      calc 4 * p ^ 6 ≤ p ^ 2 * p ^ 6 :=
            Nat.mul_le_mul_right (p ^ 6) (by nlinarith [hp2])
        _ = p ^ 8 := by ring
    omega
  have hpn_lt : p < n := by
    have hle : p ≤ p ^ 2 := by
      calc p = p * 1 := by ring
        _ ≤ p * p := Nat.mul_le_mul_left p (by omega : 1 ≤ p)
        _ = p ^ 2 := by ring
    omega
  have hprod4 : 4 * m ≤ n ^ 2 := by
    rw [hmdef]
    zify [hu_le]
    nlinarith [sq_nonneg ((n : ℤ) - 2 * u)]
  have h4m_lt : 4 * m < p ^ 6 := by
    apply lt_of_le_of_lt hprod4
    calc n ^ 2 < (p ^ 3) ^ 2 :=
          pow_lt_pow_left₀ hnlt (Nat.zero_le n) (by norm_num)
      _ = p ^ 6 := by ring
  have hquot_eq : p * (m / p) = m := Nat.mul_div_cancel' hpdvd
  have hquot_lt : 4 * (m / p) < p ^ 5 := by
    by_contra hcon
    push_neg at hcon
    have hmul := Nat.mul_le_mul_left p hcon
    have e1 : p * p ^ 5 = p ^ 6 := by ring
    have e2 : p * (4 * (m / p)) = 4 * m := by
      calc p * (4 * (m / p)) = 4 * (p * (m / p)) := by ring
        _ = 4 * m := by rw [hquot_eq]
    omega
  set k := ArithmeticFunction.cardFactors m with hkdef
  have hcard_pos : 1 ≤ k :=
    ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr hm1
  have hkey : ∀ l : List ℕ, (∀ x ∈ l, p ≤ x) → p ^ l.length ≤ l.prod := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a l ih =>
      intro h
      have ha : p ≤ a := h a (by simp)
      have hl : p ^ l.length ≤ l.prod :=
        ih (fun x hx => h x (List.mem_cons_of_mem a hx))
      simp only [List.length_cons, List.prod_cons, pow_succ']
      exact Nat.mul_le_mul ha hl
  have hle_prod : p ^ k ≤ m := by
    have hlen : k = m.primeFactorsList.length :=
      ArithmeticFunction.cardFactors_apply
    rw [hlen]
    have h := hkey m.primeFactorsList (fun x hx => by
      have hxp : Nat.Prime x := Nat.prime_of_mem_primeFactorsList hx
      have hxd : x ∣ m := Nat.dvd_of_mem_primeFactorsList hx
      have hle := Nat.minFac_le_of_dvd hxp.two_le hxd
      rwa [hmin] at hle)
    rwa [Nat.prod_primeFactorsList (by omega : m ≠ 0)] at h
  have hcard_le : k ≤ 5 := by
    by_contra hcon
    push_neg at hcon
    have h6 : p ^ 6 ≤ p ^ k := pow_le_pow_right₀ (by omega) (by omega)
    have hm_lt : m < p ^ 6 := by omega
    omega
  have ht_all : ∀ t : ℕ, Nat.Prime t → t ∣ m → p ≤ t ∧ Odd t := by
    intro t ht htdvd
    constructor
    · have hle := Nat.minFac_le_of_dvd ht.two_le htdvd
      rwa [hmin] at hle
    · apply ht.odd_of_ne_two
      intro hteq
      rw [hteq] at htdvd
      obtain ⟨a, ha⟩ := hmodd
      obtain ⟨b, hb⟩ := htdvd
      omega
  exact ⟨hp2n, hpn_lt, hpodd, hnotpn, hquot_lt, hquot_eq, hcard_le,
    hcard_pos, ht_all, hsum, hn3u, hn3v⟩

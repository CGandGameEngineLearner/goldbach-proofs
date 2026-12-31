import Mathlib

theorem Conjectures.Goldbach.BlueFareyMidLateCardfactorsCap : (∀ n u p a b : ℕ, 64 ≤ n → Even n → (n + 2) / 3 ≤ u → u ≤ (2 * n) / 3 →
  Nat.Coprime u n → (u * (n - u)).minFac = p → Nat.Prime p →
  a < p → p ≤ b → n ^ 3 < (a + 1) ^ 8 → b ^ 16 ≤ n ^ 7 →
  Odd u ∧ Odd (n - u) ∧ Nat.Coprime u (n - u) ∧ ¬ p ∣ n ∧
  ((p ∣ u ∧ ¬ p ∣ n - u) ∨ (p ∣ n - u ∧ ¬ p ∣ u)) ∧
  p ≤ u.minFac ∧ p ≤ (n - u).minFac ∧
  ArithmeticFunction.cardFactors u ≤ 2 ∧
  ArithmeticFunction.cardFactors (n - u) ≤ 2 ∧
  ArithmeticFunction.cardFactors (u * (n - u)) ≤ 4 ∧
  (Nat.Prime u ∨ ∃ r s : ℕ, Nat.Prime r ∧ Nat.Prime s ∧ u = r * s) ∧
  (Nat.Prime (n - u) ∨
    ∃ r s : ℕ, Nat.Prime r ∧ Nat.Prime s ∧ n - u = r * s) ∧
  (u / u.minFac = 1 ∨ Nat.Prime (u / u.minFac)) ∧
  ((n - u) / (n - u).minFac = 1 ∨
    Nat.Prime ((n - u) / (n - u).minFac)) ∧
  p ^ 3 > n ∧ p ^ 16 ≤ n ^ 7) := by
  intro n u p a b hn hEven hlo hhi hcop hmin hp hap hpb hpow1 hpow2
  have hu_le : u ≤ n := by omega
  have hu1 : 1 < u := by omega
  have hv1 : 1 < n - u := by omega
  have hu_lt : u < n := by omega
  have hv_lt : n - u < n := by omega
  have hsum : u + (n - u) = n := Nat.add_sub_cancel' hu_le
  have hg : Nat.gcd u n = 1 := hcop
  have h2n : 2 ∣ n := hEven.two_dvd
  have h2u : ¬ 2 ∣ u := by
    intro h
    have hd : 2 ∣ Nat.gcd u n := Nat.dvd_gcd h h2n
    rw [hg] at hd
    have h1 := Nat.dvd_one.mp hd
    omega
  have hodd_u : Odd u := by
    rw [Nat.odd_iff]
    omega
  have hodd_v : Odd (n - u) := by
    obtain ⟨r, hr⟩ := hEven
    obtain ⟨s, hs⟩ := hodd_u
    exact ⟨r - s - 1, by omega⟩
  have hcop_uv : Nat.Coprime u (n - u) := by
    have h1 := Nat.gcd_dvd_left u (n - u)
    have h2 := Nat.gcd_dvd_right u (n - u)
    have h3 : Nat.gcd u (n - u) ∣ n := by
      have h := dvd_add h1 h2
      rwa [hsum] at h
    have h4 : Nat.gcd u (n - u) ∣ Nat.gcd u n := Nat.dvd_gcd h1 h3
    rw [hg] at h4
    exact Nat.dvd_one.mp h4
  have hp_dvd : p ∣ u * (n - u) := by
    rw [← hmin]
    exact Nat.minFac_dvd _
  have hp_cases := hp.dvd_mul.mp hp_dvd
  have hp_not_n : ¬ p ∣ n := by
    intro hpn
    have hpu : p ∣ u := by
      rcases hp_cases with h | h
      · exact h
      · have hsub : p ∣ n - (n - u) := Nat.dvd_sub hpn h
        have heq : n - (n - u) = u := by omega
        rwa [heq] at hsub
    have hd : p ∣ Nat.gcd u n := Nat.dvd_gcd hpu hpn
    rw [hg] at hd
    have h1 := Nat.dvd_one.mp hd
    have h2 := hp.two_le
    omega
  have hp_one : (p ∣ u ∧ ¬ p ∣ n - u) ∨ (p ∣ n - u ∧ ¬ p ∣ u) := by
    rcases hp_cases with h | h
    · left
      refine ⟨h, fun hv => hp_not_n ?_⟩
      have hsumd := dvd_add h hv
      rwa [hsum] at hsumd
    · right
      refine ⟨h, fun hu => hp_not_n ?_⟩
      have hsumd := dvd_add hu h
      rwa [hsum] at hsumd
  have hp_le_u : p ≤ u.minFac := by
    have h := Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : u ≠ 1)).two_le
      (dvd_mul_of_dvd_left (Nat.minFac_dvd u) (n - u))
    rwa [hmin] at h
  have hp_le_v : p ≤ (n - u).minFac := by
    have h := Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : n - u ≠ 1)).two_le
      (dvd_mul_of_dvd_right (Nat.minFac_dvd (n - u)) u)
    rwa [hmin] at h
  have hp3 : n < p ^ 3 := by
    have h8 : n ^ 3 < p ^ 8 :=
      lt_of_lt_of_le hpow1 (Nat.pow_le_pow_left (by omega : a + 1 ≤ p) 8)
    by_contra hcon
    have hcon : p ^ 3 ≤ n := by omega
    have h9le : p ^ 9 ≤ n ^ 3 := by
      calc p ^ 9 = (p ^ 3) ^ 3 := by ring
        _ ≤ n ^ 3 := Nat.pow_le_pow_left hcon 3
    have h89 : p ^ 8 < p ^ 9 := by
      show p ^ 8 < p ^ (8 + 1)
      rw [pow_succ]
      have hmul : p ^ 8 * 2 ≤ p ^ 8 * p := Nat.mul_le_mul_left _ hp.two_le
      have hpos8 : 0 < p ^ 8 := pow_pos hp.pos 8
      calc p ^ 8 < p ^ 8 + p ^ 8 := Nat.lt_add_of_pos_right hpos8
        _ = p ^ 8 * 2 := by ring
        _ ≤ p ^ 8 * p := hmul
    omega
  have hp16 : p ^ 16 ≤ n ^ 7 := le_trans (Nat.pow_le_pow_left hpb 16) hpow2
  have hlist : ∀ l : List ℕ, (∀ r ∈ l, p ≤ r) → p ^ l.length ≤ l.prod := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons x xs ih =>
      intro h
      have hx : p ≤ x := h x (by simp)
      have hxs := ih (fun r hr => h r (List.mem_cons_of_mem x hr))
      rw [List.length_cons, List.prod_cons, pow_succ']
      exact Nat.mul_le_mul hx hxs
  have hcap : ∀ m : ℕ, 1 < m → m < n → p ≤ m.minFac →
      ArithmeticFunction.cardFactors m ≤ 2 := by
    intro m hm1 hmn hpm
    by_contra hcon
    have hcon : 2 < ArithmeticFunction.cardFactors m := by omega
    have hlen : 3 ≤ m.primeFactorsList.length := by
      rwa [ArithmeticFunction.cardFactors_apply] at hcon
    have hprod : m.primeFactorsList.prod = m :=
      Nat.prod_primeFactorsList (by omega)
    have hall : ∀ r ∈ m.primeFactorsList, p ≤ r := by
      intro r hr
      have hrp : Nat.Prime r := Nat.prime_of_mem_primeFactorsList hr
      have hrd : r ∣ m := ((Nat.mem_primeFactorsList (by omega : m ≠ 0)).mp hr).2
      exact le_trans hpm (Nat.minFac_le_of_dvd hrp.two_le hrd)
    have hle1 : p ^ 3 ≤ p ^ m.primeFactorsList.length :=
      Nat.pow_le_pow_right hp.pos hlen
    have hle2 := hlist _ hall
    omega
  have hcard_u := hcap u hu1 hu_lt hp_le_u
  have hcard_v := hcap (n - u) hv1 hv_lt hp_le_v
  have hcard_prod : ArithmeticFunction.cardFactors (u * (n - u)) ≤ 4 := by
    rw [ArithmeticFunction.cardFactors_mul (by omega) (by omega)]
    omega
  have hclass : ∀ m : ℕ, 1 < m → ArithmeticFunction.cardFactors m ≤ 2 →
      Nat.Prime m ∨ ∃ r s : ℕ, Nat.Prime r ∧ Nat.Prime s ∧ m = r * s := by
    intro m hm1 hm2
    have hpos : 0 < ArithmeticFunction.cardFactors m :=
      ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr hm1
    rcases (by omega : ArithmeticFunction.cardFactors m = 1 ∨
        ArithmeticFunction.cardFactors m = 2) with h | h
    · left
      exact ArithmeticFunction.cardFactors_eq_one_iff_prime.mp h
    · right
      have hlen : m.primeFactorsList.length = 2 := by
        rw [← ArithmeticFunction.cardFactors_apply]
        exact h
      obtain ⟨r, s, hl⟩ := List.length_eq_two.mp hlen
      have hrp : Nat.Prime r :=
        Nat.prime_of_mem_primeFactorsList (by rw [hl]; simp)
      have hsp : Nat.Prime s :=
        Nat.prime_of_mem_primeFactorsList (by rw [hl]; simp)
      have hprod := Nat.prod_primeFactorsList (show m ≠ 0 by omega)
      rw [hl] at hprod
      simp at hprod
      exact ⟨r, s, hrp, hsp, hprod.symm⟩
  have hquot : ∀ m : ℕ, 1 < m → ArithmeticFunction.cardFactors m ≤ 2 →
      m / m.minFac = 1 ∨ Nat.Prime (m / m.minFac) := by
    intro m hm1 hm2
    have hq : Nat.Prime m.minFac := Nat.minFac_prime (by omega)
    obtain ⟨t, ht⟩ := Nat.minFac_dvd m
    have ht0 : t ≠ 0 := by
      rintro rfl
      simp at ht
      omega
    have hdiv : m / m.minFac = t := by
      have hcancel := Nat.mul_div_cancel_left t hq.pos
      rwa [← ht] at hcancel
    have hcard : ArithmeticFunction.cardFactors m =
        1 + ArithmeticFunction.cardFactors t := by
      rw [ht, ArithmeticFunction.cardFactors_mul hq.ne_zero ht0,
        ArithmeticFunction.cardFactors_apply_prime hq]
    rcases eq_or_ne t 1 with rfl | ht1
    · left
      exact hdiv
    · right
      rw [hdiv]
      have htgt : 1 < t := by omega
      have hpos : 0 < ArithmeticFunction.cardFactors t :=
        ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr htgt
      have hone : ArithmeticFunction.cardFactors t = 1 := by omega
      exact ArithmeticFunction.cardFactors_eq_one_iff_prime.mp hone
  exact ⟨hodd_u, hodd_v, hcop_uv, hp_not_n, hp_one, hp_le_u, hp_le_v,
    hcard_u, hcard_v, hcard_prod, hclass u hu1 hcard_u,
    hclass (n - u) hv1 hcard_v, hquot u hu1 hcard_u,
    hquot (n - u) hv1 hcard_v, hp3, hp16⟩

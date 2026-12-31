import Mathlib

theorem Conjectures.Goldbach.NearSqrtCentralHitSideQuotient : (∀ n u p a b : ℕ,
  64 ≤ n → Even n → (n + 2) / 3 ≤ u → u ≤ (2 * n) / 3 →
  Nat.Coprime u n → (u * (n - u)).minFac = p → Nat.Prime p →
  a < p → p ≤ b → a ^ 16 ≤ n ^ 7 → b ^ 2 ≤ n →
  n ≤ 3 * u ∧ 3 * u ≤ 2 * n ∧ n ≤ 3 * (n - u) ∧ 3 * (n - u) ≤ 2 * n ∧
  u + (n - u) = n ∧ Nat.Coprime u (n - u) ∧ Nat.Coprime (n - u) n ∧
  ((p ∣ u ∧ ¬ p ∣ n - u ∧ p ^ 2 ≤ u) ∨
    (¬ p ∣ u ∧ p ∣ n - u ∧ p ^ 2 ≤ n - u)) ∧
  ¬ p ∣ n ∧ p < u ∧ p < n - u ∧ p ^ 2 ≤ n ∧ a ^ 16 < p ^ 16 ∧
  (∀ t : ℕ, Nat.Prime t → t ∣ u → p ≤ t) ∧
  (∀ t : ℕ, Nat.Prime t → t ∣ n - u → p ≤ t) ∧
  (∀ t : ℕ, Nat.Prime t → t ∣ u * (n - u) → p ≤ t)) := by

  intro n u p a b hn hEven hlo hhi hcop hmin hp hap hpb ha16 hb2
  have hu_le : u ≤ n := by omega
  have hsum : u + (n - u) = n := Nat.add_sub_cancel' hu_le
  have hb1 : n ≤ 3 * u := by omega
  have hb2' : 3 * u ≤ 2 * n := by omega
  have hb3 : n ≤ 3 * (n - u) := by omega
  have hb4 : 3 * (n - u) ≤ 2 * n := by omega
  have hg : Nat.gcd u n = 1 := hcop
  have hcop_uv : Nat.Coprime u (n - u) := by
    have h1 := Nat.gcd_dvd_left u (n - u)
    have h2 := Nat.gcd_dvd_right u (n - u)
    have h3 : Nat.gcd u (n - u) ∣ n := by
      have h := dvd_add h1 h2
      rwa [hsum] at h
    have h4 : Nat.gcd u (n - u) ∣ Nat.gcd u n := Nat.dvd_gcd h1 h3
    rw [hg] at h4
    exact Nat.dvd_one.mp h4
  have hcop_vn : Nat.Coprime (n - u) n := by
    have h1 := Nat.gcd_dvd_left (n - u) n
    have h2 := Nat.gcd_dvd_right (n - u) n
    have h3 : Nat.gcd (n - u) n ∣ u := by
      have h := Nat.dvd_sub h2 h1
      have heq : n - (n - u) = u := by omega
      rwa [heq] at h
    have h4 : Nat.gcd (n - u) n ∣ Nat.gcd u n := Nat.dvd_gcd h3 h2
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
  have hp2n : p ^ 2 ≤ n := by
    calc p ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (Nat.zero_le p) hpb 2
    _ ≤ n := hb2
  have hp_lt_u : p < u := by
    by_contra h
    push_neg at h
    have h1 : p * p ≤ p * 3 := by
      calc p * p = p ^ 2 := (pow_two p).symm
      _ ≤ n := hp2n
      _ ≤ 3 * u := hb1
      _ ≤ 3 * p := Nat.mul_le_mul_left 3 h
      _ = p * 3 := Nat.mul_comm 3 p
    have hp3 : p ≤ 3 := Nat.le_of_mul_le_mul_left h1 hp.pos
    omega
  have hp_lt_v : p < n - u := by
    by_contra h
    push_neg at h
    have h1 : p * p ≤ p * 3 := by
      calc p * p = p ^ 2 := (pow_two p).symm
      _ ≤ n := hp2n
      _ ≤ 3 * (n - u) := hb3
      _ ≤ 3 * p := Nat.mul_le_mul_left 3 h
      _ = p * 3 := Nat.mul_comm 3 p
    have hp3 : p ≤ 3 := Nat.le_of_mul_le_mul_left h1 hp.pos
    omega
  have hfac_prod : ∀ t : ℕ, Nat.Prime t → t ∣ u * (n - u) → p ≤ t := by
    intro t ht htd
    have h := Nat.minFac_le_of_dvd ht.two_le htd
    rwa [hmin] at h
  have hfac_u : ∀ t : ℕ, Nat.Prime t → t ∣ u → p ≤ t := by
    intro t ht htd
    exact hfac_prod t ht (dvd_mul_of_dvd_left htd (n - u))
  have hfac_v : ∀ t : ℕ, Nat.Prime t → t ∣ n - u → p ≤ t := by
    intro t ht htd
    exact hfac_prod t ht (dvd_mul_of_dvd_right htd u)
  have hside_u : p ∣ u → p ^ 2 ≤ u := by
    intro hd
    obtain ⟨q, hq⟩ := hd
    have hq1 : 1 < q := by
      by_contra h
      push_neg at h
      interval_cases q <;> simp_all
    have htprime : Nat.Prime q.minFac := Nat.minFac_prime (by omega)
    have ht_dvd_u : q.minFac ∣ u := by
      rw [hq]
      exact dvd_mul_of_dvd_right (Nat.minFac_dvd q) p
    have hple : p ≤ q := le_trans (hfac_u q.minFac htprime ht_dvd_u)
      (Nat.le_of_dvd (by omega) (Nat.minFac_dvd q))
    calc p ^ 2 = p * p := pow_two p
    _ ≤ p * q := Nat.mul_le_mul_left p hple
    _ = u := hq.symm
  have hside_v : p ∣ n - u → p ^ 2 ≤ n - u := by
    intro hd
    obtain ⟨q, hq⟩ := hd
    have hq1 : 1 < q := by
      by_contra h
      push_neg at h
      interval_cases q <;> simp_all
    have htprime : Nat.Prime q.minFac := Nat.minFac_prime (by omega)
    have ht_dvd_v : q.minFac ∣ n - u := by
      rw [hq]
      exact dvd_mul_of_dvd_right (Nat.minFac_dvd q) p
    have hple : p ≤ q := le_trans (hfac_v q.minFac htprime ht_dvd_v)
      (Nat.le_of_dvd (by omega) (Nat.minFac_dvd q))
    calc p ^ 2 = p * p := pow_two p
    _ ≤ p * q := Nat.mul_le_mul_left p hple
    _ = n - u := hq.symm
  have hone : (p ∣ u ∧ ¬ p ∣ n - u ∧ p ^ 2 ≤ u) ∨
      (¬ p ∣ u ∧ p ∣ n - u ∧ p ^ 2 ≤ n - u) := by
    rcases hp_cases with h | h
    · left
      refine ⟨h, fun hv => hp_not_n ?_, hside_u h⟩
      have hsumd := dvd_add h hv
      rwa [hsum] at hsumd
    · right
      refine ⟨fun hu => hp_not_n ?_, h, hside_v h⟩
      have hsumd := dvd_add hu h
      rwa [hsum] at hsumd
  have ha16p : a ^ 16 < p ^ 16 :=
    pow_lt_pow_left₀ hap (Nat.zero_le a) (by norm_num)
  exact ⟨hb1, hb2', hb3, hb4, hsum, hcop_uv, hcop_vn, hone, hp_not_n,
    hp_lt_u, hp_lt_v, hp2n, ha16p, hfac_u, hfac_v, hfac_prod⟩

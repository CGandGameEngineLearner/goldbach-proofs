import Mathlib

theorem Conjectures.Goldbach.FareyMiddleHitSideExclusivity : (∀ n u p : ℕ,
  4096 ≤ n → Even n → (n + 2) / 3 ≤ u → u ≤ (2 * n) / 3 →
  Nat.Coprime u n → Nat.Prime p → (u * (n - u)).minFac = p → p ^ 3 ≤ n →
  Odd u ∧ Odd (n - u) ∧ Odd p ∧ Nat.Coprime u (n - u) ∧
  Nat.Coprime (n - u) n ∧ ¬ p ∣ n ∧
  (p ∣ u ∨ p ∣ n - u) ∧ ¬ (p ∣ u ∧ p ∣ n - u) ∧
  (p ∣ u → ¬ p ∣ n - u) ∧ (p ∣ n - u → ¬ p ∣ u) ∧
  (∀ t : ℕ, Nat.Prime t → t ∣ u → p ≤ t) ∧
  (∀ t : ℕ, Nat.Prime t → t ∣ n - u → p ≤ t) ∧
  u + (n - u) = n ∧ n ≤ 3 * u ∧ n ≤ 3 * (n - u) ∧
  p ≤ u ∧ p ≤ n - u ∧ p < n) := by
  intro n u p hn hEven hlo hhi hcop hp hmin hp3
  have hu_le : u ≤ n := by omega
  have hu_lt : u < n := by omega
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
  have hcop_vn : Nat.Coprime (n - u) n := by
    have h1 := Nat.gcd_dvd_left (n - u) n
    have h2 := Nat.gcd_dvd_right (n - u) n
    have h3 : Nat.gcd (n - u) n ∣ u := by
      have hsub : Nat.gcd (n - u) n ∣ n - (n - u) := Nat.dvd_sub h2 h1
      have heq : n - (n - u) = u := by omega
      rwa [heq] at hsub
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
  have hnot_both : ¬ (p ∣ u ∧ p ∣ n - u) := by
    rintro ⟨h1, h2⟩
    apply hp_not_n
    have h := dvd_add h1 h2
    rwa [hsum] at h
  have hodd_p : Odd p := by
    rcases hp.eq_two_or_odd with h | h
    · exfalso
      subst h
      rcases hp_cases with hd | hd
      · exact h2u hd
      · obtain ⟨s, hs⟩ := hodd_v
        obtain ⟨t, ht⟩ := hd
        omega
    · rw [Nat.odd_iff]
      exact h
  have hside_u : ∀ t : ℕ, Nat.Prime t → t ∣ u → p ≤ t := by
    intro t ht htd
    have h := Nat.minFac_le_of_dvd ht.two_le
      (dvd_mul_of_dvd_left htd (n - u))
    rwa [hmin] at h
  have hside_v : ∀ t : ℕ, Nat.Prime t → t ∣ n - u → p ≤ t := by
    intro t ht htd
    have h := Nat.minFac_le_of_dvd ht.two_le
      (dvd_mul_of_dvd_right htd u)
    rwa [hmin] at h
  have hn3u : n ≤ 3 * u := by omega
  have hn3v : n ≤ 3 * (n - u) := by omega
  have hple : ∀ m : ℕ, n ≤ 3 * m → p ≤ m := by
    intro m hm
    by_contra hcon
    have hlt : m < p := by omega
    have h1 : p ^ 3 < 3 * p := by omega
    have hp2 : 4 ≤ p ^ 2 := by
      have h := Nat.mul_le_mul hp.two_le hp.two_le
      calc (4 : ℕ) = 2 * 2 := by norm_num
        _ ≤ p * p := h
        _ = p ^ 2 := by ring
    have h2 : 3 * p < p ^ 3 := by
      calc 3 * p < 4 * p := by omega
        _ ≤ p ^ 2 * p := Nat.mul_le_mul_right p hp2
        _ = p ^ 3 := by ring
    omega
  have hp_le_u : p ≤ u := hple u hn3u
  have hp_le_v : p ≤ n - u := hple (n - u) hn3v
  exact ⟨hodd_u, hodd_v, hodd_p, hcop_uv, hcop_vn, hp_not_n, hp_cases,
    hnot_both, fun h1 h2 => hnot_both ⟨h1, h2⟩,
    fun h2 h1 => hnot_both ⟨h1, h2⟩, hside_u, hside_v, hsum, hn3u, hn3v,
    hp_le_u, hp_le_v, by omega⟩

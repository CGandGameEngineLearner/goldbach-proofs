import Mathlib

theorem Conjectures.Goldbach.RoughStripSquarefreeComplementFactorLock : (∀ N p s j : ℕ,
  4096 ≤ N → Even N → Nat.Prime p → N < 3 * p → 3 * p < 2 * N →
  Nat.Prime s → 2 ^ j ≤ s → s ≤ 2 ^ (j + 1) - 1 →
  N < s ^ 6 → s ^ 5 ≤ N → (N - p).minFac = s → Squarefree (N - p) →
  N < 3 * (N - p) ∧ 3 * (N - p) < 2 * N ∧ p + (N - p) = N ∧
  Odd p ∧ Odd (N - p) ∧ Odd s ∧ 5 ≤ s ∧ 3 * s < N ∧ s < p ∧ s < N - p ∧
  s ∣ N - p ∧ ¬ s ^ 2 ∣ N - p ∧ Nat.Coprime s ((N - p) / s) ∧
  s * ((N - p) / s) = N - p ∧
  ((N - p) / s = 1 ∨ s ≤ ((N - p) / s).minFac) ∧
  (∀ t : ℕ, Nat.Prime t → t ∣ N - p → s ≤ t) ∧
  ArithmeticFunction.cardFactors (N - p) ≤ 5 ∧
  1 ≤ ArithmeticFunction.cardFactors (N - p) ∧
  ArithmeticFunction.moebius (N - p) ≠ 0 ∧
  |ArithmeticFunction.moebius (N - p)| = 1 ∧
  p ≠ s ∧ ¬ s ∣ p ∧ Nat.Coprime s p ∧
  (p ∣ N - p → N - p = p) ∧
  (Nat.Coprime p (N - p) ∨ (N = 2 * p ∧ N - p = p))) := by
  intro N p s j hN hEven hp hN3 h3N hs hjlo hjhi hN6 hs5 hmin hsqf
  have hpN : p < N := by omega
  have hm3 : N < 3 * (N - p) := by omega
  have h3m : 3 * (N - p) < 2 * N := by omega
  have hpsum : p + (N - p) = N := by omega
  have hmgt : 1 < N - p := by omega
  have hpod : Odd p := hp.odd_of_ne_two (by omega)
  have hmod : Odd (N - p) := by
    obtain ⟨r, hr⟩ := hEven
    obtain ⟨k, hk⟩ := hpod
    exact ⟨r - k - 1, by omega⟩
  have hsge5 : 5 ≤ s := by
    by_contra h
    push_neg at h
    have hle : s ^ 6 ≤ 4 ^ 6 := pow_le_pow_left₀ (by omega) (by omega) 6
    norm_num at hle
    omega
  have hsod : Odd s := hs.odd_of_ne_two (by omega)
  have h3sN : 3 * s < N := by
    by_contra h
    push_neg at h
    have hs4 : 625 ≤ s ^ 4 := by
      calc (625 : ℕ) = 5 ^ 4 := by norm_num
        _ ≤ s ^ 4 := pow_le_pow_left₀ (by omega) hsge5 4
    have hmul : 625 * s ≤ s ^ 4 * s := Nat.mul_le_mul_right s hs4
    have hdecomp : s ^ 5 = s ^ 4 * s := by ring
    omega
  have hsp : s < p := by omega
  have hsm : s < N - p := by omega
  have hdvd : s ∣ N - p := by
    have h := Nat.minFac_dvd (N - p)
    rwa [hmin] at h
  have hnotsq : ¬ s ^ 2 ∣ N - p := by
    intro h
    rw [pow_two] at h
    have hu : IsUnit s := hsqf s h
    rw [Nat.isUnit_iff] at hu
    omega
  have hnotquot : ¬ s ∣ (N - p) / s := by
    intro hdquot
    obtain ⟨k, hk⟩ := hdquot
    apply hnotsq
    refine ⟨k, ?_⟩
    have h1 : s * ((N - p) / s) = N - p := Nat.mul_div_cancel' hdvd
    rw [hk] at h1
    calc N - p = s * (s * k) := h1.symm
      _ = s ^ 2 * k := by ring
  have hcopquot : Nat.Coprime s ((N - p) / s) :=
    (hs.coprime_iff_not_dvd).mpr hnotquot
  have hmuldiv : s * ((N - p) / s) = N - p := Nat.mul_div_cancel' hdvd
  have hquot : (N - p) / s = 1 ∨ s ≤ ((N - p) / s).minFac := by
    by_cases hq : (N - p) / s = 1
    · exact Or.inl hq
    · right
      have hqpos : 0 < (N - p) / s := Nat.div_pos hsm.le (by omega)
      have hqprime : Nat.Prime ((N - p) / s).minFac := Nat.minFac_prime hq
      have hqdvd : ((N - p) / s).minFac ∣ (N - p) / s := Nat.minFac_dvd _
      have hqdm : (N - p) / s ∣ N - p := ⟨s, by rw [mul_comm ((N - p) / s) s]; exact hmuldiv.symm⟩
      have hd : ((N - p) / s).minFac ∣ N - p := dvd_trans hqdvd hqdm
      have hle : (N - p).minFac ≤ ((N - p) / s).minFac :=
        Nat.minFac_le_of_dvd hqprime.two_le hd
      rwa [hmin] at hle
  have hminle : ∀ t : ℕ, Nat.Prime t → t ∣ N - p → s ≤ t := by
    intro t ht hd
    have hle : (N - p).minFac ≤ t := Nat.minFac_le_of_dvd ht.two_le hd
    rwa [hmin] at hle
  have hcard : ArithmeticFunction.cardFactors (N - p) ≤ 5 := by
    set k := ArithmeticFunction.cardFactors (N - p) with hkdef
    have hkey : ∀ l : List ℕ, (∀ x ∈ l, s ≤ x) → s ^ l.length ≤ l.prod := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a l ih =>
        intro h
        have ha : s ≤ a := h a (by simp)
        have hl : s ^ l.length ≤ l.prod :=
          ih (fun x hx => h x (List.mem_cons_of_mem a hx))
        simp only [List.length_cons, List.prod_cons, pow_succ']
        exact Nat.mul_le_mul ha hl
    have hle : s ^ k ≤ N - p := by
      have hlen : k = (N - p).primeFactorsList.length :=
        ArithmeticFunction.cardFactors_apply
      rw [hlen]
      have h := hkey (N - p).primeFactorsList (fun x hx => by
        have hxp : Nat.Prime x := Nat.prime_of_mem_primeFactorsList hx
        have hxd : x ∣ N - p := Nat.dvd_of_mem_primeFactorsList hx
        exact hminle x hxp hxd)
      rwa [Nat.prod_primeFactorsList (by omega : N - p ≠ 0)] at h
    have hlt6 : s ^ k < s ^ 6 := lt_of_le_of_lt (le_trans hle (by omega)) hN6
    by_contra h
    push_neg at h
    have h6k : s ^ 6 ≤ s ^ k := pow_le_pow_right₀ (by omega) h
    omega
  have hcardpos : 1 ≤ ArithmeticFunction.cardFactors (N - p) :=
    ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr hmgt
  have hmu : ArithmeticFunction.moebius (N - p) ≠ 0 :=
    ArithmeticFunction.moebius_ne_zero_iff_squarefree.mpr hsqf
  have hmabs : |ArithmeticFunction.moebius (N - p)| = 1 :=
    ArithmeticFunction.abs_moebius_eq_one_of_squarefree hsqf
  have hpne : p ≠ s := by omega
  have hnotsp : ¬ s ∣ p := by
    intro hd
    rcases hp.eq_one_or_self_of_dvd s hd with h1 | h1 <;> omega
  have hcopsp : Nat.Coprime s p := (Nat.coprime_primes hs hp).mpr (ne_of_lt hsp)
  have hpm : p ∣ N - p → N - p = p := by
    intro hd
    obtain ⟨k, hk⟩ := hd
    have hm2p : N - p < 2 * p := by omega
    have hkpos : 0 < k := by
      by_contra h0
      push_neg at h0
      interval_cases k
      simp at hk
      omega
    have hklt : k < 2 := by
      by_contra h
      push_neg at h
      have hle : p * 2 ≤ p * k := Nat.mul_le_mul_left p h
      omega
    have hk1 : k = 1 := by omega
    rw [hk1] at hk
    simpa using hk
  have hcoppm : Nat.Coprime p (N - p) ∨ (N = 2 * p ∧ N - p = p) := by
    by_cases hd : p ∣ N - p
    · right
      have h1 : N - p = p := hpm hd
      exact ⟨by omega, h1⟩
    · left
      exact (hp.coprime_iff_not_dvd).mpr hd
  exact ⟨hm3, h3m, hpsum, hpod, hmod, hsod, hsge5, h3sN, hsp, hsm, hdvd,
    hnotsq, hcopquot, hmuldiv, hquot, hminle, hcard, hcardpos, hmu, hmabs,
    hpne, hnotsp, hcopsp, hpm, hcoppm⟩

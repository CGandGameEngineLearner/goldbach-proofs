import Mathlib

theorem Conjectures.Goldbach.RoughMobiusStripPrimeOffTarget : (∀ N p s : ℕ, Even N → Nat.Prime p → N < 3 * p → 3 * p < 2 * N →
  1 < N - p → (N - p).minFac = s → Nat.Prime s →
  s ^ 5 ≤ N → N < s ^ 6 →
  s < p ∧ ¬ s ∣ p ∧ ¬ s ∣ N ∧ Nat.Coprime s p ∧ s ∣ N - p ∧
  ¬ N < (N - p).minFac ^ 5 ∧
  (ArithmeticFunction.moebius (N - p) ≠ 0 → ¬ s ∣ (N - p) / s) ∧
  ArithmeticFunction.cardFactors (N - p) ≤ 5) := by
  intro N p s _hEven hp hN3 h3N hgt hmin hs hs5 hN6
  have hp2 : 2 ≤ p := hp.two_le
  have hs2 : 2 ≤ s := hs.two_le
  have hpN : p < N := by omega
  have hdvd : s ∣ N - p := by
    have h := Nat.minFac_dvd (N - p)
    rwa [hmin] at h
  have hsp : s < p := by
    by_contra h
    push_neg at h
    have hp5 : p ^ 5 ≤ s ^ 5 := pow_le_pow_left₀ (by omega) h 5
    have hlt : p ^ 5 < 3 * p := lt_of_le_of_lt (le_trans hp5 hs5) hN3
    have h4 : 16 ≤ p ^ 4 := by
      calc (16 : ℕ) = 2 ^ 4 := by norm_num
        _ ≤ p ^ 4 := pow_le_pow_left₀ (by omega) hp2 4
    have hdecomp : p ^ 5 = p ^ 4 * p := by ring
    nlinarith [hlt, h4, hp2, hdecomp]
  have hcop : Nat.Coprime s p := (Nat.coprime_primes hs hp).mpr (ne_of_lt hsp)
  have hnotsp : ¬ s ∣ p := by
    intro hd
    rcases hp.eq_one_or_self_of_dvd s hd with h1 | h1 <;> omega
  have hnotN : ¬ s ∣ N := by
    intro hdN
    have hsub : s ∣ N - (N - p) := Nat.dvd_sub hdN hdvd
    have heq : N - (N - p) = p := by omega
    rw [heq] at hsub
    exact hnotsp hsub
  have hnotM : ¬ N < (N - p).minFac ^ 5 := by
    rw [hmin]
    exact not_lt.mpr hs5
  have hmu : ArithmeticFunction.moebius (N - p) ≠ 0 → ¬ s ∣ (N - p) / s := by
    intro hmu0 hdquot
    obtain ⟨k, hk⟩ := hdquot
    have hsq : s ^ 2 ∣ N - p := by
      refine ⟨k, ?_⟩
      have h1 : s * ((N - p) / s) = N - p := Nat.mul_div_cancel' hdvd
      rw [hk] at h1
      calc N - p = s * (s * k) := h1.symm
        _ = s ^ 2 * k := by ring
    have hnsq : ¬ Squarefree (N - p) := by
      intro hsf
      have hss : s * s ∣ N - p := by
        have h2 : s * s = s ^ 2 := by ring
        rw [h2]
        exact hsq
      have hu : IsUnit s := hsf s hss
      rw [Nat.isUnit_iff] at hu
      omega
    exact hmu0 (ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq)
  have hcard : ArithmeticFunction.cardFactors (N - p) ≤ 5 := by
    set m := N - p with hmdef
    set k := ArithmeticFunction.cardFactors m with hkdef
    have hmN : m < N := by omega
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
    have hle : s ^ k ≤ m := by
      have hlen : k = m.primeFactorsList.length :=
        ArithmeticFunction.cardFactors_apply
      rw [hlen]
      have h := hkey m.primeFactorsList (fun x hx => by
        have hxp : Nat.Prime x := Nat.prime_of_mem_primeFactorsList hx
        have hxd : x ∣ m := Nat.dvd_of_mem_primeFactorsList hx
        have hminle : m.minFac ≤ x := Nat.minFac_le_of_dvd hxp.two_le hxd
        rwa [hmdef, hmin] at hminle)
      rwa [Nat.prod_primeFactorsList (by omega : m ≠ 0)] at h
    have hlt6 : s ^ k < s ^ 6 := lt_of_le_of_lt (le_trans hle (le_of_lt hmN)) hN6
    by_contra h
    push_neg at h
    have h6k : s ^ 6 ≤ s ^ k := pow_le_pow_right₀ (by omega) h
    omega
  exact ⟨hsp, hnotsp, hnotN, hcop, hdvd, hnotM, hmu, hcard⟩

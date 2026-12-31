import Mathlib

theorem Conjectures.Goldbach.MovingCutResidueDivisibilityBound : (∀ N q n : ℕ,
  4 ≤ N → Even N → 1 ≤ q → q < N → n < N → Nat.Coprime q N →
  N ^ 49 * q ^ 100 < (N - n) ^ 100 →
  Odd q ∧ q < N - n ∧ q ^ 100 < (N - n) ^ 100 ∧ q ^ 100 < N ^ 51 ∧
  N ^ 49 < (N - n) ^ 100 ∧ (N - n) ^ 100 ≤ N ^ 100 ∧
  0 < N - n ∧ N - n ≤ N ∧ (n % q = N % q ↔ q ∣ N - n) ∧
  1 ≤ Nat.totient q ∧ (q ∣ N - n → q = 1 ∨ ¬ Nat.Coprime q (N - n))) := by
  intro N q n hN hEven hq1 hqN hn hcop hlt
  have hN49 : 1 ≤ N ^ 49 := Nat.one_le_pow 49 N (by omega)
  have hq100 : 1 ≤ q ^ 100 := Nat.one_le_pow 100 q (by omega)
  have hqpow : q ^ 100 < (N - n) ^ 100 := by
    calc q ^ 100 = 1 * q ^ 100 := (one_mul _).symm
      _ ≤ N ^ 49 * q ^ 100 := Nat.mul_le_mul_right _ hN49
      _ < (N - n) ^ 100 := hlt
  have hN49lt : N ^ 49 < (N - n) ^ 100 := by
    calc N ^ 49 = N ^ 49 * 1 := (mul_one _).symm
      _ ≤ N ^ 49 * q ^ 100 := Nat.mul_le_mul_left _ hq100
      _ < (N - n) ^ 100 := hlt
  have hq_lt : q < N - n := by
    by_contra h
    push_neg at h
    exact absurd (Nat.pow_le_pow_left h 100) (not_le.mpr hqpow)
  have hm_pow : (N - n) ^ 100 ≤ N ^ 100 :=
    Nat.pow_le_pow_left (Nat.sub_le N n) 100
  have hq51 : q ^ 100 < N ^ 51 := by
    by_contra h
    push_neg at h
    have hsplit : N ^ 100 = N ^ 49 * N ^ 51 := by
      rw [← pow_add]
    have hle : N ^ 49 * N ^ 51 ≤ N ^ 49 * q ^ 100 :=
      Nat.mul_le_mul_left _ h
    omega
  have hq_odd : Odd q := by
    by_contra h
    rw [Nat.not_odd_iff_even] at h
    obtain ⟨r, hr⟩ := h
    obtain ⟨s, hs⟩ := hEven
    have h2q : 2 ∣ q := ⟨r, by omega⟩
    have h2N : 2 ∣ N := ⟨s, by omega⟩
    have h2g : 2 ∣ Nat.gcd q N := Nat.dvd_gcd h2q h2N
    rw [hcop] at h2g
    exact absurd (Nat.le_of_dvd (by norm_num) h2g) (by norm_num)
  have hmod : n % q = N % q ↔ q ∣ N - n := by
    have h := Nat.modEq_iff_dvd' (n := q) (a := n) (b := N) (le_of_lt hn)
    unfold Nat.ModEq at h
    exact h
  have htot : 1 ≤ Nat.totient q := Nat.totient_pos.mpr (by omega)
  have hlast : q ∣ N - n → q = 1 ∨ ¬ Nat.Coprime q (N - n) := by
    intro hd
    by_cases hq : q = 1
    · exact Or.inl hq
    · refine Or.inr ?_
      intro hcop2
      have hqg : q ∣ Nat.gcd q (N - n) := Nat.dvd_gcd (dvd_refl q) hd
      rw [hcop2] at hqg
      exact hq (Nat.dvd_one.mp hqg)
  exact ⟨hq_odd, hq_lt, hqpow, hq51, hN49lt, hm_pow, by omega,
    Nat.sub_le N n, hmod, htot, hlast⟩

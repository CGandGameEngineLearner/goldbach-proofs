import Mathlib

theorem Conjectures.ArxivProblems.EvenBandNineDvdChoose : (∀ r k : ℕ, r % 6 = 4 → 2 < k → k < 2 ^ r → Nat.Coprime k (2 ^ r + 2) → 9 ∣ Nat.choose (2 ^ r + 2) k) := by
  intro r k hr hk2 _hklt hcop
  obtain ⟨m, hm⟩ : ∃ m, r = 6 * m + 4 := ⟨r / 6, by omega⟩
  have hpow : ∀ m : ℕ, ∃ t : ℕ, 64 ^ m = 9 * t + 1 := by
    intro m
    induction m with
    | zero => exact ⟨0, by norm_num⟩
    | succ m ih =>
      obtain ⟨t, ht⟩ := ih
      exact ⟨64 * t + 7, by rw [pow_succ', ht]; ring⟩
  obtain ⟨t, ht⟩ := hpow m
  have h9n : 9 ∣ 2 ^ r + 2 := by
    refine ⟨16 * t + 2, ?_⟩
    have e : 2 ^ r = 16 * 64 ^ m := by
      rw [hm]
      rw [pow_add, pow_mul]
      norm_num
      ring
    rw [e, ht]
    ring
  have hcop9 : Nat.Coprime k 9 := hcop.coprime_dvd_right h9n
  have hid : k * Nat.choose (2 ^ r + 2) k =
      (2 ^ r + 2) * Nat.choose (2 ^ r + 1) (k - 1) := by
    have h := Nat.choose_mul (n := 2 ^ r + 2) (k := k) (s := 1) (by omega)
    simpa [Nat.choose_one_right, mul_comm] using h
  have h9dvd : 9 ∣ k * Nat.choose (2 ^ r + 2) k := by
    rw [hid]
    exact dvd_mul_of_dvd_left h9n _
  exact hcop9.symm.dvd_of_dvd_mul_left h9dvd

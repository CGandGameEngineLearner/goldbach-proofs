import Mathlib

theorem Conjectures.ArxivProblems.EvenBandTwentySevenDvdChoose : (∀ r k : ℕ, r % 18 = 10 → 2 < k → k < 2 ^ r → Nat.Coprime k (2 ^ r + 2) → 27 ∣ Nat.choose (2 ^ r + 2) k) := by
  intro r k hr hk2 _hklt hcop
  obtain ⟨m, hm⟩ : ∃ m, r = 18 * m + 10 := ⟨r / 18, by omega⟩
  have hpow : ∀ m : ℕ, ∃ t : ℕ, 262144 ^ m = 27 * t + 1 := by
    intro m
    induction m with
    | zero => exact ⟨0, by norm_num⟩
    | succ m ih =>
      obtain ⟨t, ht⟩ := ih
      exact ⟨262144 * t + 9709, by rw [pow_succ', ht]; ring⟩
  obtain ⟨t, ht⟩ := hpow m
  have h27n : 27 ∣ 2 ^ r + 2 := by
    refine ⟨1024 * t + 38, ?_⟩
    have e : 2 ^ r = 1024 * 262144 ^ m := by
      rw [hm]
      rw [pow_add, pow_mul]
      norm_num
      ring
    rw [e, ht]
    ring
  have hcop27 : Nat.Coprime k 27 := hcop.coprime_dvd_right h27n
  have hid : k * Nat.choose (2 ^ r + 2) k =
      (2 ^ r + 2) * Nat.choose (2 ^ r + 1) (k - 1) := by
    have h := Nat.choose_mul (n := 2 ^ r + 2) (k := k) (s := 1) (by omega)
    simpa [Nat.choose_one_right, mul_comm] using h
  have h27dvd : 27 ∣ k * Nat.choose (2 ^ r + 2) k := by
    rw [hid]
    exact dvd_mul_of_dvd_left h27n _
  exact hcop27.symm.dvd_of_dvd_mul_left h27dvd

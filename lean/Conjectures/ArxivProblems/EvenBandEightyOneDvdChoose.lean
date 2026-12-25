import Mathlib

theorem Conjectures.ArxivProblems.EvenBandEightyOneDvdChoose : (∀ r k : ℕ, r % 54 = 28 → 2 < k → k < 2 ^ r → Nat.Coprime k (2 ^ r + 2) → 81 ∣ Nat.choose (2 ^ r + 2) k) := by
  intro r k hr hk2 _hklt hcop
  obtain ⟨m, hm⟩ : ∃ m, r = 54 * m + 28 := ⟨r / 54, by omega⟩
  have hpow : ∀ m : ℕ, ∃ t : ℕ, 18014398509481984 ^ m = 81 * t + 1 := by
    intro m
    induction m with
    | zero => exact ⟨0, by norm_num⟩
    | succ m ih =>
      obtain ⟨t, ht⟩ := ih
      exact ⟨18014398509481984 * t + 222399981598543,
        by rw [pow_succ', ht]; ring⟩
  obtain ⟨t, ht⟩ := hpow m
  have h81n : 81 ∣ 2 ^ r + 2 := by
    refine ⟨268435456 * t + 3314018, ?_⟩
    have e : 2 ^ r = 268435456 * 18014398509481984 ^ m := by
      rw [hm, pow_add, pow_mul]
      norm_num
      ring
    rw [e, ht]
    ring
  have hcop81 : Nat.Coprime k 81 := hcop.coprime_dvd_right h81n
  have hid : k * Nat.choose (2 ^ r + 2) k =
      (2 ^ r + 2) * Nat.choose (2 ^ r + 1) (k - 1) := by
    have h := Nat.choose_mul (n := 2 ^ r + 2) (k := k) (s := 1) (by omega)
    simpa [Nat.choose_one_right, mul_comm] using h
  have h81dvd : 81 ∣ k * Nat.choose (2 ^ r + 2) k := by
    rw [hid]
    exact dvd_mul_of_dvd_left h81n _
  exact hcop81.symm.dvd_of_dvd_mul_left h81dvd

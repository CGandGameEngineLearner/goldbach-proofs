import Mathlib

theorem Conjectures.ArxivProblems.EvenBand14348907DvdChoose : (∀ r k : ℕ, r % 9565938 = 4782970 → 2 < k → k < 2 ^ r → Nat.Coprime k (2 ^ r + 2) → 14348907 ∣ Nat.choose (2 ^ r + 2) k) := by
  intro r k hr hk2 _hklt hcop
  obtain ⟨m, hm⟩ : ∃ m, r = 9565938 * m + 4782970 := ⟨r / 9565938, by omega⟩
  have h14348907n : 14348907 ∣ 2 ^ r + 2 := by
    have hcast : ((2 ^ r + 2 : ℕ) : ZMod 14348907) = 0 := by
      push_cast
      rw [hm, pow_add, pow_mul]
      have h1 : (2 : ZMod 14348907) ^ 9565938 = 1 := by decide
      have h2 : (2 : ZMod 14348907) ^ 4782970 = -2 := by decide
      rw [h1, h2]
      simp
    exact (ZMod.natCast_eq_zero_iff _ _).mp hcast
  have hcop14348907 : Nat.Coprime k 14348907 := hcop.coprime_dvd_right h14348907n
  have hid : k * Nat.choose (2 ^ r + 2) k =
      (2 ^ r + 2) * Nat.choose (2 ^ r + 1) (k - 1) := by
    have h := Nat.choose_mul (n := 2 ^ r + 2) (k := k) (s := 1) (by omega)
    simpa [Nat.choose_one_right, mul_comm] using h
  have h14348907dvd : 14348907 ∣ k * Nat.choose (2 ^ r + 2) k := by
    rw [hid]
    exact dvd_mul_of_dvd_left h14348907n _
  exact hcop14348907.symm.dvd_of_dvd_mul_left h14348907dvd

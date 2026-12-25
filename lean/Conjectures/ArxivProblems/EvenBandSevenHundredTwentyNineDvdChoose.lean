import Mathlib

theorem Conjectures.ArxivProblems.EvenBandSevenHundredTwentyNineDvdChoose : (∀ r k : ℕ, r % 486 = 244 → 2 < k → k < 2 ^ r → Nat.Coprime k (2 ^ r + 2) → 729 ∣ Nat.choose (2 ^ r + 2) k) := by
  intro r k hr hk2 _hklt hcop
  obtain ⟨m, hm⟩ : ∃ m, r = 486 * m + 244 := ⟨r / 486, by omega⟩
  have h729n : 729 ∣ 2 ^ r + 2 := by
    have hcast : ((2 ^ r + 2 : ℕ) : ZMod 729) = 0 := by
      push_cast
      rw [hm, pow_add, pow_mul]
      have h1 : (2 : ZMod 729) ^ 486 = 1 := by decide
      have h2 : (2 : ZMod 729) ^ 244 = -2 := by decide
      rw [h1, h2]
      simp
    exact (ZMod.natCast_eq_zero_iff _ _).mp hcast
  have hcop729 : Nat.Coprime k 729 := hcop.coprime_dvd_right h729n
  have hid : k * Nat.choose (2 ^ r + 2) k =
      (2 ^ r + 2) * Nat.choose (2 ^ r + 1) (k - 1) := by
    have h := Nat.choose_mul (n := 2 ^ r + 2) (k := k) (s := 1) (by omega)
    simpa [Nat.choose_one_right, mul_comm] using h
  have h729dvd : 729 ∣ k * Nat.choose (2 ^ r + 2) k := by
    rw [hid]
    exact dvd_mul_of_dvd_left h729n _
  exact hcop729.symm.dvd_of_dvd_mul_left h729dvd

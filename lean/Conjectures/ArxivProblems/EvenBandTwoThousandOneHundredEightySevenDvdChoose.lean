import Mathlib

theorem Conjectures.ArxivProblems.EvenBandTwoThousandOneHundredEightySevenDvdChoose : (∀ r k : ℕ, r % 1458 = 730 → 2 < k → k < 2 ^ r → Nat.Coprime k (2 ^ r + 2) → 2187 ∣ Nat.choose (2 ^ r + 2) k) := by
  intro r k hr hk2 _hklt hcop
  obtain ⟨m, hm⟩ : ∃ m, r = 1458 * m + 730 := ⟨r / 1458, by omega⟩
  have h2187n : 2187 ∣ 2 ^ r + 2 := by
    have hcast : ((2 ^ r + 2 : ℕ) : ZMod 2187) = 0 := by
      push_cast
      rw [hm, pow_add, pow_mul]
      have h1 : (2 : ZMod 2187) ^ 1458 = 1 := by decide
      have h2 : (2 : ZMod 2187) ^ 730 = -2 := by decide
      rw [h1, h2]
      simp
    exact (ZMod.natCast_eq_zero_iff _ _).mp hcast
  have hcop2187 : Nat.Coprime k 2187 := hcop.coprime_dvd_right h2187n
  have hid : k * Nat.choose (2 ^ r + 2) k =
      (2 ^ r + 2) * Nat.choose (2 ^ r + 1) (k - 1) := by
    have h := Nat.choose_mul (n := 2 ^ r + 2) (k := k) (s := 1) (by omega)
    simpa [Nat.choose_one_right, mul_comm] using h
  have h2187dvd : 2187 ∣ k * Nat.choose (2 ^ r + 2) k := by
    rw [hid]
    exact dvd_mul_of_dvd_left h2187n _
  exact hcop2187.symm.dvd_of_dvd_mul_left h2187dvd

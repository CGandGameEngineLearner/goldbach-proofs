import Mathlib

theorem Conjectures.ArxivProblems.EvenBandNineteenThousandSixHundredEightyThreeDvdChoose : (∀ r k : ℕ, r % 13122 = 6562 → 2 < k → k < 2 ^ r → Nat.Coprime k (2 ^ r + 2) → 19683 ∣ Nat.choose (2 ^ r + 2) k) := by
  intro r k hr hk2 _hklt hcop
  obtain ⟨m, hm⟩ : ∃ m, r = 13122 * m + 6562 := ⟨r / 13122, by omega⟩
  have h19683n : 19683 ∣ 2 ^ r + 2 := by
    have hcast : ((2 ^ r + 2 : ℕ) : ZMod 19683) = 0 := by
      push_cast
      rw [hm, pow_add, pow_mul]
      have h1 : (2 : ZMod 19683) ^ 13122 = 1 := by decide
      have h2 : (2 : ZMod 19683) ^ 6562 = -2 := by decide
      rw [h1, h2]
      simp
    exact (ZMod.natCast_eq_zero_iff _ _).mp hcast
  have hcop19683 : Nat.Coprime k 19683 := hcop.coprime_dvd_right h19683n
  have hid : k * Nat.choose (2 ^ r + 2) k =
      (2 ^ r + 2) * Nat.choose (2 ^ r + 1) (k - 1) := by
    have h := Nat.choose_mul (n := 2 ^ r + 2) (k := k) (s := 1) (by omega)
    simpa [Nat.choose_one_right, mul_comm] using h
  have h19683dvd : 19683 ∣ k * Nat.choose (2 ^ r + 2) k := by
    rw [hid]
    exact dvd_mul_of_dvd_left h19683n _
  exact hcop19683.symm.dvd_of_dvd_mul_left h19683dvd

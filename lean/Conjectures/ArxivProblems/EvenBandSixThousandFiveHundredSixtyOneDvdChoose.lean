import Mathlib

theorem Conjectures.ArxivProblems.EvenBandSixThousandFiveHundredSixtyOneDvdChoose : (∀ r k : ℕ, r % 4374 = 2188 → 2 < k → k < 2 ^ r → Nat.Coprime k (2 ^ r + 2) → 6561 ∣ Nat.choose (2 ^ r + 2) k) := by
  intro r k hr hk2 _hklt hcop
  obtain ⟨m, hm⟩ : ∃ m, r = 4374 * m + 2188 := ⟨r / 4374, by omega⟩
  have h6561n : 6561 ∣ 2 ^ r + 2 := by
    have hcast : ((2 ^ r + 2 : ℕ) : ZMod 6561) = 0 := by
      push_cast
      rw [hm, pow_add, pow_mul]
      have h1 : (2 : ZMod 6561) ^ 4374 = 1 := by decide
      have h2 : (2 : ZMod 6561) ^ 2188 = -2 := by decide
      rw [h1, h2]
      simp
    exact (ZMod.natCast_eq_zero_iff _ _).mp hcast
  have hcop6561 : Nat.Coprime k 6561 := hcop.coprime_dvd_right h6561n
  have hid : k * Nat.choose (2 ^ r + 2) k =
      (2 ^ r + 2) * Nat.choose (2 ^ r + 1) (k - 1) := by
    have h := Nat.choose_mul (n := 2 ^ r + 2) (k := k) (s := 1) (by omega)
    simpa [Nat.choose_one_right, mul_comm] using h
  have h6561dvd : 6561 ∣ k * Nat.choose (2 ^ r + 2) k := by
    rw [hid]
    exact dvd_mul_of_dvd_left h6561n _
  exact hcop6561.symm.dvd_of_dvd_mul_left h6561dvd

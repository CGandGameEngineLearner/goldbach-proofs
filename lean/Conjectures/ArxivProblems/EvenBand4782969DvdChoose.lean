import Mathlib

theorem Conjectures.ArxivProblems.EvenBand4782969DvdChoose : (∀ r k : ℕ, r % 3188646 = 1594324 → 2 < k → k < 2 ^ r → Nat.Coprime k (2 ^ r + 2) → 4782969 ∣ Nat.choose (2 ^ r + 2) k) := by
  intro r k hr hk2 _hklt hcop
  obtain ⟨m, hm⟩ : ∃ m, r = 3188646 * m + 1594324 := ⟨r / 3188646, by omega⟩
  have h4782969n : 4782969 ∣ 2 ^ r + 2 := by
    have hcast : ((2 ^ r + 2 : ℕ) : ZMod 4782969) = 0 := by
      push_cast
      rw [hm, pow_add, pow_mul]
      have h1 : (2 : ZMod 4782969) ^ 3188646 = 1 := by decide
      have h2 : (2 : ZMod 4782969) ^ 1594324 = -2 := by decide
      rw [h1, h2]
      simp
    exact (ZMod.natCast_eq_zero_iff _ _).mp hcast
  have hcop4782969 : Nat.Coprime k 4782969 := hcop.coprime_dvd_right h4782969n
  have hid : k * Nat.choose (2 ^ r + 2) k =
      (2 ^ r + 2) * Nat.choose (2 ^ r + 1) (k - 1) := by
    have h := Nat.choose_mul (n := 2 ^ r + 2) (k := k) (s := 1) (by omega)
    simpa [Nat.choose_one_right, mul_comm] using h
  have h4782969dvd : 4782969 ∣ k * Nat.choose (2 ^ r + 2) k := by
    rw [hid]
    exact dvd_mul_of_dvd_left h4782969n _
  exact hcop4782969.symm.dvd_of_dvd_mul_left h4782969dvd

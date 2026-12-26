import Mathlib

theorem Conjectures.ArxivProblems.EvenBand531441DvdChoose : (∀ r k : ℕ, r % 354294 = 177148 → 2 < k → k < 2 ^ r → Nat.Coprime k (2 ^ r + 2) → 531441 ∣ Nat.choose (2 ^ r + 2) k) := by
  intro r k hr hk2 _hklt hcop
  obtain ⟨m, hm⟩ : ∃ m, r = 354294 * m + 177148 := ⟨r / 354294, by omega⟩
  have h531441n : 531441 ∣ 2 ^ r + 2 := by
    have hcast : ((2 ^ r + 2 : ℕ) : ZMod 531441) = 0 := by
      push_cast
      rw [hm, pow_add, pow_mul]
      have h1 : (2 : ZMod 531441) ^ 354294 = 1 := by decide
      have h2 : (2 : ZMod 531441) ^ 177148 = -2 := by decide
      rw [h1, h2]
      simp
    exact (ZMod.natCast_eq_zero_iff _ _).mp hcast
  have hcop531441 : Nat.Coprime k 531441 := hcop.coprime_dvd_right h531441n
  have hid : k * Nat.choose (2 ^ r + 2) k =
      (2 ^ r + 2) * Nat.choose (2 ^ r + 1) (k - 1) := by
    have h := Nat.choose_mul (n := 2 ^ r + 2) (k := k) (s := 1) (by omega)
    simpa [Nat.choose_one_right, mul_comm] using h
  have h531441dvd : 531441 ∣ k * Nat.choose (2 ^ r + 2) k := by
    rw [hid]
    exact dvd_mul_of_dvd_left h531441n _
  exact hcop531441.symm.dvd_of_dvd_mul_left h531441dvd

import Mathlib

theorem Conjectures.ArxivProblems.EvenBand1594323DvdChoose : (∀ r k : ℕ, r % 1062882 = 531442 → 2 < k → k < 2 ^ r → Nat.Coprime k (2 ^ r + 2) → 1594323 ∣ Nat.choose (2 ^ r + 2) k) := by
  intro r k hr hk2 _hklt hcop
  obtain ⟨m, hm⟩ : ∃ m, r = 1062882 * m + 531442 := ⟨r / 1062882, by omega⟩
  have h1594323n : 1594323 ∣ 2 ^ r + 2 := by
    have hcast : ((2 ^ r + 2 : ℕ) : ZMod 1594323) = 0 := by
      push_cast
      rw [hm, pow_add, pow_mul]
      have h1 : (2 : ZMod 1594323) ^ 1062882 = 1 := by decide
      have h2 : (2 : ZMod 1594323) ^ 531442 = -2 := by decide
      rw [h1, h2]
      simp
    exact (ZMod.natCast_eq_zero_iff _ _).mp hcast
  have hcop1594323 : Nat.Coprime k 1594323 := hcop.coprime_dvd_right h1594323n
  have hid : k * Nat.choose (2 ^ r + 2) k =
      (2 ^ r + 2) * Nat.choose (2 ^ r + 1) (k - 1) := by
    have h := Nat.choose_mul (n := 2 ^ r + 2) (k := k) (s := 1) (by omega)
    simpa [Nat.choose_one_right, mul_comm] using h
  have h1594323dvd : 1594323 ∣ k * Nat.choose (2 ^ r + 2) k := by
    rw [hid]
    exact dvd_mul_of_dvd_left h1594323n _
  exact hcop1594323.symm.dvd_of_dvd_mul_left h1594323dvd

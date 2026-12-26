import Mathlib

theorem Conjectures.ArxivProblems.EvenBand177147DvdChoose : (∀ r k : ℕ, r % 118098 = 59050 → 2 < k → k < 2 ^ r → Nat.Coprime k (2 ^ r + 2) → 177147 ∣ Nat.choose (2 ^ r + 2) k) := by
  intro r k hr hk2 _hklt hcop
  obtain ⟨m, hm⟩ : ∃ m, r = 118098 * m + 59050 := ⟨r / 118098, by omega⟩
  have h177147n : 177147 ∣ 2 ^ r + 2 := by
    have hcast : ((2 ^ r + 2 : ℕ) : ZMod 177147) = 0 := by
      push_cast
      rw [hm, pow_add, pow_mul]
      have h1 : (2 : ZMod 177147) ^ 118098 = 1 := by decide
      have h2 : (2 : ZMod 177147) ^ 59050 = -2 := by decide
      rw [h1, h2]
      simp
    exact (ZMod.natCast_eq_zero_iff _ _).mp hcast
  have hcop177147 : Nat.Coprime k 177147 := hcop.coprime_dvd_right h177147n
  have hid : k * Nat.choose (2 ^ r + 2) k =
      (2 ^ r + 2) * Nat.choose (2 ^ r + 1) (k - 1) := by
    have h := Nat.choose_mul (n := 2 ^ r + 2) (k := k) (s := 1) (by omega)
    simpa [Nat.choose_one_right, mul_comm] using h
  have h177147dvd : 177147 ∣ k * Nat.choose (2 ^ r + 2) k := by
    rw [hid]
    exact dvd_mul_of_dvd_left h177147n _
  exact hcop177147.symm.dvd_of_dvd_mul_left h177147dvd

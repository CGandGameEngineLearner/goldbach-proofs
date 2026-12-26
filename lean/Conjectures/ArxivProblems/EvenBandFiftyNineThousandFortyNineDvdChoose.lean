import Mathlib

theorem Conjectures.ArxivProblems.EvenBandFiftyNineThousandFortyNineDvdChoose : (∀ r k : ℕ, r % 39366 = 19684 → 2 < k → k < 2 ^ r → Nat.Coprime k (2 ^ r + 2) → 59049 ∣ Nat.choose (2 ^ r + 2) k) := by
  intro r k hr hk2 _hklt hcop
  obtain ⟨m, hm⟩ : ∃ m, r = 39366 * m + 19684 := ⟨r / 39366, by omega⟩
  have h59049n : 59049 ∣ 2 ^ r + 2 := by
    have hcast : ((2 ^ r + 2 : ℕ) : ZMod 59049) = 0 := by
      push_cast
      rw [hm, pow_add, pow_mul]
      have h1 : (2 : ZMod 59049) ^ 39366 = 1 := by decide
      have h2 : (2 : ZMod 59049) ^ 19684 = -2 := by decide
      rw [h1, h2]
      simp
    exact (ZMod.natCast_eq_zero_iff _ _).mp hcast
  have hcop59049 : Nat.Coprime k 59049 := hcop.coprime_dvd_right h59049n
  have hid : k * Nat.choose (2 ^ r + 2) k =
      (2 ^ r + 2) * Nat.choose (2 ^ r + 1) (k - 1) := by
    have h := Nat.choose_mul (n := 2 ^ r + 2) (k := k) (s := 1) (by omega)
    simpa [Nat.choose_one_right, mul_comm] using h
  have h59049dvd : 59049 ∣ k * Nat.choose (2 ^ r + 2) k := by
    rw [hid]
    exact dvd_mul_of_dvd_left h59049n _
  exact hcop59049.symm.dvd_of_dvd_mul_left h59049dvd

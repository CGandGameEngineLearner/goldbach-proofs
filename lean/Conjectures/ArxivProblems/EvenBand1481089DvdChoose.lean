import Mathlib

theorem Conjectures.ArxivProblems.EvenBand1481089DvdChoose : (∀ r k : ℕ, r % 184984 = 92493 → 2 < k → k < 2 ^ r → Nat.Coprime k (2 ^ r + 2) → 1481089 ∣ Nat.choose (2 ^ r + 2) k) := by
  intro r k hr hk2 _hklt hcop
  obtain ⟨m, hm⟩ : ∃ m, r = 184984 * m + 92493 := ⟨r / 184984, by omega⟩
  have hP : 1481089 ∣ 2 ^ r + 2 := by
    have hcast : ((2 ^ r + 2 : ℕ) : ZMod 1481089) = 0 := by
      push_cast
      rw [hm, pow_add, pow_mul]
      have h1 : (2 : ZMod 1481089) ^ 184984 = 1 := by decide
      have h2 : (2 : ZMod 1481089) ^ 92493 = -2 := by decide
      rw [h1, h2]
      simp
    exact (ZMod.natCast_eq_zero_iff _ _).mp hcast
  have hcopP : Nat.Coprime k 1481089 := hcop.coprime_dvd_right hP
  have hid : k * Nat.choose (2 ^ r + 2) k =
      (2 ^ r + 2) * Nat.choose (2 ^ r + 1) (k - 1) := by
    have h := Nat.choose_mul (n := 2 ^ r + 2) (k := k) (s := 1) (by omega)
    simpa [Nat.choose_one_right, mul_comm] using h
  have hdvd : 1481089 ∣ k * Nat.choose (2 ^ r + 2) k := by
    rw [hid]
    exact dvd_mul_of_dvd_left hP _
  exact hcopP.symm.dvd_of_dvd_mul_left hdvd

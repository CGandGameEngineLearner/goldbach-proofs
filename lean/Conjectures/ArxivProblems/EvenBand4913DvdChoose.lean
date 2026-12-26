import Mathlib

theorem Conjectures.ArxivProblems.EvenBand4913DvdChoose : (∀ r k : ℕ, r % 2312 = 1157 → 2 < k → k < 2 ^ r → Nat.Coprime k (2 ^ r + 2) → 4913 ∣ Nat.choose (2 ^ r + 2) k) := by
  intro r k hr hk2 _hklt hcop
  obtain ⟨m, hm⟩ : ∃ m, r = 2312 * m + 1157 := ⟨r / 2312, by omega⟩
  have hP : 4913 ∣ 2 ^ r + 2 := by
    have hcast : ((2 ^ r + 2 : ℕ) : ZMod 4913) = 0 := by
      push_cast
      rw [hm, pow_add, pow_mul]
      have h1 : (2 : ZMod 4913) ^ 2312 = 1 := by decide
      have h2 : (2 : ZMod 4913) ^ 1157 = -2 := by decide
      rw [h1, h2]
      simp
    exact (ZMod.natCast_eq_zero_iff _ _).mp hcast
  have hcopP : Nat.Coprime k 4913 := hcop.coprime_dvd_right hP
  have hid : k * Nat.choose (2 ^ r + 2) k =
      (2 ^ r + 2) * Nat.choose (2 ^ r + 1) (k - 1) := by
    have h := Nat.choose_mul (n := 2 ^ r + 2) (k := k) (s := 1) (by omega)
    simpa [Nat.choose_one_right, mul_comm] using h
  have hdvd : 4913 ∣ k * Nat.choose (2 ^ r + 2) k := by
    rw [hid]
    exact dvd_mul_of_dvd_left hP _
  exact hcopP.symm.dvd_of_dvd_mul_left hdvd

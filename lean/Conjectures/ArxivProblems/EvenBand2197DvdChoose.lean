import Mathlib

theorem Conjectures.ArxivProblems.EvenBand2197DvdChoose : (∀ r k : ℕ, r % 2028 = 1015 → 2 < k → k < 2 ^ r → Nat.Coprime k (2 ^ r + 2) → 2197 ∣ Nat.choose (2 ^ r + 2) k) := by
  intro r k hr hk _ h
  have hd : 2197 ∣ 2 ^ r + 2 := by
    obtain ⟨m, hm⟩ : ∃ m, r = 1015 + 2028 * m := ⟨r / 2028, by omega⟩
    rw [hm, pow_add, pow_mul, ← Nat.modEq_zero_iff_dvd]
    have ht : 2 ^ 2028 ≡ 1 [MOD 2197] := by
      rw [show 2028 = 33 * 60 + 48 by decide, pow_add, pow_mul]
      norm_num [Nat.ModEq]
    apply (((ht.pow m).mul_left (2 ^ 1015)).add_right 2).trans
    rw [one_pow, mul_one]
    rw [show 1015 = 16 * 60 + 55 by decide, pow_add, pow_mul]
    norm_num [Nat.ModEq]
  apply (h.coprime_dvd_right hd).symm.dvd_of_dvd_mul_right
  have hc := Nat.choose_mul (n := 2 ^ r + 2) (k := k) (s := 1) (by omega)
  rw [Nat.choose_one_right, Nat.choose_one_right] at hc
  rw [hc]
  exact dvd_mul_of_dvd_left hd _

import Mathlib

theorem Conjectures.Goldbach.RomanovUniqueExponentGapDivisible : (∀ n p q e f : ℕ, Odd n → Nat.Prime p → Nat.Prime q →
  1 ≤ e → e < f → f ≤ Nat.log 2 n → n = p + 2 ^ e → n = q + 2 ^ f →
  Odd p ∧ Odd q ∧ 3 ≤ p ∧ 3 ≤ q ∧ q < p ∧
  p = n - 2 ^ e ∧ q = n - 2 ^ f ∧ 2 ^ f ≤ n ∧
  p - q = 2 ^ e * (2 ^ (f - e) - 1) ∧ 2 ^ e ∣ p - q ∧ 2 ^ e ≤ p - q) := by
  intro n p q e f hn hp hq he hef hf hnp hnq
  have hde : 2 ∣ 2 ^ e := dvd_pow_self 2 (by omega)
  have hdf : 2 ∣ 2 ^ f := dvd_pow_self 2 (by omega)
  obtain ⟨k, hk⟩ := hn
  obtain ⟨a, ha⟩ := hde
  obtain ⟨b, hb⟩ := hdf
  have hpodd : Odd p := ⟨k - a, by have := hp.two_le; omega⟩
  have hqodd : Odd q := ⟨k - b, by have := hq.two_le; omega⟩
  have hp3 : 3 ≤ p := by
    obtain ⟨u, hu⟩ := hpodd
    have := hp.two_le
    omega
  have hq3 : 3 ≤ q := by
    obtain ⟨u, hu⟩ := hqodd
    have := hq.two_le
    omega
  have hn0 : n ≠ 0 := by omega
  have hfn : 2 ^ f ≤ n := by
    calc 2 ^ f ≤ 2 ^ Nat.log 2 n := Nat.pow_le_pow_right (by norm_num) hf
      _ ≤ n := Nat.pow_log_le_self 2 hn0
  have hlt : 2 ^ e < 2 ^ f := Nat.pow_lt_pow_right (by norm_num) hef
  have hqp : q < p := by omega
  have hpow : 2 ^ f = 2 ^ e * 2 ^ (f - e) := by
    conv_lhs => rw [show f = e + (f - e) by omega]
    rw [pow_add]
  have hd2 : 2 ≤ 2 ^ (f - e) := by
    calc (2 : ℕ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (f - e) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hgap : p - q = 2 ^ e * (2 ^ (f - e) - 1) := by
    have h1 : p - q = 2 ^ f - 2 ^ e := by omega
    rw [h1, hpow, Nat.mul_sub, mul_one]
  have hdvd : 2 ^ e ∣ p - q := ⟨2 ^ (f - e) - 1, hgap⟩
  have hle : 2 ^ e ≤ p - q := by
    rw [hgap]
    calc 2 ^ e = 2 ^ e * 1 := by rw [mul_one]
      _ ≤ 2 ^ e * (2 ^ (f - e) - 1) :=
          Nat.mul_le_mul_left _ (by omega)
  exact ⟨hpodd, hqodd, hp3, hq3, hqp, by omega, by omega, hfn, hgap, hdvd, hle⟩

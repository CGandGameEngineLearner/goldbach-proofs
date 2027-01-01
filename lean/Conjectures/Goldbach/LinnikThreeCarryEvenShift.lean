import Mathlib

theorem Conjectures.Goldbach.LinnikThreeCarryEvenShift : (∀ x y z N : ℕ,
  1 ≤ x → 1 ≤ y → 1 ≤ z → Even N → 2 * 2 ^ x + 2 ^ y + 2 ^ z + 4 ≤ N →
  Even (2 * 2 ^ x + 2 ^ y + 2 ^ z) ∧ 8 ≤ 2 * 2 ^ x + 2 ^ y + 2 ^ z ∧ Even (N - (2 * 2 ^ x + 2 ^ y + 2 ^ z)) ∧ 4 ≤ N - (2 * 2 ^ x + 2 ^ y + 2 ^ z)) := by
  intro x y z N hx hy hz hN hle
  obtain ⟨t, ht⟩ := hN
  obtain ⟨a, ha⟩ : 2 ∣ 2 ^ x := dvd_pow_self 2 (by omega)
  obtain ⟨b, hb⟩ : 2 ∣ 2 ^ y := dvd_pow_self 2 (by omega)
  obtain ⟨c, hc⟩ : 2 ∣ 2 ^ z := dvd_pow_self 2 (by omega)
  have hpx : 0 < 2 ^ x := pow_pos (by norm_num) x
  have hpy : 0 < 2 ^ y := pow_pos (by norm_num) y
  have hpz : 0 < 2 ^ z := pow_pos (by norm_num) z
  exact ⟨⟨2 * a + b + c, by omega⟩, by omega, ⟨t - (2 * a + b + c), by omega⟩, by omega⟩

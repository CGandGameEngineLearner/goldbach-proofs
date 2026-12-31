import Mathlib

theorem Conjectures.Goldbach.LinnikSinglePowerModThreeSupport : (∀ m p a : ℕ, Odd m → Nat.Prime p → m = p + 2 ^ (a + 1) →
  Odd p ∧ 3 ≤ p ∧ p < m ∧ 2 ^ (a + 1) < m ∧
  (Even a → 2 ^ (a + 1) % 3 = 2 ∧ p % 3 = (m + 1) % 3) ∧
  (Odd a → 2 ^ (a + 1) % 3 = 1 ∧ p % 3 = (m + 2) % 3)) := by
  intro m p a hm hp hmp
  have hx2 : 2 ≤ 2 ^ (a + 1) := by
    calc (2 : ℕ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hxmod2 : 2 ^ (a + 1) % 2 = 0 := by
    have h : 2 ∣ 2 ^ (a + 1) := dvd_pow_self 2 (by omega)
    omega
  have hmmod2 : m % 2 = 1 := Nat.odd_iff.mp hm
  have hpmod2 : p % 2 = 1 := by omega
  have hpodd : Odd p := Nat.odd_iff.mpr hpmod2
  have hp3 : 3 ≤ p := by
    have h := hp.two_le
    omega
  have hmod3 : ∀ c : ℕ, ((2 ^ (a + 1) : ℕ) : ZMod 3) = (c : ZMod 3) →
      2 ^ (a + 1) % 3 = c % 3 := by
    intro c hc
    have h := (ZMod.natCast_eq_natCast_iff (2 ^ (a + 1)) c 3).mp hc
    exact h
  have hzeven : Even a → 2 ^ (a + 1) % 3 = 2 := by
    intro ha
    have hodd : Odd (a + 1) := ha.add_one
    have hz : ((2 ^ (a + 1) : ℕ) : ZMod 3) = (2 : ZMod 3) := by
      push_cast
      have h2 : (2 : ZMod 3) = -1 := by decide
      rw [h2, hodd.neg_one_pow]
    have h := hmod3 2 hz
    omega
  have hzodd : Odd a → 2 ^ (a + 1) % 3 = 1 := by
    intro ha
    have heven : Even (a + 1) := ha.add_one
    have hz : ((2 ^ (a + 1) : ℕ) : ZMod 3) = (1 : ZMod 3) := by
      push_cast
      have h2 : (2 : ZMod 3) = -1 := by decide
      rw [h2, heven.neg_one_pow]
    have h := hmod3 1 hz
    omega
  refine ⟨hpodd, hp3, by omega, by omega, ?_, ?_⟩
  · intro ha
    have h := hzeven ha
    exact ⟨h, by omega⟩
  · intro ha
    have h := hzodd ha
    exact ⟨h, by omega⟩

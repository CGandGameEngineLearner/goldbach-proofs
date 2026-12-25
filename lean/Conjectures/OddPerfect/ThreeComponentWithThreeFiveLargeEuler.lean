import Mathlib

theorem Conjectures.OddPerfect.ThreeComponentWithThreeFiveLargeEuler : (∀ p a b c : ℕ, Nat.Prime p → p % 4 = 1 → a % 4 = 1 → 17 ≤ p → 2 ≤ b → b % 2 = 0 → 2 ≤ c → c % 2 = 0 → (∑ i ∈ Finset.range (a + 1), p ^ i) * (∑ i ∈ Finset.range (b + 1), 3 ^ i) * (∑ i ∈ Finset.range (c + 1), 5 ^ i) ≠ 2 * p ^ a * 3 ^ b * 5 ^ c) := by
  intro p a b c hp _hp4 _ha4 hp17 _hb2 _hbeven _hc2 _hceven heq
  have key : ∀ x e m : ℕ, m + 1 ≤ x →
      m * (∑ i ∈ Finset.range (e + 1), x ^ i) ≤ (m + 1) * x ^ e := by
    intro x e m hm
    induction e with
    | zero => simp
    | succ e ih =>
      rw [Finset.sum_range_succ]
      have h1 : (m + 1) * x ^ e ≤ x ^ (e + 1) := by
        rw [pow_succ']
        exact Nat.mul_le_mul_right _ hm
      have hpos : 0 < x ^ e := pow_pos (by omega) e
      nlinarith [ih, h1, hpos]
  have h1 := key p a 16 hp17
  have h2 := key 3 b 2 (by norm_num)
  have h3 := key 5 c 4 (by norm_num)
  have hmul1 := Nat.mul_le_mul h1 h2
  have hmul := Nat.mul_le_mul hmul1 h3
  have hpos : 0 < p ^ a * 3 ^ b * 5 ^ c :=
    Nat.mul_pos (Nat.mul_pos (pow_pos (by omega) a) (pow_pos (by norm_num) b))
      (pow_pos (by norm_num) c)
  nlinarith [hmul, heq, hpos]

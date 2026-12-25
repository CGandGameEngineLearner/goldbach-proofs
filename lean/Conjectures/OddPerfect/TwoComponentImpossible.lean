import Mathlib

theorem Conjectures.OddPerfect.TwoComponentImpossible : (∀ p a q b : ℕ, Nat.Prime p → p % 4 = 1 → a % 4 = 1 → Nat.Prime q → q % 2 = 1 → 2 ≤ b → b % 2 = 0 → (∑ i ∈ Finset.range (a + 1), p ^ i) * (∑ i ∈ Finset.range (b + 1), q ^ i) ≠ 2 * p ^ a * q ^ b) := by
  intro p a q b hp hp4 _ha4 hq hq2 _hb2 _hbeven heq
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    omega
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    omega
  have key1 : ∀ a : ℕ, 4 * (∑ i ∈ Finset.range (a + 1), p ^ i) ≤ 5 * p ^ a := by
    intro a
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Finset.sum_range_succ]
      have h1 : 5 * p ^ a ≤ p ^ (a + 1) := by
        rw [pow_succ']
        exact Nat.mul_le_mul_right _ hp5
      nlinarith [ih, h1, pow_pos (show 0 < p by omega) a]
  have key2 : ∀ b : ℕ, 2 * (∑ i ∈ Finset.range (b + 1), q ^ i) ≤ 3 * q ^ b := by
    intro b
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Finset.sum_range_succ]
      have h1 : 3 * q ^ b ≤ q ^ (b + 1) := by
        rw [pow_succ']
        exact Nat.mul_le_mul_right _ hq3
      nlinarith [ih, h1, pow_pos (show 0 < q by omega) b]
  have hmul := Nat.mul_le_mul (key1 a) (key2 b)
  have hpos : 0 < p ^ a * q ^ b :=
    Nat.mul_pos (pow_pos (by omega) a) (pow_pos (by omega) b)
  nlinarith [hmul, heq, hpos]

import Mathlib

theorem Conjectures.OddPerfect.ThreeComponentWithThreeFiftyThreeImpossible : (∀ p a b c : ℕ, Nat.Prime p → p % 4 = 1 → p ≠ 53 → a % 4 = 1 → 2 ≤ b → b % 2 = 0 → 2 ≤ c → c % 2 = 0 → (∑ i ∈ Finset.range (a + 1), p ^ i) * (∑ i ∈ Finset.range (b + 1), 3 ^ i) * (∑ i ∈ Finset.range (c + 1), 53 ^ i) ≠ 2 * p ^ a * 3 ^ b * 53 ^ c) := by
  intro p a b c hp hm _ _ _ _ _ _ he
  have aux (q k m : ℕ) (hm : m+1 ≤ q) :
      m * (∑ i ∈ Finset.range (k + 1), q ^ i) ≤ (m+1) * q^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Nat.mul_add, Nat.add_mul, one_mul]
      have hl : (m+1) * q ^ k ≤ q ^ (k+1) := by
        rw [pow_succ, mul_comm]
        exact Nat.mul_le_mul_left _ hm
      omega
  have hl := hp.two_le
  have h := (Nat.mul_le_mul (Nat.mul_le_mul (aux p a 4 (by omega)) (aux 3 b 2 (by decide))) (aux 53 c 52 (by decide)))
  have pos : 0 < p ^ a * 3 ^ b * 53 ^ c := by positivity
  linarith only [h, he, pos]

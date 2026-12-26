import Mathlib

theorem Conjectures.OddPerfect.FiveComponentWith3Part11Part13Part43EulerFive : (∀ p a b c d e : ℕ, Nat.Prime p → p % 4 = 1 → p ≠ 11 → p ≠ 13 → p ≠ 43 → a % 4 = 1 → 2 ≤ b → b % 2 = 0 → 2 ≤ c → c % 2 = 0 → 2 ≤ d → d % 2 = 0 → 2 ≤ e → e % 2 = 0 → (∑ i ∈ Finset.range (a + 1), p ^ i) * (∑ i ∈ Finset.range (b + 1), 3 ^ i) * (∑ i ∈ Finset.range (c + 1), 11 ^ i) * (∑ i ∈ Finset.range (d + 1), 13 ^ i) * (∑ i ∈ Finset.range (e + 1), 43 ^ i) = 2 * p ^ a * 3 ^ b * 11 ^ c * 13 ^ d * 43 ^ e → p = 5) := by
  intro p a b c d e hp hm _ hx _ _ _ _ _ _ _ _ _ _ he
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
  by_contra hn
  have h9 : p ≠ 9 := by intro eq; rw [eq] at hp; exact (by decide : ¬Nat.Prime 9) hp
  have h := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (aux p a 16 (by omega)) (aux 3 b 2 (by decide))) (aux 11 c 10 (by decide))) (aux 13 d 12 (by decide))) (aux 43 e 42 (by decide)))
  have pos : 0 < p ^ a * 3 ^ b * 11 ^ c * 13 ^ d * 43 ^ e := by positivity
  linarith only [h, he, pos]

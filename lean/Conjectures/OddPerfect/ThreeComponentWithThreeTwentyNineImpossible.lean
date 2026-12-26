import Mathlib

private lemma sumLess {p a : ℕ} (hp : a + 1 ≤ p) (b : ℕ) :
    a * (∑ i ∈ Finset.range (b+1), p^i) < (a+1)*p^b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_range_succ,pow_succ]
    linarith only [ih,Nat.mul_le_mul_right (p^b) hp]

theorem Conjectures.OddPerfect.ThreeComponentWithThreeTwentyNineImpossible : (∀ p a b c : ℕ, Nat.Prime p → p % 4 = 1 → p ≠ 29 → a % 4 = 1 → 2 ≤ b → b % 2 = 0 → 2 ≤ c → c % 2 = 0 → (∑ i ∈ Finset.range (a + 1), p ^ i) * (∑ i ∈ Finset.range (b + 1), 3 ^ i) * (∑ i ∈ Finset.range (c + 1), 29 ^ i) ≠ 2 * p ^ a * 3 ^ b * 29 ^ c) := by
  intro p a b c hp pm _ _ _ _ _ _ he
  have low := hp.two_le
  have u := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt
    (sumLess (by omega : 4+1 ≤ p) a) (sumLess (by decide : 2+1 ≤ 3) b))
    (sumLess (by decide : 28+1 ≤ 29) c)
  linarith only [u,he,Nat.zero_le (p^a*3^b*29^c)]

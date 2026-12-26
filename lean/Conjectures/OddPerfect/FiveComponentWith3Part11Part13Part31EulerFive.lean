import Mathlib

private lemma sumLess {p a : ℕ} (hp : a + 1 ≤ p) (b : ℕ) :
    a * (∑ i ∈ Finset.range (b+1), p^i) < (a+1)*p^b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_range_succ,pow_succ]
    linarith only [ih,Nat.mul_le_mul_right (p^b) hp]

theorem Conjectures.OddPerfect.FiveComponentWith3Part11Part13Part31EulerFive : (∀ p a b c d e : ℕ, Nat.Prime p → p % 4 = 1 → p ≠ 11 → p ≠ 13 → p ≠ 31 → a % 4 = 1 → 2 ≤ b → b % 2 = 0 → 2 ≤ c → c % 2 = 0 → 2 ≤ d → d % 2 = 0 → 2 ≤ e → e % 2 = 0 → (∑ i ∈ Finset.range (a + 1), p ^ i) * (∑ i ∈ Finset.range (b + 1), 3 ^ i) * (∑ i ∈ Finset.range (c + 1), 11 ^ i) * (∑ i ∈ Finset.range (d + 1), 13 ^ i) * (∑ i ∈ Finset.range (e + 1), 31 ^ i) = 2 * p ^ a * 3 ^ b * 11 ^ c * 13 ^ d * 31 ^ e → p = 5) := by
  intro p a b c d e hp pm h11 h13 h31 _ _ _ _ _ _ _ _ _ he
  by_contra! h5
  have h9 : p ≠ 9 := fun h => (by decide : ¬ Nat.Prime 9) (h ▸ hp)
  have low := hp.two_le
  have U := (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (sumLess (by omega : 16+1 ≤ p) a) (sumLess (by decide : 2+1 ≤ 3) b)) (sumLess (by decide : 10+1 ≤ 11) c)) (sumLess (by decide : 12+1 ≤ 13) d)) (sumLess (by decide : 30+1 ≤ 31) e))
  linarith only [U,he,Nat.zero_le (p^a*3^b*11^c*13^d*31^e)]

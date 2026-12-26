import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

private theorem capSum (m p e : ℕ) (h : m+1 ≤ p) :
    m * (∑ i ∈ Finset.range (e+1), p ^ i) ≤ (m+1) * p ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    refine Nat.add_le_add_left ?_ _
    exact ih.trans (by rw [pow_succ']; exact Nat.mul_le_mul_right _ h)



theorem Conjectures.OddPerfect.FourComponentWith3Part11Part23EulerFive : (∀ p a b c d : ℕ, Nat.Prime p → p % 4 = 1 → p ≠ 11 → p ≠ 23 → a % 4 = 1 → 2 ≤ b → b % 2 = 0 → 2 ≤ c → c % 2 = 0 → 2 ≤ d → d % 2 = 0 → (∑ i ∈ Finset.range (a + 1), p ^ i) * (∑ i ∈ Finset.range (b + 1), 3 ^ i) * (∑ i ∈ Finset.range (c + 1), 11 ^ i) * (∑ i ∈ Finset.range (d + 1), 23 ^ i) = 2 * p ^ a * 3 ^ b * 11 ^ c * 23 ^ d → p = 5) := by
  intro p a b c d hyp0 hyp1 hyp2 hyp3 hyp4 hyp5 hyp6 hyp7 hyp8 hyp9 hyp10 heq
  apply Classical.byContradiction
  intro hout
  have out0 : p ≠ 5 := fun hx => hout (hx)
  have lowp := hyp0.two_le
  have compositep9 : p ≠ 9 := by
    intro hx
    rw [hx] at hyp0
    exact (by decide : ¬ Nat.Prime 9) hyp0
  have h := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (capSum 12 p a (by omega)) (capSum 2 3 b (by omega))) (capSum 10 11 c (by omega))) (capSum 22 23 d (by omega)))
  have ht := (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega : 0 < p) (n := a)) (Nat.pow_pos (by omega : 0 < 3) (n := b))) (Nat.pow_pos (by omega : 0 < 11) (n := c))) (Nat.pow_pos (by omega : 0 < 23) (n := d)))
  linarith only [h,ht,heq]

import Mathlib

namespace InvWin

/-- A lower bound on a single step along a column of Pascal's triangle. -/
private lemma ratio (n k a b : ℕ) (hk : k ≤ n)
    (h : b * (n+1-k) ≤ a * (n+1)) :
    b * n.choose k ≤ a * (n+1).choose k := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < n+1-k by omega)
  calc
    _ = n.choose k * (b * (n+1-k)) := by ring
    _ ≤ n.choose k * (a * (n+1)) := Nat.mul_le_mul_left _ h
    _ = a * (n.choose k * (n+1)) := by ring
    _ = _ := by rw [Nat.choose_mul_succ_eq, mul_assoc]

/-- Three column steps and one diagonal step give a factor of at least eight. -/
private lemma fourfold (k : ℕ) (hk : 20 ≤ k) : 8^k ≤ (4*k).choose k := by
  induction k, hk using Nat.le_induction with
  | base =>
    apply Nat.le_of_mul_le_mul_right _
      (Nat.mul_pos (Nat.factorial_pos 20) (Nat.factorial_pos (4*20-20)))
    rw [← mul_assoc, ← mul_assoc,
      Nat.choose_mul_factorial_mul_factorial (show 20 ≤ 4*20 by decide)]
    decide
  | succ k hk ih =>
    have h1 := ratio (4*k) k 10 13 (by omega) (by omega)
    have h2 := ratio (4*k+1) k 10 13 (by omega) (by omega)
    have h3 := ratio (4*k+2) k 10 13 (by omega) (by omega)
    change 13 * (4*k+1).choose k ≤ 10 * (4*k+2).choose k at h2
    change 13 * (4*k+2).choose k ≤ 10 * (4*k+3).choose k at h3
    have h4 : (4*(k+1)).choose (k+1) = 4 * (4*k+3).choose k := by
      apply Nat.eq_of_mul_eq_mul_right (show 0 < k+1 by omega)
      rw [show 4*(k+1) = 4*k+3+1 by omega, ← Nat.add_one_mul_choose_eq]
      ring
    rw [h4, pow_succ]
    omega

private lemma initial (k : ℕ) (hk : 20 ≤ k) :
    2^(7*k+1) * (2 * 3^(k-1))^5 < (8^k)^5 := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    calc
      _ = (2^(7*k+1) * (2 * 3^(k-1))^5) * (2^7 * 3^5) := by
        rw [show 7*(k+1)+1 = 7*k+1+7 by omega, pow_add,
          show k+1-1 = k-1+1 by omega, pow_succ 3 (k-1)]
        ring
      _ < (8^k)^5 * (2^7 * 3^5) := Nat.mul_lt_mul_of_pos_right ih (by decide)
      _ ≤ (8^k)^5 * 8^5 := Nat.mul_le_mul_left _ (by decide)
      _ = _ := by rw [pow_succ 8 k, mul_pow]

theorem grows (k m : ℕ) (hk : 20 ≤ k) (h₀ : 7*k ≤ m) (h₁ : m ≤ 9*k) :
    2^(m+1) * (2 * 3^(k-1))^5 < (Nat.choose (m-3*k) k)^5 := by
  induction m, h₀ using Nat.le_induction with
  | base =>
    rw [show 7*k-3*k = 4*k by omega]
    exact (initial k hk).trans_le (Nat.pow_le_pow_left (fourfold k hk) 5)
  | succ m hm ih =>
    have h := ratio (m-3*k) k 5 6 (by omega) (by omega)
    have hs : 2 * ((m-3*k).choose k)^5 ≤ ((m+1-3*k).choose k)^5 := by
      rw [show m+1-3*k = m-3*k+1 by omega]
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 5^5 by decide)
      rw [← mul_assoc]
      refine (Nat.mul_le_mul_right _ (show 5^5 * 2 ≤ 6^5 by decide)).trans ?_
      rw [← mul_pow, ← mul_pow]
      exact Nat.pow_le_pow_left h _
    rw [pow_succ' 2 (m+1), mul_assoc]
    exact (Nat.mul_lt_mul_of_pos_left (ih (by omega)) (by decide : 0 < 2)).trans_le hs

end InvWin

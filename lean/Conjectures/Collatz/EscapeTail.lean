import Mathlib


theorem Conjectures.Collatz.EscapeTail : (by
  classical
  exact (∀ k t : ℕ, 11 * k ≤ 20 * t → t ≤ k → (∑ i ∈ Finset.range (k + 1 - t), (k.choose (t + i) : ℝ)) ≤ (11 / 2 : ℝ) * (k.choose t : ℝ))) := by
  intro k t ht _
  have ratio (j : ℕ) (hj : t ≤ j) :
      11 * (k.choose (j + 1) : ℝ) ≤ 9 * (k.choose j : ℝ) := by
    have e : 11 * k.choose (j + 1) ≤ 9 * k.choose j := by
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos j)
      rw [Nat.mul_assoc, Nat.choose_succ_right_eq]
      calc
        _ = k.choose j * (11 * (k - j)) := by ring
        _ ≤ k.choose j * (9 * (j + 1)) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by rw [Nat.succ_eq_add_one]; ring
    exact_mod_cast e
  suffices h : ∀ n j : ℕ, t ≤ j →
      (∑ i ∈ Finset.range n, (k.choose (j + i) : ℝ)) ≤ (11 / 2 : ℝ) * (k.choose j : ℝ) from
    h _ _ le_rfl
  intro n
  induction n with
  | zero =>
    intro j _
    simp only [Finset.range_zero, Finset.sum_empty]
    positivity
  | succ n ih =>
    intro j hj
    rw [Finset.sum_range_succ', Nat.add_zero]
    have hs : (∑ i ∈ Finset.range n, (k.choose (j + (i + 1)) : ℝ)) =
        ∑ i ∈ Finset.range n, (k.choose (j + 1 + i) : ℝ) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [show j + (i + 1) = j + 1 + i by omega]
    rw [hs]
    linarith [ih (j+1) (by omega), ratio j hj]

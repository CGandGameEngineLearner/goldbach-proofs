import Mathlib

theorem Conjectures.MolsTen.MyersonPaymentIncentiveCompatibility : (∀ (n : ℕ) (a : ℕ → ℝ), (∀ i j, i ≤ j → j < n → a i ≤ a j) → ∀ i j, i < n → j < n → (i : ℝ) * a j - ((j : ℝ) * a j - ∑ k ∈ Finset.range j, a k) ≤ ∑ k ∈ Finset.range i, a k) := by
  intro n a h i j hi hj
  rcases le_total i j with e | e
  · have t : (∑ k ∈ Finset.Ico i j, a k) ≤ ∑ _k ∈ Finset.Ico i j, a j :=
      Finset.sum_le_sum fun k hk => h k j (Finset.mem_Ico.mp hk).2.le hj
    rw [Finset.sum_Ico_eq_sub a e, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
      Nat.cast_sub e] at t
    linarith
  · have t : (∑ _k ∈ Finset.Ico j i, a j) ≤ ∑ k ∈ Finset.Ico j i, a k :=
      Finset.sum_le_sum fun k hk => h j k (Finset.mem_Ico.mp hk).1
        ((Finset.mem_Ico.mp hk).2.trans hi)
    rw [Finset.sum_Ico_eq_sub a e, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
      Nat.cast_sub e] at t
    linarith

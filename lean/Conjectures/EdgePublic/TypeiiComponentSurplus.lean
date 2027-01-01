import Mathlib

theorem Conjectures.EdgePublic.TypeiiComponentSurplus : (by
  classical
  exact (∀ (k n : ℕ) (m : Fin k → ℤ) (r : Fin k → ℝ),
  (∀ i, 0 ≤ r i ∧ r i ≤ (m i : ℝ) ∧ (r i = 0 → 0 < m i)) →
  (n : ℝ) - 1/2 ≤ ∑ i, r i →
  (∀ i, 1 ≤ m i) ∧ (n : ℤ) ≤ ∑ i, m i ∧
  (n : ℝ) - 1/2 - ((∑ i, (m i : ℝ)) - k) ≤
    ((Finset.univ.filter (fun i => 0 < r i)).card : ℝ))) := by
  classical
  intro k n m r h hn
  have hm (i : Fin k) : 1 ≤ m i := by
    obtain ⟨a,b,c⟩ := h i
    by_cases e : r i = 0
    · exact c e
    have q : (0:ℝ) < m i := lt_of_lt_of_le (lt_of_le_of_ne a (Ne.symm e)) b
    exact_mod_cast (show (1:ℤ) ≤ m i by
      have j : (0:ℤ) < m i := by exact_mod_cast q
      omega)
  refine ⟨hm, ?_, ?_⟩
  · have hu : (n:ℝ) - 1/2 ≤ ∑ i, (m i:ℝ) :=
      hn.trans (Finset.sum_le_sum fun i _ => (h i).2.1)
    have hx : (n:ℝ) < (↑(∑ i, m i):ℝ) + 1 := by
      rw [Int.cast_sum]
      linarith
    have hy : (n:ℤ) < (∑ i, m i) + 1 := by exact_mod_cast hx
    omega
  · have hx : ∑ i, r i ≤ ∑ i, ((m i:ℝ) - 1 + (if 0 < r i then (1:ℝ) else 0)) := by
      apply Finset.sum_le_sum
      intro i _
      split
      · linarith [(h i).2.1]
      · have q : (1:ℝ) ≤ m i := by exact_mod_cast hm i
        linarith
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_filter] at hx
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at hx
    linarith
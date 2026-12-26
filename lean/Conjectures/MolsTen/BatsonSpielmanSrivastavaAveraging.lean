import Mathlib

theorem Conjectures.MolsTen.BatsonSpielmanSrivastavaAveraging : ∀ (n m : ℕ) (v : Fin m → Fin n → ℝ) (w : Fin m → ℝ) (B : Fin n → Fin n → ℝ), 0 < m → (∀ i, 0 < w i) → (∀ j k, ∑ i, w i * (v i j * v i k) = if j = k then 1 else 0) → ∃ i, (∑ j, ∑ k, v i j * B j k * v i k) ≤ (∑ j, B j j) / (∑ i, w i) := by
  intro n m v w B hm hw hframe
  have hwsum_pos : 0 < ∑ i, w i := by
    apply Finset.sum_pos
    · intro i _
      exact hw i
    · exact ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have havg : ∑ i, w i * (∑ j, ∑ k, v i j * B j k * v i k) = ∑ j, B j j := by
    calc ∑ i, w i * (∑ j, ∑ k, v i j * B j k * v i k)
        = ∑ i, ∑ j, ∑ k, B j k * (w i * (v i j * v i k)) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          ring
      _ = ∑ j, ∑ i, ∑ k, B j k * (w i * (v i j * v i k)) := Finset.sum_comm
      _ = ∑ j, ∑ k, ∑ i, B j k * (w i * (v i j * v i k)) := by
          apply Finset.sum_congr rfl
          intro j _
          exact Finset.sum_comm
      _ = ∑ j, ∑ k, B j k * (if j = k then (1 : ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro j _
          apply Finset.sum_congr rfl
          intro k _
          rw [← Finset.mul_sum, hframe j k]
      _ = ∑ j, B j j * (if j = j then (1 : ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro j _
          apply Finset.sum_eq_single j
          · intro k _ hk
            rw [if_neg (Ne.symm hk), mul_zero]
          · intro hj
            exact absurd (Finset.mem_univ j) hj
      _ = ∑ j, B j j := by
          apply Finset.sum_congr rfl
          intro j _
          simp
  by_contra hcon
  push_neg at hcon
  have hlt : ∑ i, w i * ((∑ j, B j j) / (∑ i, w i))
      < ∑ i, w i * (∑ j, ∑ k, v i j * B j k * v i k) := by
    apply Finset.sum_lt_sum
    · intro i _
      exact mul_le_mul_of_nonneg_left (hcon i).le (hw i).le
    · exact ⟨⟨0, hm⟩, Finset.mem_univ _,
        mul_lt_mul_of_pos_left (hcon ⟨0, hm⟩) (hw ⟨0, hm⟩)⟩
  rw [havg, ← Finset.sum_mul, mul_div_cancel₀ _ hwsum_pos.ne'] at hlt
  exact lt_irrefl _ hlt

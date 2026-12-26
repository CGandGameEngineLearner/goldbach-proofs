import Mathlib

theorem Conjectures.MolsTen.BeckFialaSignChoiceBound : ∀ (d : ℕ) (s : Finset ℕ) (v : ℕ → Fin d → ℝ), ∃ eps : ℕ → ℝ, (∀ i ∈ s, eps i = 1 ∨ eps i = -1) ∧ ∑ j, (∑ i ∈ s, eps i * v i j) ^ 2 ≤ ∑ i ∈ s, ∑ j, (v i j) ^ 2 := by
  intro d s v
  induction s using Finset.induction with
  | empty =>
    refine ⟨fun _ => 1, fun i hi => by simp at hi, ?_⟩
    simp
  | insert a s ha ih =>
    obtain ⟨eps, heps, hbound⟩ := ih
    set S : Fin d → ℝ := fun j => ∑ i ∈ s, eps i * v i j with hS
    set T : ℝ := ∑ j, S j * v a j with hT
    set sigma : ℝ := if 0 ≤ T then -1 else 1 with hsigma
    have hsigma_cases : sigma = 1 ∨ sigma = -1 := by
      rw [hsigma]
      split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
    have hsigma_sq : sigma ^ 2 = 1 := by
      rcases hsigma_cases with h | h <;> rw [h] <;> norm_num
    have hsigma_T : sigma * T ≤ 0 := by
      rw [hsigma]
      split_ifs with h
      · nlinarith
      · push_neg at h
        linarith
    refine ⟨Function.update eps a sigma, ?_, ?_⟩
    · intro i hi
      rw [Finset.mem_insert] at hi
      rcases hi with rfl | hi
      · rw [Function.update_self]
        exact hsigma_cases
      · have hia : i ≠ a := fun h => ha (h ▸ hi)
        rw [Function.update_of_ne hia]
        exact heps i hi
    · have hsumj : ∀ j, ∑ i ∈ insert a s, Function.update eps a sigma i * v i j
          = S j + sigma * v a j := by
        intro j
        rw [Finset.sum_insert ha, Function.update_self, add_comm]
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        have hia : i ≠ a := fun h => ha (h ▸ hi)
        rw [Function.update_of_ne hia]
      have hexp : ∑ j, (S j + sigma * v a j) ^ 2
          = (∑ j, (S j) ^ 2) + 2 * sigma * T + ∑ j, (v a j) ^ 2 := by
        calc ∑ j, (S j + sigma * v a j) ^ 2
            = ∑ j, ((S j) ^ 2 + 2 * sigma * (S j * v a j) + (v a j) ^ 2) := by
              apply Finset.sum_congr rfl
              intro j _
              linear_combination (v a j) ^ 2 * hsigma_sq
          _ = (∑ j, (S j) ^ 2) + (∑ j, 2 * sigma * (S j * v a j))
              + ∑ j, (v a j) ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
          _ = (∑ j, (S j) ^ 2) + 2 * sigma * T + ∑ j, (v a j) ^ 2 := by
              congr 1
              congr 1
              rw [hT, Finset.mul_sum]
      have hSbound : ∑ j, (S j) ^ 2 ≤ ∑ i ∈ s, ∑ j, (v i j) ^ 2 := hbound
      calc ∑ j, (∑ i ∈ insert a s, Function.update eps a sigma i * v i j) ^ 2
          = ∑ j, (S j + sigma * v a j) ^ 2 := by
            apply Finset.sum_congr rfl
            intro j _
            rw [hsumj j]
        _ ≤ (∑ i ∈ s, ∑ j, (v i j) ^ 2) + ∑ j, (v a j) ^ 2 := by
            rw [hexp]
            have h2 : 2 * sigma * T ≤ 0 := by nlinarith [hsigma_T]
            linarith
        _ = ∑ i ∈ insert a s, ∑ j, (v i j) ^ 2 := by
            rw [Finset.sum_insert ha, add_comm]

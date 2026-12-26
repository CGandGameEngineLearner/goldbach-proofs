import Mathlib

theorem Conjectures.MolsTen.EntropySubadditivity : ∀ (m n : ℕ) (p : Fin m → Fin n → ℝ), (∀ i j, 0 < p i j) → ∑ i, ∑ j, p i j = 1 → -∑ i, ∑ j, p i j * Real.log (p i j) ≤ -∑ i, (∑ j, p i j) * Real.log (∑ j, p i j) - ∑ j, (∑ i, p i j) * Real.log (∑ i, p i j) := by
  intro m n p hp hsum
  have hm : 0 < m := by
    by_contra h
    interval_cases m
    simp at hsum
  have hn : 0 < n := by
    by_contra h
    interval_cases n
    simp at hsum
  set P : Fin m → ℝ := fun i => ∑ j, p i j with hPdef
  set Q : Fin n → ℝ := fun j => ∑ i, p i j with hQdef
  have hP : ∀ i, 0 < P i := fun i =>
    Finset.sum_pos (fun j _ => hp i j) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hQ : ∀ j, 0 < Q j := fun j =>
    Finset.sum_pos (fun i _ => hp i j) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hPsum : ∑ i, P i = 1 := hsum
  have hQsum : ∑ j, Q j = 1 := by
    rw [hQdef]
    simp only []
    rw [Finset.sum_comm]
    exact hsum
  have hpoint : ∀ i j, p i j * (Real.log (P i) + Real.log (Q j)
        - Real.log (p i j)) ≤ P i * Q j - p i j := by
    intro i j
    have h1 := Real.log_le_sub_one_of_pos
      (show 0 < P i * Q j / p i j from div_pos (mul_pos (hP i) (hQ j)) (hp i j))
    rw [Real.log_div (mul_ne_zero (hP i).ne' (hQ j).ne') (hp i j).ne',
      Real.log_mul (hP i).ne' (hQ j).ne'] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (hp i j).le
    have heq : p i j * (P i * Q j / p i j - 1) = P i * Q j - p i j := by
      field_simp [(hp i j).ne']
    rw [heq] at hmul
    have hdist : p i j * (Real.log (P i) + Real.log (Q j) - Real.log (p i j))
        = p i j * (Real.log (P i) + Real.log (Q j) - Real.log (p i j)) := rfl
    exact hmul
  have htot : ∑ i, ∑ j, p i j * (Real.log (P i) + Real.log (Q j)
        - Real.log (p i j)) ≤ 0 := by
    calc ∑ i, ∑ j, p i j * (Real.log (P i) + Real.log (Q j)
          - Real.log (p i j))
        ≤ ∑ i, ∑ j, (P i * Q j - p i j) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpoint i j
      _ = 0 := by
          rw [Finset.sum_congr rfl (g := fun i => (∑ j, P i * Q j) - ∑ j, p i j)
            (fun i _ => Finset.sum_sub_distrib _ _), Finset.sum_sub_distrib]
          have e1 : ∑ i, ∑ j, P i * Q j = 1 := by
            rw [← Finset.sum_mul_sum, hPsum, hQsum, mul_one]
          rw [e1, hsum, sub_self]
  have eP : ∑ i, ∑ j, p i j * Real.log (P i) = ∑ i, P i * Real.log (P i) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_mul]
  have eQ : ∑ i, ∑ j, p i j * Real.log (Q j) = ∑ j, Q j * Real.log (Q j) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_mul]
  have eexpand : ∑ i, ∑ j, p i j * (Real.log (P i) + Real.log (Q j)
        - Real.log (p i j))
      = (∑ i, P i * Real.log (P i)) + (∑ j, Q j * Real.log (Q j))
        - ∑ i, ∑ j, p i j * Real.log (p i j) := by
    have step : ∀ i, ∑ j, p i j * (Real.log (P i) + Real.log (Q j)
          - Real.log (p i j))
        = (∑ j, p i j * Real.log (P i)) + (∑ j, p i j * Real.log (Q j))
          - ∑ j, p i j * Real.log (p i j) := by
      intro i
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [Finset.sum_congr rfl (fun i _ => step i), Finset.sum_sub_distrib,
      Finset.sum_add_distrib, eP, eQ]
  rw [eexpand] at htot
  show -∑ i, ∑ j, p i j * Real.log (p i j)
      ≤ -∑ i, P i * Real.log (P i) - ∑ j, Q j * Real.log (Q j)
  linarith [htot]

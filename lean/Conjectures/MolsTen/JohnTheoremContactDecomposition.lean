import Mathlib

theorem Conjectures.MolsTen.JohnTheoremContactDecomposition : ∀ (m d : ℕ) (c : Fin m → ℝ) (u : Fin m → Fin d → ℝ), (∀ i, 0 ≤ c i) → (∀ i, ∑ j, (u i j) ^ 2 = 1) → (∀ j, ∑ i, c i * u i j = 0) → (∀ j k, ∑ i, c i * u i j * u i k = if j = k then 1 else 0) → (∑ i, c i = d) ∧ ∀ x : Fin d → ℝ, ∑ i, c i * (∑ j, u i j * x j) ^ 2 = ∑ j, (x j) ^ 2 := by
  intro m d c u hc hu hcenter hmat
  constructor
  · calc ∑ i, c i
        = ∑ i, c i * ∑ j, (u i j) ^ 2 := by
          apply Finset.sum_congr rfl
          intro i _
          rw [hu i, mul_one]
      _ = ∑ i, ∑ j, c i * (u i j) ^ 2 := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
      _ = ∑ j, ∑ i, c i * (u i j) ^ 2 := Finset.sum_comm
      _ = ∑ j, (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro j _
          have h := hmat j j
          rw [if_pos rfl] at h
          rw [← h]
          apply Finset.sum_congr rfl
          intro i _
          ring
      _ = d := by simp
  · intro x
    have hexp : ∀ i, c i * (∑ j, u i j * x j) ^ 2
        = ∑ j, ∑ k, c i * u i j * u i k * (x j * x k) := by
      intro i
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    calc ∑ i, c i * (∑ j, u i j * x j) ^ 2
        = ∑ i, ∑ j, ∑ k, c i * u i j * u i k * (x j * x k) := by
          apply Finset.sum_congr rfl
          intro i _
          exact hexp i
      _ = ∑ j, ∑ k, ∑ i, c i * u i j * u i k * (x j * x k) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro j _
          exact Finset.sum_comm
      _ = ∑ j, ∑ k, (if j = k then (1:ℝ) else 0) * (x j * x k) := by
          apply Finset.sum_congr rfl
          intro j _
          apply Finset.sum_congr rfl
          intro k _
          rw [← Finset.sum_mul, hmat j k]
      _ = ∑ j, (x j) ^ 2 := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.sum_eq_single j]
          · rw [if_pos rfl]
            ring
          · intro k _ hk
            rw [if_neg (Ne.symm hk)]
            ring
          · intro h
            exact absurd (Finset.mem_univ j) h

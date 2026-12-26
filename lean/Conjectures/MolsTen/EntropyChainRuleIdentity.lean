import Mathlib

theorem Conjectures.MolsTen.EntropyChainRuleIdentity : ∀ (m n : ℕ) (p : Fin m → Fin n → ℝ), (∀ i j, 0 < p i j) → ∑ i, ∑ j, p i j = 1 → -(∑ i, ∑ j, p i j * Real.log (p i j)) = (-(∑ i, (∑ j, p i j) * Real.log (∑ j, p i j))) + -(∑ i, ∑ j, p i j * Real.log (p i j / ∑ k, p i k)) := by
  intro m n p hp hsum
  have hmarg : ∀ i, 0 < ∑ j, p i j := by
    intro i
    apply Finset.sum_pos
    · intro j _
      exact hp i j
    · by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [h] at hsum
      simp at hsum
  have hterm : ∀ i j, p i j * Real.log (p i j / ∑ k, p i k)
      = p i j * Real.log (p i j) - p i j * Real.log (∑ k, p i k) := by
    intro i j
    rw [Real.log_div (hp i j).ne' (hmarg i).ne']
    ring
  have hcond : ∑ i, ∑ j, p i j * Real.log (p i j / ∑ k, p i k)
      = (∑ i, ∑ j, p i j * Real.log (p i j))
        - ∑ i, (∑ j, p i j) * Real.log (∑ j, p i j) := by
    calc ∑ i, ∑ j, p i j * Real.log (p i j / ∑ k, p i k)
        = ∑ i, ∑ j, (p i j * Real.log (p i j)
            - p i j * Real.log (∑ k, p i k)) := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          exact hterm i j
      _ = (∑ i, ∑ j, p i j * Real.log (p i j))
          - ∑ i, ∑ j, p i j * Real.log (∑ k, p i k) := by
          simp only [Finset.sum_sub_distrib]
      _ = (∑ i, ∑ j, p i j * Real.log (p i j))
          - ∑ i, (∑ j, p i j) * Real.log (∑ j, p i j) := by
          congr 1
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_mul]
  rw [hcond]
  ring

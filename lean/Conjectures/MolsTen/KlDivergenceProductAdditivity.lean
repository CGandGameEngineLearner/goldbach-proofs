import Mathlib

theorem Conjectures.MolsTen.KlDivergenceProductAdditivity : ∀ (m n : ℕ) (p1 q1 : Fin m → ℝ) (p2 q2 : Fin n → ℝ), (∀ i, 0 < p1 i) → (∀ i, 0 < q1 i) → (∀ j, 0 < p2 j) → (∀ j, 0 < q2 j) → ∑ i, p1 i = 1 → ∑ j, p2 j = 1 → ∑ i, ∑ j, p1 i * p2 j * Real.log ((p1 i * p2 j) / (q1 i * q2 j)) = (∑ i, p1 i * Real.log (p1 i / q1 i)) + ∑ j, p2 j * Real.log (p2 j / q2 j) := by
  intro m n p1 q1 p2 q2 hp1 hq1 hp2 hq2 hsum1 hsum2
  have hterm : ∀ i j, p1 i * p2 j * Real.log ((p1 i * p2 j) / (q1 i * q2 j))
      = p1 i * p2 j * Real.log (p1 i / q1 i)
        + p1 i * p2 j * Real.log (p2 j / q2 j) := by
    intro i j
    have hdiv : (p1 i * p2 j) / (q1 i * q2 j)
        = (p1 i / q1 i) * (p2 j / q2 j) := by
      rw [div_mul_div_comm]
    rw [hdiv, Real.log_mul (div_pos (hp1 i) (hq1 i)).ne'
      (div_pos (hp2 j) (hq2 j)).ne']
    ring
  have hfirst : ∑ i, ∑ j, p1 i * p2 j * Real.log (p1 i / q1 i)
      = ∑ i, p1 i * Real.log (p1 i / q1 i) := by
    apply Finset.sum_congr rfl
    intro i _
    calc ∑ j, p1 i * p2 j * Real.log (p1 i / q1 i)
        = (p1 i * Real.log (p1 i / q1 i)) * ∑ j, p2 j := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
      _ = p1 i * Real.log (p1 i / q1 i) := by rw [hsum2, mul_one]
  have hsecond : ∑ i, ∑ j, p1 i * p2 j * Real.log (p2 j / q2 j)
      = ∑ j, p2 j * Real.log (p2 j / q2 j) := by
    calc ∑ i, ∑ j, p1 i * p2 j * Real.log (p2 j / q2 j)
        = ∑ i, p1 i * ∑ j, p2 j * Real.log (p2 j / q2 j) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
      _ = (∑ i, p1 i) * ∑ j, p2 j * Real.log (p2 j / q2 j) := by
          rw [Finset.sum_mul]
      _ = ∑ j, p2 j * Real.log (p2 j / q2 j) := by rw [hsum1, one_mul]
  calc ∑ i, ∑ j, p1 i * p2 j * Real.log ((p1 i * p2 j) / (q1 i * q2 j))
      = ∑ i, ∑ j, (p1 i * p2 j * Real.log (p1 i / q1 i)
          + p1 i * p2 j * Real.log (p2 j / q2 j)) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        exact hterm i j
    _ = (∑ i, ∑ j, p1 i * p2 j * Real.log (p1 i / q1 i))
        + ∑ i, ∑ j, p1 i * p2 j * Real.log (p2 j / q2 j) := by
        simp only [Finset.sum_add_distrib]
    _ = (∑ i, p1 i * Real.log (p1 i / q1 i))
        + ∑ j, p2 j * Real.log (p2 j / q2 j) := by rw [hfirst, hsecond]

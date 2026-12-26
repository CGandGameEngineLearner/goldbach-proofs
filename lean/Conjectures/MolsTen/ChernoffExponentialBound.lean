import Mathlib

theorem Conjectures.MolsTen.ChernoffExponentialBound : ∀ (ι : Type) (s : Finset ι) (w X : ι → ℝ) (lam t : ℝ), 0 ≤ lam → (∀ i ∈ s, 0 ≤ w i) → ∑ i ∈ s.filter (fun i => t ≤ X i), w i ≤ Real.exp (-lam * t) * ∑ i ∈ s, w i * Real.exp (lam * X i) := by
  intro ι s w X lam t hlam hw
  classical
  set g : ι → ℝ := fun i => Real.exp (-lam * t) * (w i * Real.exp (lam * X i)) with hg
  have hg_nonneg : ∀ i ∈ s, 0 ≤ g i := by
    intro i hi
    simp only [hg]
    exact mul_nonneg (Real.exp_nonneg _)
      (mul_nonneg (hw i hi) (Real.exp_nonneg _))
  have hterm : ∀ i ∈ s.filter (fun i => t ≤ X i), w i ≤ g i := by
    intro i hi
    have hi_s : i ∈ s := (Finset.mem_filter.mp hi).1
    have hi_t : t ≤ X i := (Finset.mem_filter.mp hi).2
    have hexp : (1 : ℝ) ≤ Real.exp (lam * (X i - t)) := by
      have h := Real.add_one_le_exp (lam * (X i - t))
      have hnonneg : 0 ≤ lam * (X i - t) :=
        mul_nonneg hlam (by linarith)
      linarith
    have heq : g i = w i * Real.exp (lam * (X i - t)) := by
      simp only [hg]
      rw [mul_comm (Real.exp (-lam * t)) (w i * Real.exp (lam * X i)), mul_assoc,
        ← Real.exp_add, show lam * X i + -lam * t = lam * (X i - t) by ring]
    rw [heq]
    calc w i = w i * 1 := (mul_one _).symm
      _ ≤ w i * Real.exp (lam * (X i - t)) :=
          mul_le_mul_of_nonneg_left hexp (hw i hi_s)
  calc ∑ i ∈ s.filter (fun i => t ≤ X i), w i
      ≤ ∑ i ∈ s.filter (fun i => t ≤ X i), g i := Finset.sum_le_sum hterm
    _ ≤ ∑ i ∈ s, g i := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ s)
        intro i hi _
        exact hg_nonneg i hi
    _ = Real.exp (-lam * t) * ∑ i ∈ s, w i * Real.exp (lam * X i) := by
        rw [Finset.mul_sum]

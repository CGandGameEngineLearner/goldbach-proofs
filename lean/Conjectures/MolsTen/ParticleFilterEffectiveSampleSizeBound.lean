import Mathlib

theorem Conjectures.MolsTen.ParticleFilterEffectiveSampleSizeBound : ∀ (n : ℕ) (w : Fin n → ℝ), 0 < n → (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → 1 ≤ (n : ℝ) * ∑ i, (w i) ^ 2 ∧ ∑ i, (w i) ^ 2 ≤ 1 := by
  intro n w hn hw0 hw
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) w
  have h1 : 1 ≤ (n : ℝ) * ∑ i, (w i) ^ 2 := by
    simpa [hw, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hcs
  refine ⟨h1, ?_⟩
  calc ∑ i, (w i) ^ 2 ≤ ∑ i, w i := by
        apply Finset.sum_le_sum
        intro i _
        have hle : w i ≤ 1 := by
          have h := Finset.single_le_sum (fun j _ => hw0 j) (Finset.mem_univ i)
          rw [hw] at h
          exact h
        nlinarith [mul_nonneg (hw0 i) (sub_nonneg.mpr hle)]
    _ = 1 := hw

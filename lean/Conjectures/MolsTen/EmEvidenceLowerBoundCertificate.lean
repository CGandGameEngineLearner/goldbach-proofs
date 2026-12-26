import Mathlib

theorem Conjectures.MolsTen.EmEvidenceLowerBoundCertificate : (∀ (n : ℕ) (q f : Fin n → ℝ) (m : ℝ), (∀ i, 0 ≤ q i) → ∑ i, q i = 1 → (∀ i, m ≤ f i) → m ≤ ∑ i, q i * f i ∧ ∑ i, q i * (f i - m) = ∑ i, q i * f i - m) := by
  intro n q f m h s k
  have e : ∑ i, q i * (f i - m) = ∑ i, q i * f i - m := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, s, one_mul]
  refine ⟨sub_nonneg.mp ?_, e⟩
  rw [← e]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (h i) (sub_nonneg.mpr (k i))

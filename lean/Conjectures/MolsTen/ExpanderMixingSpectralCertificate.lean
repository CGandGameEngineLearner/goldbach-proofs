import Mathlib

theorem Conjectures.MolsTen.ExpanderMixingSpectralCertificate : (∀ (n : ℕ) (k0 : Fin n) (lam a b : Fin n → ℝ) (e d s t L : ℝ), e = ∑ k, lam k * a k * b k → lam k0 * a k0 * b k0 = d * s * t / n → (∀ k, k ≠ k0 → |lam k| ≤ L) → 0 ≤ L → ∑ k ∈ Finset.univ.erase k0, (a k) ^ 2 ≤ s → ∑ k ∈ Finset.univ.erase k0, (b k) ^ 2 ≤ t → 0 ≤ s → 0 ≤ t → |e - d * s * t / n| ≤ L * Real.sqrt (s * t)) := by
  intro n k l a b e d s t L he hk hl hL ha hb hs ht
  let E := Finset.univ.erase k
  have id : e - d*s*t/n = ∑ i ∈ E, l i * a i * b i := by
    rw [he, ← hk, sub_eq_iff_eq_add]
    exact (Finset.sum_erase_add _ _ (Finset.mem_univ k)).symm
  rw [id]
  calc
    _ ≤ ∑ i ∈ E, |l i * a i * b i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ L * ∑ i ∈ E, |a i| * |b i| := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [abs_mul, abs_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (hl i (Finset.mem_erase.mp hi).1) (abs_nonneg _)) (abs_nonneg _)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hL
      apply Real.le_sqrt_of_sq_le
      have h := Finset.sum_mul_sq_le_sq_mul_sq E (fun i => |a i|) (fun i => |b i|)
      simp only [sq_abs] at h
      exact h.trans (mul_le_mul ha hb (by positivity) hs)

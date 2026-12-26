import Mathlib

theorem Conjectures.GeneralizedRamanujan.SpectralFilter : (by
  classical
  exact ∀ (s : Finset ℕ) (w : ℕ → ℂ) (z : ℂ) (k : ℕ), (∀ i ∈ s, w i ≠ z) → ∃ P : Polynomial ℂ, P.eval z = 1 ∧ ∀ i ∈ s, (Polynomial.X - Polynomial.C (w i)) ^ k ∣ P) := by
  classical
  intro s w z k h
  let P : Polynomial ℂ := ∏ i ∈ s, (Polynomial.X - Polynomial.C (w i)) ^ k
  have e : P.eval z ≠ 0 := by
    simp only [P, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact Finset.prod_ne_zero_iff.mpr fun i hi => pow_ne_zero _ (sub_ne_zero.mpr (h i hi).symm)
  refine ⟨Polynomial.C (P.eval z)⁻¹ * P,by simp [e],fun i hi => ?_⟩
  exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun j => (Polynomial.X - Polynomial.C (w j)) ^ k) hi) _

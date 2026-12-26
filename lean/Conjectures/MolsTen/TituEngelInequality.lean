import Mathlib

theorem Conjectures.MolsTen.TituEngelInequality : ∀ (ι : Type) (s : Finset ι) (a b : ι → ℝ), s.Nonempty → (∀ i ∈ s, 0 < b i) → (∑ i ∈ s, a i) ^ 2 / (∑ i ∈ s, b i) ≤ ∑ i ∈ s, a i ^ 2 / b i := by
  intro ι s a b hs hb
  have hbsum : 0 < ∑ i ∈ s, b i := Finset.sum_pos hb hs
  have hcauchy := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => a i / Real.sqrt (b i)) (fun i => Real.sqrt (b i))
  have hfg : ∑ i ∈ s, (a i / Real.sqrt (b i)) * Real.sqrt (b i) = ∑ i ∈ s, a i := by
    apply Finset.sum_congr rfl
    intro i hi
    exact div_mul_cancel₀ (a i) (Real.sqrt_ne_zero'.mpr (hb i hi))
  have hf2 : ∑ i ∈ s, (a i / Real.sqrt (b i)) ^ 2 = ∑ i ∈ s, a i ^ 2 / b i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [div_pow, Real.sq_sqrt (hb i hi).le]
  have hg2 : ∑ i ∈ s, (Real.sqrt (b i)) ^ 2 = ∑ i ∈ s, b i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Real.sq_sqrt (hb i hi).le]
  rw [hfg, hf2, hg2] at hcauchy
  rw [div_le_iff₀ hbsum]
  calc (∑ i ∈ s, a i) ^ 2 ≤ (∑ i ∈ s, a i ^ 2 / b i) * (∑ i ∈ s, b i) := hcauchy
    _ = (∑ i ∈ s, a i ^ 2 / b i) * (∑ i ∈ s, b i) := rfl

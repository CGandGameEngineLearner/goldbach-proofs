import Mathlib

theorem Conjectures.MolsTen.DifferentialPrivacyCompositionBound : ∀ (n : ℕ) (p q e : Fin n → ℝ), (∀ i, 0 ≤ p i) → (∀ i, p i ≤ Real.exp (e i) * q i) → ∏ i, p i ≤ Real.exp (∑ i, e i) * ∏ i, q i := by
  intro n p q e hp h
  calc ∏ i, p i ≤ ∏ i, (Real.exp (e i) * q i) :=
        Finset.prod_le_prod₀ (s := Finset.univ) (f := p) (g := fun i => Real.exp (e i) * q i) (fun i _ => hp i) (fun i _ => h i)
    _ = Real.exp (∑ i, e i) * ∏ i, q i := by
        rw [Finset.prod_mul_distrib, ← Real.exp_sum]

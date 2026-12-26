import Mathlib

theorem Conjectures.GeneralizedRamanujan.CuspidalTranslation : (by
  classical
  exact ∀ (G : Type) [Group G] [MeasurableSpace G] [MeasurableMul G] (μ : MeasureTheory.Measure G) [MeasureTheory.Measure.IsMulLeftInvariant μ] (I : Type) (f : I → G → ℂ), (∀ i, MeasureTheory.Integrable (f i) μ) → (∀ i, ∃ g : G, ∃ c : ℂ, c ≠ 1 ∧ ∀ x, f i (g*x)=c*f i x) → ∀ i, (∫ x, f i x ∂μ)=0) := by
  intro G _ _ _ μ _ I f hf h i
  obtain ⟨g, c, hc, hfg⟩ := h i
  have hint : ∫ x, f i (g * x) ∂μ = ∫ x, f i x ∂μ :=
    MeasureTheory.integral_mul_left_eq_self (f i) g
  have hc1 : ∫ x, f i (g * x) ∂μ = c * ∫ x, f i x ∂μ := by
    simp_rw [hfg]
    exact MeasureTheory.integral_const_mul c (f i)
  have hEq : ∫ x, f i x ∂μ = c * ∫ x, f i x ∂μ := hint.symm.trans hc1
  have hzero : (1 - c) * ∫ x, f i x ∂μ = 0 := by
    rw [sub_mul, one_mul, ← hEq, sub_self]
  have h1c : (1 - c) ≠ 0 := sub_ne_zero.mpr (Ne.symm hc)
  exact (mul_eq_zero.mp hzero).resolve_left h1c

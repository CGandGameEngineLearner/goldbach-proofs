import Mathlib

theorem Conjectures.GeneralizedRamanujan.FiberEnergyFinite : (by
  classical
  exact ∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (I : Type) [Countable I] (f : I → Ω → ℝ), (∀ i y, 0 ≤ f i y) → (∀ i, MeasureTheory.Integrable (f i) μ) → Summable (fun i => ∫ y, f i y ∂μ) → ∀ᵐ y ∂μ, Summable (fun i => f i y)) := by
  classical
  intro Ω _ μ I _ f hn hi hs
  have hm : ∀ i, AEMeasurable (fun y => ENNReal.ofReal (f i y)) μ :=
    fun i => (hi i).aemeasurable.ennreal_ofReal
  have hfin : (∫⁻ y, ∑' i, ENNReal.ofReal (f i y) ∂μ) ≠ ⊤ := by
    rw [MeasureTheory.lintegral_tsum hm]
    have h : ∀ i, (∫⁻ y, ENNReal.ofReal (f i y) ∂μ) =
        ENNReal.ofReal (∫ y, f i y ∂μ) :=
      fun i => (MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hi i)
        (Filter.Eventually.of_forall (hn i))).symm
    simp only [h]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => MeasureTheory.integral_nonneg (hn i)) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [MeasureTheory.ae_lt_top' (AEMeasurable.tsum hm) hfin] with y hy
  have ht := ENNReal.summable_toReal (ne_of_lt hy)
  simpa only [ENNReal.toReal_ofReal (hn _ y)] using ht

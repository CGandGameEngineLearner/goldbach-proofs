import Mathlib

theorem Conjectures.GeneralizedRamanujan.LocalWhittakerMass : (by
  classical
  exact ∀ (G : Type) [Group G] [MeasurableSpace G] (μ : MeasureTheory.Measure G) (J : Subgroup G) (χ : G →* ℂˣ) (f : G → ℂ), MeasurableSet (J : Set G) → 0 < μ (J : Set G) → μ (J : Set G) ≠ ⊤ → (∀ x ∈ J, f x=(χ x:ℂ)) → (∀ x ∉ J, f x=0) → let z := ∫ x, f x*(χ x:ℂ)⁻¹ ∂μ; z=((μ (J : Set G)).toReal:ℂ) ∧ z ≠ 0) := by
  intro G _ _ μ J χ f hJ hpos hne hJf hout
  have hfun : (fun x => f x * (χ x : ℂ)⁻¹) = (J : Set G).indicator (fun _ => (1 : ℂ)) := by
    funext x
    by_cases hx : x ∈ (J : Set G)
    · rw [Set.indicator_of_mem hx, hJf x hx]
      have hne0 : (χ x : ℂ) ≠ 0 := by
        exact_mod_cast (χ x).ne_zero
      exact mul_inv_cancel₀ hne0
    · rw [Set.indicator_of_notMem hx, hout x hx, zero_mul]
  have hint : (∫ x, f x * (χ x : ℂ)⁻¹ ∂μ) = ((μ (J : Set G)).toReal : ℂ) := by
    rw [hfun, MeasureTheory.integral_indicator_const (1 : ℂ) hJ]
    simp [MeasureTheory.Measure.real]
  constructor
  · exact hint
  · rw [hint]
    have hpos' : 0 < (μ (J : Set G)).toReal := ENNReal.toReal_pos hpos.ne' hne
    exact_mod_cast hpos'.ne'

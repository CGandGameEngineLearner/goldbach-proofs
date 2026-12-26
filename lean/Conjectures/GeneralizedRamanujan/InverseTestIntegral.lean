import Mathlib

/-- Source: EDGE-Public, function-field-ramanujan-and-reciprocity,
`02-local-parameters/paper.md` L178 (Book 2, Appendix A, item 1; C3 generic
temperedness of function-field diagonal / test-integral step).
For a right-invariant measure `μ`, a measurable subgroup `K` with `μ K = 1`
and a left-`K`-invariant coefficient function `d`, the indicator test integral
concentrated on the coset `K * (h⁻¹ * x)` evaluates to `d (h⁻¹ * x)`.
The support of the integrand is `K` translated on the right by `h⁻¹ * x`. -/
theorem Conjectures.GeneralizedRamanujan.InverseTestIntegral : (by
  classical
  exact ∀ (G : Type) [Group G] [MeasurableSpace G] [MeasurableMul G] (μ : MeasureTheory.Measure G) [MeasureTheory.Measure.IsMulRightInvariant μ] (K : Subgroup G) (d : G → ℂ), MeasurableSet (K : Set G) → μ (K : Set G)=1 → (∀ k ∈ K, ∀ y, d (k*y)=d y) → ∀ h x : G, (∫ t, if h⁻¹*(x*t⁻¹) ∈ K then d t else 0 ∂μ)=d (h⁻¹*x)) := by
  classical
  intro G _ _ _ μ _ K d hKmeas hKμ hd h x
  set c : G := h⁻¹ * x with hc
  -- the support `{t | h⁻¹ * (x * t⁻¹) ∈ K}` is the right translate `K * c`
  have hkey : ∀ t : G, (h⁻¹ * (x * t⁻¹) ∈ K) ↔ (t * c⁻¹ ∈ K) := by
    intro t
    have h1 : h⁻¹ * (x * t⁻¹) = (t * c⁻¹)⁻¹ := by
      rw [hc]; group
    rw [h1, K.inv_mem_iff]
  have hS : MeasurableSet {t : G | t * c⁻¹ ∈ K} :=
    hKmeas.preimage (measurable_mul_const c⁻¹)
  -- on the support the coefficient is constant with value `d c`
  have hfun : (fun t : G => if h⁻¹ * (x * t⁻¹) ∈ K then d t else 0)
      = {t : G | t * c⁻¹ ∈ K}.indicator (fun _ => d c) := by
    funext t
    by_cases ht : t * c⁻¹ ∈ K
    · have hdt : d t = d c := by
        have htt : t = (t * c⁻¹) * c := by group
        conv_lhs => rw [htt]
        exact hd (t * c⁻¹) ht c
      have hmem : h⁻¹ * (x * t⁻¹) ∈ K := (hkey t).2 ht
      simp [ht, hmem, hdt]
    · have hmem : ¬ (h⁻¹ * (x * t⁻¹) ∈ K) := by simpa [hkey t] using ht
      simp [ht, hmem]
  -- the support has measure one by right invariance
  have hμS : μ {t : G | t * c⁻¹ ∈ K} = 1 := by
    have h := MeasureTheory.measure_preimage_mul_right μ c⁻¹ (K : Set G)
    simpa [Set.preimage, hKμ] using h
  rw [hfun, MeasureTheory.integral_indicator_const (d c) hS]
  have hreal : μ.real {t : G | t * c⁻¹ ∈ K} = 1 := by
    unfold MeasureTheory.Measure.real
    rw [hμS]
    simp
  rw [hreal, one_smul]

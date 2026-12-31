import Mathlib

theorem Conjectures.EdgePublic.FerroTransversePointwiseConstant : (by
  classical
  exact (∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
 (m D : ℝ) (r S e : ℕ → ℝ) (B : ℕ → Set Ω) (G : Bool → ℕ → Ω → ℝ),
 0 < m → m ≤ 1/2 → 0 < D → Filter.Tendsto r Filter.atTop Filter.atTop →
 (∀ n, MeasurableSet (B n)) →
 (∀ i n, MeasureTheory.Integrable (G i n) μ) →
 (∀ n, 4*S n = (∫ ω, G true n ω ∂μ)+(∫ ω, G false n ω ∂μ)+e n) →
 Filter.Tendsto (fun n => r n*e n) Filter.atTop (nhds 0) →
 Filter.Tendsto (fun n => (μ (B n)).toReal) Filter.atTop (nhds ((2*m)^2)) →
 (∀ i, Filter.Tendsto (fun n => ∫ ω, |r n*G i n ω-
  (if ω ∈ B n then 1/(8*m*Real.pi*D) else 0)| ∂μ) Filter.atTop (nhds 0)) →
 Filter.Tendsto (fun n => r n*S n) Filter.atTop (nhds (m/(4*Real.pi*D))))) := by
  classical
  intro Ω inst μ prob m D r S e B G hm _ hD _ hB hG hS he hμ hL
  let c := 1 / (8 * m * Real.pi * D)
  have hlim (i : Bool) : Filter.Tendsto
      (fun n => r n * ∫ ω, G i n ω ∂μ) Filter.atTop (nhds ((2*m)^2 * c)) := by
    have hz : Filter.Tendsto
        (fun n => r n * (∫ ω, G i n ω ∂μ) - (μ (B n)).toReal * c)
        Filter.atTop (nhds 0) := by
      refine squeeze_zero_norm (fun n => ?_) (hL i)
      have h := MeasureTheory.norm_integral_le_integral_norm (μ := μ)
        (fun ω => r n * G i n ω - (B n).indicator (fun _ => c) ω)
      rw [MeasureTheory.integral_sub ((hG i n).const_mul (r n))
        ((MeasureTheory.integrable_const c).indicator (hB n)),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_indicator_const c (hB n),
        smul_eq_mul] at h
      simpa only [Real.norm_eq_abs, Set.indicator, MeasureTheory.measureReal_def, c] using h
    simpa only [sub_add_cancel, zero_add] using hz.add (hμ.mul_const c)
  have h := (((hlim true).add (hlim false)).add he).div_const 4
  have hc : ((2*m)^2 * c + (2*m)^2 * c + 0) / 4 = m/(4*Real.pi*D) := by
    dsimp [c]
    field_simp
    <;> ring
  rw [hc] at h
  refine h.congr' (Filter.Eventually.of_forall fun n => ?_)
  dsimp only
  linear_combination -(r n / 4) * hS n

module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Tactic

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace EHP

theorem ofReal_scaled_difference_balance (s c l : ℝ) (hs : 0 ≤ s)
    (hc : 0 ≤ c) (hl : 0 ≤ l) :
    ENNReal.ofReal (s * l) + ENNReal.ofReal (s * (c - l)) =
      ENNReal.ofReal (s * c) + ENNReal.ofReal (s * (l - c)) := by
  by_cases h : l ≤ c
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hs (sub_nonpos.mpr h)),
      add_zero, ← ENNReal.ofReal_add (mul_nonneg hs hl) (mul_nonneg hs (sub_nonneg.mpr h))]
    congr 1
    ring
  · have h' : c ≤ l := le_of_not_ge h
    rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hs (sub_nonpos.mpr h')),
      add_zero, ← ENNReal.ofReal_add (mul_nonneg hs hc) (mul_nonneg hs (sub_nonneg.mpr h'))]
    congr 1
    ring

/-- Positive and negative parts are kept separate before integration.
The identity is valid without subtracting extended integrals. -/
theorem integrated_scaled_difference_balance {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (L : X → ℝ≥0∞)
    (hL : AEMeasurable L μ) (hfinite : ∀ᵐ x ∂μ, L x ≠ ⊤)
    (s : ℝ) (hs : 0 ≤ s) (c : ℝ≥0∞) (hc : c ≠ ⊤) :
    ENNReal.ofReal s * (∫⁻ x, L x ∂μ) +
        (∫⁻ x, ENNReal.ofReal (s * (c.toReal - (L x).toReal)) ∂μ) =
      ENNReal.ofReal s * c +
        (∫⁻ x, ENNReal.ofReal (s * ((L x).toReal - c.toReal)) ∂μ) := by
  have he : ∀ᵐ x ∂μ,
      ENNReal.ofReal s * L x + ENNReal.ofReal (s * (c.toReal - (L x).toReal)) =
        ENNReal.ofReal s * c + ENNReal.ofReal (s * ((L x).toReal - c.toReal)) := by
    filter_upwards [hfinite] with x hx
    have H := ofReal_scaled_difference_balance s c.toReal (L x).toReal hs
      ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    simpa only [ENNReal.ofReal_mul hs, ENNReal.ofReal_toReal hx, ENNReal.ofReal_toReal hc] using H
  have H := lintegral_congr_ae he
  have hm : AEMeasurable (fun x => ENNReal.ofReal s * L x) μ := aemeasurable_const.mul hL
  rw [lintegral_add_left' hm,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one] at H
  exact H

end EHP

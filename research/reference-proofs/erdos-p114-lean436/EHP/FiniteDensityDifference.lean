module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace EHP

/-- A signed comparison of finite nonnegative integrals, without
using truncated subtraction in the extended nonnegative reals. -/
theorem abs_toReal_lintegral_sub_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f g : α → ℝ≥0∞)
    (hfm : AEMeasurable f μ) (hgm : AEMeasurable g μ)
    (hf : (∫⁻ z, f z ∂μ) ≠ ⊤) (hg : (∫⁻ z, g z ∂μ) ≠ ⊤) :
    |(∫⁻ z, f z ∂μ).toReal - (∫⁻ z, g z ∂μ).toReal| ≤
      (∫⁻ z, ENNReal.ofReal |(f z).toReal - (g z).toReal| ∂μ).toReal := by
  rw [← integral_toReal hfm (ae_lt_top' hfm hf),
    ← integral_toReal hgm (ae_lt_top' hgm hg),
    ← integral_sub (integrable_toReal_of_lintegral_ne_top hfm hf)
      (integrable_toReal_of_lintegral_ne_top hgm hg)]
  simpa only [Real.norm_eq_abs] using
    (norm_integral_le_lintegral_norm (μ := μ) (fun z => (f z).toReal - (g z).toReal))

end EHP

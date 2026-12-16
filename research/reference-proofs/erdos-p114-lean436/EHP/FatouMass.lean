module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace EHP

/-- Fatou's inequality with a nonnegative coefficient contribution and
a negative part whose integral vanishes. All limiting and domination
hypotheses are explicit; this is a measure-theoretic lemma. -/
theorem fatou_mass_of_vanishing_negative {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (A B N : ℕ → ℝ≥0∞) (a b : ℝ≥0∞) (f : ℕ → X → ℝ≥0∞) (g : X → ℝ≥0∞)
    (hA : Tendsto A atTop (𝓝 a)) (hB : Tendsto B atTop (𝓝 b))
    (hN : Tendsto N atTop (𝓝 0))
    (hm : ∀ k, AEMeasurable (f k) μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun k => f k x) atTop (𝓝 (g x)))
    (hbound : ∀ᶠ k in atTop, A k + ∫⁻ x, f k x ∂μ ≤ B k + N k) :
    a + ∫⁻ x, g x ∂μ ≤ b := by
  let H (k : ℕ) (x : X) := A k + f k x
  have hHm (k : ℕ) : AEMeasurable (H k) μ := aemeasurable_const.add (hm k)
  have hFatou : (∫⁻ x, a + g x ∂μ) ≤ liminf (fun k => ∫⁻ x, H k x ∂μ) atTop := by
    apply le_trans ?_ (lintegral_liminf_le' hHm)
    apply lintegral_mono_ae
    filter_upwards [hlim] with x hx
    exact ((hA.add hx).liminf_eq).symm.le
  have hconst (c : ℝ≥0∞) (h : X → ℝ≥0∞) :
      (∫⁻ x, c + h x ∂μ) = c + ∫⁻ x, h x ∂μ := by
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  rw [hconst] at hFatou
  have hupper : liminf (fun k => ∫⁻ x, H k x ∂μ) atTop ≤ b := by
    have hmono : (fun k => ∫⁻ x, H k x ∂μ) ≤ᶠ[atTop] (fun k => B k + N k) := by
      filter_upwards [hbound] with k hk
      simpa only [H, hconst] using hk
    have H' := liminf_le_liminf hmono
    have ht : Tendsto (fun k => B k + N k) atTop (𝓝 b) := by
      simpa only [add_zero] using hB.add hN
    exact H'.trans_eq ht.liminf_eq
  exact hFatou.trans hupper

end EHP

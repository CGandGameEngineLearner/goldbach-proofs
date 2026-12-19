module

public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal

namespace EHP

theorem limsup_lintegral_le_of_ae_limsup_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (F : ℕ → α → ℝ≥0∞) (f g : α → ℝ≥0∞)
    (hF : ∀ k, AEMeasurable (F k) μ) (hbound : ∀ k, F k ≤ᵐ[μ] g)
    (hfin : (∫⁻ x, g x ∂μ) ≠ ⊤)
    (hlim : ∀ᵐ x ∂μ, limsup (fun k => F k x) atTop ≤ f x) :
    limsup (fun k => ∫⁻ x, F k x ∂μ) atTop ≤ ∫⁻ x, f x ∂μ := by
  let G : ℕ → α → ℝ≥0∞ := fun k => (hF k).mk (F k)
  have heq (k : ℕ) : F k =ᵐ[μ] G k := (hF k).ae_eq_mk
  have hall : ∀ᵐ x ∂μ, ∀ k, F k x = G k x := ae_all_iff.mpr heq
  have hbound' (k : ℕ) : G k ≤ᵐ[μ] g := by
    filter_upwards [heq k, hbound k] with x hx hb
    rwa [← hx]
  have hint (k : ℕ) : (∫⁻ x, F k x ∂μ) = ∫⁻ x, G k x ∂μ := lintegral_congr_ae (heq k)
  simp_rw [hint]
  apply (limsup_lintegral_le g (fun k => (hF k).measurable_mk) hbound' hfin).trans
  apply lintegral_mono_ae
  filter_upwards [hall, hlim] with x hx hl
  simpa only [hx] using hl

end EHP

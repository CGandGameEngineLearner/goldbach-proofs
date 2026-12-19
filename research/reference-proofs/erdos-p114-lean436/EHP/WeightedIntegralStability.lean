module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Topology.Instances.ENNReal.Lemmas

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped Topology ENNReal

namespace EHP

theorem ennreal_tendsto_of_add_error (a b e : ℕ → ℝ≥0∞) (L : ℝ≥0∞)
    (hb : Tendsto b atTop (𝓝 L)) (he : Tendsto e atTop (𝓝 0))
    (hab : ∀ k, a k ≤ b k + e k) (hba : ∀ k, b k ≤ a k + e k) :
    Tendsto a atTop (𝓝 L) := by
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
  · have h := liminf_le_liminf (f := atTop) (Filter.Eventually.of_forall hba)
    rw [hb.liminf_eq] at h
    exact h.trans_eq (ENNReal.liminf_add_of_right_tendsto_zero he a)
  · have h := limsup_le_limsup (f := atTop) (Filter.Eventually.of_forall hab)
    exact h.trans_eq ((ENNReal.limsup_add_of_right_tendsto_zero he b).trans hb.limsup_eq)

theorem tendsto_lintegral_of_uniform_add_error {α : Type*} [MeasurableSpace α]
    (μ : ℕ → Measure α) (f : ℕ → α → ℝ≥0∞) (g : α → ℝ≥0∞)
    (L M : ℝ≥0∞) (e : ℕ → ℝ≥0∞) (hM : M ≠ ⊤)
    (hmass : Tendsto (fun k => μ k Set.univ) atTop (𝓝 M))
    (hg : Tendsto (fun k => ∫⁻ z, g z ∂μ k) atTop (𝓝 L))
    (he : Tendsto e atTop (𝓝 0))
    (hfg : ∀ k, ∀ᵐ z ∂μ k, f k z ≤ g z + e k)
    (hgf : ∀ k, ∀ᵐ z ∂μ k, g z ≤ f k z + e k) :
    Tendsto (fun k => ∫⁻ z, f k z ∂μ k) atTop (𝓝 L) := by
  have herr : Tendsto (fun k => e k * μ k Set.univ) atTop (𝓝 0) := by
    simpa only [zero_mul] using ENNReal.Tendsto.mul he (Or.inr hM) hmass (Or.inr (by simp))
  apply ennreal_tendsto_of_add_error _ _ _ L hg herr
  · intro k
    calc
      _ ≤ ∫⁻ z, g z + e k ∂μ k := lintegral_mono_ae (hfg k)
      _ = (∫⁻ z, g z ∂μ k) + e k * μ k Set.univ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const]
  · intro k
    calc
      _ ≤ ∫⁻ z, f k z + e k ∂μ k := lintegral_mono_ae (hgf k)
      _ = (∫⁻ z, f k z ∂μ k) + e k * μ k Set.univ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const]

end EHP

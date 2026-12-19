module

public import EHP.CircleMeasureContinuity
public import EHP.LemniscateUniformBound

@[expose] public section

noncomputable section

open Polynomial Filter Metric Set MeasureTheory
open scoped Topology ENNReal NNReal Classical BoundedContinuousFunction

namespace EHP

theorem tendsto_weighted_circle_length_nn
    (P : ℕ → ℂ[X]) (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (f : ℂ → ℝ≥0) (hf : Continuous f) :
    Tendsto (fun k => ∫⁻ z in lemniscate (P k), (f z : ℝ≥0∞) ∂(μH[1] : Measure ℂ)) atTop
      (𝓝 (∫⁻ z in lemniscate p, (f z : ℝ≥0∞) ∂(μH[1] : Measure ℂ))) := by
  obtain ⟨R, hR, hbound⟩ := exists_uniform_lemniscate_bound P p p.natDegree hn hP hd hc
  let K := closedBall (0 : ℂ) R ∪ lemniscate p
  have hK : IsCompact K := (isCompact_closedBall 0 R).union (isCompact_lemniscate p hn)
  obtain ⟨C, hC⟩ := (hK.image hf).bddAbove
  let g : ℂ →ᵇ ℝ≥0 := ⟨⟨fun z => min (f z) C, hf.min continuous_const⟩,
    isBounded_range_iff.mp ((isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) C)).isBounded.subset (by
      rintro y ⟨z, rfl⟩
      exact ⟨zero_le, min_le_right _ _⟩))⟩
  have hg (z : ℂ) (hz : z ∈ K) : g z = f z :=
    min_eq_left (hC ⟨z, hz, rfl⟩)
  have heqp : (∫⁻ z, (g z : ℝ≥0∞) ∂(circleArclengthMeasure p hn : Measure ℂ)) =
      ∫⁻ z in lemniscate p, (f z : ℝ≥0∞) ∂(μH[1] : Measure ℂ) := by
    apply setLIntegral_congr_fun (isClosed_lemniscate p).measurableSet
    intro z hz
    dsimp only
    rw [hg z (Or.inr hz)]
  have heqP (k : ℕ) : (∫⁻ z, (g z : ℝ≥0∞)
      ∂(circleArclengthMeasure (P k) (by rw [hd k]; exact hn) : Measure ℂ)) =
      ∫⁻ z in lemniscate (P k), (f z : ℝ≥0∞) ∂(μH[1] : Measure ℂ) := by
    apply setLIntegral_congr_fun (isClosed_lemniscate (P k)).measurableSet
    intro z hz
    dsimp only
    rw [hg z (Or.inl (by simpa only [mem_closedBall, dist_zero_right] using hbound k z hz))]
  have H := FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mp
    (tendsto_circleArclengthMeasure_of_coeff_tendsto P p hp hn hP hd hc) g
  simpa only [heqp, heqP] using H

theorem tendsto_weighted_circle_length
    (P : ℕ → ℂ[X]) (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (f : ℂ → ℝ) (hf : Continuous f) :
    Tendsto (fun k => ∫⁻ z in lemniscate (P k), ENNReal.ofReal (f z) ∂(μH[1] : Measure ℂ)) atTop
      (𝓝 (∫⁻ z in lemniscate p, ENNReal.ofReal (f z) ∂(μH[1] : Measure ℂ))) := by
  exact tendsto_weighted_circle_length_nn P p hp hn hP hd hc
    (fun z => (f z).toNNReal) (continuous_real_toNNReal.comp hf)

end EHP

module

public import EHP.WeightedCircleContinuity
public import EHP.WeightedIntegralStability
public import EHP.PolynomialWeightBounds
public import EHP.PolynomialScaleLength

@[expose] public section

noncomputable section

open Polynomial Filter Metric Set MeasureTheory
open scoped Topology ENNReal NNReal Classical

namespace EHP

theorem tendsto_polynomial_weighted_circle_length
    (P : ℕ → ℂ[X]) (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (B : ℕ → ℂ[X]) (b : ℂ[X]) (d : ℕ)
    (hB : ∀ k, (B k).natDegree ≤ d) (hb : b.natDegree ≤ d)
    (hBc : ∀ j, Tendsto (fun k => (B k).coeff j) atTop (𝓝 (b.coeff j))) :
    Tendsto (fun k => ∫⁻ z in lemniscate (P k), ENNReal.ofReal (‖(B k).eval z‖ ^ 2)
      ∂(μH[1] : Measure ℂ)) atTop
      (𝓝 (∫⁻ z in lemniscate p, ENNReal.ofReal (‖b.eval z‖ ^ 2) ∂(μH[1] : Measure ℂ))) := by
  obtain ⟨R, hR, hbound⟩ := exists_uniform_lemniscate_bound P p p.natDegree hn hP hd hc
  let C := polynomialDiskBound b d R
  let δ : ℕ → ℝ := fun k => polynomialDiskBound (B k - b) d R
  let e : ℕ → ℝ := fun k => δ k * (2 * C + δ k)
  have hC : 0 ≤ C := polynomialDiskBound_nonneg b d R hR.le
  have hδ (k : ℕ) : 0 ≤ δ k := polynomialDiskBound_nonneg _ d R hR.le
  have he (k : ℕ) : 0 ≤ e k :=
    mul_nonneg (hδ k) (add_nonneg (mul_nonneg (by norm_num) hC) (hδ k))
  have hδlim : Tendsto δ atTop (𝓝 0) := tendsto_polynomialDiskBound_sub B b d R hBc
  have helim : Tendsto e atTop (𝓝 0) := by
    simpa only [zero_mul] using hδlim.mul (tendsto_const_nhds.add hδlim)
  have herr (k : ℕ) (z : ℂ) (hz : z ∈ lemniscate (P k)) :
      |‖(B k).eval z‖ ^ 2 - ‖b.eval z‖ ^ 2| ≤ e k :=
    norm_sq_difference_le _ _ C (δ k) hC (hδ k)
      (norm_eval_le_polynomialDiskBound b d hb R hR.le z (hbound k z hz))
      (norm_eval_sub_le_polynomialDiskBound (B k) b d (hB k) hb R hR.le z (hbound k z hz))
  apply tendsto_lintegral_of_uniform_add_error
    (fun k => (μH[1] : Measure ℂ).restrict (lemniscate (P k)))
    (fun k z => ENNReal.ofReal (‖(B k).eval z‖ ^ 2))
    (fun z => ENNReal.ofReal (‖b.eval z‖ ^ 2)) _ (length p)
    (fun k => ENNReal.ofReal (e k)) (length_lt_top p hn).ne
  · simpa only [Measure.restrict_apply_univ, length] using
      tendsto_length_of_coeff_tendsto P p hp hn hP hd hc
  · exact tendsto_weighted_circle_length P p hp hn hP hd hc _ (by fun_prop)
  · simpa only [ENNReal.ofReal_zero, Function.comp_def] using ENNReal.continuous_ofReal.tendsto 0 |>.comp helim
  · intro k
    filter_upwards [ae_restrict_mem (isClosed_lemniscate (P k)).measurableSet] with z hz
    rw [← ENNReal.ofReal_add (sq_nonneg _) (he k)]
    exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp (herr k z hz)).2])
  · intro k
    filter_upwards [ae_restrict_mem (isClosed_lemniscate (P k)).measurableSet] with z hz
    rw [← ENNReal.ofReal_add (sq_nonneg _) (he k)]
    exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp (herr k z hz)).1])

theorem continuous_polynomial_weighted_circle_scaleRoots
    (p B : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree) :
    Continuous (fun t : ℂ => ∫⁻ z in lemniscate (p.scaleRoots t),
      ENNReal.ofReal (‖(B.scaleRoots t).eval z‖ ^ 2) ∂(μH[1] : Measure ℂ)) := by
  apply continuous_iff_seqContinuous.mpr
  intro a t ht
  apply tendsto_polynomial_weighted_circle_length
    (fun k => p.scaleRoots (a k)) (p.scaleRoots t) ((monic_scaleRoots_iff t).mpr hp)
    (by simpa only [natDegree_scaleRoots] using hn)
    (fun k => (monic_scaleRoots_iff (a k)).mpr hp)
    (fun k => by simp only [natDegree_scaleRoots])
    (fun j => by simp only [coeff_scaleRoots]; exact tendsto_const_nhds.mul (ht.pow _))
    (fun k => B.scaleRoots (a k)) (B.scaleRoots t) B.natDegree
    (fun k => by simp only [natDegree_scaleRoots, le_refl]) (by simp only [natDegree_scaleRoots, le_refl])
  intro j
  simp only [coeff_scaleRoots]
  exact tendsto_const_nhds.mul (ht.pow _)

end EHP

module

public import EHP.SampledProjectionRate
public import EHP.ProjectionSlopeSampling
public import EHP.TruncatedProjectionArea
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

noncomputable section

open Polynomial Complex MeasureTheory Filter Set
open scoped Topology ENNReal

namespace EHP

set_option maxHeartbeats 800000 in
theorem sampled_target_truncation_limit (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (hc : IsCentered p) (k : ℕ) (hk : 0 < k) (ψ : ℝ) :
    sampledLineDeficit p k ψ<⊤ ∧
      Tendsto (fun T : ℝ => 2*(p.natDegree:ℝ)*T-
        (1/2:ℝ)*(∫ z in {z : ℂ | ‖p.eval z‖≤T^p.natDegree},
          ‖p.derivative.eval z/p.eval z‖*
            sampledSine k (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg)))
        atTop (𝓝 (sampledLineDeficit p k ψ).toReal) := by
  let μ := volume.restrict (Icc (0:ℝ) Real.pi)
  let M := sampledProjectionDeficit p k ψ
  let D : ℝ → ℝ := fun θ => (M θ).toReal
  let A : ℝ → ℝ := fun θ => modelProjectionSlope p.natDegree
    (θ-(ψ-(k:ℝ)*θ)/(p.natDegree:ℝ))
  let J : ℝ → ℝ → ℝ := fun T θ =>
    projectionLength (targetDiskLineSlice p (ψ-(k:ℝ)*θ) T) θ
  let G : ℝ → ℝ → ℝ := fun T θ => A θ*T-J T θ
  obtain ⟨C,R,hC,hR,hgood⟩ := sampled_projection_uniform_rate p hp hn hc k ψ
  have hgoodμ : ∀ᵐ θ : ℝ ∂μ, M θ<⊤ ∧ ∀ T : ℝ, R≤T → |G T θ-D θ|≤C/T :=
    hgood.filter_mono (ae_mono Measure.restrict_le_self)
  let B : ℝ := 2*(p.natDegree:ℝ)*R+C/R
  let K : ℝ := B+C/R
  have hM : Measurable M := measurable_sampledProjectionDeficit p k ψ
  have hD : Measurable D := hM.ennreal_toReal
  have hA : Continuous A := (continuous_modelProjectionSlope p.natDegree).comp (by fun_prop)
  have hAi : Integrable A μ := hA.continuousOn.integrableOn_Icc
  have hG (T : ℝ) : Measurable (G T) :=
    (hA.measurable.mul_const T).sub (measurable_sampled_truncated_projection p k ψ T)
  have hDnon (θ : ℝ) : 0≤D θ := ENNReal.toReal_nonneg
  have hDb : ∀ᵐ θ : ℝ ∂μ, D θ≤B := by
    filter_upwards [hgoodμ] with θ hθ
    have hb := hθ.2 R le_rfl
    have hs := mul_le_mul_of_nonneg_right
      (modelProjectionSlope_le p.natDegree hn (θ-(ψ-(k:ℝ)*θ)/(p.natDegree:ℝ))) hR.le
    have hj := projectionLength_nonneg (targetDiskLineSlice p (ψ-(k:ℝ)*θ) R) θ
    have hh := (abs_le.mp hb).1
    dsimp only [G,J,A] at hh
    dsimp only [B]
    linarith
  have hDi : Integrable D μ := (integrable_const B).mono' hD.aestronglyMeasurable (by
    filter_upwards [hDb] with θ hθ
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hDnon θ)] using hθ)
  have hMf : (∫⁻ θ, M θ ∂μ)<⊤ := by
    have hb : ∀ᵐ θ ∂μ, M θ≤ENNReal.ofReal B := by
      filter_upwards [hgoodμ,hDb] with θ hθ hb
      rw [← ENNReal.ofReal_toReal hθ.1.ne]
      exact ENNReal.ofReal_le_ofReal hb
    apply (lintegral_mono_ae hb).trans_lt
    rw [lintegral_const]
    finiteness
  have hGb (T : ℝ) (hT : R≤T) : ∀ᵐ θ ∂μ, ‖G T θ‖≤K := by
    filter_upwards [hgoodμ,hDb] with θ hθ hb
    have hrate := abs_le.mp (hθ.2 T hT)
    have hdiv := div_le_div_of_nonneg_left hC.le hR hT
    have hnon := hDnon θ
    rw [Real.norm_eq_abs]
    apply abs_le.mpr
    dsimp only [K]
    constructor <;> linarith
  have hGi (T : ℝ) (hT : R≤T) : Integrable (G T) μ :=
    (integrable_const K).mono' (hG T).aestronglyMeasurable (hGb T hT)
  have hzero : Tendsto (fun T : ℝ => C/T) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using
      (tendsto_inv_atTop_zero.const_mul C : Tendsto (fun T : ℝ => C*T⁻¹) atTop (𝓝 (C*0)))
  have hlimθ : ∀ᵐ θ ∂μ, Tendsto (fun T : ℝ => G T θ) atTop (𝓝 (D θ)) := by
    filter_upwards [hgoodμ] with θ hθ
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun T => norm_nonneg (G T θ-D θ))) _ hzero
    filter_upwards [eventually_ge_atTop R] with T hT
    simpa only [Real.norm_eq_abs] using hθ.2 T hT
  have hlim := tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ => K)
    (Eventually.of_forall (fun T => (hG T).aestronglyMeasurable))
    (by filter_upwards [eventually_ge_atTop R] with T hT; exact hGb T hT)
    (integrable_const K : Integrable (fun _ : ℝ => K) μ) hlimθ
  have hDint : (∫ θ, D θ ∂μ)=(∫⁻ θ, M θ ∂μ).toReal :=
    integral_toReal hM.aemeasurable (hgoodμ.mono (fun _ h => h.1))
  have hval : (∫ θ, D θ ∂μ)/2=(sampledLineDeficit p k ψ).toReal := by
    rw [hDint]
    change (∫⁻ θ, M θ ∂μ).toReal/2=((2:ℝ≥0∞)⁻¹*(∫⁻ θ, M θ ∂μ)).toReal
    rw [ENNReal.toReal_mul,ENNReal.toReal_inv]
    norm_num
    ring
  constructor
  · change (2:ℝ≥0∞)⁻¹*(∫⁻ θ, M θ ∂μ)<⊤
    exact ENNReal.mul_lt_top (by norm_num) hMf
  · have hh := hlim.div_const 2
    rw [hval] at hh
    apply hh.congr'
    filter_upwards [eventually_ge_atTop R] with T hT
    have hJi : Integrable (J T) μ := by
      convert (hAi.mul_const T).sub (hGi T hT) using 1
      ext θ
      simp only [Pi.sub_apply,G]
      ring
    change (∫ θ in Icc (0:ℝ) Real.pi, (A θ*T-J T θ))/2=_
    rw [integral_sub (hAi.mul_const T) hJi,integral_mul_const]
    change ((∫ θ in Icc (0:ℝ) Real.pi,
      modelProjectionSlope p.natDegree (θ-(ψ-(k:ℝ)*θ)/(p.natDegree:ℝ)))*T-
        (∫ θ in Icc (0:ℝ) Real.pi,
          projectionLength (targetDiskLineSlice p (ψ-(k:ℝ)*θ) T) θ))/2=_
    rw [integral_modelProjectionSlope_sampled p.natDegree k hn ψ,
      integral_sampled_truncated_projection p hn k hk ψ T]
    ring

end EHP

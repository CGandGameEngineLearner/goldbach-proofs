import Mathlib
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.Defs
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.EulerLagrange
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.InteriorRegGL
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.StrictPosZeroAux
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.CompactnessAux
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.CompactnessBootAux
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.CompactnessBoot
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.CompactnessSub

open MeasureTheory Filter Topology BigOperators
open scoped Classical

namespace GeoFreeBdy
namespace Compact

open EL IntReg StrictPos

lemma hcomp_memLp_of_cont_ball {z₀ : ℂ} {r : ℝ} {f : ℂ → ℂ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (Metric.ball z₀ r)) := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball z₀ r)) := isFiniteMeasure_ball z₀ r
  obtain ⟨M, hM⟩ := (isCompact_closedBall z₀ r).exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable M
    ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun z hz => hM z (Metric.ball_subset_closedBall hz))

lemma hcomp_memLp_real_of_cont_ball {z₀ : ℂ} {r : ℝ} {f : ℂ → ℝ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (Metric.ball z₀ r)) := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball z₀ r)) := isFiniteMeasure_ball z₀ r
  obtain ⟨M, hM⟩ := (isCompact_closedBall z₀ r).exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable M
    ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun z hz => hM z (Metric.ball_subset_closedBall hz))

lemma memLp_conj {S : Set ℂ} {f : ℂ → ℂ} (hf : MemLp f 2 (volume.restrict S)) :
    MemLp (fun z => starRingEnd ℂ (f z)) 2 (volume.restrict S) :=
  hf.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun _ => by rw [Complex.norm_conj])

lemma memLp_mul_bdd_left {S : Set ℂ} {b f : ℂ → ℂ} {M : ℝ} (_hM : 0 ≤ M)
    (hb : AEStronglyMeasurable b (volume.restrict S))
    (hbd : ∀ᵐ z ∂(volume.restrict S), ‖b z‖ ≤ M)
    (hf : MemLp f 2 (volume.restrict S)) :
    MemLp (fun z => b z * f z) 2 (volume.restrict S) :=
  (hf.norm.const_mul M).mono' (hb.mul hf.aestronglyMeasurable)
    (hbd.mono fun z hz => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hz (norm_nonneg _))

lemma memLp_mul_bdd_right {S : Set ℂ} {f b : ℂ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hb : AEStronglyMeasurable b (volume.restrict S))
    (hbd : ∀ᵐ z ∂(volume.restrict S), ‖b z‖ ≤ M)
    (hf : MemLp f 2 (volume.restrict S)) :
    MemLp (fun z => f z * b z) 2 (volume.restrict S) := by
  simpa [mul_comm] using memLp_mul_bdd_left hM hb hbd hf

lemma tendsto_l2_mul_bdd {S : Set ℂ} {b : ℂ → ℂ} {M : ℝ} (_hM : 0 ≤ M)
    (hbd : ∀ᵐ z ∂(volume.restrict S), ‖b z‖ ≤ M)
    {u : ℕ → ℂ → ℂ} {u₀ : ℂ → ℂ}
    (ht : Tendsto (fun n => ∫ z in S, ‖u n z - u₀ z‖ ^ 2) atTop (𝓝 0))
    (hu_i : ∀ n, IntegrableOn (fun z => ‖u n z - u₀ z‖ ^ 2) S)
    (hub_i : ∀ n, IntegrableOn (fun z => ‖b z * u n z - b z * u₀ z‖ ^ 2) S) :
    Tendsto (fun n => ∫ z in S, ‖b z * u n z - b z * u₀ z‖ ^ 2) atTop (𝓝 0) :=
  squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun n => by
    exact (integral_mono_ae (hub_i n) ((hu_i n).const_mul (M ^ 2))
      (hbd.mono fun z hz => by
        dsimp only
        rw [← mul_sub, norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz 2) (sq_nonneg _))).trans_eq
      (integral_const_mul _ _))
    (by have h := ht.const_mul (M ^ 2); rwa [mul_zero] at h)

private lemma weak_subseq_comp {S : Set ℂ} {u : ℕ → ℂ → ℂ} {u₀ : ℂ → ℂ} {ψ : ℕ → ℕ}
    (hψ : StrictMono ψ)
    (hw : ∀ g : ℂ → ℂ, MemLp g 2 (volume.restrict S) →
      Tendsto (fun n => ∫ z in S, u n z * starRingEnd ℂ (g z)) atTop
        (𝓝 (∫ z in S, u₀ z * starRingEnd ℂ (g z)))) :
    ∀ g : ℂ → ℂ, MemLp g 2 (volume.restrict S) →
      Tendsto (fun n => ∫ z in S, u (ψ n) z * starRingEnd ℂ (g z)) atTop
        (𝓝 (∫ z in S, u₀ z * starRingEnd ℂ (g z))) :=
  fun g hg => (hw g hg).comp hψ.tendsto_atTop

private lemma weak_subseq_comp_real {S : Set ℂ} {u : ℕ → ℂ → ℝ} {u₀ : ℂ → ℝ} {ψ : ℕ → ℕ}
    (hψ : StrictMono ψ)
    (hw : ∀ g : ℂ → ℝ, MemLp g 2 (volume.restrict S) →
      Tendsto (fun n => ∫ z in S, u n z * g z) atTop (𝓝 (∫ z in S, u₀ z * g z))) :
    ∀ g : ℂ → ℝ, MemLp g 2 (volume.restrict S) →
      Tendsto (fun n => ∫ z in S, u (ψ n) z * g z) atTop (𝓝 (∫ z in S, u₀ z * g z)) :=
  fun g hg => (hw g hg).comp hψ.tendsto_atTop

private lemma l2_subseq_comp {S : Set ℂ} {u : ℕ → ℂ → ℂ} {u₀ : ℂ → ℂ} {ψ : ℕ → ℕ}
    (hψ : StrictMono ψ)
    (ht : Tendsto (fun n => ∫ z in S, ‖u n z - u₀ z‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z in S, ‖u (ψ n) z - u₀ z‖ ^ 2) atTop (𝓝 0) :=
  ht.comp hψ.tendsto_atTop

private lemma weak_real_to_c {S : Set ℂ} (hS : MeasurableSet S) {u : ℕ → ℂ → ℝ} {u₀ : ℂ → ℝ}
    (hu_l2 : ∀ n, MemLp (u n) 2 (volume.restrict S)) (hu0_l2 : MemLp u₀ 2 (volume.restrict S))
    (hw : ∀ g : ℂ → ℝ, MemLp g 2 (volume.restrict S) →
      Tendsto (fun n => ∫ z in S, u n z * g z) atTop (𝓝 (∫ z in S, u₀ z * g z))) :
    ∀ g : ℂ → ℂ, MemLp g 2 (volume.restrict S) →
      Tendsto (fun n => ∫ z in S, (u n z : ℂ) * starRingEnd ℂ (g z)) atTop
        (𝓝 (∫ z in S, (u₀ z : ℂ) * starRingEnd ℂ (g z))) := fun g hg => by
  have hre := hw (fun z => (g z).re) (Complex.reCLM.comp_memLp' hg)
  have him := hw (fun z => -(g z).im) (Complex.imCLM.comp_memLp' hg).neg
  have hcomb : Tendsto (fun n => ((∫ z in S, u n z * (g z).re : ℝ) : ℂ) +
      Complex.I * ((∫ z in S, u n z * (-(g z).im) : ℝ) : ℂ)) atTop
      (𝓝 (((∫ z in S, u₀ z * (g z).re : ℝ) : ℂ) + Complex.I * ((∫ z in S, u₀ z * (-(g z).im) : ℝ) : ℂ))) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hre).add
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp him).const_mul Complex.I)
  have hmerge : ∀ {w : ℂ → ℝ}, MemLp w 2 (volume.restrict S) →
      ((∫ z in S, w z * (g z).re : ℝ) : ℂ) + Complex.I * ((∫ z in S, w z * (-(g z).im) : ℝ) : ℂ) =
      ∫ z in S, (w z : ℂ) * starRingEnd ℂ (g z) := fun {w} hw_lp => by
    have hi1 : IntegrableOn (fun z => ((w z * (g z).re : ℝ) : ℂ)) S :=
      (hw_lp.integrable_mul (Complex.reCLM.comp_memLp' hg)).ofReal
    have hi2 : IntegrableOn (fun z => Complex.I * ((w z * (-(g z).im) : ℝ) : ℂ)) S :=
      ((hw_lp.integrable_mul (Complex.imCLM.comp_memLp' hg).neg).ofReal).const_mul Complex.I
    rw [← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_const_mul, ← integral_add hi1 hi2]
    exact setIntegral_congr_fun hS fun z _ => by
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  rw [hmerge hu0_l2] at hcomb
  exact hcomb.congr fun n => hmerge (hu_l2 n)

private lemma hasWeakGrad_of_lim {z₀ : ℂ} {r : ℝ} (_hr : 0 < r)
    {u ux uy : ℕ → ℂ → ℂ} {u₀ ux₀ uy₀ : ℂ → ℂ}
    (hu_cd : ∀ n, ContDiff ℝ smTop (u n))
    (hux_eq : ∀ n z, ux n z = deriv (fun t : ℝ => u n (z + (t : ℂ))) 0)
    (huy_eq : ∀ n z, uy n z = deriv (fun t : ℝ => u n (z + Complex.I * (t : ℂ))) 0)
    (hu_w : ∀ g : ℂ → ℂ, MemLp g 2 (volume.restrict (Metric.ball z₀ r)) →
      Tendsto (fun n => ∫ z in Metric.ball z₀ r, u n z * starRingEnd ℂ (g z)) atTop
        (𝓝 (∫ z in Metric.ball z₀ r, u₀ z * starRingEnd ℂ (g z))))
    (hux_w : ∀ g : ℂ → ℂ, MemLp g 2 (volume.restrict (Metric.ball z₀ r)) →
      Tendsto (fun n => ∫ z in Metric.ball z₀ r, ux n z * starRingEnd ℂ (g z)) atTop
        (𝓝 (∫ z in Metric.ball z₀ r, ux₀ z * starRingEnd ℂ (g z))))
    (huy_w : ∀ g : ℂ → ℂ, MemLp g 2 (volume.restrict (Metric.ball z₀ r)) →
      Tendsto (fun n => ∫ z in Metric.ball z₀ r, uy n z * starRingEnd ℂ (g z)) atTop
        (𝓝 (∫ z in Metric.ball z₀ r, uy₀ z * starRingEnd ℂ (g z)))) :
    HasWeakGrad (Metric.ball z₀ r) u₀ ux₀ uy₀ := by
  have h0_φ : ∀ (φ : ℂ → ℝ), tsupport φ ⊆ Metric.ball z₀ r → ∀ z, z ∉ Metric.ball z₀ r → φ z = 0 :=
    fun φ hts z hz => image_eq_zero_of_notMem_tsupport fun hm => hz (hts hm)
  constructor
  · intro φ hφ hcs hts
    have ht1 := hu_w (fun z => (dx φ z : ℂ)) (hcomp_memLp_of_cont_ball (Complex.continuous_ofReal.comp (contDiff_dx hφ).continuous))
    have ht2 := (hux_w (fun z => (φ z : ℂ)) (hcomp_memLp_of_cont_ball (Complex.continuous_ofReal.comp hφ.continuous))).neg
    have hcon : ∀ n, ∫ z in Metric.ball z₀ r, u n z * starRingEnd ℂ (dx φ z : ℂ) =
        -∫ z in Metric.ball z₀ r, ux n z * starRingEnd ℂ (φ z : ℂ) := fun n => by
      simp only [Complex.conj_ofReal]
      have hibp := integral_mul_dx_univ_c (hu_cd n) hφ hcs
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.ball z₀ r) (f := fun z => u n z * (dx φ z : ℂ))
            fun z hz => by rw [dx_zero_of_ev_zero (Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds fun hm => hz (hts hm)) fun _ hw => image_eq_zero_of_notMem_tsupport hw), Complex.ofReal_zero, mul_zero],
          ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.ball z₀ r) (f := fun z => deriv (fun t : ℝ => u n (z + (t : ℂ))) 0 * (φ z : ℂ))
            fun z hz => by rw [h0_φ φ hts z hz, Complex.ofReal_zero, mul_zero]] at hibp
      simpa [hux_eq n] using hibp
    have heq := tendsto_nhds_unique (ht1.congr hcon) ht2
    simpa [Complex.conj_ofReal] using heq
  · intro φ hφ hcs hts
    have ht1 := hu_w (fun z => (dy φ z : ℂ)) (hcomp_memLp_of_cont_ball (Complex.continuous_ofReal.comp (contDiff_dy hφ).continuous))
    have ht2 := (huy_w (fun z => (φ z : ℂ)) (hcomp_memLp_of_cont_ball (Complex.continuous_ofReal.comp hφ.continuous))).neg
    have hcon : ∀ n, ∫ z in Metric.ball z₀ r, u n z * starRingEnd ℂ (dy φ z : ℂ) =
        -∫ z in Metric.ball z₀ r, uy n z * starRingEnd ℂ (φ z : ℂ) := fun n => by
      simp only [Complex.conj_ofReal]
      have hibp := integral_mul_dy_univ_c (hu_cd n) hφ hcs
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.ball z₀ r) (f := fun z => u n z * (dy φ z : ℂ))
            fun z hz => by rw [dy_zero_of_ev_zero (Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds fun hm => hz (hts hm)) fun _ hw => image_eq_zero_of_notMem_tsupport hw), Complex.ofReal_zero, mul_zero],
          ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.ball z₀ r) (f := fun z => deriv (fun t : ℝ => u n (z + Complex.I * (t : ℂ))) 0 * (φ z : ℂ))
            fun z hz => by rw [h0_φ φ hts z hz, Complex.ofReal_zero, mul_zero]] at hibp
      simpa [huy_eq n] using hibp
    have heq := tendsto_nhds_unique (ht1.congr hcon) ht2
    simpa [Complex.conj_ofReal] using heq

private lemma weak_of_strong_l2 {S : Set ℂ}
    {u : ℕ → ℂ → ℂ} {u₀ : ℂ → ℂ}
    (hu_l2 : ∀ n, MemLp (u n) 2 (volume.restrict S)) (hu0_l2 : MemLp u₀ 2 (volume.restrict S))
    (ht : Tendsto (fun n => ∫ z in S, ‖u n z - u₀ z‖ ^ 2) atTop (𝓝 0)) :
    ∀ g : ℂ → ℂ, MemLp g 2 (volume.restrict S) →
      Tendsto (fun n => ∫ z in S, u n z * starRingEnd ℂ (g z)) atTop
        (𝓝 (∫ z in S, u₀ z * starRingEnd ℂ (g z))) := fun g hg => by
  let K := Real.sqrt (∫ z in S, ‖g z‖ ^ 2)
  have ht0 : Tendsto (fun n => Real.sqrt (∫ z in S, ‖u n z - u₀ z‖ ^ 2) * K) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.continuousAt.tendsto.comp ht).mul_const K
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht0 ε hε
  refine ⟨N, fun n hn => ?_⟩
  have hi1 : IntegrableOn (fun z => u n z * starRingEnd ℂ (g z)) S := (hu_l2 n).integrable_mul (memLp_conj hg)
  have hi2 : IntegrableOn (fun z => u₀ z * starRingEnd ℂ (g z)) S := hu0_l2.integrable_mul (memLp_conj hg)
  rw [dist_eq_norm, ← integral_sub hi1 hi2]
  have heq : (fun z => u n z * starRingEnd ℂ (g z) - u₀ z * starRingEnd ℂ (g z)) =
      fun z => (u n z - u₀ z) * starRingEnd ℂ (g z) := funext fun _ => by ring
  rw [heq]
  have hhold := integral_mul_norm_le_Lp_mul_Lq (p := 2) (q := 2) (μ := volume.restrict S)
    (by constructor <;> norm_num) ((hu_l2 n).sub hu0_l2) (memLp_conj hg)
  have hcs : ‖∫ z in S, (u n z - u₀ z) * starRingEnd ℂ (g z)‖ ≤
      Real.sqrt (∫ z in S, ‖u n z - u₀ z‖ ^ 2) * K := by
    have h1 : (∫ z in S, ‖(u n z - u₀ z) * starRingEnd ℂ (g z)‖) =
        ∫ z in S, ‖(u n - u₀) z‖ * ‖starRingEnd ℂ (g z)‖ := by
      simp_rw [norm_mul, Pi.sub_apply]
    have h2 : (∫ z in S, ‖(u n - u₀) z‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = Real.sqrt (∫ z in S, ‖u n z - u₀ z‖ ^ 2) := by
      simp_rw [Pi.sub_apply, Real.rpow_two, Real.sqrt_eq_rpow]
    have h3 : (∫ z in S, ‖starRingEnd ℂ (g z)‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = K := by
      simp_rw [Complex.norm_conj, Real.rpow_two]; exact (Real.sqrt_eq_rpow _).symm
    rw [h2, h3] at hhold
    exact (norm_integral_le_integral_norm _).trans (h1.le.trans hhold)
  have hlt := hN n hn; rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
  exact hcs.trans_lt hlt

private lemma deriv_ofReal_pair {f : ℂ → ℝ} (hf : ContDiff ℝ smTop f) (z : ℂ) :
    deriv (fun t : ℝ => (f (z + (t : ℂ)) : ℂ)) 0 = (dx f z : ℂ) ∧
    deriv (fun t : ℝ => (f (z + Complex.I * (t : ℂ)) : ℂ)) 0 = (dy f z : ℂ) := by
  have hofR : ∀ {g : ℝ → ℝ} {d : ℝ}, HasDerivAt g d 0 →
      deriv (fun t : ℝ => (g t : ℂ)) 0 = (d : ℂ) := fun {g d} hg => by
    have hd : HasDerivAt (fun t : ℝ => (g t : ℂ)) (d : ℂ) 0 := by
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have h0 := hasDerivAt_iff_tendsto_slope_zero.mp hg
      refine ((Complex.continuous_ofReal.tendsto d).comp h0).congr fun t => ?_
      change ((t⁻¹ • (g (0 + t) - g 0) : ℝ) : ℂ) = t⁻¹ • ((g (0 + t) : ℂ) - (g 0 : ℂ))
      rw [Complex.real_smul, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_sub]
    exact hd.deriv
  have hd_line : ∀ (v : ℂ), HasDerivAt (fun t : ℝ => f (z + (t : ℝ) • v)) (fderiv ℝ f z v) 0 := fun v => by
    have hl : HasDerivAt (fun t : ℝ => z + (t : ℝ) • v) v 0 := by
      have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
      simpa only [one_smul, id_eq] using h1
    have h0 := (hf.differentiable smTop_ne_zero (z + (0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt 0 hl
    rwa [zero_smul, add_zero] at h0
  have hx : HasDerivAt (fun t : ℝ => f (z + (t : ℂ))) (dx f z) 0 := by
    have h1 := hd_line 1
    rw [← dx_eq_fderiv (hf.differentiable smTop_ne_zero z)] at h1
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp [Complex.real_smul])
  have hy : HasDerivAt (fun t : ℝ => f (z + Complex.I * (t : ℂ))) (dy f z) 0 := by
    have h1 := hd_line Complex.I
    rw [← dy_eq_fderiv (hf.differentiable smTop_ne_zero z)] at h1
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp [Complex.real_smul, mul_comm])
  exact ⟨hofR hx, hofR hy⟩

private lemma intOn_ball_sum3 {z₀ : ℂ} {r : ℝ} {f₁ f₂ f₃ : ℂ → ℝ}
    (h1 : Continuous f₁) (h2 : Continuous f₂) (h3 : Continuous f₃) :
    IntegrableOn (fun z => f₁ z ^ 2 + f₂ z ^ 2 + f₃ z ^ 2) (Metric.ball z₀ r) :=
  ((hcomp_memLp_real_of_cont_ball h1).integrable_sq.add
    (hcomp_memLp_real_of_cont_ball h2).integrable_sq).add
    (hcomp_memLp_real_of_cont_ball h3).integrable_sq

private lemma intOn_ball_sum6 {z₀ : ℂ} {r : ℝ} {f₁ f₂ f₃ g₁ g₂ g₃ : ℂ → ℝ}
    (h1 : Continuous f₁) (h2 : Continuous f₂) (h3 : Continuous f₃)
    (h4 : Continuous g₁) (h5 : Continuous g₂) (h6 : Continuous g₃) :
    IntegrableOn (fun z => f₁ z ^ 2 + f₂ z ^ 2 + f₃ z ^ 2 + g₁ z ^ 2 + g₂ z ^ 2 + g₃ z ^ 2) (Metric.ball z₀ r) :=
  (((intOn_ball_sum3 h1 h2 h3).add (hcomp_memLp_real_of_cont_ball h4).integrable_sq).add
    (hcomp_memLp_real_of_cont_ball h5).integrable_sq).add
    (hcomp_memLp_real_of_cont_ball h6).integrable_sq

private lemma intOn_ball_mono_r1 {z₀ : ℂ} {r₁ r₀ C : ℝ} (hle : r₁ ≤ r₀)
    {f g : ℂ → ℝ} (hf : IntegrableOn f (Metric.ball z₀ r₀)) (hg : IntegrableOn g (Metric.ball z₀ r₀))
    (hf_nn : ∀ z, 0 ≤ f z) (hfg : ∀ z, f z ≤ g z) (hbd : ∫ z in Metric.ball z₀ r₀, g z ≤ C) :
    ∫ z in Metric.ball z₀ r₁, f z ≤ C :=
  (setIntegral_mono_set hf (Filter.Eventually.of_forall hf_nn)
    (Filter.Eventually.of_forall (Metric.ball_subset_ball hle))).trans
    ((setIntegral_mono_on hf hg Metric.isOpen_ball.measurableSet fun z _ => hfg z).trans hbd)

/-- Bundled subsequence + strong/weak `L²` limits on `ball z₀ (3 * r₀ / 4)`. -/
structure LocalLimitData (Ω : Set ℂ) (k a s q H : ℂ → ℝ) (U : ℕ → Field)
    (M_P : ℝ) (B_lim : ℂ → ℝ) (z₀ : ℂ) (r₀ : ℝ) where
  σ : ℕ → ℕ
  hσ_mono : StrictMono σ
  W : ℕ → Field
  hW_ok : ∀ n, okS (W n)
  hW_norm : ∀ n z, ‖(W n).1 z‖ = ‖(U (σ n)).1 z‖
  hW_B : ∀ n z, B (W n) z = B (U (σ n)) z
  hW_E : ∀ n, energy Ω k a s q H (W n) = energy Ω k a s q H (U (σ n))
  hW_div : ∀ n, ∀ z ∈ Metric.ball z₀ r₀, dx (W n).2.1 z + dy (W n).2.2 z = 0
  P₀ : ℂ → ℂ
  Px₀ : ℂ → ℂ
  Py₀ : ℂ → ℂ
  A₁ : ℂ → ℂ
  A₂ : ℂ → ℂ
  A₁x : ℂ → ℂ
  A₁y : ℂ → ℂ
  A₂x : ℂ → ℂ
  A₂y : ℂ → ℂ
  covX₀ : ℂ → ℂ
  covY₀ : ℂ → ℂ
  Y : ℂ → ℝ
  Yx : ℂ → ℝ
  Yy : ℂ → ℝ
  hA_re : ∀ z, (A₁ z).im = 0 ∧ (A₂ z).im = 0 ∧ (A₁x z).im = 0 ∧ (A₁y z).im = 0 ∧
    (A₂x z).im = 0 ∧ (A₂y z).im = 0
  hP0_lp : MemLp P₀ 2 (volume.restrict (Metric.ball z₀ (3 * r₀ / 4)))
  hPx0_lp : MemLp Px₀ 2 (volume.restrict (Metric.ball z₀ (3 * r₀ / 4)))
  hPy0_lp : MemLp Py₀ 2 (volume.restrict (Metric.ball z₀ (3 * r₀ / 4)))
  hA1_lp : MemLp A₁ 2 (volume.restrict (Metric.ball z₀ (3 * r₀ / 4)))
  hA2_lp : MemLp A₂ 2 (volume.restrict (Metric.ball z₀ (3 * r₀ / 4)))
  hA1x_lp : MemLp A₁x 2 (volume.restrict (Metric.ball z₀ (3 * r₀ / 4)))
  hA1y_lp : MemLp A₁y 2 (volume.restrict (Metric.ball z₀ (3 * r₀ / 4)))
  hA2x_lp : MemLp A₂x 2 (volume.restrict (Metric.ball z₀ (3 * r₀ / 4)))
  hA2y_lp : MemLp A₂y 2 (volume.restrict (Metric.ball z₀ (3 * r₀ / 4)))
  hcovX0_lp : MemLp covX₀ 2 (volume.restrict (Metric.ball z₀ (3 * r₀ / 4)))
  hcovY0_lp : MemLp covY₀ 2 (volume.restrict (Metric.ball z₀ (3 * r₀ / 4)))
  hP_s : Tendsto (fun n => ∫ z in Metric.ball z₀ (3 * r₀ / 4), ‖(W n).1 z - P₀ z‖ ^ 2) atTop (𝓝 0)
  hA1_s : Tendsto (fun n => ∫ z in Metric.ball z₀ (3 * r₀ / 4), ‖((W n).2.1 z : ℂ) - A₁ z‖ ^ 2) atTop (𝓝 0)
  hA2_s : Tendsto (fun n => ∫ z in Metric.ball z₀ (3 * r₀ / 4), ‖((W n).2.2 z : ℂ) - A₂ z‖ ^ 2) atTop (𝓝 0)
  hP_w : ∀ g : ℂ → ℂ, MemLp g 2 (volume.restrict (Metric.ball z₀ (3 * r₀ / 4))) →
    Tendsto (fun n => ∫ z in Metric.ball z₀ (3 * r₀ / 4), (W n).1 z * starRingEnd ℂ (g z)) atTop
      (𝓝 (∫ z in Metric.ball z₀ (3 * r₀ / 4), P₀ z * starRingEnd ℂ (g z)))
  hPx_w : ∀ g : ℂ → ℂ, MemLp g 2 (volume.restrict (Metric.ball z₀ (3 * r₀ / 4))) →
    Tendsto (fun n => ∫ z in Metric.ball z₀ (3 * r₀ / 4), deriv (fun t : ℝ => (W n).1 (z + (t : ℂ))) 0 * starRingEnd ℂ (g z)) atTop
      (𝓝 (∫ z in Metric.ball z₀ (3 * r₀ / 4), Px₀ z * starRingEnd ℂ (g z)))
  hPy_w : ∀ g : ℂ → ℂ, MemLp g 2 (volume.restrict (Metric.ball z₀ (3 * r₀ / 4))) →
    Tendsto (fun n => ∫ z in Metric.ball z₀ (3 * r₀ / 4), deriv (fun t : ℝ => (W n).1 (z + Complex.I * (t : ℂ))) 0 * starRingEnd ℂ (g z)) atTop
      (𝓝 (∫ z in Metric.ball z₀ (3 * r₀ / 4), Py₀ z * starRingEnd ℂ (g z)))
  hcovX_w : ∀ g : ℂ → ℂ, MemLp g 2 (volume.restrict (Metric.ball z₀ (3 * r₀ / 4))) →
    Tendsto (fun n => ∫ z in Metric.ball z₀ (3 * r₀ / 4), covX (W n) z * starRingEnd ℂ (g z)) atTop
      (𝓝 (∫ z in Metric.ball z₀ (3 * r₀ / 4), covX₀ z * starRingEnd ℂ (g z)))
  hcovY_w : ∀ g : ℂ → ℂ, MemLp g 2 (volume.restrict (Metric.ball z₀ (3 * r₀ / 4))) →
    Tendsto (fun n => ∫ z in Metric.ball z₀ (3 * r₀ / 4), covY (W n) z * starRingEnd ℂ (g z)) atTop
      (𝓝 (∫ z in Metric.ball z₀ (3 * r₀ / 4), covY₀ z * starRingEnd ℂ (g z)))
  hP0_bdd : ∀ᵐ z ∂(volume.restrict (Metric.ball z₀ (3 * r₀ / 4))), ‖P₀ z‖ ≤ M_P
  hP_bdd_n : ∀ n, ∀ᵐ z ∂(volume.restrict (Metric.ball z₀ (3 * r₀ / 4))), ‖(W n).1 z‖ ≤ M_P
  hwgP : HasWeakGrad (Metric.ball z₀ (3 * r₀ / 4)) P₀ Px₀ Py₀
  hwgA1 : HasWeakGrad (Metric.ball z₀ (3 * r₀ / 4)) A₁ A₁x A₁y
  hwgA2 : HasWeakGrad (Metric.ball z₀ (3 * r₀ / 4)) A₂ A₂x A₂y
  hcovX_eq : covX₀ =ᵐ[volume.restrict (Metric.ball z₀ (3 * r₀ / 4))] (fun z => Px₀ z - Complex.I * A₁ z * P₀ z)
  hcovY_eq : covY₀ =ᵐ[volume.restrict (Metric.ball z₀ (3 * r₀ / 4))] (fun z => Py₀ z - Complex.I * A₂ z * P₀ z)
  hdiv0 : ∀ᵐ z ∂(volume.restrict (Metric.ball z₀ (3 * r₀ / 4))), A₁x z + A₂y z = 0
  hB_eq_ae : ∀ᵐ z ∂(volume.restrict (Metric.ball z₀ (3 * r₀ / 4))), (B_lim z : ℂ) = A₂x z - A₁y z
  hY_def : ∀ z, Y z = a z * B_lim z - H z
  hY_l2 : MemLp (fun z => (Y z : ℂ)) 2 (volume.restrict (Metric.ball z₀ (3 * r₀ / 4)))
  hYx_l2 : MemLp (fun z => (Yx z : ℂ)) 2 (volume.restrict (Metric.ball z₀ (3 * r₀ / 4)))
  hYy_l2 : MemLp (fun z => (Yy z : ℂ)) 2 (volume.restrict (Metric.ball z₀ (3 * r₀ / 4)))
  hYx_def : ∀ᵐ z ∂(volume.restrict (Metric.ball z₀ (3 * r₀ / 4))), Yx z = -k z * (starRingEnd ℂ (P₀ z) * (Py₀ z - Complex.I * A₂ z * P₀ z)).im
  hYy_def : ∀ᵐ z ∂(volume.restrict (Metric.ball z₀ (3 * r₀ / 4))), Yy z = k z * (starRingEnd ℂ (P₀ z) * (Px₀ z - Complex.I * A₁ z * P₀ z)).im
  C_A : ℝ
  C_cov : ℝ
  C_P_H1 : ℝ
  hCA_nn : 0 ≤ C_A
  hCcov_nn : 0 ≤ C_cov
  hCPH1_nn : 0 ≤ C_P_H1
  hA_r1 : ∀ n, ∫ z in Metric.ball z₀ (3 * r₀ / 4),
    ((W n).2.1 z ^ 2 + dx (W n).2.1 z ^ 2 + dy (W n).2.1 z ^ 2 +
     (W n).2.2 z ^ 2 + dx (W n).2.2 z ^ 2 + dy (W n).2.2 z ^ 2) ≤ C_A
  hcov_r1 : ∀ n, ∫ z in Metric.ball z₀ (3 * r₀ / 4), ‖covX (W n) z‖ ^ 2 ≤ C_cov ∧
    ∫ z in Metric.ball z₀ (3 * r₀ / 4), ‖covY (W n) z‖ ^ 2 ≤ C_cov
  hpx_bd : ∀ n, ∫ z in Metric.ball z₀ (3 * r₀ / 4), ‖deriv (fun t : ℝ => (W n).1 (z + (t : ℂ))) 0‖ ^ 2 ≤ C_P_H1
  hpy_bd : ∀ n, ∫ z in Metric.ball z₀ (3 * r₀ / 4), ‖deriv (fun t : ℝ => (W n).1 (z + Complex.I * (t : ℂ))) 0‖ ^ 2 ≤ C_P_H1

/-- Extract Coulomb-gauged sequence and uniform `H¹`/`L²` bounds on `ball z₀ r₀` and `ball z₀ (3 * r₀ / 4)`. -/
private lemma gl_coulomb_bounds {Ω : Set ℂ} {k a s q H : ℂ → ℝ}
    (hΩ : SmoothDom Ω) (hc : CoeffsOk Ω k a s q H)
    {U : ℕ → Field} {M_P E_max : ℝ}
    (hU_ok : ∀ n, okS (U n)) (hP_bd : ∀ n, ∀ z ∈ Ω, ‖(U n).1 z‖ ≤ M_P) (_hMP_nn : 0 ≤ M_P)
    (hE_bd : ∀ n, energy Ω k a s q H (U n) ≤ E_max)
    {z₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀) (hcl_Ω : Metric.closedBall z₀ r₀ ⊆ Ω) :
    ∃ (V : ℕ → Field) (C_A C_cov C_P_H1 : ℝ),
      0 ≤ C_A ∧ 0 ≤ C_cov ∧ 0 ≤ C_P_H1 ∧
      (∀ n, okS (V n)) ∧
      (∀ n z, ‖(V n).1 z‖ = ‖(U n).1 z‖) ∧
      (∀ n z, B (V n) z = B (U n) z) ∧
      (∀ n, energy Ω k a s q H (V n) = energy Ω k a s q H (U n)) ∧
      (∀ n, ∀ z ∈ Metric.ball z₀ r₀, dx (V n).2.1 z + dy (V n).2.2 z = 0) ∧
      (∀ n, ∫ z in Metric.ball z₀ r₀,
        ((V n).2.1 z ^ 2 + dx (V n).2.1 z ^ 2 + dy (V n).2.1 z ^ 2 +
         (V n).2.2 z ^ 2 + dx (V n).2.2 z ^ 2 + dy (V n).2.2 z ^ 2) ≤ C_A) ∧
      (∀ n, ∫ z in Metric.ball z₀ r₀,
        (‖(V n).1 z‖ ^ 2 + ‖deriv (fun t : ℝ => (V n).1 (z + (t : ℂ))) 0‖ ^ 2 +
         ‖deriv (fun t : ℝ => (V n).1 (z + Complex.I * (t : ℂ))) 0‖ ^ 2) ≤ C_P_H1) ∧
      (∀ n, ∫ z in Metric.ball z₀ r₀, (‖covX (V n) z‖ ^ 2 + ‖covY (V n) z‖ ^ 2) ≤ C_cov) := by
  have hcl_ne : (closure Ω).Nonempty := ⟨z₀, subset_closure (hcl_Ω (Metric.mem_closedBall_self hr₀.le))⟩
  obtain ⟨z_Ω_bd, hz_bd⟩ := hΩ.2.2.1.isBounded.subset_ball (0 : ℂ)
  let R_Ω : ℝ := max z_Ω_bd 1
  have hRΩ : 0 < R_Ω := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hΩ_sub : Ω ⊆ Metric.ball (0 : ℂ) R_Ω :=
    subset_closure.trans (hz_bd.trans (Metric.ball_subset_ball (le_max_left _ _)))
  obtain ⟨C_BS, hCBS_nn, hgauge⟩ := biot_savart_coulomb_gauge hΩ hRΩ hΩ_sub hr₀ hcl_Ω
  obtain ⟨zk, hzk, hk_min⟩ := hΩ.2.2.1.exists_isMinOn hcl_ne hc.1.continuous.continuousOn
  obtain ⟨za, hza, ha_min⟩ := hΩ.2.2.1.exists_isMinOn hcl_ne hc.2.1.continuous.continuousOn
  let k_lo := k zk; let a_lo := a za
  have hk_lo_pos : 0 < k_lo := (hc.2.2.2.2.2 zk hzk).1
  have ha_lo_pos : 0 < a_lo := (hc.2.2.2.2.2 za hza).2.1
  obtain ⟨Ma0, hMa0⟩ := hΩ.2.2.1.exists_bound_of_continuousOn hc.2.1.continuous.continuousOn
  obtain ⟨MH0, hMH0⟩ := hΩ.2.2.1.exists_bound_of_continuousOn hc.2.2.2.2.1.continuous.continuousOn
  let a_hi := max Ma0 0; let M_H := max MH0 0
  have ha_hi_bd : ∀ z ∈ closure Ω, a z ≤ a_hi := fun z hz => (le_abs_self _).trans ((by simpa [Real.norm_eq_abs] using hMa0 z hz : |a z| ≤ Ma0).trans (le_max_left _ _))
  have hH_bd : ∀ z ∈ closure Ω, |H z| ≤ M_H := fun z hz => (by simpa [Real.norm_eq_abs] using hMH0 z hz : |H z| ≤ MH0).trans (le_max_left _ _)
  have hvol_Ω_lt : volume Ω < ⊤ := (measure_mono subset_closure).trans_lt hΩ.2.2.1.measure_lt_top
  let C_B : ℝ := 2 / a_lo ^ 2 * (2 * a_hi * max E_max 0 + M_H ^ 2 * (volume Ω).toReal)
  have hCB_nn : 0 ≤ C_B := by positivity
  have hB_bd : ∀ n, ∫ z in Ω, B (U n) z ^ 2 ≤ C_B := fun n => by
    have hdens_i : IntegrableOn (dens k a s q H (U n)) Ω :=
      intOn_of_contOn_compact hΩ.2.2.1 (by
        have h1 : ContinuousOn (fun z => k z * (‖covX (U n) z‖ ^ 2 + ‖covY (U n) z‖ ^ 2)) (closure Ω) :=
          (hc.1.continuous.mul (((contDiff_covX (hU_ok n)).continuous.norm.pow 2).add ((contDiff_covY (hU_ok n)).continuous.norm.pow 2))).continuousOn
        have h2 : ContinuousOn (fun z => (a z * B (U n) z - H z) ^ 2 / a z) (closure Ω) :=
          (((hc.2.1.continuous.mul (contDiff_B (hU_ok n)).continuous).sub hc.2.2.2.2.1.continuous).pow 2).continuousOn.div
            hc.2.1.continuous.continuousOn fun z hz => (hc.2.2.2.2.2 z hz).2.1.ne'
        have h3 : ContinuousOn (fun z => s z / 4 * (q z - ‖(U n).1 z‖ ^ 2) ^ 2) (closure Ω) :=
          ((hc.2.2.1.continuous.div_const 4).mul ((hc.2.2.2.1.continuous.sub ((hU_ok n).1.continuous.norm.pow 2)).pow 2)).continuousOn
        exact (((h1.add h2).add h3).div_const 2).congr fun _ _ => rfl)
    have hpt : ∀ z ∈ Ω, B (U n) z ^ 2 ≤ 2 / a_lo ^ 2 * (2 * a_hi * dens k a s q H (U n) z + M_H ^ 2) := fun z hz => by
      have ha_p : 0 < a z := (hc.2.2.2.2.2 z (subset_closure hz)).2.1
      have ha_ge : a_lo ≤ a z := ha_min (subset_closure hz)
      have ha_le : a z ≤ a_hi := ha_hi_bd z (subset_closure hz)
      have hk_p := (hc.2.2.2.2.2 z (subset_closure hz)).1
      have hs_p := (hc.2.2.2.2.2 z (subset_closure hz)).2.2.1
      have hY_le : Yfield a H (U n) z ^ 2 ≤ 2 * a_hi * dens k a s q H (U n) z := by
        have hd : Yfield a H (U n) z ^ 2 / a z ≤ 2 * dens k a s q H (U n) z := by
          dsimp [dens, Yfield]
          nlinarith [sq_nonneg ‖covX (U n) z‖, sq_nonneg ‖covY (U n) z‖,
            sq_nonneg (q z - ‖(U n).1 z‖ ^ 2), hk_p, hs_p]
        calc Yfield a H (U n) z ^ 2 = a z * (Yfield a H (U n) z ^ 2 / a z) := (mul_div_cancel₀ _ ha_p.ne').symm
          _ ≤ a_hi * (2 * dens k a s q H (U n) z) := mul_le_mul ha_le hd (by positivity) (le_max_right _ _)
          _ = 2 * a_hi * dens k a s q H (U n) z := by ring
      have hH2 : H z ^ 2 ≤ M_H ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) (hH_bd z (subset_closure hz)) 2; rwa [sq_abs] at this
      have hab : (a z * B (U n) z) ^ 2 ≤ 2 * (Yfield a H (U n) z ^ 2 + H z ^ 2) := by
        have heq : a z * B (U n) z = Yfield a H (U n) z + H z := by dsimp [Yfield]; ring
        rw [heq]; nlinarith [sq_nonneg (Yfield a H (U n) z - H z)]
      have h1 : a_lo ^ 2 * B (U n) z ^ 2 ≤ 2 * (2 * a_hi * dens k a s q H (U n) z + M_H ^ 2) :=
        calc a_lo ^ 2 * B (U n) z ^ 2 ≤ a z ^ 2 * B (U n) z ^ 2 :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha_lo_pos.le ha_ge 2) (sq_nonneg _)
          _ = (a z * B (U n) z) ^ 2 := (mul_pow _ _ 2).symm
          _ ≤ 2 * (Yfield a H (U n) z ^ 2 + H z ^ 2) := hab
          _ ≤ 2 * (2 * a_hi * dens k a s q H (U n) z + M_H ^ 2) := by linarith
      calc B (U n) z ^ 2 = (a_lo ^ 2)⁻¹ * (a_lo ^ 2 * B (U n) z ^ 2) := by field_simp [ha_lo_pos.ne']
        _ ≤ (a_lo ^ 2)⁻¹ * (2 * (2 * a_hi * dens k a s q H (U n) z + M_H ^ 2)) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 2 / a_lo ^ 2 * (2 * a_hi * dens k a s q H (U n) z + M_H ^ 2) := by ring
    have hiB := intOn_of_contOn_compact hΩ.2.2.1 ((contDiff_B (hU_ok n)).continuous.pow 2).continuousOn
    have hiR1 : IntegrableOn (fun z => 2 * a_hi * dens k a s q H (U n) z) Ω := hdens_i.const_mul (2 * a_hi)
    have hiR2 : IntegrableOn (fun _ : ℂ => M_H ^ 2) Ω := integrableOn_const (hs := hvol_Ω_lt.ne)
    have hiR : IntegrableOn (fun z => 2 * a_hi * dens k a s q H (U n) z + M_H ^ 2) Ω := hiR1.add hiR2
    refine (setIntegral_mono_on hiB (hiR.const_mul (2 / a_lo ^ 2)) hΩ.1.measurableSet hpt).trans ?_
    rw [integral_const_mul, integral_add hiR1 hiR2,
        integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real]
    dsimp [C_B]
    have hE := (hE_bd n).trans (le_max_left E_max 0)
    exact mul_le_mul_of_nonneg_left (by
      have hE' : 2 * a_hi * ∫ z in Ω, dens k a s q H (U n) z ≤ 2 * a_hi * max E_max 0 :=
        mul_le_mul_of_nonneg_left hE (by positivity)
      linarith) (by positivity)
  choose V hV_ok hV_norm hV_B hV_E hV_div hV_H1 using fun n => hgauge (U n) (hU_ok n)
  have hB0_Ω : Metric.ball z₀ r₀ ⊆ Ω := Metric.ball_subset_closedBall.trans hcl_Ω
  let C_A : ℝ := C_BS * C_B
  have hCA_nn : 0 ≤ C_A := mul_nonneg hCBS_nn hCB_nn
  have hA_H1_bd : ∀ n, ∫ z in Metric.ball z₀ r₀,
      ((V n).2.1 z ^ 2 + dx (V n).2.1 z ^ 2 + dy (V n).2.1 z ^ 2 +
       (V n).2.2 z ^ 2 + dx (V n).2.2 z ^ 2 + dy (V n).2.2 z ^ 2) ≤ C_A := fun n =>
    (hV_H1 n).trans (mul_le_mul_of_nonneg_left (hB_bd n) hCBS_nn)
  let C_cov : ℝ := 2 / k_lo * max E_max 0
  have hCcov_nn : 0 ≤ C_cov := by positivity
  have hcov_bd : ∀ n, ∫ z in Metric.ball z₀ r₀, (‖covX (V n) z‖ ^ 2 + ‖covY (V n) z‖ ^ 2) ≤ C_cov := fun n => by
    have hdens_i : IntegrableOn (dens k a s q H (V n)) Ω :=
      intOn_of_contOn_compact hΩ.2.2.1 (by
        have h1 : ContinuousOn (fun z => k z * (‖covX (V n) z‖ ^ 2 + ‖covY (V n) z‖ ^ 2)) (closure Ω) :=
          (hc.1.continuous.mul (((contDiff_covX (hV_ok n)).continuous.norm.pow 2).add ((contDiff_covY (hV_ok n)).continuous.norm.pow 2))).continuousOn
        have h2 : ContinuousOn (fun z => (a z * B (V n) z - H z) ^ 2 / a z) (closure Ω) :=
          (((hc.2.1.continuous.mul (contDiff_B (hV_ok n)).continuous).sub hc.2.2.2.2.1.continuous).pow 2).continuousOn.div
            hc.2.1.continuous.continuousOn fun z hz => (hc.2.2.2.2.2 z hz).2.1.ne'
        have h3 : ContinuousOn (fun z => s z / 4 * (q z - ‖(V n).1 z‖ ^ 2) ^ 2) (closure Ω) :=
          ((hc.2.2.1.continuous.div_const 4).mul ((hc.2.2.2.1.continuous.sub ((hV_ok n).1.continuous.norm.pow 2)).pow 2)).continuousOn
        exact (((h1.add h2).add h3).div_const 2).congr fun _ _ => rfl)
    have hpt : ∀ z ∈ Ω, ‖covX (V n) z‖ ^ 2 + ‖covY (V n) z‖ ^ 2 ≤ 2 / k_lo * dens k a s q H (V n) z := fun z hz => by
      have hk_ge := hk_min (subset_closure hz)
      have ha_p := (hc.2.2.2.2.2 z (subset_closure hz)).2.1
      have hs_p := (hc.2.2.2.2.2 z (subset_closure hz)).2.2.1
      have h1 : k_lo * (‖covX (V n) z‖ ^ 2 + ‖covY (V n) z‖ ^ 2) ≤ 2 * dens k a s q H (V n) z := by
        have h2 : k z * (‖covX (V n) z‖ ^ 2 + ‖covY (V n) z‖ ^ 2) ≤ 2 * dens k a s q H (V n) z := by
          dsimp [dens]
          have : 0 ≤ (a z * B (V n) z - H z) ^ 2 / a z := by positivity
          have : 0 ≤ s z / 4 * (q z - ‖(V n).1 z‖ ^ 2) ^ 2 := by positivity
          linarith
        exact (mul_le_mul_of_nonneg_right hk_ge (by positivity)).trans h2
      calc ‖covX (V n) z‖ ^ 2 + ‖covY (V n) z‖ ^ 2
          = k_lo⁻¹ * (k_lo * (‖covX (V n) z‖ ^ 2 + ‖covY (V n) z‖ ^ 2)) := by field_simp [hk_lo_pos.ne']
        _ ≤ k_lo⁻¹ * (2 * dens k a s q H (V n) z) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 2 / k_lo * dens k a s q H (V n) z := by ring
    have hi_c : IntegrableOn (fun z => ‖covX (V n) z‖ ^ 2 + ‖covY (V n) z‖ ^ 2) Ω :=
      intOn_of_contOn_compact hΩ.2.2.1 (((contDiff_covX (hV_ok n)).continuous.norm.pow 2).add ((contDiff_covY (hV_ok n)).continuous.norm.pow 2)).continuousOn
    exact (setIntegral_mono_set hi_c (Filter.Eventually.of_forall fun _ => by positivity) (Filter.Eventually.of_forall hB0_Ω)).trans
      ((setIntegral_mono_on hi_c (hdens_i.const_mul (2 / k_lo)) hΩ.1.measurableSet hpt).trans (by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left ((hV_E n k a s q H).le.trans ((hE_bd n).trans (le_max_left _ _))) (by positivity)))
  let C_P_H1 : ℝ := M_P ^ 2 * (volume (Metric.ball z₀ r₀)).toReal + 2 * (C_cov + M_P ^ 2 * C_A)
  have hCPH1_nn : 0 ≤ C_P_H1 := by positivity
  have hP_H1_bd : ∀ n, ∫ z in Metric.ball z₀ r₀,
      (‖(V n).1 z‖ ^ 2 + ‖deriv (fun t : ℝ => (V n).1 (z + (t : ℂ))) 0‖ ^ 2 +
       ‖deriv (fun t : ℝ => (V n).1 (z + Complex.I * (t : ℂ))) 0‖ ^ 2) ≤ C_P_H1 := fun n => by
    have hpt : ∀ z ∈ Metric.ball z₀ r₀,
        ‖(V n).1 z‖ ^ 2 + ‖deriv (fun t : ℝ => (V n).1 (z + (t : ℂ))) 0‖ ^ 2 +
          ‖deriv (fun t : ℝ => (V n).1 (z + Complex.I * (t : ℂ))) 0‖ ^ 2 ≤
        M_P ^ 2 + 2 * (‖covX (V n) z‖ ^ 2 + ‖covY (V n) z‖ ^ 2) +
          2 * M_P ^ 2 * ((V n).2.1 z ^ 2 + dx (V n).2.1 z ^ 2 + dy (V n).2.1 z ^ 2 +
            (V n).2.2 z ^ 2 + dx (V n).2.2 z ^ 2 + dy (V n).2.2 z ^ 2) := fun z hz => by
      have hPz : ‖(V n).1 z‖ ≤ M_P := by rw [hV_norm n z]; exact hP_bd n z (hB0_Ω hz)
      have hP2 : ‖(V n).1 z‖ ^ 2 ≤ M_P ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hPz 2
      have hdx_bd : ‖deriv (fun t : ℝ => (V n).1 (z + (t : ℂ))) 0‖ ^ 2 ≤
          2 * ‖covX (V n) z‖ ^ 2 + 2 * M_P ^ 2 * (V n).2.1 z ^ 2 := by
        have heq : deriv (fun t : ℝ => (V n).1 (z + (t : ℂ))) 0 = covX (V n) z + Complex.I * ((V n).2.1 z : ℂ) * (V n).1 z := by
          dsimp [covX]; ring
        rw [heq]
        have ht := norm_add_le (covX (V n) z) (Complex.I * ((V n).2.1 z : ℂ) * (V n).1 z)
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at ht
        have hsq := pow_le_pow_left₀ (norm_nonneg _) ht 2
        have ha : (|(V n).2.1 z| * ‖(V n).1 z‖) ^ 2 ≤ M_P ^ 2 * (V n).2.1 z ^ 2 := by
          rw [mul_pow, sq_abs]; exact (mul_le_mul_of_nonneg_left hP2 (sq_nonneg _)).trans_eq (mul_comm _ _)
        nlinarith [hsq, sq_nonneg (‖covX (V n) z‖ - |(V n).2.1 z| * ‖(V n).1 z‖), ha]
      have hdy_bd : ‖deriv (fun t : ℝ => (V n).1 (z + Complex.I * (t : ℂ))) 0‖ ^ 2 ≤
          2 * ‖covY (V n) z‖ ^ 2 + 2 * M_P ^ 2 * (V n).2.2 z ^ 2 := by
        have heq : deriv (fun t : ℝ => (V n).1 (z + Complex.I * (t : ℂ))) 0 = covY (V n) z + Complex.I * ((V n).2.2 z : ℂ) * (V n).1 z := by
          dsimp [covY]; ring
        rw [heq]
        have ht := norm_add_le (covY (V n) z) (Complex.I * ((V n).2.2 z : ℂ) * (V n).1 z)
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at ht
        have hsq := pow_le_pow_left₀ (norm_nonneg _) ht 2
        have ha : (|(V n).2.2 z| * ‖(V n).1 z‖) ^ 2 ≤ M_P ^ 2 * (V n).2.2 z ^ 2 := by
          rw [mul_pow, sq_abs]; exact (mul_le_mul_of_nonneg_left hP2 (sq_nonneg _)).trans_eq (mul_comm _ _)
        nlinarith [hsq, sq_nonneg (‖covY (V n) z‖ - |(V n).2.2 z| * ‖(V n).1 z‖), ha]
      nlinarith [hP2, hdx_bd, hdy_bd, sq_nonneg (dx (V n).2.1 z), sq_nonneg (dy (V n).2.1 z),
        sq_nonneg (dx (V n).2.2 z), sq_nonneg (dy (V n).2.2 z), sq_nonneg M_P]
    have hpx_c : Continuous (fun z => deriv (fun t : ℝ => (V n).1 (z + (t : ℂ))) 0) :=
      (((hV_ok n).1.continuous_fderiv smTop_ne_zero).clm_apply continuous_const).congr fun z => (deriv_x_eq_fderiv ((hV_ok n).1.differentiable smTop_ne_zero z)).symm
    have hpy_c : Continuous (fun z => deriv (fun t : ℝ => (V n).1 (z + Complex.I * (t : ℂ))) 0) :=
      (((hV_ok n).1.continuous_fderiv smTop_ne_zero).clm_apply continuous_const).congr fun z => (deriv_y_eq_fderiv ((hV_ok n).1.differentiable smTop_ne_zero z)).symm
    have hi_lhs : IntegrableOn (fun z => ‖(V n).1 z‖ ^ 2 + ‖deriv (fun t : ℝ => (V n).1 (z + (t : ℂ))) 0‖ ^ 2 +
        ‖deriv (fun t : ℝ => (V n).1 (z + Complex.I * (t : ℂ))) 0‖ ^ 2) (Metric.ball z₀ r₀) :=
      (((hcomp_memLp_of_cont_ball (hV_ok n).1.continuous).norm.integrable_sq).add
        ((hcomp_memLp_of_cont_ball hpx_c).norm.integrable_sq)).add ((hcomp_memLp_of_cont_ball hpy_c).norm.integrable_sq)
    have hi_1 : IntegrableOn (fun _ : ℂ => M_P ^ 2) (Metric.ball z₀ r₀) := integrableOn_const (hs := measure_ball_lt_top.ne)
    have hi_2 : IntegrableOn (fun z => ‖covX (V n) z‖ ^ 2 + ‖covY (V n) z‖ ^ 2) (Metric.ball z₀ r₀) :=
      ((hcomp_memLp_of_cont_ball (contDiff_covX (hV_ok n)).continuous).norm.integrable_sq).add
        ((hcomp_memLp_of_cont_ball (contDiff_covY (hV_ok n)).continuous).norm.integrable_sq)
    have hi_3 : IntegrableOn (fun z => (V n).2.1 z ^ 2 + dx (V n).2.1 z ^ 2 + dy (V n).2.1 z ^ 2 +
        (V n).2.2 z ^ 2 + dx (V n).2.2 z ^ 2 + dy (V n).2.2 z ^ 2) (Metric.ball z₀ r₀) :=
      intOn_ball_sum6 (hV_ok n).2.1.continuous (contDiff_dx (hV_ok n).2.1).continuous (contDiff_dy (hV_ok n).2.1).continuous
        (hV_ok n).2.2.continuous (contDiff_dx (hV_ok n).2.2).continuous (contDiff_dy (hV_ok n).2.2).continuous
    have hi_12 : IntegrableOn (fun z => M_P ^ 2 + 2 * (‖covX (V n) z‖ ^ 2 + ‖covY (V n) z‖ ^ 2)) (Metric.ball z₀ r₀) :=
      hi_1.add (hi_2.const_mul 2)
    have hi_rhs : IntegrableOn (fun z => M_P ^ 2 + 2 * (‖covX (V n) z‖ ^ 2 + ‖covY (V n) z‖ ^ 2) +
        2 * M_P ^ 2 * ((V n).2.1 z ^ 2 + dx (V n).2.1 z ^ 2 + dy (V n).2.1 z ^ 2 +
          (V n).2.2 z ^ 2 + dx (V n).2.2 z ^ 2 + dy (V n).2.2 z ^ 2)) (Metric.ball z₀ r₀) :=
      hi_12.add (hi_3.const_mul (2 * M_P ^ 2))
    refine (setIntegral_mono_on hi_lhs hi_rhs Metric.isOpen_ball.measurableSet hpt).trans ?_
    rw [integral_add hi_12 (hi_3.const_mul (2 * M_P ^ 2)), integral_add hi_1 (hi_2.const_mul 2),
        integral_const_mul, integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real]
    dsimp [C_P_H1]; nlinarith [hcov_bd n, hA_H1_bd n, sq_nonneg M_P]
  exact ⟨V, C_A, C_cov, C_P_H1, hCA_nn, hCcov_nn, hCPH1_nn, hV_ok, hV_norm, hV_B, fun n => hV_E n k a s q H, hV_div, hA_H1_bd, hP_H1_bd, hcov_bd⟩

/-- Helper: identify `cov₀ =ᵐ ∂P₀ - i A P₀` from weak/strong `L²` limits on `ball z₀ r₁`. -/
private lemma cov_eq_ae_of_weak {z₀ : ℂ} {r₁ M_P C_A : ℝ} (hr₁_pos : 0 < r₁)
    (hMP_nn : 0 ≤ M_P) (hCA_nn : 0 ≤ C_A)
    {Pn dPn_val An covn : ℕ → ℂ → ℂ} {P₀ dP₀ A₀ cov₀ : ℂ → ℂ}
    (hPn_lp : ∀ n, MemLp (Pn n) 2 (volume.restrict (Metric.ball z₀ r₁)))
    (hAn_lp : ∀ n, MemLp (An n) 2 (volume.restrict (Metric.ball z₀ r₁)))
    (_hcovn_lp : ∀ n, MemLp (covn n) 2 (volume.restrict (Metric.ball z₀ r₁)))
    (hP0_lp : MemLp P₀ 2 (volume.restrict (Metric.ball z₀ r₁)))
    (hdP0_lp : MemLp dP₀ 2 (volume.restrict (Metric.ball z₀ r₁)))
    (hA0_lp : MemLp A₀ 2 (volume.restrict (Metric.ball z₀ r₁)))
    (hcov0_lp : MemLp cov₀ 2 (volume.restrict (Metric.ball z₀ r₁)))
    (hP0_bdd : ∀ᵐ z ∂(volume.restrict (Metric.ball z₀ r₁)), ‖P₀ z‖ ≤ M_P)
    (hAn_bd : ∀ n, ∫ z in Metric.ball z₀ r₁, ‖An n z‖ ^ 2 ≤ C_A)
    (hcov_def : ∀ n z, covn n z = dPn_val n z - Complex.I * An n z * Pn n z)
    (hdPn_lp : ∀ n, MemLp (dPn_val n) 2 (volume.restrict (Metric.ball z₀ r₁)))
    (hP_s : Tendsto (fun n => ∫ z in Metric.ball z₀ r₁, ‖Pn n z - P₀ z‖ ^ 2) atTop (𝓝 0))
    (hcov_w : ∀ g : ℂ → ℂ, MemLp g 2 (volume.restrict (Metric.ball z₀ r₁)) →
      Tendsto (fun n => ∫ z in Metric.ball z₀ r₁, covn n z * starRingEnd ℂ (g z)) atTop
        (𝓝 (∫ z in Metric.ball z₀ r₁, cov₀ z * starRingEnd ℂ (g z))))
    (hdP_w : ∀ g : ℂ → ℂ, MemLp g 2 (volume.restrict (Metric.ball z₀ r₁)) →
      Tendsto (fun n => ∫ z in Metric.ball z₀ r₁, dPn_val n z * starRingEnd ℂ (g z)) atTop
        (𝓝 (∫ z in Metric.ball z₀ r₁, dP₀ z * starRingEnd ℂ (g z))))
    (hA_w : ∀ g : ℂ → ℂ, MemLp g 2 (volume.restrict (Metric.ball z₀ r₁)) →
      Tendsto (fun n => ∫ z in Metric.ball z₀ r₁, An n z * starRingEnd ℂ (g z)) atTop
        (𝓝 (∫ z in Metric.ball z₀ r₁, A₀ z * starRingEnd ℂ (g z)))) :
    cov₀ =ᵐ[volume.restrict (Metric.ball z₀ r₁)] (fun z => dP₀ z - Complex.I * A₀ z * P₀ z) := by
  have hAP_lp : MemLp (fun z => A₀ z * P₀ z) 2 (volume.restrict (Metric.ball z₀ r₁)) :=
    memLp_mul_bdd_right hMP_nn hP0_lp.aestronglyMeasurable hP0_bdd hA0_lp
  refine (ae_eq_of_integral_mul_eq_zero_ball hr₁_pos (hcov0_lp.sub (hdP0_lp.sub (hAP_lp.const_mul Complex.I))) ?_).mono
    fun z hz => by
      dsimp only [Pi.sub_apply, Pi.zero_apply] at hz
      rw [← mul_assoc] at hz; exact sub_eq_zero.mp hz
  intro φ hφ _ _
  obtain ⟨Mφ0, hMφ0⟩ := (isCompact_closedBall z₀ r₁).exists_bound_of_continuousOn hφ.continuous.continuousOn
  let Mφ := max Mφ0 0
  have hMφ_nn : 0 ≤ Mφ := le_max_right _ _
  have hφ_bd : ∀ᵐ z ∂(volume.restrict (Metric.ball z₀ r₁)), ‖(φ z : ℂ)‖ ≤ Mφ :=
    (ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun z hz => by
      rw [Complex.norm_real]; exact (hMφ0 z (Metric.ball_subset_closedBall hz)).trans (le_max_left _ _)
  have hφ_lp := hcomp_memLp_of_cont_ball (z₀ := z₀) (r := r₁) (Complex.continuous_ofReal.comp hφ.continuous)
  have ht_l := hcov_w (fun z => (φ z : ℂ)) hφ_lp
  have ht_dp := hdP_w (fun z => (φ z : ℂ)) hφ_lp
  have hPφ_s : Tendsto (fun n => ∫ z in Metric.ball z₀ r₁, ‖(φ z : ℂ) * starRingEnd ℂ (Pn n z) - (φ z : ℂ) * starRingEnd ℂ (P₀ z)‖ ^ 2) atTop (𝓝 0) :=
    tendsto_l2_mul_bdd hMφ_nn hφ_bd (hP_s.congr fun n => setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z _ => by
      rw [← map_sub, Complex.norm_conj])
      (fun n => ((memLp_conj (hPn_lp n)).sub (memLp_conj hP0_lp)).norm.integrable_sq)
      (fun n => ((memLp_mul_bdd_left hMφ_nn hφ_lp.aestronglyMeasurable hφ_bd (memLp_conj (hPn_lp n))).sub
        (memLp_mul_bdd_left hMφ_nn hφ_lp.aestronglyMeasurable hφ_bd (memLp_conj hP0_lp))).norm.integrable_sq)
  have ht_ap := tendsto_integral_weak_mul_strong Metric.isOpen_ball.measurableSet hCA_nn
    hAn_lp hA0_lp hAn_bd
    (fun n => memLp_mul_bdd_left hMφ_nn hφ_lp.aestronglyMeasurable hφ_bd (memLp_conj (hPn_lp n)))
    (memLp_mul_bdd_left hMφ_nn hφ_lp.aestronglyMeasurable hφ_bd (memLp_conj hP0_lp))
    hPφ_s hA_w
  have hlim_eq : ∫ z in Metric.ball z₀ r₁, cov₀ z * (φ z : ℂ) =
      ∫ z in Metric.ball z₀ r₁, (dP₀ z - Complex.I * A₀ z * P₀ z) * (φ z : ℂ) := by
    have hsub := ht_dp.sub (ht_ap.const_mul Complex.I)
    have hlim_r : (∫ z in Metric.ball z₀ r₁, dP₀ z * starRingEnd ℂ (φ z : ℂ)) -
        Complex.I * (∫ z in Metric.ball z₀ r₁, A₀ z * starRingEnd ℂ ((Complex.ofReal ∘ φ) z * starRingEnd ℂ (P₀ z))) =
        ∫ z in Metric.ball z₀ r₁, (dP₀ z - Complex.I * A₀ z * P₀ z) * (φ z : ℂ) := by
      have hi1 := hdP0_lp.integrable_mul (memLp_conj hφ_lp)
      have hi2 := (hA0_lp.integrable_mul (memLp_conj (memLp_mul_bdd_left hMφ_nn hφ_lp.aestronglyMeasurable hφ_bd (memLp_conj hP0_lp)))).const_mul Complex.I
      rw [← integral_const_mul]
      refine (MeasureTheory.integral_sub hi1 hi2).symm.trans (setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z _ => ?_)
      simp only [Pi.mul_apply, Function.comp_apply, Complex.conj_ofReal, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]; ring
    rw [hlim_r] at hsub
    have ht_l' : Tendsto (fun n => ∫ z in Metric.ball z₀ r₁, covn n z * starRingEnd ℂ (φ z : ℂ)) atTop
        (𝓝 (∫ z in Metric.ball z₀ r₁, cov₀ z * (φ z : ℂ))) := by simpa [Complex.conj_ofReal] using ht_l
    refine tendsto_nhds_unique (ht_l'.congr fun n => ?_) hsub
    have hi1 := (hdPn_lp n).integrable_mul (memLp_conj hφ_lp)
    have hi2 := ((hAn_lp n).integrable_mul
      (memLp_conj (memLp_mul_bdd_left hMφ_nn hφ_lp.aestronglyMeasurable hφ_bd (memLp_conj (hPn_lp n))))).const_mul Complex.I
    rw [← integral_const_mul]
    refine ((MeasureTheory.integral_sub hi1 hi2).symm.trans (setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z _ => ?_)).symm
    simp only [Pi.mul_apply, Function.comp_apply, hcov_def, Complex.conj_ofReal, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]; ring
  have hi1 : IntegrableOn (fun z => cov₀ z * (φ z : ℂ)) (Metric.ball z₀ r₁) :=
    IntegrableOn.congr_fun (hcov0_lp.integrable_mul hφ_lp) (fun _ _ => rfl) Metric.isOpen_ball.measurableSet
  have hi2 : IntegrableOn (fun z => (dP₀ z - Complex.I * A₀ z * P₀ z) * (φ z : ℂ)) (Metric.ball z₀ r₁) :=
    IntegrableOn.congr_fun ((hdP0_lp.sub (hAP_lp.const_mul Complex.I)).integrable_mul hφ_lp)
      (fun z _ => by dsimp only [Pi.sub_apply, Pi.mul_apply, Function.comp_apply]; ring) Metric.isOpen_ball.measurableSet
  have heq0 : (fun z => (cov₀ - (dP₀ - fun x => Complex.I * (A₀ x * P₀ x))) z * (φ z : ℂ)) =
      fun z => cov₀ z * (φ z : ℂ) - (dP₀ z - Complex.I * A₀ z * P₀ z) * (φ z : ℂ) := funext fun z => by
    dsimp only [Pi.sub_apply]; ring
  rw [heq0, MeasureTheory.integral_sub hi1 hi2, sub_eq_zero]; exact hlim_eq

private lemma real_H1_to_complex_bd {z₀ : ℂ} {r₀ C_A : ℝ} {f : ℂ → ℝ} (hf : ContDiff ℝ smTop f)
    (h : ∫ z in Metric.ball z₀ r₀, (f z ^ 2 + dx f z ^ 2 + dy f z ^ 2) ≤ C_A) :
    ∫ z in Metric.ball z₀ r₀,
      (‖(f z : ℂ)‖ ^ 2 + ‖deriv (fun t : ℝ => (f (z + (t : ℂ)) : ℂ)) 0‖ ^ 2 +
       ‖deriv (fun t : ℝ => (f (z + Complex.I * (t : ℂ)) : ℂ)) 0‖ ^ 2) ≤ C_A := by
  refine (le_of_eq (setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z _ => ?_)).trans h
  have hp := deriv_ofReal_pair hf z
  rw [hp.1, hp.2]; simp [Complex.norm_real, sq_abs]

private lemma rellich_real_subseq {z₀ : ℂ} {r₀ r₁ C_A : ℝ}
    (hr₁_pos : 0 < r₁) (hr₁_lt : r₁ < r₀) (hCA_nn : 0 ≤ C_A)
    {f : ℕ → ℂ → ℝ} (hf : ∀ n, ContDiff ℝ smTop (f n))
    (hbd : ∀ n, ∫ z in Metric.ball z₀ r₀, (f n z ^ 2 + dx (f n) z ^ 2 + dy (f n) z ^ 2) ≤ C_A) :
    ∃ (φ : ℕ → ℕ) (L : ℂ → ℂ), StrictMono φ ∧ (∀ z, (L z).im = 0) ∧
      MemLp L 2 (volume.restrict (Metric.ball z₀ r₁)) ∧
      Tendsto (fun n => ∫ z in Metric.ball z₀ r₁, ‖((f (φ n) z : ℂ) - L z)‖ ^ 2) atTop (𝓝 0) := by
  obtain ⟨φ, Lc, hφ, hLc_lp, hL_t⟩ := rellich_ball_subseq hr₁_pos hr₁_lt hCA_nn
    (fun n => Complex.ofRealCLM.contDiff.comp (hf n))
    (fun n => real_H1_to_complex_bd (hf n) (hbd n))
  let L : ℂ → ℂ := fun z => ((Lc z).re : ℂ)
  have hL_lp : MemLp L 2 (volume.restrict (Metric.ball z₀ r₁)) :=
    Complex.ofRealCLM.comp_memLp' (Complex.reCLM.comp_memLp' hLc_lp)
  refine ⟨φ, L, hφ, fun _ => rfl, hL_lp,
    squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_) hL_t⟩
  refine setIntegral_mono_on
    (((hcomp_memLp_of_cont_ball (Complex.continuous_ofReal.comp (hf (φ n)).continuous)).sub hL_lp).norm.integrable_sq)
    (((hcomp_memLp_of_cont_ball (Complex.continuous_ofReal.comp (hf (φ n)).continuous)).sub hLc_lp).norm.integrable_sq)
    Metric.isOpen_ball.measurableSet fun z _ => ?_
  have hre : ‖((f (φ n) z : ℂ) - L z)‖ = |(((f (φ n) z : ℂ) - Lc z).re)| := by
    dsimp [L]; rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [hre]
  exact (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2).trans_eq rfl

/-- Helper part 1: extract strong `L²` limits for `(P, A₁, A₂)` on `ball z₀ r₁`. -/
private lemma extract_strong3 {z₀ : ℂ} {r₀ r₁ C_A C_P_H1 : ℝ}
    (hr₁_pos : 0 < r₁) (hr₁_lt : r₁ < r₀) (hCA_nn : 0 ≤ C_A) (hCPH1_nn : 0 ≤ C_P_H1)
    {V : ℕ → Field} (hV_ok : ∀ n, okS (V n))
    (hA_H1_bd : ∀ n, ∫ z in Metric.ball z₀ r₀,
      ((V n).2.1 z ^ 2 + dx (V n).2.1 z ^ 2 + dy (V n).2.1 z ^ 2 +
       (V n).2.2 z ^ 2 + dx (V n).2.2 z ^ 2 + dy (V n).2.2 z ^ 2) ≤ C_A)
    (hP_H1_bd : ∀ n, ∫ z in Metric.ball z₀ r₀,
      (‖(V n).1 z‖ ^ 2 + ‖deriv (fun t : ℝ => (V n).1 (z + (t : ℂ))) 0‖ ^ 2 +
       ‖deriv (fun t : ℝ => (V n).1 (z + Complex.I * (t : ℂ))) 0‖ ^ 2) ≤ C_P_H1) :
    ∃ (s3 : ℕ → ℕ) (P₀ A₁ A₂ : ℂ → ℂ),
      StrictMono s3 ∧ (∀ z, (A₁ z).im = 0 ∧ (A₂ z).im = 0) ∧
      MemLp P₀ 2 (volume.restrict (Metric.ball z₀ r₁)) ∧
      MemLp A₁ 2 (volume.restrict (Metric.ball z₀ r₁)) ∧
      MemLp A₂ 2 (volume.restrict (Metric.ball z₀ r₁)) ∧
      Tendsto (fun n => ∫ z in Metric.ball z₀ r₁, ‖(V (s3 n)).1 z - P₀ z‖ ^ 2) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ z in Metric.ball z₀ r₁, ‖((V (s3 n)).2.1 z : ℂ) - A₁ z‖ ^ 2) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ z in Metric.ball z₀ r₁, ‖((V (s3 n)).2.2 z : ℂ) - A₂ z‖ ^ 2) atTop (𝓝 0) := by
  have hA1_bd : ∀ n, ∫ z in Metric.ball z₀ r₀, ((V n).2.1 z ^ 2 + dx (V n).2.1 z ^ 2 + dy (V n).2.1 z ^ 2) ≤ C_A := fun n =>
    (setIntegral_mono_on
      (intOn_ball_sum3 (hV_ok n).2.1.continuous (contDiff_dx (hV_ok n).2.1).continuous (contDiff_dy (hV_ok n).2.1).continuous)
      (intOn_ball_sum6 (hV_ok n).2.1.continuous (contDiff_dx (hV_ok n).2.1).continuous (contDiff_dy (hV_ok n).2.1).continuous
        (hV_ok n).2.2.continuous (contDiff_dx (hV_ok n).2.2).continuous (contDiff_dy (hV_ok n).2.2).continuous)
      Metric.isOpen_ball.measurableSet fun z _ => by
        linarith [sq_nonneg ((V n).2.2 z), sq_nonneg (dx (V n).2.2 z), sq_nonneg (dy (V n).2.2 z)]).trans (hA_H1_bd n)
  have hA2_bd : ∀ n, ∫ z in Metric.ball z₀ r₀, ((V n).2.2 z ^ 2 + dx (V n).2.2 z ^ 2 + dy (V n).2.2 z ^ 2) ≤ C_A := fun n =>
    (setIntegral_mono_on
      (intOn_ball_sum3 (hV_ok n).2.2.continuous (contDiff_dx (hV_ok n).2.2).continuous (contDiff_dy (hV_ok n).2.2).continuous)
      (intOn_ball_sum6 (hV_ok n).2.1.continuous (contDiff_dx (hV_ok n).2.1).continuous (contDiff_dy (hV_ok n).2.1).continuous
        (hV_ok n).2.2.continuous (contDiff_dx (hV_ok n).2.2).continuous (contDiff_dy (hV_ok n).2.2).continuous)
      Metric.isOpen_ball.measurableSet fun z _ => by
        linarith [sq_nonneg ((V n).2.1 z), sq_nonneg (dx (V n).2.1 z), sq_nonneg (dy (V n).2.1 z)]).trans (hA_H1_bd n)
  obtain ⟨φ1, P₀, hφ1, hP0_lp, hP1_t⟩ := rellich_ball_subseq hr₁_pos hr₁_lt hCPH1_nn (fun n => (hV_ok n).1) hP_H1_bd
  obtain ⟨φ2, A₁, hφ2, hA1_im, hA1_lp, hA1_t⟩ := rellich_real_subseq hr₁_pos hr₁_lt hCA_nn (fun n => (hV_ok (φ1 n)).2.1) (fun n => hA1_bd (φ1 n))
  obtain ⟨φ3, A₂, hφ3, hA2_im, hA2_lp, hA2_t⟩ := rellich_real_subseq hr₁_pos hr₁_lt hCA_nn (fun n => (hV_ok (φ1 (φ2 n))).2.2) (fun n => hA2_bd (φ1 (φ2 n)))
  let s3 : ℕ → ℕ := fun n => φ1 (φ2 (φ3 n))
  refine ⟨s3, P₀, A₁, A₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hφ1.comp (hφ2.comp hφ3)
  · intro z; exact ⟨hA1_im z, hA2_im z⟩
  · exact hP0_lp
  · exact hA1_lp
  · exact hA2_lp
  · exact hP1_t.comp (hφ2.comp hφ3).tendsto_atTop
  · exact hA1_t.comp hφ3.tendsto_atTop
  · exact hA2_t

private lemma extract_weak_dP {z₀ : ℂ} {r₀ r₁ C_P_H1 : ℝ}
    (hr₁_pos : 0 < r₁) (hr₁_lt : r₁ < r₀) (hCPH1_nn : 0 ≤ C_P_H1)
    {V : ℕ → Field} (hV_ok : ∀ n, okS (V n))
    (hP_H1_bd : ∀ n, ∫ z in Metric.ball z₀ r₀,
      (‖(V n).1 z‖ ^ 2 + ‖deriv (fun t : ℝ => (V n).1 (z + (t : ℂ))) 0‖ ^ 2 +
       ‖deriv (fun t : ℝ => (V n).1 (z + Complex.I * (t : ℂ))) 0‖ ^ 2) ≤ C_P_H1) :
    ∃ (φ : ℕ → ℕ) (Px₀ Py₀ : ℂ → ℂ), StrictMono φ ∧
      MemLp Px₀ 2 (volume.restrict (Metric.ball z₀ r₁)) ∧
      MemLp Py₀ 2 (volume.restrict (Metric.ball z₀ r₁)) ∧
      (∀ g, MemLp g 2 (volume.restrict (Metric.ball z₀ r₁)) →
        Tendsto (fun n => ∫ z in Metric.ball z₀ r₁, deriv (fun t : ℝ => (V (φ n)).1 (z + (t : ℂ))) 0 * starRingEnd ℂ (g z)) atTop
          (𝓝 (∫ z in Metric.ball z₀ r₁, Px₀ z * starRingEnd ℂ (g z)))) ∧
      (∀ g, MemLp g 2 (volume.restrict (Metric.ball z₀ r₁)) →
        Tendsto (fun n => ∫ z in Metric.ball z₀ r₁, deriv (fun t : ℝ => (V (φ n)).1 (z + Complex.I * (t : ℂ))) 0 * starRingEnd ℂ (g z)) atTop
          (𝓝 (∫ z in Metric.ball z₀ r₁, Py₀ z * starRingEnd ℂ (g z)))) ∧
      (∀ n, ∫ z in Metric.ball z₀ r₁, ‖deriv (fun t : ℝ => (V n).1 (z + (t : ℂ))) 0‖ ^ 2 ≤ C_P_H1) ∧
      (∀ n, ∫ z in Metric.ball z₀ r₁, ‖deriv (fun t : ℝ => (V n).1 (z + Complex.I * (t : ℂ))) 0‖ ^ 2 ≤ C_P_H1) := by
  have hpx_bd : ∀ n, ∫ z in Metric.ball z₀ r₁, ‖deriv (fun t : ℝ => (V n).1 (z + (t : ℂ))) 0‖ ^ 2 ≤ C_P_H1 := fun n => by
    have hpx_c : Continuous (fun z => deriv (fun t : ℝ => (V n).1 (z + (t : ℂ))) 0) :=
      (((hV_ok n).1.continuous_fderiv smTop_ne_zero).clm_apply continuous_const).congr fun z => (deriv_x_eq_fderiv ((hV_ok n).1.differentiable smTop_ne_zero z)).symm
    have hpy_c : Continuous (fun z => deriv (fun t : ℝ => (V n).1 (z + Complex.I * (t : ℂ))) 0) :=
      (((hV_ok n).1.continuous_fderiv smTop_ne_zero).clm_apply continuous_const).congr fun z => (deriv_y_eq_fderiv ((hV_ok n).1.differentiable smTop_ne_zero z)).symm
    have h0m := (hcomp_memLp_of_cont_ball (z₀ := z₀) (r := r₀) (hV_ok n).1.continuous).norm.integrable_sq
    have h1m := (hcomp_memLp_of_cont_ball (z₀ := z₀) (r := r₀) hpx_c).norm.integrable_sq
    have h2m := (hcomp_memLp_of_cont_ball (z₀ := z₀) (r := r₀) hpy_c).norm.integrable_sq
    exact intOn_ball_mono_r1 hr₁_lt.le h1m ((h0m.add h1m).add h2m) (fun _ => sq_nonneg _)
      (fun z => by
        change _ ≤ (‖(V n).1 z‖ ^ 2 + ‖deriv (fun t : ℝ => (V n).1 (z + (t : ℂ))) 0‖ ^ 2) + _
        linarith [sq_nonneg ‖(V n).1 z‖, sq_nonneg ‖deriv (fun t : ℝ => (V n).1 (z + Complex.I * (t : ℂ))) 0‖])
      (hP_H1_bd n)
  have hpy_bd : ∀ n, ∫ z in Metric.ball z₀ r₁, ‖deriv (fun t : ℝ => (V n).1 (z + Complex.I * (t : ℂ))) 0‖ ^ 2 ≤ C_P_H1 := fun n => by
    have hpx_c : Continuous (fun z => deriv (fun t : ℝ => (V n).1 (z + (t : ℂ))) 0) :=
      (((hV_ok n).1.continuous_fderiv smTop_ne_zero).clm_apply continuous_const).congr fun z => (deriv_x_eq_fderiv ((hV_ok n).1.differentiable smTop_ne_zero z)).symm
    have hpy_c : Continuous (fun z => deriv (fun t : ℝ => (V n).1 (z + Complex.I * (t : ℂ))) 0) :=
      (((hV_ok n).1.continuous_fderiv smTop_ne_zero).clm_apply continuous_const).congr fun z => (deriv_y_eq_fderiv ((hV_ok n).1.differentiable smTop_ne_zero z)).symm
    have h0m := (hcomp_memLp_of_cont_ball (z₀ := z₀) (r := r₀) (hV_ok n).1.continuous).norm.integrable_sq
    have h1m := (hcomp_memLp_of_cont_ball (z₀ := z₀) (r := r₀) hpx_c).norm.integrable_sq
    have h2m := (hcomp_memLp_of_cont_ball (z₀ := z₀) (r := r₀) hpy_c).norm.integrable_sq
    exact intOn_ball_mono_r1 hr₁_lt.le h2m ((h0m.add h1m).add h2m) (fun _ => sq_nonneg _)
      (fun z => by
        change _ ≤ (‖(V n).1 z‖ ^ 2 + ‖deriv (fun t : ℝ => (V n).1 (z + (t : ℂ))) 0‖ ^ 2) + _
        linarith [sq_nonneg ‖(V n).1 z‖, sq_nonneg ‖deriv (fun t : ℝ => (V n).1 (z + (t : ℂ))) 0‖])
      (hP_H1_bd n)
  obtain ⟨φ4, Px₀, hφ4, hPx0_lp, _, hPx_w⟩ := weak_l2_subseq_on Metric.isOpen_ball hr₁_pos (Set.Subset.refl _) hCPH1_nn
    (fun n => hcomp_memLp_of_cont_ball ((((hV_ok n).1.continuous_fderiv smTop_ne_zero).clm_apply continuous_const).congr
      fun z => (deriv_x_eq_fderiv ((hV_ok n).1.differentiable smTop_ne_zero z)).symm))
    hpx_bd
  obtain ⟨φ5, Py₀, hφ5, hPy0_lp, _, hPy_w⟩ := weak_l2_subseq_on Metric.isOpen_ball hr₁_pos (Set.Subset.refl _) hCPH1_nn
    (fun n => hcomp_memLp_of_cont_ball ((((hV_ok (φ4 n)).1.continuous_fderiv smTop_ne_zero).clm_apply continuous_const).congr
      fun z => (deriv_y_eq_fderiv ((hV_ok (φ4 n)).1.differentiable smTop_ne_zero z)).symm))
    (fun n => hpy_bd (φ4 n))
  refine ⟨fun n => φ4 (φ5 n), Px₀, Py₀, hφ4.comp hφ5, hPx0_lp, hPy0_lp, ?_, ?_, hpx_bd, hpy_bd⟩
  · intro g hg; exact (hPx_w g hg).comp hφ5.tendsto_atTop
  · intro g hg; exact hPy_w g hg

private lemma extract_weak_dA {z₀ : ℂ} {r₀ r₁ C_A : ℝ}
    (hr₁_pos : 0 < r₁) (hr₁_lt : r₁ < r₀) (hCA_nn : 0 ≤ C_A)
    {V : ℕ → Field} (hV_ok : ∀ n, okS (V n))
    (hA_H1_bd : ∀ n, ∫ z in Metric.ball z₀ r₀,
      ((V n).2.1 z ^ 2 + dx (V n).2.1 z ^ 2 + dy (V n).2.1 z ^ 2 +
       (V n).2.2 z ^ 2 + dx (V n).2.2 z ^ 2 + dy (V n).2.2 z ^ 2) ≤ C_A) :
    ∃ (φ : ℕ → ℕ) (A1xr A1yr A2xr A2yr : ℂ → ℝ), StrictMono φ ∧
      MemLp A1xr 2 (volume.restrict (Metric.ball z₀ r₁)) ∧
      MemLp A1yr 2 (volume.restrict (Metric.ball z₀ r₁)) ∧
      MemLp A2xr 2 (volume.restrict (Metric.ball z₀ r₁)) ∧
      MemLp A2yr 2 (volume.restrict (Metric.ball z₀ r₁)) ∧
      (∀ g, MemLp g 2 (volume.restrict (Metric.ball z₀ r₁)) →
        Tendsto (fun n => ∫ z in Metric.ball z₀ r₁, dx (V (φ n)).2.1 z * g z) atTop (𝓝 (∫ z in Metric.ball z₀ r₁, A1xr z * g z))) ∧
      (∀ g, MemLp g 2 (volume.restrict (Metric.ball z₀ r₁)) →
        Tendsto (fun n => ∫ z in Metric.ball z₀ r₁, dy (V (φ n)).2.1 z * g z) atTop (𝓝 (∫ z in Metric.ball z₀ r₁, A1yr z * g z))) ∧
      (∀ g, MemLp g 2 (volume.restrict (Metric.ball z₀ r₁)) →
        Tendsto (fun n => ∫ z in Metric.ball z₀ r₁, dx (V (φ n)).2.2 z * g z) atTop (𝓝 (∫ z in Metric.ball z₀ r₁, A2xr z * g z))) ∧
      (∀ g, MemLp g 2 (volume.restrict (Metric.ball z₀ r₁)) →
        Tendsto (fun n => ∫ z in Metric.ball z₀ r₁, dy (V (φ n)).2.2 z * g z) atTop (𝓝 (∫ z in Metric.ball z₀ r₁, A2yr z * g z))) := by
  have hdA_bd : ∀ (f : ℕ → ℂ → ℝ) (hf_ok : ∀ n, ContDiff ℝ smTop (f n))
      (h : ∀ n, ∫ z in Metric.ball z₀ r₀, (f n z ^ 2 + dx (f n) z ^ 2 + dy (f n) z ^ 2) ≤ C_A),
      ∀ n, ∫ z in Metric.ball z₀ r₁, dx (f n) z ^ 2 ≤ C_A ∧ ∫ z in Metric.ball z₀ r₁, dy (f n) z ^ 2 ≤ C_A := fun f hf_ok h n => by
    have hi0 := (hcomp_memLp_real_of_cont_ball (z₀ := z₀) (r := r₀) (hf_ok n).continuous).integrable_sq
    have hi1 := (hcomp_memLp_real_of_cont_ball (z₀ := z₀) (r := r₀) (contDiff_dx (hf_ok n)).continuous).integrable_sq
    have hi2 := (hcomp_memLp_real_of_cont_ball (z₀ := z₀) (r := r₀) (contDiff_dy (hf_ok n)).continuous).integrable_sq
    exact ⟨intOn_ball_mono_r1 hr₁_lt.le hi1 ((hi0.add hi1).add hi2) (fun _ => sq_nonneg _)
        (fun z => by change _ ≤ (f n z ^ 2 + dx (f n) z ^ 2) + _; nlinarith [sq_nonneg (f n z), sq_nonneg (dy (f n) z)]) (h n),
      intOn_ball_mono_r1 hr₁_lt.le hi2 ((hi0.add hi1).add hi2) (fun _ => sq_nonneg _)
        (fun z => by change _ ≤ (f n z ^ 2 + dx (f n) z ^ 2) + _; nlinarith [sq_nonneg (f n z), sq_nonneg (dx (f n) z)]) (h n)⟩
  have hA1_sub : ∀ n, ∫ z in Metric.ball z₀ r₀, ((V n).2.1 z ^ 2 + dx (V n).2.1 z ^ 2 + dy (V n).2.1 z ^ 2) ≤ C_A := fun n =>
    (setIntegral_mono_on
      (intOn_ball_sum3 (hV_ok n).2.1.continuous (contDiff_dx (hV_ok n).2.1).continuous (contDiff_dy (hV_ok n).2.1).continuous)
      (intOn_ball_sum6 (hV_ok n).2.1.continuous (contDiff_dx (hV_ok n).2.1).continuous (contDiff_dy (hV_ok n).2.1).continuous
        (hV_ok n).2.2.continuous (contDiff_dx (hV_ok n).2.2).continuous (contDiff_dy (hV_ok n).2.2).continuous)
      Metric.isOpen_ball.measurableSet fun z _ => by
        linarith [sq_nonneg ((V n).2.2 z), sq_nonneg (dx (V n).2.2 z), sq_nonneg (dy (V n).2.2 z)]).trans (hA_H1_bd n)
  have hA2_sub : ∀ n, ∫ z in Metric.ball z₀ r₀, ((V n).2.2 z ^ 2 + dx (V n).2.2 z ^ 2 + dy (V n).2.2 z ^ 2) ≤ C_A := fun n =>
    (setIntegral_mono_on
      (intOn_ball_sum3 (hV_ok n).2.2.continuous (contDiff_dx (hV_ok n).2.2).continuous (contDiff_dy (hV_ok n).2.2).continuous)
      (intOn_ball_sum6 (hV_ok n).2.1.continuous (contDiff_dx (hV_ok n).2.1).continuous (contDiff_dy (hV_ok n).2.1).continuous
        (hV_ok n).2.2.continuous (contDiff_dx (hV_ok n).2.2).continuous (contDiff_dy (hV_ok n).2.2).continuous)
      Metric.isOpen_ball.measurableSet fun z _ => by
        linarith [sq_nonneg ((V n).2.1 z), sq_nonneg (dx (V n).2.1 z), sq_nonneg (dy (V n).2.1 z)]).trans (hA_H1_bd n)
  obtain ⟨φ6, A1xr, hφ6, hA1xr_lp, _, hA1xr_w⟩ := weak_l2_subseq_on_real Metric.isOpen_ball hr₁_pos (Set.Subset.refl _) hCA_nn
    (fun n => hcomp_memLp_real_of_cont_ball (contDiff_dx (hV_ok n).2.1).continuous)
    (fun n => (hdA_bd (fun m => (V m).2.1) (fun m => (hV_ok m).2.1) hA1_sub n).1)
  obtain ⟨φ7, A1yr, hφ7, hA1yr_lp, _, hA1yr_w⟩ := weak_l2_subseq_on_real Metric.isOpen_ball hr₁_pos (Set.Subset.refl _) hCA_nn
    (fun n => hcomp_memLp_real_of_cont_ball (contDiff_dy (hV_ok (φ6 n)).2.1).continuous)
    (fun n => (hdA_bd (fun m => (V m).2.1) (fun m => (hV_ok m).2.1) hA1_sub (φ6 n)).2)
  obtain ⟨φ8, A2xr, hφ8, hA2xr_lp, _, hA2xr_w⟩ := weak_l2_subseq_on_real Metric.isOpen_ball hr₁_pos (Set.Subset.refl _) hCA_nn
    (fun n => hcomp_memLp_real_of_cont_ball (contDiff_dx (hV_ok (φ6 (φ7 n))).2.2).continuous)
    (fun n => (hdA_bd (fun m => (V m).2.2) (fun m => (hV_ok m).2.2) hA2_sub (φ6 (φ7 n))).1)
  obtain ⟨φ9, A2yr, hφ9, hA2yr_lp, _, hA2yr_w⟩ := weak_l2_subseq_on_real Metric.isOpen_ball hr₁_pos (Set.Subset.refl _) hCA_nn
    (fun n => hcomp_memLp_real_of_cont_ball (contDiff_dy (hV_ok (φ6 (φ7 (φ8 n)))).2.2).continuous)
    (fun n => (hdA_bd (fun m => (V m).2.2) (fun m => (hV_ok m).2.2) hA2_sub (φ6 (φ7 (φ8 n)))).2)
  refine ⟨fun n => φ6 (φ7 (φ8 (φ9 n))), A1xr, A1yr, A2xr, A2yr,
    (hφ6.comp hφ7).comp (hφ8.comp hφ9), hA1xr_lp, hA1yr_lp, hA2xr_lp, hA2yr_lp, ?_, ?_, ?_, ?_⟩
  · intro g hg; exact (hA1xr_w g hg).comp (hφ7.comp (hφ8.comp hφ9)).tendsto_atTop
  · intro g hg; exact (hA1yr_w g hg).comp (hφ8.comp hφ9).tendsto_atTop
  · intro g hg; exact (hA2xr_w g hg).comp hφ9.tendsto_atTop
  · intro g hg; exact hA2yr_w g hg

private lemma extract_weak_cov {z₀ : ℂ} {r₀ r₁ C_cov : ℝ}
    (hr₁_pos : 0 < r₁) (hr₁_lt : r₁ < r₀) (hCcov_nn : 0 ≤ C_cov)
    {V : ℕ → Field} (hV_ok : ∀ n, okS (V n))
    (hcov_bd : ∀ n, ∫ z in Metric.ball z₀ r₀, (‖covX (V n) z‖ ^ 2 + ‖covY (V n) z‖ ^ 2) ≤ C_cov) :
    ∃ (φ : ℕ → ℕ) (covX₀ covY₀ : ℂ → ℂ), StrictMono φ ∧
      MemLp covX₀ 2 (volume.restrict (Metric.ball z₀ r₁)) ∧
      MemLp covY₀ 2 (volume.restrict (Metric.ball z₀ r₁)) ∧
      (∀ g, MemLp g 2 (volume.restrict (Metric.ball z₀ r₁)) →
        Tendsto (fun n => ∫ z in Metric.ball z₀ r₁, covX (V (φ n)) z * starRingEnd ℂ (g z)) atTop
          (𝓝 (∫ z in Metric.ball z₀ r₁, covX₀ z * starRingEnd ℂ (g z)))) ∧
      (∀ g, MemLp g 2 (volume.restrict (Metric.ball z₀ r₁)) →
        Tendsto (fun n => ∫ z in Metric.ball z₀ r₁, covY (V (φ n)) z * starRingEnd ℂ (g z)) atTop
          (𝓝 (∫ z in Metric.ball z₀ r₁, covY₀ z * starRingEnd ℂ (g z)))) ∧
      (∀ n, ∫ z in Metric.ball z₀ r₁, ‖covX (V n) z‖ ^ 2 ≤ C_cov ∧ ∫ z in Metric.ball z₀ r₁, ‖covY (V n) z‖ ^ 2 ≤ C_cov) := by
  have hcov_r1 : ∀ n, ∫ z in Metric.ball z₀ r₁, ‖covX (V n) z‖ ^ 2 ≤ C_cov ∧
      ∫ z in Metric.ball z₀ r₁, ‖covY (V n) z‖ ^ 2 ≤ C_cov := fun n => by
    have hix := (hcomp_memLp_of_cont_ball (z₀ := z₀) (r := r₀) (contDiff_covX (hV_ok n)).continuous).norm.integrable_sq
    have hiy := (hcomp_memLp_of_cont_ball (z₀ := z₀) (r := r₀) (contDiff_covY (hV_ok n)).continuous).norm.integrable_sq
    exact ⟨intOn_ball_mono_r1 hr₁_lt.le hix (hix.add hiy) (fun _ => sq_nonneg _)
        (fun z => by change _ ≤ ‖covX (V n) z‖ ^ 2 + _; linarith [sq_nonneg ‖covY (V n) z‖]) (hcov_bd n),
      intOn_ball_mono_r1 hr₁_lt.le hiy (hix.add hiy) (fun _ => sq_nonneg _)
        (fun z => by change _ ≤ ‖covX (V n) z‖ ^ 2 + _; linarith [sq_nonneg ‖covX (V n) z‖]) (hcov_bd n)⟩
  obtain ⟨φ10, covX₀, hφ10, hcovX0_lp, _, hcovX_w⟩ := weak_l2_subseq_on Metric.isOpen_ball hr₁_pos (Set.Subset.refl _) hCcov_nn
    (fun n => hcomp_memLp_of_cont_ball (contDiff_covX (hV_ok n)).continuous) (fun n => (hcov_r1 n).1)
  obtain ⟨φ11, covY₀, hφ11, hcovY0_lp, _, hcovY_w⟩ := weak_l2_subseq_on Metric.isOpen_ball hr₁_pos (Set.Subset.refl _) hCcov_nn
    (fun n => hcomp_memLp_of_cont_ball (contDiff_covY (hV_ok (φ10 n))).continuous) (fun n => (hcov_r1 (φ10 n)).2)
  refine ⟨fun n => φ10 (φ11 n), covX₀, covY₀, hφ10.comp hφ11, hcovX0_lp, hcovY0_lp, ?_, ?_, hcov_r1⟩
  · intro g hg; exact (hcovX_w g hg).comp hφ11.tendsto_atTop
  · intro g hg; exact hcovY_w g hg

/-- Helper: extract a single common subsequence giving strong `(P, A₁, A₂)` and weak derivatives/covariant derivatives on `ball z₀ r₁`. -/
private lemma extract_11_subseq {z₀ : ℂ} {r₀ r₁ C_A C_cov C_P_H1 : ℝ}
    (hr₁_pos : 0 < r₁) (hr₁_lt : r₁ < r₀)
    (hCA_nn : 0 ≤ C_A) (hCcov_nn : 0 ≤ C_cov) (hCPH1_nn : 0 ≤ C_P_H1)
    {V : ℕ → Field} (hV_ok : ∀ n, okS (V n))
    (hA_H1_bd : ∀ n, ∫ z in Metric.ball z₀ r₀,
      ((V n).2.1 z ^ 2 + dx (V n).2.1 z ^ 2 + dy (V n).2.1 z ^ 2 +
       (V n).2.2 z ^ 2 + dx (V n).2.2 z ^ 2 + dy (V n).2.2 z ^ 2) ≤ C_A)
    (hP_H1_bd : ∀ n, ∫ z in Metric.ball z₀ r₀,
      (‖(V n).1 z‖ ^ 2 + ‖deriv (fun t : ℝ => (V n).1 (z + (t : ℂ))) 0‖ ^ 2 +
       ‖deriv (fun t : ℝ => (V n).1 (z + Complex.I * (t : ℂ))) 0‖ ^ 2) ≤ C_P_H1)
    (hcov_bd : ∀ n, ∫ z in Metric.ball z₀ r₀, (‖covX (V n) z‖ ^ 2 + ‖covY (V n) z‖ ^ 2) ≤ C_cov) :
    ∃ (σ : ℕ → ℕ) (P₀ Px₀ Py₀ A₁ A₂ A₁x A₁y A₂x A₂y covX₀ covY₀ : ℂ → ℂ)
      (A1xr A1yr A2xr A2yr : ℂ → ℝ),
      StrictMono σ ∧
      (∀ z, A₁x z = (A1xr z : ℂ) ∧ A₁y z = (A1yr z : ℂ) ∧ A₂x z = (A2xr z : ℂ) ∧ A₂y z = (A2yr z : ℂ) ∧
        (A₁ z).im = 0 ∧ (A₂ z).im = 0) ∧
      MemLp P₀ 2 (volume.restrict (Metric.ball z₀ r₁)) ∧
      MemLp Px₀ 2 (volume.restrict (Metric.ball z₀ r₁)) ∧
      MemLp Py₀ 2 (volume.restrict (Metric.ball z₀ r₁)) ∧
      MemLp A₁ 2 (volume.restrict (Metric.ball z₀ r₁)) ∧
      MemLp A₂ 2 (volume.restrict (Metric.ball z₀ r₁)) ∧
      MemLp A₁x 2 (volume.restrict (Metric.ball z₀ r₁)) ∧
      MemLp A₁y 2 (volume.restrict (Metric.ball z₀ r₁)) ∧
      MemLp A₂x 2 (volume.restrict (Metric.ball z₀ r₁)) ∧
      MemLp A₂y 2 (volume.restrict (Metric.ball z₀ r₁)) ∧
      MemLp A1xr 2 (volume.restrict (Metric.ball z₀ r₁)) ∧
      MemLp A1yr 2 (volume.restrict (Metric.ball z₀ r₁)) ∧
      MemLp A2xr 2 (volume.restrict (Metric.ball z₀ r₁)) ∧
      MemLp A2yr 2 (volume.restrict (Metric.ball z₀ r₁)) ∧
      MemLp covX₀ 2 (volume.restrict (Metric.ball z₀ r₁)) ∧
      MemLp covY₀ 2 (volume.restrict (Metric.ball z₀ r₁)) ∧
      Tendsto (fun n => ∫ z in Metric.ball z₀ r₁, ‖(V (σ n)).1 z - P₀ z‖ ^ 2) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ z in Metric.ball z₀ r₁, ‖((V (σ n)).2.1 z : ℂ) - A₁ z‖ ^ 2) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ z in Metric.ball z₀ r₁, ‖((V (σ n)).2.2 z : ℂ) - A₂ z‖ ^ 2) atTop (𝓝 0) ∧
      (∀ g, MemLp g 2 (volume.restrict (Metric.ball z₀ r₁)) →
        Tendsto (fun n => ∫ z in Metric.ball z₀ r₁, deriv (fun t : ℝ => (V (σ n)).1 (z + (t : ℂ))) 0 * starRingEnd ℂ (g z)) atTop
          (𝓝 (∫ z in Metric.ball z₀ r₁, Px₀ z * starRingEnd ℂ (g z)))) ∧
      (∀ g, MemLp g 2 (volume.restrict (Metric.ball z₀ r₁)) →
        Tendsto (fun n => ∫ z in Metric.ball z₀ r₁, deriv (fun t : ℝ => (V (σ n)).1 (z + Complex.I * (t : ℂ))) 0 * starRingEnd ℂ (g z)) atTop
          (𝓝 (∫ z in Metric.ball z₀ r₁, Py₀ z * starRingEnd ℂ (g z)))) ∧
      (∀ g, MemLp g 2 (volume.restrict (Metric.ball z₀ r₁)) →
        Tendsto (fun n => ∫ z in Metric.ball z₀ r₁, (dx (V (σ n)).2.1 z : ℂ) * starRingEnd ℂ (g z)) atTop
          (𝓝 (∫ z in Metric.ball z₀ r₁, A₁x z * starRingEnd ℂ (g z)))) ∧
      (∀ g, MemLp g 2 (volume.restrict (Metric.ball z₀ r₁)) →
        Tendsto (fun n => ∫ z in Metric.ball z₀ r₁, (dy (V (σ n)).2.1 z : ℂ) * starRingEnd ℂ (g z)) atTop
          (𝓝 (∫ z in Metric.ball z₀ r₁, A₁y z * starRingEnd ℂ (g z)))) ∧
      (∀ g, MemLp g 2 (volume.restrict (Metric.ball z₀ r₁)) →
        Tendsto (fun n => ∫ z in Metric.ball z₀ r₁, (dx (V (σ n)).2.2 z : ℂ) * starRingEnd ℂ (g z)) atTop
          (𝓝 (∫ z in Metric.ball z₀ r₁, A₂x z * starRingEnd ℂ (g z)))) ∧
      (∀ g, MemLp g 2 (volume.restrict (Metric.ball z₀ r₁)) →
        Tendsto (fun n => ∫ z in Metric.ball z₀ r₁, (dy (V (σ n)).2.2 z : ℂ) * starRingEnd ℂ (g z)) atTop
          (𝓝 (∫ z in Metric.ball z₀ r₁, A₂y z * starRingEnd ℂ (g z)))) ∧
      (∀ g, MemLp g 2 (volume.restrict (Metric.ball z₀ r₁)) →
        Tendsto (fun n => ∫ z in Metric.ball z₀ r₁, dx (V (σ n)).2.2 z * g z) atTop
          (𝓝 (∫ z in Metric.ball z₀ r₁, A2xr z * g z))) ∧
      (∀ g, MemLp g 2 (volume.restrict (Metric.ball z₀ r₁)) →
        Tendsto (fun n => ∫ z in Metric.ball z₀ r₁, dy (V (σ n)).2.1 z * g z) atTop
          (𝓝 (∫ z in Metric.ball z₀ r₁, A1yr z * g z))) ∧
      (∀ g, MemLp g 2 (volume.restrict (Metric.ball z₀ r₁)) →
        Tendsto (fun n => ∫ z in Metric.ball z₀ r₁, covX (V (σ n)) z * starRingEnd ℂ (g z)) atTop
          (𝓝 (∫ z in Metric.ball z₀ r₁, covX₀ z * starRingEnd ℂ (g z)))) ∧
      (∀ g, MemLp g 2 (volume.restrict (Metric.ball z₀ r₁)) →
        Tendsto (fun n => ∫ z in Metric.ball z₀ r₁, covY (V (σ n)) z * starRingEnd ℂ (g z)) atTop
          (𝓝 (∫ z in Metric.ball z₀ r₁, covY₀ z * starRingEnd ℂ (g z)))) ∧
      (∀ n, ∫ z in Metric.ball z₀ r₁, ‖covX (V n) z‖ ^ 2 ≤ C_cov ∧ ∫ z in Metric.ball z₀ r₁, ‖covY (V n) z‖ ^ 2 ≤ C_cov) ∧
      (∀ n, ∫ z in Metric.ball z₀ r₁, ‖deriv (fun t : ℝ => (V n).1 (z + (t : ℂ))) 0‖ ^ 2 ≤ C_P_H1) ∧
      (∀ n, ∫ z in Metric.ball z₀ r₁, ‖deriv (fun t : ℝ => (V n).1 (z + Complex.I * (t : ℂ))) 0‖ ^ 2 ≤ C_P_H1) := by
  obtain ⟨s3, P₀, A₁, A₂, hs3, hAim, hP0_lp, hA1_lp, hA2_lp, hP_s3, hA1_s3, hA2_s3⟩ :=
    extract_strong3 hr₁_pos hr₁_lt hCA_nn hCPH1_nn hV_ok hA_H1_bd hP_H1_bd
  obtain ⟨φP, Px₀, Py₀, hφP, hPx0_lp, hPy0_lp, hPx_w, hPy_w, hpx_bd, hpy_bd⟩ :=
    extract_weak_dP hr₁_pos hr₁_lt hCPH1_nn (fun n => hV_ok (s3 n)) (fun n => hP_H1_bd (s3 n))
  let s5 := fun n => s3 (φP n)
  obtain ⟨φA, A1xr, A1yr, A2xr, A2yr, hφA, hA1xr_lp, hA1yr_lp, hA2xr_lp, hA2yr_lp,
    hA1xr_w, hA1yr_w, hA2xr_w, hA2yr_w⟩ :=
    extract_weak_dA hr₁_pos hr₁_lt hCA_nn (fun n => hV_ok (s5 n)) (fun n => hA_H1_bd (s5 n))
  let s9 := fun n => s5 (φA n)
  obtain ⟨φC, covX₀, covY₀, hφC, hcovX0_lp, hcovY0_lp, hcovX_w, hcovY_w, _⟩ :=
    extract_weak_cov hr₁_pos hr₁_lt hCcov_nn (fun n => hV_ok (s9 n)) (fun n => hcov_bd (s9 n))
  have hcov_r1 : ∀ n, ∫ z in Metric.ball z₀ r₁, ‖covX (V n) z‖ ^ 2 ≤ C_cov ∧
      ∫ z in Metric.ball z₀ r₁, ‖covY (V n) z‖ ^ 2 ≤ C_cov := fun n => by
    have hix := (hcomp_memLp_of_cont_ball (z₀ := z₀) (r := r₀) (contDiff_covX (hV_ok n)).continuous).norm.integrable_sq
    have hiy := (hcomp_memLp_of_cont_ball (z₀ := z₀) (r := r₀) (contDiff_covY (hV_ok n)).continuous).norm.integrable_sq
    exact ⟨intOn_ball_mono_r1 hr₁_lt.le hix (hix.add hiy) (fun _ => sq_nonneg _)
        (fun z => by change _ ≤ ‖covX (V n) z‖ ^ 2 + _; linarith [sq_nonneg ‖covY (V n) z‖]) (hcov_bd n),
      intOn_ball_mono_r1 hr₁_lt.le hiy (hix.add hiy) (fun _ => sq_nonneg _)
        (fun z => by change _ ≤ ‖covX (V n) z‖ ^ 2 + _; linarith [sq_nonneg ‖covX (V n) z‖]) (hcov_bd n)⟩
  have hpx_bd_all : ∀ n, ∫ z in Metric.ball z₀ r₁, ‖deriv (fun t : ℝ => (V n).1 (z + (t : ℂ))) 0‖ ^ 2 ≤ C_P_H1 := fun n => by
    have hpx_c : Continuous (fun z => deriv (fun t : ℝ => (V n).1 (z + (t : ℂ))) 0) :=
      (((hV_ok n).1.continuous_fderiv smTop_ne_zero).clm_apply continuous_const).congr fun z => (deriv_x_eq_fderiv ((hV_ok n).1.differentiable smTop_ne_zero z)).symm
    have hpy_c : Continuous (fun z => deriv (fun t : ℝ => (V n).1 (z + Complex.I * (t : ℂ))) 0) :=
      (((hV_ok n).1.continuous_fderiv smTop_ne_zero).clm_apply continuous_const).congr fun z => (deriv_y_eq_fderiv ((hV_ok n).1.differentiable smTop_ne_zero z)).symm
    have h0m := (hcomp_memLp_of_cont_ball (z₀ := z₀) (r := r₀) (hV_ok n).1.continuous).norm.integrable_sq
    have h1m := (hcomp_memLp_of_cont_ball (z₀ := z₀) (r := r₀) hpx_c).norm.integrable_sq
    have h2m := (hcomp_memLp_of_cont_ball (z₀ := z₀) (r := r₀) hpy_c).norm.integrable_sq
    exact intOn_ball_mono_r1 hr₁_lt.le h1m ((h0m.add h1m).add h2m) (fun _ => sq_nonneg _)
      (fun z => by
        change _ ≤ (‖(V n).1 z‖ ^ 2 + ‖deriv (fun t : ℝ => (V n).1 (z + (t : ℂ))) 0‖ ^ 2) + _
        linarith [sq_nonneg ‖(V n).1 z‖, sq_nonneg ‖deriv (fun t : ℝ => (V n).1 (z + Complex.I * (t : ℂ))) 0‖])
      (hP_H1_bd n)
  have hpy_bd_all : ∀ n, ∫ z in Metric.ball z₀ r₁, ‖deriv (fun t : ℝ => (V n).1 (z + Complex.I * (t : ℂ))) 0‖ ^ 2 ≤ C_P_H1 := fun n => by
    have hpx_c : Continuous (fun z => deriv (fun t : ℝ => (V n).1 (z + (t : ℂ))) 0) :=
      (((hV_ok n).1.continuous_fderiv smTop_ne_zero).clm_apply continuous_const).congr fun z => (deriv_x_eq_fderiv ((hV_ok n).1.differentiable smTop_ne_zero z)).symm
    have hpy_c : Continuous (fun z => deriv (fun t : ℝ => (V n).1 (z + Complex.I * (t : ℂ))) 0) :=
      (((hV_ok n).1.continuous_fderiv smTop_ne_zero).clm_apply continuous_const).congr fun z => (deriv_y_eq_fderiv ((hV_ok n).1.differentiable smTop_ne_zero z)).symm
    have h0m := (hcomp_memLp_of_cont_ball (z₀ := z₀) (r := r₀) (hV_ok n).1.continuous).norm.integrable_sq
    have h1m := (hcomp_memLp_of_cont_ball (z₀ := z₀) (r := r₀) hpx_c).norm.integrable_sq
    have h2m := (hcomp_memLp_of_cont_ball (z₀ := z₀) (r := r₀) hpy_c).norm.integrable_sq
    exact intOn_ball_mono_r1 hr₁_lt.le h2m ((h0m.add h1m).add h2m) (fun _ => sq_nonneg _)
      (fun z => by
        change _ ≤ (‖(V n).1 z‖ ^ 2 + ‖deriv (fun t : ℝ => (V n).1 (z + (t : ℂ))) 0‖ ^ 2) + _
        linarith [sq_nonneg ‖(V n).1 z‖, sq_nonneg ‖deriv (fun t : ℝ => (V n).1 (z + (t : ℂ))) 0‖])
      (hP_H1_bd n)
  let σ : ℕ → ℕ := fun n => s9 (φC n)
  have hσ_mono : StrictMono σ := ((hs3.comp hφP).comp hφA).comp hφC
  let A₁x : ℂ → ℂ := fun z => (A1xr z : ℂ)
  let A₁y : ℂ → ℂ := fun z => (A1yr z : ℂ)
  let A₂x : ℂ → ℂ := fun z => (A2xr z : ℂ)
  let A₂y : ℂ → ℂ := fun z => (A2yr z : ℂ)
  have hA1x_lp : MemLp A₁x 2 (volume.restrict (Metric.ball z₀ r₁)) := Complex.ofRealCLM.comp_memLp' hA1xr_lp
  have hA1y_lp : MemLp A₁y 2 (volume.restrict (Metric.ball z₀ r₁)) := Complex.ofRealCLM.comp_memLp' hA1yr_lp
  have hA2x_lp : MemLp A₂x 2 (volume.restrict (Metric.ball z₀ r₁)) := Complex.ofRealCLM.comp_memLp' hA2xr_lp
  have hA2y_lp : MemLp A₂y 2 (volume.restrict (Metric.ball z₀ r₁)) := Complex.ofRealCLM.comp_memLp' hA2yr_lp
  have hP_s := l2_subseq_comp ((hφP.comp hφA).comp hφC) hP_s3
  have hA1_s := l2_subseq_comp ((hφP.comp hφA).comp hφC) hA1_s3
  have hA2_s := l2_subseq_comp ((hφP.comp hφA).comp hφC) hA2_s3
  have hPx_w' := weak_subseq_comp (hφA.comp hφC) hPx_w
  have hPy_w' := weak_subseq_comp (hφA.comp hφC) hPy_w
  have hA1xr_w' := weak_subseq_comp_real hφC hA1xr_w
  have hA1yr_w' := weak_subseq_comp_real hφC hA1yr_w
  have hA2xr_w' := weak_subseq_comp_real hφC hA2xr_w
  have hA2yr_w' := weak_subseq_comp_real hφC hA2yr_w
  have hA1x_w' := weak_real_to_c Metric.isOpen_ball.measurableSet (fun n => hcomp_memLp_real_of_cont_ball (contDiff_dx (hV_ok (σ n)).2.1).continuous) hA1xr_lp hA1xr_w'
  have hA1y_w' := weak_real_to_c Metric.isOpen_ball.measurableSet (fun n => hcomp_memLp_real_of_cont_ball (contDiff_dy (hV_ok (σ n)).2.1).continuous) hA1yr_lp hA1yr_w'
  have hA2x_w' := weak_real_to_c Metric.isOpen_ball.measurableSet (fun n => hcomp_memLp_real_of_cont_ball (contDiff_dx (hV_ok (σ n)).2.2).continuous) hA2xr_lp hA2xr_w'
  have hA2y_w' := weak_real_to_c Metric.isOpen_ball.measurableSet (fun n => hcomp_memLp_real_of_cont_ball (contDiff_dy (hV_ok (σ n)).2.2).continuous) hA2yr_lp hA2yr_w'
  exact ⟨σ, P₀, Px₀, Py₀, A₁, A₂, A₁x, A₁y, A₂x, A₂y, covX₀, covY₀, A1xr, A1yr, A2xr, A2yr, hσ_mono,
    fun z => ⟨rfl, rfl, rfl, rfl, (hAim z).1, (hAim z).2⟩,
    hP0_lp, hPx0_lp, hPy0_lp, hA1_lp, hA2_lp, hA1x_lp, hA1y_lp, hA2x_lp, hA2y_lp,
    hA1xr_lp, hA1yr_lp, hA2xr_lp, hA2yr_lp, hcovX0_lp, hcovY0_lp,
    hP_s, hA1_s, hA2_s, hPx_w', hPy_w', hA1x_w', hA1y_w', hA2x_w', hA2y_w', hA2xr_w', hA1yr_w', hcovX_w, hcovY_w,
    hcov_r1, hpx_bd_all, hpy_bd_all⟩

/-- Extract Coulomb-gauged subsequence with all strong/weak `L²` limits on `ball z₀ (3 * r₀ / 4)`. -/
lemma local_gl_limit_subseq {Ω : Set ℂ} {k a s q H : ℂ → ℝ}
    (hΩ : SmoothDom Ω) (hc : CoeffsOk Ω k a s q H)
    {U : ℕ → Field} {M_P E_max : ℝ} {B_lim : ℂ → ℝ}
    (hU_ok : ∀ n, okS (U n)) (hP_bd : ∀ n, ∀ z ∈ Ω, ‖(U n).1 z‖ ≤ M_P) (hMP_nn : 0 ≤ M_P)
    (hE_bd : ∀ n, energy Ω k a s q H (U n) ≤ E_max)
    (hB_l2 : MemLp B_lim 2 (volume.restrict Ω))
    (hB_weak : ∀ g : ℂ → ℝ, MemLp g 2 (volume.restrict Ω) →
      Tendsto (fun n => ∫ z in Ω, B (U n) z * g z) atTop (𝓝 (∫ z in Ω, B_lim z * g z)))
    {z₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀) (hcl_Ω : Metric.closedBall z₀ r₀ ⊆ Ω) :
    Nonempty (LocalLimitData Ω k a s q H U M_P B_lim z₀ r₀) := by
  have hcl_ne : (closure Ω).Nonempty := ⟨z₀, subset_closure (hcl_Ω (Metric.mem_closedBall_self hr₀.le))⟩
  obtain ⟨Mk0, hMk0⟩ := hΩ.2.2.1.exists_bound_of_continuousOn hc.1.continuous.continuousOn
  obtain ⟨Ma0, hMa0⟩ := hΩ.2.2.1.exists_bound_of_continuousOn hc.2.1.continuous.continuousOn
  let k_hi := max Mk0 0; let a_hi := max Ma0 0
  have hk_hi_bd : ∀ z ∈ closure Ω, k z ≤ k_hi := fun z hz => (le_abs_self _).trans ((by simpa [Real.norm_eq_abs] using hMk0 z hz : |k z| ≤ Mk0).trans (le_max_left _ _))
  have ha_hi_bd : ∀ z ∈ closure Ω, a z ≤ a_hi := fun z hz => (le_abs_self _).trans ((by simpa [Real.norm_eq_abs] using hMa0 z hz : |a z| ≤ Ma0).trans (le_max_left _ _))
  obtain ⟨V, C_A, C_cov, C_P_H1, hCA_nn, hCcov_nn, hCPH1_nn, hV_ok, hV_norm, hV_B, hV_E, hV_div, hA_H1_bd, hP_H1_bd, hcov_bd⟩ :=
    gl_coulomb_bounds hΩ hc hU_ok hP_bd hMP_nn hE_bd hr₀ hcl_Ω
  let r₁ : ℝ := 3 * r₀ / 4
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; linarith
  have hr₁_lt : r₁ < r₀ := by dsimp [r₁]; linarith
  have hB0_Ω : Metric.ball z₀ r₀ ⊆ Ω := Metric.ball_subset_closedBall.trans hcl_Ω
  have hB1_B0 : Metric.ball z₀ r₁ ⊆ Metric.ball z₀ r₀ := Metric.ball_subset_ball hr₁_lt.le
  have hB1_Ω : Metric.ball z₀ r₁ ⊆ Ω := hB1_B0.trans hB0_Ω
  have hcomp_c : ∀ {f : ℂ → ℝ}, ContDiff ℝ smTop f → ∀ z,
      deriv (fun t : ℝ => (f (z + (t : ℂ)) : ℂ)) 0 = (dx f z : ℂ) ∧
      deriv (fun t : ℝ => (f (z + Complex.I * (t : ℂ)) : ℂ)) 0 = (dy f z : ℂ) := fun hf z => deriv_ofReal_pair hf z
  obtain ⟨σ, P₀, Px₀, Py₀, A₁, A₂, A₁x, A₁y, A₂x, A₂y, covX₀, covY₀, A1xr, A1yr, A2xr, A2yr, hσ_mono, hA_real,
    hP0_lp, hPx0_lp, hPy0_lp, hA1_lp, hA2_lp, hA1x_lp, hA1y_lp, hA2x_lp, hA2y_lp,
    _hA1xr_lp, hA1yr_lp, hA2xr_lp, _hA2yr_lp, hcovX0_lp, hcovY0_lp,
    hP_s, hA1_s, hA2_s, hPx_w', hPy_w', hA1x_w', hA1y_w', hA2x_w', hA2y_w', hA2xr_w', hA1yr_w', hcovX_w', hcovY_w',
    hcov_r1, hpx_bd, hpy_bd⟩ :=
    extract_11_subseq hr₁_pos hr₁_lt hCA_nn hCcov_nn hCPH1_nn hV_ok hA_H1_bd hP_H1_bd hcov_bd
  let W : ℕ → Field := fun n => V (σ n)
  have hW_ok : ∀ n, okS (W n) := fun n => hV_ok (σ n)
  have hA1_sub : ∀ n, ∫ z in Metric.ball z₀ r₀, ((V n).2.1 z ^ 2 + dx (V n).2.1 z ^ 2 + dy (V n).2.1 z ^ 2) ≤ C_A := fun n =>
    (setIntegral_mono_on
      (intOn_ball_sum3 (hV_ok n).2.1.continuous (contDiff_dx (hV_ok n).2.1).continuous (contDiff_dy (hV_ok n).2.1).continuous)
      (intOn_ball_sum6 (hV_ok n).2.1.continuous (contDiff_dx (hV_ok n).2.1).continuous (contDiff_dy (hV_ok n).2.1).continuous
        (hV_ok n).2.2.continuous (contDiff_dx (hV_ok n).2.2).continuous (contDiff_dy (hV_ok n).2.2).continuous)
      Metric.isOpen_ball.measurableSet fun z _ => by
        linarith [sq_nonneg ((V n).2.2 z), sq_nonneg (dx (V n).2.2 z), sq_nonneg (dy (V n).2.2 z)]).trans (hA_H1_bd n)
  have hA2_sub : ∀ n, ∫ z in Metric.ball z₀ r₀, ((V n).2.2 z ^ 2 + dx (V n).2.2 z ^ 2 + dy (V n).2.2 z ^ 2) ≤ C_A := fun n =>
    (setIntegral_mono_on
      (intOn_ball_sum3 (hV_ok n).2.2.continuous (contDiff_dx (hV_ok n).2.2).continuous (contDiff_dy (hV_ok n).2.2).continuous)
      (intOn_ball_sum6 (hV_ok n).2.1.continuous (contDiff_dx (hV_ok n).2.1).continuous (contDiff_dy (hV_ok n).2.1).continuous
        (hV_ok n).2.2.continuous (contDiff_dx (hV_ok n).2.2).continuous (contDiff_dy (hV_ok n).2.2).continuous)
      Metric.isOpen_ball.measurableSet fun z _ => by
        linarith [sq_nonneg ((V n).2.1 z), sq_nonneg (dx (V n).2.1 z), sq_nonneg (dy (V n).2.1 z)]).trans (hA_H1_bd n)
  have hP_w' := weak_of_strong_l2 (fun n => hcomp_memLp_of_cont_ball (hW_ok n).1.continuous) hP0_lp hP_s
  have hA1_w' := weak_of_strong_l2 (fun n => hcomp_memLp_of_cont_ball (Complex.continuous_ofReal.comp (hW_ok n).2.1.continuous)) hA1_lp hA1_s
  have hA2_w' := weak_of_strong_l2 (fun n => hcomp_memLp_of_cont_ball (Complex.continuous_ofReal.comp (hW_ok n).2.2.continuous)) hA2_lp hA2_s
  -- `‖P₀ z‖ ≤ M_P` a.e. on `ball z₀ r₁`
  have hP_bdd_n : ∀ n, ∀ᵐ z ∂(volume.restrict (Metric.ball z₀ r₁)), ‖(W n).1 z‖ ≤ M_P := fun n =>
    (ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun z hz => by rw [hV_norm (σ n) z]; exact hP_bd (σ n) z (hB1_Ω hz)
  have hP0_bdd : ∀ᵐ z ∂(volume.restrict (Metric.ball z₀ r₁)), ‖P₀ z‖ ≤ M_P :=
    ae_norm_le_of_l2_tendsto Metric.isOpen_ball.measurableSet hMP_nn
      (fun n => hcomp_memLp_of_cont_ball (hW_ok n).1.continuous) hP0_lp hP_bdd_n hP_s
  -- Weak gradients on `ball z₀ r₁`
  have hwgP : HasWeakGrad (Metric.ball z₀ r₁) P₀ Px₀ Py₀ :=
    hasWeakGrad_of_lim hr₁_pos (fun n => (hW_ok n).1) (fun _ _ => rfl) (fun _ _ => rfl) hP_w' hPx_w' hPy_w'
  have hwgA1 : HasWeakGrad (Metric.ball z₀ r₁) A₁ A₁x A₁y :=
    hasWeakGrad_of_lim hr₁_pos (fun n => Complex.ofRealCLM.contDiff.comp (hW_ok n).2.1)
      (fun n z => ((hcomp_c (hW_ok n).2.1 z).1).symm) (fun n z => ((hcomp_c (hW_ok n).2.1 z).2).symm)
      hA1_w' hA1x_w' hA1y_w'
  have hwgA2 : HasWeakGrad (Metric.ball z₀ r₁) A₂ A₂x A₂y :=
    hasWeakGrad_of_lim hr₁_pos (fun n => Complex.ofRealCLM.contDiff.comp (hW_ok n).2.2)
      (fun n z => ((hcomp_c (hW_ok n).2.2 z).1).symm) (fun n z => ((hcomp_c (hW_ok n).2.2 z).2).symm)
      hA2_w' hA2x_w' hA2y_w'
  have hcovX_eq : covX₀ =ᵐ[volume.restrict (Metric.ball z₀ r₁)] (fun z => Px₀ z - Complex.I * A₁ z * P₀ z) :=
    cov_eq_ae_of_weak hr₁_pos hMP_nn hCA_nn
      (fun n => hcomp_memLp_of_cont_ball (hW_ok n).1.continuous)
      (fun n => hcomp_memLp_of_cont_ball (Complex.continuous_ofReal.comp (hW_ok n).2.1.continuous))
      (fun n => hcomp_memLp_of_cont_ball (contDiff_covX (hW_ok n)).continuous)
      hP0_lp hPx0_lp hA1_lp hcovX0_lp hP0_bdd
      (fun n => by
        have hi0 := (hcomp_memLp_real_of_cont_ball (z₀ := z₀) (r := r₀) (hW_ok n).2.1.continuous).integrable_sq
        have hi1 := (hcomp_memLp_real_of_cont_ball (z₀ := z₀) (r := r₀) (contDiff_dx (hW_ok n).2.1).continuous).integrable_sq
        have hi2 := (hcomp_memLp_real_of_cont_ball (z₀ := z₀) (r := r₀) (contDiff_dy (hW_ok n).2.1).continuous).integrable_sq
        exact (le_of_eq (setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun _ _ => by simp [Complex.norm_real, sq_abs])).trans
          ((setIntegral_mono_set hi0 (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall hB1_B0)).trans
            ((setIntegral_mono_on hi0 ((hi0.add hi1).add hi2) Metric.isOpen_ball.measurableSet fun z _ => by
              dsimp only [Pi.add_apply]; linarith [sq_nonneg (dx (W n).2.1 z), sq_nonneg (dy (W n).2.1 z)]).trans (hA1_sub (σ n)))))
      (fun _ _ => rfl)
      (fun n => hcomp_memLp_of_cont_ball ((((hW_ok n).1.continuous_fderiv smTop_ne_zero).clm_apply continuous_const).congr
        fun z => (deriv_x_eq_fderiv ((hW_ok n).1.differentiable smTop_ne_zero z)).symm))
      hP_s hcovX_w' hPx_w' hA1_w'
  have hcovY_eq : covY₀ =ᵐ[volume.restrict (Metric.ball z₀ r₁)] (fun z => Py₀ z - Complex.I * A₂ z * P₀ z) :=
    cov_eq_ae_of_weak hr₁_pos hMP_nn hCA_nn
      (fun n => hcomp_memLp_of_cont_ball (hW_ok n).1.continuous)
      (fun n => hcomp_memLp_of_cont_ball (Complex.continuous_ofReal.comp (hW_ok n).2.2.continuous))
      (fun n => hcomp_memLp_of_cont_ball (contDiff_covY (hW_ok n)).continuous)
      hP0_lp hPy0_lp hA2_lp hcovY0_lp hP0_bdd
      (fun n => by
        have hi0 := (hcomp_memLp_real_of_cont_ball (z₀ := z₀) (r := r₀) (hW_ok n).2.2.continuous).integrable_sq
        have hi1 := (hcomp_memLp_real_of_cont_ball (z₀ := z₀) (r := r₀) (contDiff_dx (hW_ok n).2.2).continuous).integrable_sq
        have hi2 := (hcomp_memLp_real_of_cont_ball (z₀ := z₀) (r := r₀) (contDiff_dy (hW_ok n).2.2).continuous).integrable_sq
        exact (le_of_eq (setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun _ _ => by simp [Complex.norm_real, sq_abs])).trans
          ((setIntegral_mono_set hi0 (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall hB1_B0)).trans
            ((setIntegral_mono_on hi0 ((hi0.add hi1).add hi2) Metric.isOpen_ball.measurableSet fun z _ => by
              dsimp only [Pi.add_apply]; linarith [sq_nonneg (dx (W n).2.2 z), sq_nonneg (dy (W n).2.2 z)]).trans (hA2_sub (σ n)))))
      (fun _ _ => rfl)
      (fun n => hcomp_memLp_of_cont_ball ((((hW_ok n).1.continuous_fderiv smTop_ne_zero).clm_apply continuous_const).congr
        fun z => (deriv_y_eq_fderiv ((hW_ok n).1.differentiable smTop_ne_zero z)).symm))
      hP_s hcovY_w' hPy_w' hA2_w'
  -- `div A = 0` and `curl A = B_lim` a.e. on `ball z₀ r₁`
  have hdiv0 : ∀ᵐ z ∂(volume.restrict (Metric.ball z₀ r₁)), A₁x z + A₂y z = 0 := by
    refine ae_eq_of_integral_mul_eq_zero_ball hr₁_pos (hA1x_lp.add hA2y_lp) fun φ hφ _ _ => ?_
    have hφ_lp := hcomp_memLp_of_cont_ball (z₀ := z₀) (r := r₁) (Complex.continuous_ofReal.comp hφ.continuous)
    have ht := (hA1x_w' (fun z => (φ z : ℂ)) hφ_lp).add (hA2y_w' (fun z => (φ z : ℂ)) hφ_lp)
    have hzero : ∀ n, (∫ z in Metric.ball z₀ r₁, (dx (W n).2.1 z : ℂ) * starRingEnd ℂ (φ z : ℂ)) +
        (∫ z in Metric.ball z₀ r₁, (dy (W n).2.2 z : ℂ) * starRingEnd ℂ (φ z : ℂ)) = 0 := fun n => by
      have hi1 : IntegrableOn (fun z => (dx (W n).2.1 z : ℂ) * starRingEnd ℂ (φ z : ℂ)) (Metric.ball z₀ r₁) :=
        (hcomp_memLp_of_cont_ball (Complex.continuous_ofReal.comp (contDiff_dx (hW_ok n).2.1).continuous)).integrable_mul (memLp_conj hφ_lp)
      have hi2 : IntegrableOn (fun z => (dy (W n).2.2 z : ℂ) * starRingEnd ℂ (φ z : ℂ)) (Metric.ball z₀ r₁) :=
        (hcomp_memLp_of_cont_ball (Complex.continuous_ofReal.comp (contDiff_dy (hW_ok n).2.2).continuous)).integrable_mul (memLp_conj hφ_lp)
      rw [← MeasureTheory.integral_add hi1 hi2]
      exact integral_eq_zero_of_ae ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun z hz => by
        change (dx (W n).2.1 z : ℂ) * starRingEnd ℂ (φ z : ℂ) + (dy (W n).2.2 z : ℂ) * starRingEnd ℂ (φ z : ℂ) = 0
        rw [← add_mul, ← Complex.ofReal_add, hV_div (σ n) z (hB1_B0 hz), Complex.ofReal_zero, zero_mul])
    have heq := tendsto_nhds_unique (ht.congr hzero) tendsto_const_nhds
    have hi1 : IntegrableOn (fun z => A₁x z * starRingEnd ℂ (φ z : ℂ)) (Metric.ball z₀ r₁) :=
      hA1x_lp.integrable_mul (memLp_conj hφ_lp)
    have hi2 : IntegrableOn (fun z => A₂y z * starRingEnd ℂ (φ z : ℂ)) (Metric.ball z₀ r₁) :=
      hA2y_lp.integrable_mul (memLp_conj hφ_lp)
    rw [← MeasureTheory.integral_add hi1 hi2] at heq
    simpa [Complex.conj_ofReal, add_mul] using heq
  have hB_eq_ae : ∀ᵐ z ∂(volume.restrict (Metric.ball z₀ r₁)), A₂x z - A₁y z = (B_lim z : ℂ) := by
    have hBl_lp : MemLp (fun z => (B_lim z : ℂ)) 2 (volume.restrict (Metric.ball z₀ r₁)) :=
      Complex.ofRealCLM.comp_memLp' (hB_l2.mono_measure (Measure.restrict_mono hB1_Ω le_rfl))
    refine (ae_eq_of_integral_mul_eq_zero_ball hr₁_pos ((hA2x_lp.sub hA1y_lp).sub hBl_lp) ?_).mono fun z hz => sub_eq_zero.mp hz
    intro φ hφ _ hts
    have hφr_lp := hcomp_memLp_real_of_cont_ball (z₀ := z₀) (r := r₁) hφ.continuous
    have hφ_Ω : MemLp (Ω.indicator φ) 2 (volume.restrict Ω) := by
      have : IsFiniteMeasure (volume.restrict Ω) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono subset_closure).trans_lt hΩ.2.2.1.measure_lt_top⟩
      have hm : AEStronglyMeasurable (Ω.indicator φ) (volume.restrict Ω) :=
        ((aestronglyMeasurable_indicator_iff hΩ.1.measurableSet).mpr hφ.continuous.aestronglyMeasurable).mono_measure Measure.restrict_le_self
      obtain ⟨M, hM⟩ := (isCompact_closedBall z₀ r₁).exists_bound_of_continuousOn hφ.continuous.continuousOn
      exact MemLp.of_bound hm (max M 0) ((ae_restrict_mem hΩ.1.measurableSet).mono fun z hz => by
        rw [Set.indicator_of_mem hz]; by_cases hb : z ∈ Metric.ball z₀ r₁
        · exact (hM z (Metric.ball_subset_closedBall hb)).trans (le_max_left _ _)
        · rw [image_eq_zero_of_notMem_tsupport fun hm => hb (hts hm), norm_zero]; exact le_max_right _ _)
    have hB_t := ((hB_weak (Ω.indicator φ) hφ_Ω).comp hσ_mono.tendsto_atTop)
    have hB_t' : Tendsto (fun n => ∫ z in Metric.ball z₀ r₁, B (W n) z * φ z) atTop
        (𝓝 (∫ z in Metric.ball z₀ r₁, B_lim z * φ z)) := by
      have hrew : ∀ (g : ℂ → ℝ), ∫ z in Ω, g z * Ω.indicator φ z = ∫ z in Metric.ball z₀ r₁, g z * φ z := fun g => by
        rw [setIntegral_subset_of_zero hΩ.1.measurableSet Metric.isOpen_ball.measurableSet hB1_Ω fun z hz hb => by
          rw [Set.indicator_of_mem hz, image_eq_zero_of_notMem_tsupport fun hm => hb (hts hm), mul_zero]]
        exact setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z hz => by rw [Set.indicator_of_mem (hB1_Ω hz)]
      rw [hrew B_lim] at hB_t
      exact hB_t.congr fun n => by
        dsimp only [Function.comp_apply]
        rw [hrew (B (U (σ n)))]
        exact setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z _ => by rw [hV_B (σ n) z]
    have hcur_t := (hA2xr_w' φ hφr_lp).sub (hA1yr_w' φ hφr_lp)
    have hcur_eq : ∀ n, (∫ z in Metric.ball z₀ r₁, dx (W n).2.2 z * φ z) - (∫ z in Metric.ball z₀ r₁, dy (W n).2.1 z * φ z) =
        ∫ z in Metric.ball z₀ r₁, B (W n) z * φ z := fun n => by
      have hi1 : IntegrableOn (fun z => dx (W n).2.2 z * φ z) (Metric.ball z₀ r₁) :=
        (hcomp_memLp_real_of_cont_ball (contDiff_dx (hW_ok n).2.2).continuous).integrable_mul hφr_lp
      have hi2 : IntegrableOn (fun z => dy (W n).2.1 z * φ z) (Metric.ball z₀ r₁) :=
        (hcomp_memLp_real_of_cont_ball (contDiff_dy (hW_ok n).2.1).continuous).integrable_mul hφr_lp
      rw [← MeasureTheory.integral_sub hi1 hi2]
      exact setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z _ => by dsimp [B]; ring
    have hr_eq := tendsto_nhds_unique (hcur_t.congr hcur_eq) hB_t'
    have hreal0 : ∫ z in Metric.ball z₀ r₁, (A2xr z - A1yr z - B_lim z) * φ z = 0 := by
      have hi1 : IntegrableOn (fun z => A2xr z * φ z) (Metric.ball z₀ r₁) := hA2xr_lp.integrable_mul hφr_lp
      have hi2 : IntegrableOn (fun z => A1yr z * φ z) (Metric.ball z₀ r₁) := hA1yr_lp.integrable_mul hφr_lp
      have hi3 : IntegrableOn (fun z => B_lim z * φ z) (Metric.ball z₀ r₁) :=
        (hB_l2.mono_measure (Measure.restrict_mono hB1_Ω le_rfl)).integrable_mul hφr_lp
      have h12 : IntegrableOn (fun z => A2xr z * φ z - A1yr z * φ z) (Metric.ball z₀ r₁) := hi1.sub hi2
      rw [show (fun z => (A2xr z - A1yr z - B_lim z) * φ z) = fun z => (A2xr z * φ z - A1yr z * φ z) - B_lim z * φ z from funext fun _ => by ring,
          MeasureTheory.integral_sub h12 hi3, MeasureTheory.integral_sub hi1 hi2, hr_eq, sub_self]
    calc ∫ z in Metric.ball z₀ r₁, ((A₂x z - A₁y z - (B_lim z : ℂ)) * (φ z : ℂ))
        = ∫ z in Metric.ball z₀ r₁, (((A2xr z - A1yr z - B_lim z) * φ z : ℝ) : ℂ) :=
          setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z _ => by
            rw [(hA_real z).2.2.1, (hA_real z).2.1]; push_cast; ring
      _ = ((∫ z in Metric.ball z₀ r₁, (A2xr z - A1yr z - B_lim z) * φ z : ℝ) : ℂ) := integral_ofReal
      _ = 0 := by rw [hreal0, Complex.ofReal_zero]
  -- Define `Y, Yx, Yy` on `ball z₀ r₁`
  let Y : ℂ → ℝ := fun z => a z * B_lim z - H z
  let Yx : ℂ → ℝ := fun z => -k z * (starRingEnd ℂ (P₀ z) * covY₀ z).im
  let Yy : ℂ → ℝ := fun z => k z * (starRingEnd ℂ (P₀ z) * covX₀ z).im
  have ha_hi_b : ∀ᵐ z ∂(volume.restrict (Metric.ball z₀ r₁)), ‖(a z : ℂ)‖ ≤ a_hi :=
    (ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun z hz => by
      rw [Complex.norm_real, Real.norm_of_nonneg (hc.2.2.2.2.2 z (subset_closure (hB1_Ω hz))).2.1.le]
      exact ha_hi_bd z (subset_closure (hB1_Ω hz))
  have hk_hi_b : ∀ᵐ z ∂(volume.restrict (Metric.ball z₀ r₁)), ‖(k z : ℂ)‖ ≤ k_hi :=
    (ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun z hz => by
      rw [Complex.norm_real, Real.norm_of_nonneg (hc.2.2.2.2.2 z (subset_closure (hB1_Ω hz))).1.le]
      exact hk_hi_bd z (subset_closure (hB1_Ω hz))
  have hY_l2 : MemLp (fun z => (Y z : ℂ)) 2 (volume.restrict (Metric.ball z₀ r₁)) := by
    have h1 := memLp_mul_bdd_left (le_max_right Ma0 0) (Complex.continuous_ofReal.comp hc.2.1.continuous).aestronglyMeasurable ha_hi_b
      (Complex.ofRealCLM.comp_memLp' (hB_l2.mono_measure (Measure.restrict_mono hB1_Ω le_rfl)))
    have h2 := hcomp_memLp_of_cont_ball (z₀ := z₀) (r := r₁) (Complex.continuous_ofReal.comp hc.2.2.2.2.1.continuous)
    exact (h1.sub h2).congr_norm
      (Complex.continuous_ofReal.comp_aestronglyMeasurable
        ((hc.2.1.continuous.aestronglyMeasurable.mul (hB_l2.mono_measure (Measure.restrict_mono hB1_Ω le_rfl)).aestronglyMeasurable).sub
          hc.2.2.2.2.1.continuous.aestronglyMeasurable))
      (Filter.Eventually.of_forall fun _ => by
        dsimp only [Pi.sub_apply, Pi.mul_apply, Function.comp_apply, Y]; simp)
  have hYx_l2 : MemLp (fun z => (Yx z : ℂ)) 2 (volume.restrict (Metric.ball z₀ r₁)) := by
    have h1 := memLp_mul_bdd_left hMP_nn (memLp_conj hP0_lp).aestronglyMeasurable (hP0_bdd.mono fun _ h => by rwa [Complex.norm_conj]) hcovY0_lp
    have h2 := memLp_mul_bdd_left (le_max_right Mk0 0) (Complex.continuous_ofReal.comp hc.1.continuous).aestronglyMeasurable hk_hi_b
      (Complex.ofRealCLM.comp_memLp' (Complex.imCLM.comp_memLp' h1))
    exact h2.neg.congr_norm (Complex.continuous_ofReal.comp_aestronglyMeasurable (hc.1.continuous.neg.aestronglyMeasurable.mul
      (Complex.continuous_im.comp_aestronglyMeasurable ((memLp_conj hP0_lp).aestronglyMeasurable.mul hcovY0_lp.aestronglyMeasurable))))
      (Filter.Eventually.of_forall fun z => by
        dsimp only [Pi.neg_apply, Pi.mul_apply, Function.comp_apply, Yx]
        simp [Complex.norm_real])
  have hYy_l2 : MemLp (fun z => (Yy z : ℂ)) 2 (volume.restrict (Metric.ball z₀ r₁)) := by
    have h1 := memLp_mul_bdd_left hMP_nn (memLp_conj hP0_lp).aestronglyMeasurable (hP0_bdd.mono fun _ h => by rwa [Complex.norm_conj]) hcovX0_lp
    have h2 := memLp_mul_bdd_left (le_max_right Mk0 0) (Complex.continuous_ofReal.comp hc.1.continuous).aestronglyMeasurable hk_hi_b
      (Complex.ofRealCLM.comp_memLp' (Complex.imCLM.comp_memLp' h1))
    exact h2.congr_norm (Complex.continuous_ofReal.comp_aestronglyMeasurable (hc.1.continuous.aestronglyMeasurable.mul
      (Complex.continuous_im.comp_aestronglyMeasurable ((memLp_conj hP0_lp).aestronglyMeasurable.mul hcovX0_lp.aestronglyMeasurable))))
      (Filter.Eventually.of_forall fun z => by
        dsimp only [Pi.mul_apply, Function.comp_apply, Yy]
        simp [Complex.norm_real])
  have hYx_def : ∀ᵐ z ∂(volume.restrict (Metric.ball z₀ r₁)), Yx z = -k z * (starRingEnd ℂ (P₀ z) * (Py₀ z - Complex.I * A₂ z * P₀ z)).im :=
    hcovY_eq.mono fun z hz => by dsimp [Yx]; rw [hz]
  have hYy_def : ∀ᵐ z ∂(volume.restrict (Metric.ball z₀ r₁)), Yy z = k z * (starRingEnd ℂ (P₀ z) * (Px₀ z - Complex.I * A₁ z * P₀ z)).im :=
    hcovX_eq.mono fun z hz => by dsimp [Yy]; rw [hz]
  have hA_r1 : ∀ n, ∫ z in Metric.ball z₀ r₁,
      ((W n).2.1 z ^ 2 + dx (W n).2.1 z ^ 2 + dy (W n).2.1 z ^ 2 +
       (W n).2.2 z ^ 2 + dx (W n).2.2 z ^ 2 + dy (W n).2.2 z ^ 2) ≤ C_A := fun n => by
    have hi := intOn_ball_sum6 (z₀ := z₀) (r := r₀) (hW_ok n).2.1.continuous (contDiff_dx (hW_ok n).2.1).continuous (contDiff_dy (hW_ok n).2.1).continuous
      (hW_ok n).2.2.continuous (contDiff_dx (hW_ok n).2.2).continuous (contDiff_dy (hW_ok n).2.2).continuous
    exact (setIntegral_mono_set hi (Filter.Eventually.of_forall fun _ => by positivity) (Filter.Eventually.of_forall hB1_B0)).trans (hA_H1_bd (σ n))
  exact ⟨⟨σ, hσ_mono, W, hW_ok, fun n z => hV_norm (σ n) z, fun n z => hV_B (σ n) z, fun n => hV_E (σ n),
    fun n z hz => hV_div (σ n) z hz,
    P₀, Px₀, Py₀, A₁, A₂, A₁x, A₁y, A₂x, A₂y, covX₀, covY₀, Y, Yx, Yy,
    fun z => ⟨(hA_real z).2.2.2.2.1, (hA_real z).2.2.2.2.2,
      by rw [(hA_real z).1]; rfl, by rw [(hA_real z).2.1]; rfl,
      by rw [(hA_real z).2.2.1]; rfl, by rw [(hA_real z).2.2.2.1]; rfl⟩,
    hP0_lp, hPx0_lp, hPy0_lp, hA1_lp, hA2_lp, hA1x_lp, hA1y_lp, hA2x_lp, hA2y_lp, hcovX0_lp, hcovY0_lp,
    hP_s, hA1_s, hA2_s, hP_w', hPx_w', hPy_w', hcovX_w', hcovY_w',
    hP0_bdd, hP_bdd_n, hwgP, hwgA1, hwgA2, hcovX_eq, hcovY_eq, hdiv0, hB_eq_ae.mono (fun _ h => h.symm),
    fun _ => rfl, hY_l2, hYx_l2, hYy_l2, hYx_def, hYy_def,
    C_A, C_cov, C_P_H1, hCA_nn, hCcov_nn, hCPH1_nn, hA_r1, fun n => hcov_r1 (σ n), fun n => hpx_bd (σ n), fun n => hpy_bd (σ n)⟩⟩

end Compact
end GeoFreeBdy

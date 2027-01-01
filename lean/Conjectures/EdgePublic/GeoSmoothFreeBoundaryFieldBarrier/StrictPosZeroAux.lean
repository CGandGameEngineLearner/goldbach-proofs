import Mathlib
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.Defs
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.MollifyExt
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.EulerLagrange
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.IntegerProjDir1
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.StrictPosBarrier

open MeasureTheory Filter Topology BigOperators
open scoped Classical

namespace GeoFreeBdy
namespace StrictPos

open EL IntProj

/-! ### Part 1: Interior fundamental lemma and strong Euler–Lagrange PDE for `P` -/

private lemma dx_zero_of_ev_zero {f : ℂ → ℝ} {z : ℂ} (h : f =ᶠ[nhds z] 0) : dx f z = 0 := by
  have h1 : (fun t : ℝ => f (z + (t : ℂ))) =ᶠ[nhds (0 : ℝ)] 0 :=
    Filter.EventuallyEq.comp_tendsto h (by simpa only [Complex.ofReal_zero, add_zero] using
      (show ContinuousAt (fun t : ℝ => z + (t : ℂ)) 0 by fun_prop).tendsto)
  change deriv (fun t : ℝ => f (z + (t : ℂ))) 0 = 0
  rw [h1.deriv_eq]; simp

private lemma dy_zero_of_ev_zero {f : ℂ → ℝ} {z : ℂ} (h : f =ᶠ[nhds z] 0) : dy f z = 0 := by
  have h1 : (fun t : ℝ => f (z + Complex.I * (t : ℂ))) =ᶠ[nhds (0 : ℝ)] 0 :=
    Filter.EventuallyEq.comp_tendsto h (by simpa only [Complex.ofReal_zero, mul_zero, add_zero] using
      (show ContinuousAt (fun t : ℝ => z + Complex.I * (t : ℂ)) 0 by fun_prop).tendsto)
  change deriv (fun t : ℝ => f (z + Complex.I * (t : ℂ))) 0 = 0
  rw [h1.deriv_eq]; simp

lemma eq_zero_on_open_of_integral_mul_eq_zero {Ω : Set ℂ} (hΩo : IsOpen Ω)
    {g : ℂ → ℝ} (hg : ContinuousOn g Ω)
    (hpair : ∀ φ : ℂ → ℝ, ContDiff ℝ smTop φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ z in Ω, g z * φ z = 0) :
    ∀ z ∈ Ω, g z = 0 := by
  intro z₀ hz₀
  by_contra hne
  have hpos_case : ∀ g' : ℂ → ℝ, ContinuousOn g' Ω →
      (∀ φ : ℂ → ℝ, ContDiff ℝ smTop φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
        ∫ z in Ω, g' z * φ z = 0) →
      0 < g' z₀ → False := fun g' hg' hpair' hgt => by
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hΩo z₀ hz₀
    have hcont_at : ContinuousAt g' z₀ := hg'.continuousAt (hΩo.mem_nhds hz₀)
    obtain ⟨ε, hε, hε_gt⟩ := Metric.continuousAt_iff.mp hcont_at (g' z₀ / 2) (half_pos hgt)
    let r : ℝ := min (δ / 2) (ε / 2)
    have hr : 0 < r := lt_min (half_pos hδ) (half_pos hε)
    let b : ContDiffBump z₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
    have hb_cd : ContDiff ℝ smTop (b : ℂ → ℝ) := b.contDiff
    have hb_ts : tsupport (b : ℂ → ℝ) ⊆ Metric.closedBall z₀ r := by
      rw [b.tsupport_eq]
    have hb_Ω : tsupport (b : ℂ → ℝ) ⊆ Ω := fun z hz =>
      hball (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp (hb_ts hz))
        (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ))))
    have hb_cs : HasCompactSupport (b : ℂ → ℝ) :=
      (isCompact_closedBall z₀ r).of_isClosed_subset (isClosed_tsupport _) hb_ts
    have hzero := hpair' b hb_cd hb_cs hb_Ω
    have hlb : ∀ z ∈ Ω, (g' z₀ / 2) * b z ≤ g' z * b z := fun z _ => by
      by_cases hzm : z ∈ Metric.ball z₀ r
      · have hdist : dist z z₀ < ε := lt_trans (Metric.mem_ball.mp hzm)
          (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε))
        have hg_lo : g' z₀ / 2 ≤ g' z := by
          have := hε_gt hdist; rw [Real.dist_eq, abs_lt] at this; linarith only [this.1]
        exact mul_le_mul_of_nonneg_right hg_lo b.nonneg
      · have hbz : b z = 0 := b.zero_of_le_dist (le_of_not_gt (by rwa [Metric.mem_ball] at hzm))
        simp [hbz]
    have hi_b : IntegrableOn (fun z => (g' z₀ / 2) * b z) Ω volume :=
      ((continuous_const.mul hb_cd.continuous).continuousOn.integrableOn_compact
        (isCompact_closedBall z₀ r)).integrable_indicator Metric.isClosed_closedBall.measurableSet
        |>.congr (Filter.Eventually.of_forall fun z => by
          by_cases hz : z ∈ Metric.closedBall z₀ r
          · exact Set.indicator_of_mem hz _
          · rw [Set.indicator_of_notMem hz, b.zero_of_le_dist (le_of_not_ge (by rwa [Metric.mem_closedBall] at hz)), mul_zero])
        |>.integrableOn
    have hi_gb : IntegrableOn (fun z => g' z * b z) Ω volume := by
      have hcont : ContinuousOn (fun z => g' z * b z) (Metric.closedBall z₀ r) :=
        (hg'.mono fun z hz => hball (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hz)
          (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ))))).mul hb_cd.continuous.continuousOn
      exact ((hcont.integrableOn_compact (isCompact_closedBall z₀ r)).integrable_indicator
        Metric.isClosed_closedBall.measurableSet).congr (Filter.Eventually.of_forall fun z => by
          by_cases hz : z ∈ Metric.closedBall z₀ r
          · simp [hz]
          · simp [hz, b.zero_of_le_dist (le_of_not_ge (by rwa [Metric.mem_closedBall] at hz))])
        |>.integrableOn
    have hle : ∫ z in Ω, (g' z₀ / 2) * b z ≤ ∫ z in Ω, g' z * b z :=
      setIntegral_mono_on hi_b hi_gb hΩo.measurableSet hlb
    have hb_pos : 0 < ∫ z in Ω, b z := by
      have hsub : Metric.ball z₀ (r / 2) ⊆ Ω := fun z hz =>
        hball (Metric.mem_ball.mpr (lt_trans (Metric.mem_ball.mp hz)
          (lt_trans (half_lt_self hr) (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)))))
      have h1 : ∫ z in Metric.ball z₀ (r / 2), b z ≤ ∫ z in Ω, b z :=
        setIntegral_mono_set
          ((hb_cd.continuous.continuousOn.integrableOn_compact (isCompact_closedBall z₀ r)).integrable_indicator
            Metric.isClosed_closedBall.measurableSet |>.congr (Filter.Eventually.of_forall fun z => by
              by_cases hz : z ∈ Metric.closedBall z₀ r
              · simp [hz]
              · simp [hz, b.zero_of_le_dist (le_of_not_ge (by rwa [Metric.mem_closedBall] at hz))])
            |>.integrableOn)
          (Filter.Eventually.of_forall fun _ => b.nonneg) (ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr hsub]; simp))
      have h2 : ∫ z in Metric.ball z₀ (r / 2), b z = (volume (Metric.ball z₀ (r / 2))).toReal := by
        rw [setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z hz =>
          b.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)]
        simp [Measure.real]; rfl
      have h3 : 0 < (volume (Metric.ball z₀ (r / 2))).toReal :=
        ENNReal.toReal_pos (Metric.measure_ball_pos volume z₀ (half_pos hr)).ne'
          (lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
            (isCompact_closedBall z₀ (r / 2)).measure_lt_top).ne
      linarith only [h1, h2, h3]
    rw [integral_const_mul] at hle
    linarith only [hle, hzero, mul_pos (half_pos hgt) hb_pos]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hpos_case (fun z => -g z) hg.neg (fun φ hφ hcs hts => by
      have := hpair φ hφ hcs hts
      rw [show (fun z => -g z * φ z) = fun z => -(g z * φ z) from funext fun _ => by ring,
          integral_neg, this, neg_zero]) (neg_pos.mpr hlt)
  · exact hpos_case g hg hpair hgt

/-- Local Euler–Lagrange equations holding on an open set `Ω` (without global minimality). -/
structure LocalEL (Ω : Set ℂ) (k a s q H : ℂ → ℝ) (U : Field) : Prop where
  hfvP : ∀ Q : ℂ → ℂ, ContDiff ℝ smTop Q → HasCompactSupport Q → tsupport Q ⊆ Ω →
    ∫ z in Ω, (k z * ((covX U z * starRingEnd ℂ (covX (Q, U.2.1, U.2.2) z)).re +
      (covY U z * starRingEnd ℂ (covY (Q, U.2.1, U.2.2) z)).re) -
      s z / 2 * (q z - ‖U.1 z‖ ^ 2) * (U.1 z * starRingEnd ℂ (Q z)).re) = 0
  hdxY : ∀ z ∈ Ω, dx (EL.Yfield a H U) z = -k z * (starRingEnd ℂ (U.1 z) * covY U z).im
  hdyY : ∀ z ∈ Ω, dy (EL.Yfield a H U) z = k z * (starRingEnd ℂ (U.1 z) * covX U z).im

lemma localEL_of_min {Ω : Set ℂ} {k a s q H : ℂ → ℝ} {U : Field}
    (hΩ : SmoothDom Ω) (hc : CoeffsOk Ω k a s q H) (hU : okS U)
    (hmin : ∀ W, okS W → energy Ω k a s q H U ≤ energy Ω k a s q H W) :
    LocalEL Ω k a s q H U :=
  ⟨fun _ hQ _ _ => first_var_P hΩ hc hU hmin hQ,
   fun z hz => dx_Yfield_eq hΩ hc hU hmin z (subset_closure hz),
   fun z hz => dy_Yfield_eq hΩ hc hU hmin z (subset_closure hz)⟩

lemma LocalEL.rot_const {Ω : Set ℂ} {k a s q H : ℂ → ℝ} {U : Field}
    (hΩo : IsOpen Ω) (hU : okS U) (hel : LocalEL Ω k a s q H U) {e : ℂ} (he : ‖e‖ = 1) :
    LocalEL Ω k a s q H (fun z => e * U.1 z, U.2.1, U.2.2) := by
  let U' : Field := (fun z => e * U.1 z, U.2.1, U.2.2)
  have he_mul : e * starRingEnd ℂ e = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, he]; norm_num
  have hcx : ∀ {f : ℂ → ℂ}, ContDiff ℝ smTop f → ∀ z,
      covX (fun w => e * f w, U.2.1, U.2.2) z = e * covX (f, U.2.1, U.2.2) z := fun {f} hf z => by
    dsimp [covX]
    have hd : DifferentiableAt ℝ (fun t : ℝ => f (z + (t : ℂ))) 0 :=
      (hf.differentiable smTop_ne_zero (z + ((0 : ℝ) : ℂ))).comp (0 : ℝ)
        ((Complex.ofRealCLM.differentiableAt (x := (0 : ℝ))).const_add z)
    rw [deriv_const_mul e hd]; ring
  have hcy : ∀ {f : ℂ → ℂ}, ContDiff ℝ smTop f → ∀ z,
      covY (fun w => e * f w, U.2.1, U.2.2) z = e * covY (f, U.2.1, U.2.2) z := fun {f} hf z => by
    dsimp [covY]
    have hd : DifferentiableAt ℝ (fun t : ℝ => f (z + Complex.I * (t : ℂ))) 0 :=
      (hf.differentiable smTop_ne_zero (z + Complex.I * ((0 : ℝ) : ℂ))).comp (0 : ℝ)
        (((Complex.ofRealCLM.differentiableAt (x := (0 : ℝ))).const_mul Complex.I).const_add z)
    rw [deriv_const_mul e hd]; ring
  have hce : ∀ z w : ℂ, (e * z) * starRingEnd ℂ (e * w) = z * starRingEnd ℂ w := fun z w => by
    calc (e * z) * starRingEnd ℂ (e * w) = (e * starRingEnd ℂ e) * (z * starRingEnd ℂ w) := by
          rw [map_mul]; ring
      _ = z * starRingEnd ℂ w := by rw [he_mul, one_mul]
  have hce' : ∀ z w : ℂ, starRingEnd ℂ (e * z) * (e * w) = starRingEnd ℂ z * w := fun z w => by
    calc starRingEnd ℂ (e * z) * (e * w) = (e * starRingEnd ℂ e) * (starRingEnd ℂ z * w) := by
          rw [map_mul]; ring
      _ = starRingEnd ℂ z * w := by rw [he_mul, one_mul]
  refine ⟨fun Q hQ hcs hts => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · let Q' : ℂ → ℂ := fun z => starRingEnd ℂ e * Q z
    have hQ' : ContDiff ℝ smTop Q' := contDiff_const.mul hQ
    have hcs' : HasCompactSupport Q' := hcs.mul_left
    have hts' : tsupport Q' ⊆ Ω := fun _ hz => hts (closure_mono (Function.support_mul_subset_right _ Q) hz)
    have hQ_eq : (fun z => e * Q' z) = Q := funext fun z => by
      dsimp [Q']; rw [← mul_assoc, he_mul, one_mul]
    have hfv := hel.hfvP Q' hQ' hcs' hts'
    rw [← hfv]
    refine setIntegral_congr_fun hΩo.measurableSet fun z _ => ?_
    have hqx : covX (Q, U.2.1, U.2.2) z = e * covX (Q', U.2.1, U.2.2) z := by
      have := hcx hQ' z; rwa [hQ_eq] at this
    have hqy : covY (Q, U.2.1, U.2.2) z = e * covY (Q', U.2.1, U.2.2) z := by
      have := hcy hQ' z; rwa [hQ_eq] at this
    dsimp [U']
    rw [hcx hU.1 z, hcy hU.1 z, hqx, hqy, hce, hce, norm_mul, he, one_mul]
    conv_lhs => rw [← congrFun hQ_eq z]
    rw [hce]
  · change dx (EL.Yfield a H U) z = _
    rw [hel.hdxY z hz]; dsimp [U']; rw [hcy hU.1 z, hce']
  · change dy (EL.Yfield a H U) z = _
    rw [hel.hdyY z hz]; dsimp [U']; rw [hcx hU.1 z, hce']

lemma LocalEL.phase_gauge {Ω : Set ℂ} {k a s q H : ℂ → ℝ} {U : Field}
    (hΩo : IsOpen Ω) (hU : okS U) (hel : LocalEL Ω k a s q H U)
    {ψ : ℂ → ℝ} (hψ : ContDiff ℝ smTop ψ) :
    LocalEL Ω k a s q H (fun z => Complex.exp (-Complex.I * (ψ z : ℂ)) * U.1 z,
      fun z => U.2.1 z - dx ψ z, fun z => U.2.2 z - dy ψ z) := by
  let U' : Field := (fun z => Complex.exp (-Complex.I * (ψ z : ℂ)) * U.1 z,
    fun z => U.2.1 z - dx ψ z, fun z => U.2.2 z - dy ψ z)
  let em : ℂ → ℂ := fun z => Complex.exp (-Complex.I * (ψ z : ℂ))
  let ep : ℂ → ℂ := fun z => Complex.exp (Complex.I * (ψ z : ℂ))
  have hem_cd : ContDiff ℝ smTop em :=
    Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hψ))
  have hep_cd : ContDiff ℝ smTop ep :=
    Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hψ))
  have hem_n : ∀ z, ‖em z‖ = 1 := fun z => by
    dsimp [em]; rw [show -Complex.I * (ψ z : ℂ) = ((-ψ z : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hem_ep : ∀ z, em z * ep z = 1 := fun z => by
    dsimp [em, ep]; rw [← Complex.exp_add]; ring_nf; simp
  have hconj_ep : ∀ z, starRingEnd ℂ (ep z) = em z := fun z => by
    dsimp [em, ep]; rw [← Complex.exp_conj]; congr 1; simp
  have hcov_em : ∀ {f : ℂ → ℂ}, ContDiff ℝ smTop f → ∀ z,
      covX (fun w => em w * f w, fun w => U.2.1 w - dx ψ w, fun w => U.2.2 w - dy ψ w) z =
        em z * covX (f, U.2.1, U.2.2) z ∧
      covY (fun w => em w * f w, fun w => U.2.1 w - dx ψ w, fun w => U.2.2 w - dy ψ w) z =
        em z * covY (f, U.2.1, U.2.2) z := fun {f} hf z => by
    have hψ_d := (hψ.differentiable smTop_ne_zero z).hasFDerivAt
    have he_fd : HasFDerivAt em (em z • ((-Complex.I) • (Complex.ofRealCLM.comp (fderiv ℝ ψ z)))) z := by
      have h1 : HasFDerivAt (fun w : ℂ => (-Complex.I) * (ψ w : ℂ))
          ((-Complex.I) • (Complex.ofRealCLM.comp (fderiv ℝ ψ z))) z :=
        (Complex.ofRealCLM.hasFDerivAt.comp z hψ_d).const_mul (-Complex.I)
      refine ((Complex.hasDerivAt_exp (-Complex.I * (ψ z : ℂ))).hasFDerivAt.restrictScalars ℝ |>.comp z h1).congr_fderiv ?_
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.toSpanSingleton_apply, smul_apply, Complex.ofRealCLM_apply, smul_eq_mul]
      dsimp [em]; ring
    have hf_d := (hf.differentiable smTop_ne_zero z).hasFDerivAt
    have hmul := he_fd.mul hf_d
    constructor
    · dsimp [covX]
      rw [show deriv (fun t : ℝ => em (z + (t : ℂ)) * f (z + (t : ℂ))) 0 = fderiv ℝ (em * f) z 1 from deriv_x_eq_fderiv hmul.differentiableAt,
          hmul.fderiv, deriv_x_eq_fderiv hf_d.differentiableAt]
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
        smul_eq_mul, ← dx_eq_fderiv hψ_d.differentiableAt]
      push_cast; ring
    · dsimp [covY]
      rw [show deriv (fun t : ℝ => em (z + Complex.I * (t : ℂ)) * f (z + Complex.I * (t : ℂ))) 0 = fderiv ℝ (em * f) z Complex.I from deriv_y_eq_fderiv hmul.differentiableAt,
          hmul.fderiv, deriv_y_eq_fderiv hf_d.differentiableAt]
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
        smul_eq_mul, ← dy_eq_fderiv hψ_d.differentiableAt]
      push_cast; ring
  have hB_eq : B U' = B U := funext fun z => by
    have h1 := (hU.2.2.differentiable smTop_ne_zero z).hasFDerivAt.sub ((contDiff_dy hψ).differentiable smTop_ne_zero z).hasFDerivAt
    have h2 := (hU.2.1.differentiable smTop_ne_zero z).hasFDerivAt.sub ((contDiff_dx hψ).differentiable smTop_ne_zero z).hasFDerivAt
    dsimp [B, U']
    rw [show dx (fun w => U.2.2 w - dy ψ w) z = fderiv ℝ (U.2.2 - dy ψ) z 1 from dx_eq_fderiv h1.differentiableAt,
        h1.fderiv, sub_apply, ← dx_eq_fderiv (hU.2.2.differentiable smTop_ne_zero z),
        ← dx_eq_fderiv ((contDiff_dy hψ).differentiable smTop_ne_zero z),
        show dy (fun w => U.2.1 w - dx ψ w) z = fderiv ℝ (U.2.1 - dx ψ) z Complex.I from dy_eq_fderiv h2.differentiableAt,
        h2.fderiv, sub_apply, ← dy_eq_fderiv (hU.2.1.differentiable smTop_ne_zero z),
        ← dy_eq_fderiv ((contDiff_dx hψ).differentiable smTop_ne_zero z),
        dx_dy_comm hψ z]; ring
  have hce : ∀ z (x y : ℂ), (em z * x) * starRingEnd ℂ (em z * y) = x * starRingEnd ℂ y := fun z x y => by
    have h1 : em z * starRingEnd ℂ (em z) = 1 := by
      have : starRingEnd ℂ (em z) = ep z := by dsimp [em, ep]; rw [← Complex.exp_conj]; congr 1; simp
      rw [this, hem_ep]
    calc (em z * x) * starRingEnd ℂ (em z * y) = (em z * starRingEnd ℂ (em z)) * (x * starRingEnd ℂ y) := by
          rw [map_mul]; ring
      _ = x * starRingEnd ℂ y := by rw [h1, one_mul]
  have hce' : ∀ z (x y : ℂ), starRingEnd ℂ (em z * x) * (em z * y) = starRingEnd ℂ x * y := fun z x y => by
    have h1 : em z * starRingEnd ℂ (em z) = 1 := by
      have : starRingEnd ℂ (em z) = ep z := by dsimp [em, ep]; rw [← Complex.exp_conj]; congr 1; simp
      rw [this, hem_ep]
    calc starRingEnd ℂ (em z * x) * (em z * y) = (em z * starRingEnd ℂ (em z)) * (starRingEnd ℂ x * y) := by
          rw [map_mul]; ring
      _ = starRingEnd ℂ x * y := by rw [h1, one_mul]
  refine ⟨fun Q hQ hcs hts => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · let Q' : ℂ → ℂ := fun z => ep z * Q z
    have hQ' : ContDiff ℝ smTop Q' := hep_cd.mul hQ
    have hcs' : HasCompactSupport Q' := hcs.mul_left
    have hts' : tsupport Q' ⊆ Ω := fun _ hz => hts (closure_mono (Function.support_mul_subset_right _ Q) hz)
    have hQ_eq : (fun w => em w * Q' w) = Q := funext fun w => by
      dsimp [Q']; rw [← mul_assoc, hem_ep, one_mul]
    have hfv := hel.hfvP Q' hQ' hcs' hts'
    rw [← hfv]
    refine setIntegral_congr_fun hΩo.measurableSet fun z _ => ?_
    obtain ⟨hux, huy⟩ := hcov_em hU.1 z
    obtain ⟨hqx, hqy⟩ := hcov_em hQ' z
    rw [hQ_eq] at hqx hqy
    dsimp [U', em] at hux huy hqx hqy ⊢
    rw [hux, huy, hqx, hqy, hce, hce, norm_mul, hem_n z, one_mul]
    conv_lhs => rw [← congrFun hQ_eq z]
    rw [hce]
  · have hY : EL.Yfield a H U' = EL.Yfield a H U := funext fun w => by dsimp [EL.Yfield]; rw [hB_eq]
    rw [hY, hel.hdxY z hz]; obtain ⟨_, huy⟩ := hcov_em hU.1 z; dsimp [U', em] at huy ⊢; rw [huy, hce']
  · have hY : EL.Yfield a H U' = EL.Yfield a H U := funext fun w => by dsimp [EL.Yfield]; rw [hB_eq]
    rw [hY, hel.hdyY z hz]; obtain ⟨hux, _⟩ := hcov_em hU.1 z; dsimp [U', em] at hux ⊢; rw [hux, hce']

lemma smoothDom_ball (z₀ : ℂ) {R : ℝ} (hR : 0 < R) : SmoothDom (Metric.ball z₀ R) := by
  refine ⟨Metric.isOpen_ball, (convex_ball z₀ R).isConnected (Metric.nonempty_ball.mpr hR),
    (isCompact_closedBall z₀ R).of_isClosed_subset isClosed_closure
      (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall), fun z hz => ?_⟩
  let f : ℂ → ℝ := fun w => (w.re - z₀.re) ^ 2 + (w.im - z₀.im) ^ 2 - R ^ 2
  have hf_cd : ContDiff ℝ smTop f :=
    (((Complex.reCLM.contDiff.sub contDiff_const).pow 2).add
      ((Complex.imCLM.contDiff.sub contDiff_const).pow 2)).sub contDiff_const
  have hz_norm : ‖z - z₀‖ = R := by
    have h := hz; rw [frontier_ball z₀ hR.ne', Metric.mem_sphere, dist_eq_norm] at h; exact h
  have hz_sq : (z.re - z₀.re) ^ 2 + (z.im - z₀.im) ^ 2 = R ^ 2 := by
    have hns : ‖z - z₀‖ ^ 2 = (z - z₀).re ^ 2 + (z - z₀).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [hz_norm] at hns; simpa using hns.symm
  have hgrad_ne : dx f z ≠ 0 ∨ dy f z ≠ 0 := by
    have hfd : HasFDerivAt f
        ((2 • (Complex.reCLM z - z₀.re) ^ (2 - 1)) • Complex.reCLM +
          (2 • (Complex.imCLM z - z₀.im) ^ (2 - 1)) • Complex.imCLM) z :=
      ((((Complex.reCLM.hasFDerivAt (x := z)).sub_const z₀.re).pow 2).add
        (((Complex.imCLM.hasFDerivAt (x := z)).sub_const z₀.im).pow 2)).sub_const (R ^ 2)
    have hdx_f : dx f z = 2 * (z.re - z₀.re) := by
      rw [dx_eq_fderiv hfd.differentiableAt, hfd.fderiv]
      simp only [add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul,
        Complex.one_re, Complex.one_im]; ring
    have hdy_f : dy f z = 2 * (z.im - z₀.im) := by
      rw [dy_eq_fderiv hfd.differentiableAt, hfd.fderiv]
      simp only [add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul,
        Complex.I_re, Complex.I_im]; ring
    rw [hdx_f, hdy_f]; by_contra hall; push Not at hall
    have hx : z.re - z₀.re = 0 := by linarith only [hall.1]
    have hy : z.im - z₀.im = 0 := by linarith only [hall.2]
    rw [hx, hy] at hz_sq; nlinarith only [hR, hz_sq]
  refine ⟨f, 1, one_pos, hf_cd, by dsimp [f]; linarith only [hz_sq], hgrad_ne, fun w _ => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hns : ‖w - z₀‖ ^ 2 = (w.re - z₀.re) ^ 2 + (w.im - z₀.im) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  dsimp [f]; constructor
  · intro hlt; nlinarith only [hlt, hns, norm_nonneg (w - z₀), hR]
  · intro hlt; nlinarith only [hlt, hns, norm_nonneg (w - z₀), hR]

lemma strong_el_P_re {Ω : Set ℂ} {k a s q H : ℂ → ℝ} {U : Field}
    (hΩ : SmoothDom Ω) (hc : CoeffsOk Ω k a s q H) (hU : okS U)
    (hel : LocalEL Ω k a s q H U) :
    let u : ℂ → ℝ := fun z => (U.1 z).re
    let v : ℂ → ℝ := fun z => (U.1 z).im
    let A₁ := U.2.1; let A₂ := U.2.2
    ∀ z ∈ Ω,
      dx (fun w => k w * (dx u w + A₁ w * v w)) z +
      dy (fun w => k w * (dy u w + A₂ w * v w)) z +
      k z * A₁ z * (dx v z - A₁ z * u z) +
      k z * A₂ z * (dy v z - A₂ z * u z) +
      s z / 2 * (q z - ‖U.1 z‖ ^ 2) * u z = 0 := by
  intro u v A₁ A₂
  have hu_cd : ContDiff ℝ smTop u := contDiff_re hU.1
  have hv_cd : ContDiff ℝ smTop v := contDiff_im hU.1
  have hFx_cd : ContDiff ℝ smTop (fun w => k w * (dx u w + A₁ w * v w)) :=
    hc.1.mul ((contDiff_dx hu_cd).add (hU.2.1.mul hv_cd))
  have hFy_cd : ContDiff ℝ smTop (fun w => k w * (dy u w + A₂ w * v w)) :=
    hc.1.mul ((contDiff_dy hu_cd).add (hU.2.2.mul hv_cd))
  have hnorm_cd : ContDiff ℝ smTop (fun w => ‖U.1 w‖ ^ 2) := by
    have heq : (fun w => ‖U.1 w‖ ^ 2) = fun w => u w ^ 2 + v w ^ 2 :=
      funext fun w => by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [u, v, sq]
    rw [heq]; exact (hu_cd.pow 2).add (hv_cd.pow 2)
  have hg_cd : ContDiff ℝ smTop (fun w =>
      dx (fun t => k t * (dx u t + A₁ t * v t)) w +
      dy (fun t => k t * (dy u t + A₂ t * v t)) w +
      k w * A₁ w * (dx v w - A₁ w * u w) +
      k w * A₂ w * (dy v w - A₂ w * u w) +
      s w / 2 * (q w - ‖U.1 w‖ ^ 2) * u w) :=
    ((((contDiff_dx hFx_cd).add (contDiff_dy hFy_cd)).add
      ((hc.1.mul hU.2.1).mul ((contDiff_dx hv_cd).sub (hU.2.1.mul hu_cd)))).add
      ((hc.1.mul hU.2.2).mul ((contDiff_dy hv_cd).sub (hU.2.2.mul hu_cd)))).add
      (((hc.2.2.1.div_const 2).mul (hc.2.2.2.1.sub hnorm_cd)).mul hu_cd)
  refine eq_zero_on_open_of_integral_mul_eq_zero hΩ.1 hg_cd.continuous.continuousOn fun φ hφ hφcs hφts => ?_
  have hQ_cd : ContDiff ℝ smTop (fun w => (φ w : ℂ)) := Complex.ofRealCLM.contDiff.comp hφ
  have hfv := hel.hfvP _ hQ_cd (hφcs.comp_left Complex.ofReal_zero)
    ((tsupport_comp_subset Complex.ofReal_zero φ).trans hφts)
  have hcov_re : ∀ w, (covX U w).re = dx u w + A₁ w * v w ∧ (covX U w).im = dx v w - A₁ w * u w := fun w => by
    have hd := deriv_x_eq_fderiv (hU.1.differentiable smTop_ne_zero w)
    have hre_d : dx u w = (fderiv ℝ U.1 w 1).re := by
      rw [dx_eq_fderiv (hu_cd.differentiable smTop_ne_zero w)]
      exact congrArg (fun L : ℂ →L[ℝ] ℝ => L 1) (Complex.reCLM.hasFDerivAt.comp w (hU.1.differentiable smTop_ne_zero w).hasFDerivAt).fderiv
    have him_d : dx v w = (fderiv ℝ U.1 w 1).im := by
      rw [dx_eq_fderiv (hv_cd.differentiable smTop_ne_zero w)]
      exact congrArg (fun L : ℂ →L[ℝ] ℝ => L 1) (Complex.imCLM.hasFDerivAt.comp w (hU.1.differentiable smTop_ne_zero w).hasFDerivAt).fderiv
    dsimp [covX, A₁, u, v]; rw [hd, hre_d, him_d]; simp [Complex.mul_re, Complex.mul_im]
  have hcov_im : ∀ w, (covY U w).re = dy u w + A₂ w * v w ∧ (covY U w).im = dy v w - A₂ w * u w := fun w => by
    have hd := deriv_y_eq_fderiv (hU.1.differentiable smTop_ne_zero w)
    have hre_d : dy u w = (fderiv ℝ U.1 w Complex.I).re := by
      rw [dy_eq_fderiv (hu_cd.differentiable smTop_ne_zero w)]
      exact congrArg (fun L : ℂ →L[ℝ] ℝ => L Complex.I) (Complex.reCLM.hasFDerivAt.comp w (hU.1.differentiable smTop_ne_zero w).hasFDerivAt).fderiv
    have him_d : dy v w = (fderiv ℝ U.1 w Complex.I).im := by
      rw [dy_eq_fderiv (hv_cd.differentiable smTop_ne_zero w)]
      exact congrArg (fun L : ℂ →L[ℝ] ℝ => L Complex.I) (Complex.imCLM.hasFDerivAt.comp w (hU.1.differentiable smTop_ne_zero w).hasFDerivAt).fderiv
    dsimp [covY, A₂, u, v]; rw [hd, hre_d, him_d]; simp [Complex.mul_re, Complex.mul_im]
  have hqX : ∀ w, covX (fun t => (φ t : ℂ), U.2.1, U.2.2) w = (dx φ w : ℂ) - Complex.I * (A₁ w * φ w : ℂ) := fun w => by
    dsimp [covX, A₁]; rw [deriv_x_eq_fderiv (hQ_cd.differentiable smTop_ne_zero w)]
    have := congrArg (fun L : ℂ →L[ℝ] ℂ => L 1) (Complex.ofRealCLM.hasFDerivAt.comp w (hφ.differentiable smTop_ne_zero w).hasFDerivAt).fderiv
    change (fderiv ℝ (Complex.ofRealCLM ∘ φ) w) 1 - _ = _
    rw [this, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, ← dx_eq_fderiv (hφ.differentiable smTop_ne_zero w)]
    ring
  have hqY : ∀ w, covY (fun t => (φ t : ℂ), U.2.1, U.2.2) w = (dy φ w : ℂ) - Complex.I * (A₂ w * φ w : ℂ) := fun w => by
    dsimp [covY, A₂]; rw [deriv_y_eq_fderiv (hQ_cd.differentiable smTop_ne_zero w)]
    have := congrArg (fun L : ℂ →L[ℝ] ℂ => L Complex.I) (Complex.ofRealCLM.hasFDerivAt.comp w (hφ.differentiable smTop_ne_zero w).hasFDerivAt).fderiv
    change (fderiv ℝ (Complex.ofRealCLM ∘ φ) w) Complex.I - _ = _
    rw [this, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, ← dy_eq_fderiv (hφ.differentiable smTop_ne_zero w)]
    ring
  have hpt : ∀ w, k w * ((covX U w * starRingEnd ℂ (covX (fun t => (φ t : ℂ), U.2.1, U.2.2) w)).re +
      (covY U w * starRingEnd ℂ (covY (fun t => (φ t : ℂ), U.2.1, U.2.2) w)).re) -
      s w / 2 * (q w - ‖U.1 w‖ ^ 2) * (U.1 w * starRingEnd ℂ (φ w : ℂ)).re =
      (k w * (dx u w + A₁ w * v w)) * dx φ w +
      (k w * (dy u w + A₂ w * v w)) * dy φ w -
      (k w * A₁ w * (dx v w - A₁ w * u w) + k w * A₂ w * (dy v w - A₂ w * u w) +
        s w / 2 * (q w - ‖U.1 w‖ ^ 2) * u w) * φ w := fun w => by
    rw [hqX w, hqY w]
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, (hcov_re w).1, (hcov_re w).2, (hcov_im w).1, (hcov_im w).2]
    dsimp [u, v]; ring
  have hsupp_eq : ∀ f : ℂ → ℝ, (∀ w ∉ Ω, f w = 0) → ∫ w in Ω, f w = ∫ w, f w := fun f hf =>
    setIntegral_eq_integral_of_forall_compl_eq_zero hf
  have hφ_out : ∀ w ∉ Ω, φ w = 0 := fun w hw => image_eq_zero_of_notMem_tsupport fun h => hw (hφts h)
  have hdxφ_out : ∀ w ∉ Ω, dx φ w = 0 := fun w hw =>
    dx_zero_of_ev_zero (notMem_tsupport_iff_eventuallyEq.mp fun h => hw (hφts h))
  have hdyφ_out : ∀ w ∉ Ω, dy φ w = 0 := fun w hw =>
    dy_zero_of_ev_zero (notMem_tsupport_iff_eventuallyEq.mp fun h => hw (hφts h))
  have hibp_x := integral_mul_dx_univ hFx_cd hφ hφcs
  have hibp_y := integral_mul_dy_univ hFy_cd hφ hφcs
  have hi_x : Integrable (fun w => (k w * (dx u w + A₁ w * v w)) * dx φ w) volume :=
    ((hFx_cd.continuous.mul (contDiff_dx hφ).continuous).continuousOn.integrableOn_compact hφcs.isCompact)
      |>.integrable_indicator hφcs.isCompact.isClosed.measurableSet |>.congr (Filter.Eventually.of_forall fun w => by
        by_cases hw : w ∈ tsupport φ
        · simp [hw]
        · simp [hw, dx_zero_of_ev_zero (notMem_tsupport_iff_eventuallyEq.mp hw)])
  have hi_y : Integrable (fun w => (k w * (dy u w + A₂ w * v w)) * dy φ w) volume :=
    ((hFy_cd.continuous.mul (contDiff_dy hφ).continuous).continuousOn.integrableOn_compact hφcs.isCompact)
      |>.integrable_indicator hφcs.isCompact.isClosed.measurableSet |>.congr (Filter.Eventually.of_forall fun w => by
        by_cases hw : w ∈ tsupport φ
        · simp [hw]
        · simp [hw, dy_zero_of_ev_zero (notMem_tsupport_iff_eventuallyEq.mp hw)])
  have hi_dxF : Integrable (fun w => dx (fun t => k t * (dx u t + A₁ t * v t)) w * φ w) volume :=
    (((contDiff_dx hFx_cd).continuous.mul hφ.continuous).continuousOn.integrableOn_compact hφcs.isCompact)
      |>.integrable_indicator hφcs.isCompact.isClosed.measurableSet |>.congr (Filter.Eventually.of_forall fun w => by
        by_cases hw : w ∈ tsupport φ; simp [hw]; simp [hw, image_eq_zero_of_notMem_tsupport hw])
  have hi_dyF : Integrable (fun w => dy (fun t => k t * (dy u t + A₂ t * v t)) w * φ w) volume :=
    (((contDiff_dy hFy_cd).continuous.mul hφ.continuous).continuousOn.integrableOn_compact hφcs.isCompact)
      |>.integrable_indicator hφcs.isCompact.isClosed.measurableSet |>.congr (Filter.Eventually.of_forall fun w => by
        by_cases hw : w ∈ tsupport φ; simp [hw]; simp [hw, image_eq_zero_of_notMem_tsupport hw])
  have hi_rest : Integrable (fun w => (k w * A₁ w * (dx v w - A₁ w * u w) +
      k w * A₂ w * (dy v w - A₂ w * u w) + s w / 2 * (q w - ‖U.1 w‖ ^ 2) * u w) * φ w) volume :=
    ((((hc.1.mul hU.2.1).mul ((contDiff_dx hv_cd).sub (hU.2.1.mul hu_cd))).add
      ((hc.1.mul hU.2.2).mul ((contDiff_dy hv_cd).sub (hU.2.2.mul hu_cd))) |>.add
      (((hc.2.2.1.div_const 2).mul (hc.2.2.2.1.sub hnorm_cd)).mul hu_cd)).continuous.mul hφ.continuous
      |>.continuousOn.integrableOn_compact hφcs.isCompact)
      |>.integrable_indicator hφcs.isCompact.isClosed.measurableSet |>.congr (Filter.Eventually.of_forall fun w => by
        by_cases hw : w ∈ tsupport φ
        · exact Set.indicator_of_mem hw _
        · rw [Set.indicator_of_notMem hw]; dsimp only; rw [image_eq_zero_of_notMem_tsupport hw, mul_zero])
  have h1 : ∫ w, ((k w * (dx u w + A₁ w * v w)) * dx φ w +
      (k w * (dy u w + A₂ w * v w)) * dy φ w -
      (k w * A₁ w * (dx v w - A₁ w * u w) + k w * A₂ w * (dy v w - A₂ w * u w) +
        s w / 2 * (q w - ‖U.1 w‖ ^ 2) * u w) * φ w) = 0 := by
    rw [← hsupp_eq _ fun w hw => by simp [hφ_out w hw, hdxφ_out w hw, hdyφ_out w hw]]
    rw [setIntegral_congr_fun hΩ.1.measurableSet fun w _ => (hpt w).symm]
    exact hfv
  have hsub1 := integral_sub (hi_x.add hi_y) hi_rest
  dsimp only [Pi.add_apply] at hsub1
  rw [hsub1, integral_add hi_x hi_y, hibp_x, hibp_y] at h1
  rw [hsupp_eq _ fun w hw => by simp [hφ_out w hw]]
  have h2 : ∫ w, (dx (fun t => k t * (dx u t + A₁ t * v t)) w +
      dy (fun t => k t * (dy u t + A₂ t * v t)) w +
      k w * A₁ w * (dx v w - A₁ w * u w) +
      k w * A₂ w * (dy v w - A₂ w * u w) +
      s w / 2 * (q w - ‖U.1 w‖ ^ 2) * u w) * φ w =
      (∫ w, dx (fun t => k t * (dx u t + A₁ t * v t)) w * φ w) +
      (∫ w, dy (fun t => k t * (dy u t + A₂ t * v t)) w * φ w) +
      ∫ w, (k w * A₁ w * (dx v w - A₁ w * u w) + k w * A₂ w * (dy v w - A₂ w * u w) +
        s w / 2 * (q w - ‖U.1 w‖ ^ 2) * u w) * φ w := by
    have ha1 := (integral_add hi_dxF hi_dyF).symm
    have ha2 := (integral_add (hi_dxF.add hi_dyF) hi_rest).symm
    dsimp only [Pi.add_apply] at ha1 ha2
    rw [ha1, ha2]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by ring)
  linarith only [h1, h2]

lemma strong_el_P_im {Ω : Set ℂ} {k a s q H : ℂ → ℝ} {U : Field}
    (hΩ : SmoothDom Ω) (hc : CoeffsOk Ω k a s q H) (hU : okS U)
    (hel : LocalEL Ω k a s q H U) :
    let u : ℂ → ℝ := fun z => (U.1 z).re
    let v : ℂ → ℝ := fun z => (U.1 z).im
    let A₁ := U.2.1; let A₂ := U.2.2
    ∀ z ∈ Ω,
      dx (fun w => k w * (dx v w - A₁ w * u w)) z +
      dy (fun w => k w * (dy v w - A₂ w * u w)) z -
      k z * A₁ z * (dx u z + A₁ z * v z) -
      k z * A₂ z * (dy u z + A₂ z * v z) +
      s z / 2 * (q z - ‖U.1 z‖ ^ 2) * v z = 0 := by
  -- Apply `strong_el_P_re` to the global phase rotation `U' = (-I * P, A₁, A₂)`!
  intro u v A₁ A₂ z hz
  let U' : Field := (fun w => (-Complex.I) * U.1 w, U.2.1, U.2.2)
  have hU'_ok : okS U' := ⟨contDiff_const.mul hU.1, hU.2.1, hU.2.2⟩
  have hel' : LocalEL Ω k a s q H U' := hel.rot_const hΩ.1 hU (by simp)
  have h := strong_el_P_re hΩ hc hU'_ok hel' z hz
  have hre : (fun w => (U'.1 w).re) = v := funext fun w => by dsimp [U', v]; simp
  have him : (fun w => (U'.1 w).im) = fun w => -u w := funext fun w => by dsimp [U', u]; simp
  have hnm : ∀ w, ‖U'.1 w‖ = ‖U.1 w‖ := fun w => by dsimp [U']; simp
  have hdx_neg : dx (fun w => -u w) z = -dx u z := by
    have hd := ((contDiff_re hU.1).differentiable smTop_ne_zero z).hasFDerivAt.neg
    rw [show dx (fun w => -u w) z = fderiv ℝ (-u) z 1 from dx_eq_fderiv hd.differentiableAt,
        hd.fderiv, neg_apply, ← dx_eq_fderiv ((contDiff_re hU.1).differentiable smTop_ne_zero z)]
  have hdy_neg : dy (fun w => -u w) z = -dy u z := by
    have hd := ((contDiff_re hU.1).differentiable smTop_ne_zero z).hasFDerivAt.neg
    rw [show dy (fun w => -u w) z = fderiv ℝ (-u) z Complex.I from dy_eq_fderiv hd.differentiableAt,
        hd.fderiv, neg_apply, ← dy_eq_fderiv ((contDiff_re hU.1).differentiable smTop_ne_zero z)]
  dsimp only [A₁, A₂, U'] at h ⊢
  change dx (fun w => k w * (dx (fun t => (U'.1 t).re) w + U.2.1 w * (U'.1 w).im)) z +
    dy (fun w => k w * (dy (fun t => (U'.1 t).re) w + U.2.2 w * (U'.1 w).im)) z +
    k z * U.2.1 z * (dx (fun t => (U'.1 t).im) z - U.2.1 z * (U'.1 z).re) +
    k z * U.2.2 z * (dy (fun t => (U'.1 t).im) z - U.2.2 z * (U'.1 z).re) +
    s z / 2 * (q z - ‖U'.1 z‖ ^ 2) * (U'.1 z).re = 0 at h
  have hre_pt : ∀ w, (U'.1 w).re = v w := congrFun hre
  have him_pt : ∀ w, (U'.1 w).im = -u w := congrFun him
  rw [hre, hnm z] at h
  simp only [him_pt, hre_pt] at h
  rw [hdx_neg, hdy_neg] at h
  simp only [mul_neg, sub_eq_add_neg] at h ⊢
  linarith only [h]

lemma strong_el_P_expanded {Ω : Set ℂ} {k a s q H : ℂ → ℝ} {U : Field}
    (hΩ : SmoothDom Ω) (hc : CoeffsOk Ω k a s q H) (hU : okS U)
    (hel : LocalEL Ω k a s q H U) :
    let u : ℂ → ℝ := fun z => (U.1 z).re
    let v : ℂ → ℝ := fun z => (U.1 z).im
    let A₁ := U.2.1; let A₂ := U.2.2
    ∀ z ∈ Ω,
      dx (dx u) z + dy (dy u) z =
        -(dx k z / k z * dx u z + dy k z / k z * dy u z +
          2 * (A₁ z * dx v z + A₂ z * dy v z) +
          ((dx k z * A₁ z + dy k z * A₂ z) / k z + dx A₁ z + dy A₂ z) * v z +
          (s z / (2 * k z) * (q z - ‖U.1 z‖ ^ 2) - (A₁ z ^ 2 + A₂ z ^ 2)) * u z) ∧
      dx (dx v) z + dy (dy v) z =
        -(dx k z / k z * dx v z + dy k z / k z * dy v z -
          2 * (A₁ z * dx u z + A₂ z * dy u z) -
          ((dx k z * A₁ z + dy k z * A₂ z) / k z + dx A₁ z + dy A₂ z) * u z +
          (s z / (2 * k z) * (q z - ‖U.1 z‖ ^ 2) - (A₁ z ^ 2 + A₂ z ^ 2)) * v z) := by
  intro u v A₁ A₂ z hz
  have hu := contDiff_re hU.1; have hv := contDiff_im hU.1
  have hA1 := hU.2.1; have hA2 := hU.2.2
  have hk_ne : k z ≠ 0 := (hc.2.2.2.2.2 z (subset_closure hz)).1.ne'
  have hdx_mul : ∀ {f g : ℂ → ℝ}, ContDiff ℝ smTop f → ContDiff ℝ smTop g →
      dx (fun w => f w * g w) z = dx f z * g z + f z * dx g z := fun {f g} hf hg => by
    have hdf := hf.differentiable smTop_ne_zero z; have hdg := hg.differentiable smTop_ne_zero z
    have hfd := hdf.hasFDerivAt.mul hdg.hasFDerivAt
    rw [show dx (fun w => f w * g w) z = fderiv ℝ (f * g) z 1 from dx_eq_fderiv hfd.differentiableAt,
        hfd.fderiv, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        ← dx_eq_fderiv hdf, ← dx_eq_fderiv hdg]; ring
  have hdy_mul : ∀ {f g : ℂ → ℝ}, ContDiff ℝ smTop f → ContDiff ℝ smTop g →
      dy (fun w => f w * g w) z = dy f z * g z + f z * dy g z := fun {f g} hf hg => by
    have hdf := hf.differentiable smTop_ne_zero z; have hdg := hg.differentiable smTop_ne_zero z
    have hfd := hdf.hasFDerivAt.mul hdg.hasFDerivAt
    rw [show dy (fun w => f w * g w) z = fderiv ℝ (f * g) z Complex.I from dy_eq_fderiv hfd.differentiableAt,
        hfd.fderiv, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        ← dy_eq_fderiv hdf, ← dy_eq_fderiv hdg]; ring
  have hdx_add : ∀ {f g : ℂ → ℝ}, ContDiff ℝ smTop f → ContDiff ℝ smTop g →
      dx (fun w => f w + g w) z = dx f z + dx g z := fun {f g} hf hg => by
    have hdf := hf.differentiable smTop_ne_zero z; have hdg := hg.differentiable smTop_ne_zero z
    have hfd := hdf.hasFDerivAt.add hdg.hasFDerivAt
    rw [show dx (fun w => f w + g w) z = fderiv ℝ (f + g) z 1 from dx_eq_fderiv hfd.differentiableAt,
        hfd.fderiv, add_apply, ← dx_eq_fderiv hdf, ← dx_eq_fderiv hdg]
  have hdy_add : ∀ {f g : ℂ → ℝ}, ContDiff ℝ smTop f → ContDiff ℝ smTop g →
      dy (fun w => f w + g w) z = dy f z + dy g z := fun {f g} hf hg => by
    have hdf := hf.differentiable smTop_ne_zero z; have hdg := hg.differentiable smTop_ne_zero z
    have hfd := hdf.hasFDerivAt.add hdg.hasFDerivAt
    rw [show dy (fun w => f w + g w) z = fderiv ℝ (f + g) z Complex.I from dy_eq_fderiv hfd.differentiableAt,
        hfd.fderiv, add_apply, ← dy_eq_fderiv hdf, ← dy_eq_fderiv hdg]
  have hdx_sub : ∀ {f g : ℂ → ℝ}, ContDiff ℝ smTop f → ContDiff ℝ smTop g →
      dx (fun w => f w - g w) z = dx f z - dx g z := fun {f g} hf hg => by
    have hdf := hf.differentiable smTop_ne_zero z; have hdg := hg.differentiable smTop_ne_zero z
    have hfd := hdf.hasFDerivAt.sub hdg.hasFDerivAt
    rw [show dx (fun w => f w - g w) z = fderiv ℝ (f - g) z 1 from dx_eq_fderiv hfd.differentiableAt,
        hfd.fderiv, sub_apply, ← dx_eq_fderiv hdf, ← dx_eq_fderiv hdg]
  have hdy_sub : ∀ {f g : ℂ → ℝ}, ContDiff ℝ smTop f → ContDiff ℝ smTop g →
      dy (fun w => f w - g w) z = dy f z - dy g z := fun {f g} hf hg => by
    have hdf := hf.differentiable smTop_ne_zero z; have hdg := hg.differentiable smTop_ne_zero z
    have hfd := hdf.hasFDerivAt.sub hdg.hasFDerivAt
    rw [show dy (fun w => f w - g w) z = fderiv ℝ (f - g) z Complex.I from dy_eq_fderiv hfd.differentiableAt,
        hfd.fderiv, sub_apply, ← dy_eq_fderiv hdf, ← dy_eq_fderiv hdg]
  constructor
  · have h := strong_el_P_re hΩ hc hU hel z hz
    dsimp only [u, v, A₁, A₂] at h ⊢
    rw [hdx_mul hc.1 ((contDiff_dx hu).add (hA1.mul hv)),
        hdx_add (contDiff_dx hu) (hA1.mul hv), hdx_mul hA1 hv,
        hdy_mul hc.1 ((contDiff_dy hu).add (hA2.mul hv)),
        hdy_add (contDiff_dy hu) (hA2.mul hv), hdy_mul hA2 hv] at h
    field_simp [hk_ne]; linarith only [h]
  · have h := strong_el_P_im hΩ hc hU hel z hz
    dsimp only [u, v, A₁, A₂] at h ⊢
    rw [hdx_mul hc.1 ((contDiff_dx hv).sub (hA1.mul hu)),
        hdx_sub (contDiff_dx hv) (hA1.mul hu), hdx_mul hA1 hu,
        hdy_mul hc.1 ((contDiff_dy hv).sub (hA2.mul hu)),
        hdy_sub (contDiff_dy hv) (hA2.mul hu), hdy_mul hA2 hu] at h
    field_simp [hk_ne]; linarith only [h]

/-! ### Part 2: Elliptic PDE for `b = a B_*` and `b = 0 ⇒ P = 0` at `∂{b > 0}` -/

lemma b_pde_where_P_ne {Ω : Set ℂ} {k a s q H : ℂ → ℝ} {h : ℝ} {U : Field}
    (hΩ : SmoothDom Ω) (hc : CoeffsOk Ω k a s q H) (hH : ∀ z ∈ closure Ω, H z = h)
    (hU : okS U) (hel : LocalEL Ω k a s q H U)
    {z : ℂ} (hz : z ∈ Ω) (hPz : U.1 z ≠ 0) :
    let b : ℂ → ℝ := fun w => a w * B U w
    let u1 : ℝ := (starRingEnd ℂ (U.1 z) * covX U z).re
    let v1 : ℝ := (starRingEnd ℂ (U.1 z) * covY U z).re
    let c₁ : ℝ := -(dx k z / k z + 2 * u1 / ‖U.1 z‖ ^ 2)
    let c₂ : ℝ := -(dy k z / k z + 2 * v1 / ‖U.1 z‖ ^ 2)
    let c₀ : ℝ := k z / a z * ‖U.1 z‖ ^ 2
    dx (dx b) z + dy (dy b) z + c₁ * dx b z + c₂ * dy b z - c₀ * b z = 0 := by
  intro b u1 v1 c₁ c₂ c₀
  have hcl : z ∈ closure Ω := subset_closure hz
  have hk_ne : k z ≠ 0 := (hc.2.2.2.2.2 z hcl).1.ne'
  have ha_ne : a z ≠ 0 := (hc.2.2.2.2.2 z hcl).2.1.ne'
  have hP2_ne : ‖U.1 z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hPz)
  have hu := contDiff_re hU.1; have hv := contDiff_im hU.1
  have hA1 := hU.2.1; have hA2 := hU.2.2
  have hY_eq : ∀ w ∈ Ω, Yfield a H U w = b w - h := fun w hw => by
    dsimp [Yfield, b]; rw [hH w (subset_closure hw)]
  have hdx_b : ∀ᶠ w in nhds z, dx b w = -k w * (starRingEnd ℂ (U.1 w) * covY U w).im :=
    Filter.eventually_of_mem (hΩ.1.mem_nhds hz) fun w hw => by
      have hev : (fun t => Yfield a H U t) =ᶠ[nhds w] fun t => b t - h :=
        Filter.eventually_of_mem (hΩ.1.mem_nhds hw) hY_eq
      have h1 : dx (Yfield a H U) w = dx b w := by
        rw [dx_eq_fderiv ((contDiff_Yfield hc hU).differentiable smTop_ne_zero w), hev.fderiv_eq,
            fderiv_sub_const, ← dx_eq_fderiv ((hc.2.1.mul (contDiff_B hU)).differentiable smTop_ne_zero w)]
      rw [← h1]; exact hel.hdxY w hw
  have hdy_b : ∀ᶠ w in nhds z, dy b w = k w * (starRingEnd ℂ (U.1 w) * covX U w).im :=
    Filter.eventually_of_mem (hΩ.1.mem_nhds hz) fun w hw => by
      have hev : (fun t => Yfield a H U t) =ᶠ[nhds w] fun t => b t - h :=
        Filter.eventually_of_mem (hΩ.1.mem_nhds hw) hY_eq
      have h1 : dy (Yfield a H U) w = dy b w := by
        rw [dy_eq_fderiv ((contDiff_Yfield hc hU).differentiable smTop_ne_zero w), hev.fderiv_eq,
            fderiv_sub_const, ← dy_eq_fderiv ((hc.2.1.mul (contDiff_B hU)).differentiable smTop_ne_zero w)]
      rw [← h1]; exact hel.hdyY w hw
  have hdb_x : dx b z = -k z * (starRingEnd ℂ (U.1 z) * covY U z).im := hdx_b.self_of_nhds
  have hdb_y : dy b z = k z * (starRingEnd ℂ (U.1 z) * covX U z).im := hdy_b.self_of_nhds
  have hP_im_X : ∀ w, (starRingEnd ℂ (U.1 w) * covX U w).im =
      (U.1 w).re * (dx (fun t => (U.1 t).im) w - U.2.1 w * (U.1 w).re) -
      (U.1 w).im * (dx (fun t => (U.1 t).re) w + U.2.1 w * (U.1 w).im) := fun w => by
    have hd := deriv_x_eq_fderiv (hU.1.differentiable smTop_ne_zero w)
    have hre_d : dx (fun t => (U.1 t).re) w = (fderiv ℝ U.1 w 1).re := by
      rw [dx_eq_fderiv (hu.differentiable smTop_ne_zero w)]
      exact congrArg (fun L : ℂ →L[ℝ] ℝ => L 1) (Complex.reCLM.hasFDerivAt.comp w (hU.1.differentiable smTop_ne_zero w).hasFDerivAt).fderiv
    have him_d : dx (fun t => (U.1 t).im) w = (fderiv ℝ U.1 w 1).im := by
      rw [dx_eq_fderiv (hv.differentiable smTop_ne_zero w)]
      exact congrArg (fun L : ℂ →L[ℝ] ℝ => L 1) (Complex.imCLM.hasFDerivAt.comp w (hU.1.differentiable smTop_ne_zero w).hasFDerivAt).fderiv
    dsimp [covX]; rw [hd, hre_d, him_d]; simp [Complex.mul_re, Complex.mul_im]; ring
  have hP_im_Y : ∀ w, (starRingEnd ℂ (U.1 w) * covY U w).im =
      (U.1 w).re * (dy (fun t => (U.1 t).im) w - U.2.2 w * (U.1 w).re) -
      (U.1 w).im * (dy (fun t => (U.1 t).re) w + U.2.2 w * (U.1 w).im) := fun w => by
    have hd := deriv_y_eq_fderiv (hU.1.differentiable smTop_ne_zero w)
    have hre_d : dy (fun t => (U.1 t).re) w = (fderiv ℝ U.1 w Complex.I).re := by
      rw [dy_eq_fderiv (hu.differentiable smTop_ne_zero w)]
      exact congrArg (fun L : ℂ →L[ℝ] ℝ => L Complex.I) (Complex.reCLM.hasFDerivAt.comp w (hU.1.differentiable smTop_ne_zero w).hasFDerivAt).fderiv
    have him_d : dy (fun t => (U.1 t).im) w = (fderiv ℝ U.1 w Complex.I).im := by
      rw [dy_eq_fderiv (hv.differentiable smTop_ne_zero w)]
      exact congrArg (fun L : ℂ →L[ℝ] ℝ => L Complex.I) (Complex.imCLM.hasFDerivAt.comp w (hU.1.differentiable smTop_ne_zero w).hasFDerivAt).fderiv
    dsimp [covY]; rw [hd, hre_d, him_d]; simp [Complex.mul_re, Complex.mul_im]; ring
  have hP_re_X : u1 = (U.1 z).re * (dx (fun t => (U.1 t).re) z + U.2.1 z * (U.1 z).im) +
      (U.1 z).im * (dx (fun t => (U.1 t).im) z - U.2.1 z * (U.1 z).re) := by
    have hd := deriv_x_eq_fderiv (hU.1.differentiable smTop_ne_zero z)
    have hre_d : dx (fun t => (U.1 t).re) z = (fderiv ℝ U.1 z 1).re := by
      rw [dx_eq_fderiv (hu.differentiable smTop_ne_zero z)]
      exact congrArg (fun L : ℂ →L[ℝ] ℝ => L 1) (Complex.reCLM.hasFDerivAt.comp z (hU.1.differentiable smTop_ne_zero z).hasFDerivAt).fderiv
    have him_d : dx (fun t => (U.1 t).im) z = (fderiv ℝ U.1 z 1).im := by
      rw [dx_eq_fderiv (hv.differentiable smTop_ne_zero z)]
      exact congrArg (fun L : ℂ →L[ℝ] ℝ => L 1) (Complex.imCLM.hasFDerivAt.comp z (hU.1.differentiable smTop_ne_zero z).hasFDerivAt).fderiv
    dsimp [u1, covX]; rw [hd, hre_d, him_d]; simp [Complex.mul_re, Complex.mul_im]
  have hP_re_Y : v1 = (U.1 z).re * (dy (fun t => (U.1 t).re) z + U.2.2 z * (U.1 z).im) +
      (U.1 z).im * (dy (fun t => (U.1 t).im) z - U.2.2 z * (U.1 z).re) := by
    have hd := deriv_y_eq_fderiv (hU.1.differentiable smTop_ne_zero z)
    have hre_d : dy (fun t => (U.1 t).re) z = (fderiv ℝ U.1 z Complex.I).re := by
      rw [dy_eq_fderiv (hu.differentiable smTop_ne_zero z)]
      exact congrArg (fun L : ℂ →L[ℝ] ℝ => L Complex.I) (Complex.reCLM.hasFDerivAt.comp z (hU.1.differentiable smTop_ne_zero z).hasFDerivAt).fderiv
    have him_d : dy (fun t => (U.1 t).im) z = (fderiv ℝ U.1 z Complex.I).im := by
      rw [dy_eq_fderiv (hv.differentiable smTop_ne_zero z)]
      exact congrArg (fun L : ℂ →L[ℝ] ℝ => L Complex.I) (Complex.imCLM.hasFDerivAt.comp z (hU.1.differentiable smTop_ne_zero z).hasFDerivAt).fderiv
    dsimp [v1, covY]; rw [hd, hre_d, him_d]; simp [Complex.mul_re, Complex.mul_im]
  have hdx_mul : ∀ {f g : ℂ → ℝ}, ContDiff ℝ smTop f → ContDiff ℝ smTop g →
      dx (fun w => f w * g w) z = dx f z * g z + f z * dx g z := fun {f g} hf hg => by
    have hdf := hf.differentiable smTop_ne_zero z; have hdg := hg.differentiable smTop_ne_zero z
    have hfd := hdf.hasFDerivAt.mul hdg.hasFDerivAt
    rw [show dx (fun w => f w * g w) z = fderiv ℝ (f * g) z 1 from dx_eq_fderiv hfd.differentiableAt,
        hfd.fderiv, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        ← dx_eq_fderiv hdf, ← dx_eq_fderiv hdg]; ring
  have hdy_mul : ∀ {f g : ℂ → ℝ}, ContDiff ℝ smTop f → ContDiff ℝ smTop g →
      dy (fun w => f w * g w) z = dy f z * g z + f z * dy g z := fun {f g} hf hg => by
    have hdf := hf.differentiable smTop_ne_zero z; have hdg := hg.differentiable smTop_ne_zero z
    have hfd := hdf.hasFDerivAt.mul hdg.hasFDerivAt
    rw [show dy (fun w => f w * g w) z = fderiv ℝ (f * g) z Complex.I from dy_eq_fderiv hfd.differentiableAt,
        hfd.fderiv, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        ← dy_eq_fderiv hdf, ← dy_eq_fderiv hdg]; ring
  have hdx_sub : ∀ {f g : ℂ → ℝ}, ContDiff ℝ smTop f → ContDiff ℝ smTop g →
      dx (fun w => f w - g w) z = dx f z - dx g z := fun {f g} hf hg => by
    have hdf := hf.differentiable smTop_ne_zero z; have hdg := hg.differentiable smTop_ne_zero z
    have hfd := hdf.hasFDerivAt.sub hdg.hasFDerivAt
    rw [show dx (fun w => f w - g w) z = fderiv ℝ (f - g) z 1 from dx_eq_fderiv hfd.differentiableAt,
        hfd.fderiv, sub_apply, ← dx_eq_fderiv hdf, ← dx_eq_fderiv hdg]
  have hdy_sub : ∀ {f g : ℂ → ℝ}, ContDiff ℝ smTop f → ContDiff ℝ smTop g →
      dy (fun w => f w - g w) z = dy f z - dy g z := fun {f g} hf hg => by
    have hdf := hf.differentiable smTop_ne_zero z; have hdg := hg.differentiable smTop_ne_zero z
    have hfd := hdf.hasFDerivAt.sub hdg.hasFDerivAt
    rw [show dy (fun w => f w - g w) z = fderiv ℝ (f - g) z Complex.I from dy_eq_fderiv hfd.differentiableAt,
        hfd.fderiv, sub_apply, ← dy_eq_fderiv hdf, ← dy_eq_fderiv hdg]
  have hdx_add : ∀ {f g : ℂ → ℝ}, ContDiff ℝ smTop f → ContDiff ℝ smTop g →
      dx (fun w => f w + g w) z = dx f z + dx g z := fun {f g} hf hg => by
    have hdf := hf.differentiable smTop_ne_zero z; have hdg := hg.differentiable smTop_ne_zero z
    have hfd := hdf.hasFDerivAt.add hdg.hasFDerivAt
    rw [show dx (fun w => f w + g w) z = fderiv ℝ (f + g) z 1 from dx_eq_fderiv hfd.differentiableAt,
        hfd.fderiv, add_apply, ← dx_eq_fderiv hdf, ← dx_eq_fderiv hdg]
  have hdy_add : ∀ {f g : ℂ → ℝ}, ContDiff ℝ smTop f → ContDiff ℝ smTop g →
      dy (fun w => f w + g w) z = dy f z + dy g z := fun {f g} hf hg => by
    have hdf := hf.differentiable smTop_ne_zero z; have hdg := hg.differentiable smTop_ne_zero z
    have hfd := hdf.hasFDerivAt.add hdg.hasFDerivAt
    rw [show dy (fun w => f w + g w) z = fderiv ℝ (f + g) z Complex.I from dy_eq_fderiv hfd.differentiableAt,
        hfd.fderiv, add_apply, ← dy_eq_fderiv hdf, ← dy_eq_fderiv hdg]
  let gX : ℂ → ℝ := fun w => (U.1 w).re * (dx (fun t => (U.1 t).im) w - U.2.1 w * (U.1 w).re) -
      (U.1 w).im * (dx (fun t => (U.1 t).re) w + U.2.1 w * (U.1 w).im)
  let gY : ℂ → ℝ := fun w => (U.1 w).re * (dy (fun t => (U.1 t).im) w - U.2.2 w * (U.1 w).re) -
      (U.1 w).im * (dy (fun t => (U.1 t).re) w + U.2.2 w * (U.1 w).im)
  have hgX_cd : ContDiff ℝ smTop gX := (hu.mul ((contDiff_dx hv).sub (hA1.mul hu))).sub (hv.mul ((contDiff_dx hu).add (hA1.mul hv)))
  have hgY_cd : ContDiff ℝ smTop gY := (hu.mul ((contDiff_dy hv).sub (hA2.mul hu))).sub (hv.mul ((contDiff_dy hu).add (hA2.mul hv)))
  have hbxx : dx (dx b) z = -(dx k z * gY z + k z * dx gY z) := by
    have hev : dx b =ᶠ[nhds z] fun w => -(k w * gY w) := hdx_b.mono fun w hw => by rw [hw, hP_im_Y w]; ring
    have hfd : HasFDerivAt (-(k * gY)) (-fderiv ℝ (k * gY) z) z :=
      ((hc.1.mul hgY_cd).differentiable smTop_ne_zero z).hasFDerivAt.neg
    rw [dx_eq_fderiv ((contDiff_dx (hc.2.1.mul (contDiff_B hU))).differentiable smTop_ne_zero z),
        hev.fderiv_eq,
        show fderiv ℝ (fun w => -(k w * gY w)) z = fderiv ℝ (-(k * gY)) z from rfl,
        hfd.fderiv]
    rw [show (-fderiv ℝ (k * gY) z) 1 = -(fderiv ℝ (fun w => k w * gY w) z 1) from rfl,
        ← dx_eq_fderiv ((hc.1.mul hgY_cd).differentiable smTop_ne_zero z), hdx_mul hc.1 hgY_cd]
  have hbyy : dy (dy b) z = dy k z * gX z + k z * dy gX z := by
    have hev : dy b =ᶠ[nhds z] fun w => k w * gX w := hdy_b.mono fun w hw => by rw [hw, hP_im_X w]
    rw [dy_eq_fderiv ((contDiff_dy (hc.2.1.mul (contDiff_B hU))).differentiable smTop_ne_zero z),
        hev.fderiv_eq, ← dy_eq_fderiv ((hc.1.mul hgX_cd).differentiable smTop_ne_zero z), hdy_mul hc.1 hgX_cd]
  have hdy_gX : dy gX z = dy (fun t => (U.1 t).re) z * (dx (fun t => (U.1 t).im) z - U.2.1 z * (U.1 z).re) +
      (U.1 z).re * (dy (dx (fun t => (U.1 t).im)) z - (dy U.2.1 z * (U.1 z).re + U.2.1 z * dy (fun t => (U.1 t).re) z)) -
      (dy (fun t => (U.1 t).im) z * (dx (fun t => (U.1 t).re) z + U.2.1 z * (U.1 z).im) +
      (U.1 z).im * (dy (dx (fun t => (U.1 t).re)) z + (dy U.2.1 z * (U.1 z).im + U.2.1 z * dy (fun t => (U.1 t).im) z))) := by
    dsimp [gX]
    rw [hdy_sub (hu.mul ((contDiff_dx hv).sub (hA1.mul hu))) (hv.mul ((contDiff_dx hu).add (hA1.mul hv))),
        hdy_mul hu ((contDiff_dx hv).sub (hA1.mul hu)), hdy_sub (contDiff_dx hv) (hA1.mul hu), hdy_mul hA1 hu,
        hdy_mul hv ((contDiff_dx hu).add (hA1.mul hv)), hdy_add (contDiff_dx hu) (hA1.mul hv), hdy_mul hA1 hv]
  have hdx_gY : dx gY z = dx (fun t => (U.1 t).re) z * (dy (fun t => (U.1 t).im) z - U.2.2 z * (U.1 z).re) +
      (U.1 z).re * (dx (dy (fun t => (U.1 t).im)) z - (dx U.2.2 z * (U.1 z).re + U.2.2 z * dx (fun t => (U.1 t).re) z)) -
      (dx (fun t => (U.1 t).im) z * (dy (fun t => (U.1 t).re) z + U.2.2 z * (U.1 z).im) +
      (U.1 z).im * (dx (dy (fun t => (U.1 t).re)) z + (dx U.2.2 z * (U.1 z).im + U.2.2 z * dx (fun t => (U.1 t).im) z))) := by
    dsimp [gY]
    rw [hdx_sub (hu.mul ((contDiff_dy hv).sub (hA2.mul hu))) (hv.mul ((contDiff_dy hu).add (hA2.mul hv))),
        hdx_mul hu ((contDiff_dy hv).sub (hA2.mul hu)), hdx_sub (contDiff_dy hv) (hA2.mul hu), hdx_mul hA2 hu,
        hdx_mul hv ((contDiff_dy hu).add (hA2.mul hv)), hdx_add (contDiff_dy hu) (hA2.mul hv), hdx_mul hA2 hv]
  have hcomm_u : dx (dy (fun t => (U.1 t).re)) z = dy (dx (fun t => (U.1 t).re)) z := dx_dy_comm hu z
  have hcomm_v : dx (dy (fun t => (U.1 t).im)) z = dy (dx (fun t => (U.1 t).im)) z := dx_dy_comm hv z
  have hns : (U.1 z).re ^ 2 + (U.1 z).im ^ 2 = ‖U.1 z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  rw [hbxx, hbyy, hdx_gY, hdy_gX, hcomm_u, hcomm_v, hdb_x, hdb_y, hP_im_X z, hP_im_Y z]
  dsimp [c₁, c₂, c₀, b, B, gX, gY]
  rw [hP_re_X, hP_re_Y]
  field_simp [hk_ne, ha_ne, hP2_ne]
  have hns4 : ‖U.1 z‖ ^ 4 = ((U.1 z).re ^ 2 + (U.1 z).im ^ 2) ^ 2 := by
    rw [show ‖U.1 z‖ ^ 4 = (‖U.1 z‖ ^ 2) ^ 2 by ring, ← hns]
  rw [hns4, ← hns]; ring

lemma b_eq_zero_implies_P_eq_zero {Ω : Set ℂ} {k a s q H : ℂ → ℝ} {h : ℝ} {U : Field}
    (hΩ : SmoothDom Ω) (hc : CoeffsOk Ω k a s q H) (hH : ∀ z ∈ closure Ω, H z = h)
    (hU : okS U) (hel : LocalEL Ω k a s q H U)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Ω)
    (hb_nn : ∀ z ∈ closure Ω, 0 ≤ a z * B U z)
    (hb0 : a z₀ * B U z₀ = 0)
    (hfr : z₀ ∈ frontier {z ∈ Ω | 0 < a z * B U z}) :
    U.1 z₀ = 0 := by
  by_contra hPne
  let b : ℂ → ℝ := fun w => a w * B U w
  let S_pos : Set ℂ := {z ∈ Ω | 0 < b z}
  obtain ⟨r₁, hr₁, hball_Ω⟩ := Metric.isOpen_iff.mp hΩ.1 z₀ hz₀
  obtain ⟨r₂, hr₂, hball_P⟩ := Metric.isOpen_iff.mp (isOpen_ne.preimage hU.1.continuous) z₀ hPne
  let r : ℝ := min (r₁ / 2) (r₂ / 2)
  have hr : 0 < r := lt_min (half_pos hr₁) (half_pos hr₂)
  have hcl_Ω : Metric.closedBall z₀ r ⊆ Ω := fun z hz =>
    hball_Ω (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hz)
      (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₁))))
  have hcl_P : ∀ z ∈ Metric.closedBall z₀ r, U.1 z ≠ 0 := fun z hz =>
    hball_P (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hz)
      (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₂))))
  let c₁ : ℂ → ℝ := fun z => -(dx k z / k z + 2 * (starRingEnd ℂ (U.1 z) * covX U z).re / ‖U.1 z‖ ^ 2)
  let c₂ : ℂ → ℝ := fun z => -(dy k z / k z + 2 * (starRingEnd ℂ (U.1 z) * covY U z).re / ‖U.1 z‖ ^ 2)
  let c₀ : ℂ → ℝ := fun z => k z / a z * ‖U.1 z‖ ^ 2
  have hc1_cont : ContinuousOn c₁ (Metric.ball z₀ r) := by
    have hk_ne : ∀ z ∈ Metric.closedBall z₀ r, k z ≠ 0 := fun z hz => (hc.2.2.2.2.2 z (subset_closure (hcl_Ω hz))).1.ne'
    have hP_ne : ∀ z ∈ Metric.closedBall z₀ r, ‖U.1 z‖ ^ 2 ≠ 0 := fun z hz => pow_ne_zero 2 (norm_ne_zero_iff.mpr (hcl_P z hz))
    exact ((((contDiff_dx hc.1).continuous.continuousOn.div hc.1.continuous.continuousOn hk_ne).add
      ((continuousOn_const.mul (Complex.continuous_re.comp ((Complex.continuous_conj.comp hU.1.continuous).mul
        (contDiff_covX hU).continuous)).continuousOn).div (hU.1.continuous.norm.pow 2).continuousOn hP_ne)).neg).mono Metric.ball_subset_closedBall
  have hc2_cont : ContinuousOn c₂ (Metric.ball z₀ r) := by
    have hk_ne : ∀ z ∈ Metric.closedBall z₀ r, k z ≠ 0 := fun z hz => (hc.2.2.2.2.2 z (subset_closure (hcl_Ω hz))).1.ne'
    have hP_ne : ∀ z ∈ Metric.closedBall z₀ r, ‖U.1 z‖ ^ 2 ≠ 0 := fun z hz => pow_ne_zero 2 (norm_ne_zero_iff.mpr (hcl_P z hz))
    exact ((((contDiff_dy hc.1).continuous.continuousOn.div hc.1.continuous.continuousOn hk_ne).add
      ((continuousOn_const.mul (Complex.continuous_re.comp ((Complex.continuous_conj.comp hU.1.continuous).mul
        (contDiff_covY hU).continuous)).continuousOn).div (hU.1.continuous.norm.pow 2).continuousOn hP_ne)).neg).mono Metric.ball_subset_closedBall
  have hc0_cont : ContinuousOn c₀ (Metric.ball z₀ r) :=
    ((hc.1.continuous.continuousOn.div hc.2.1.continuous.continuousOn
      fun z hz => (hc.2.2.2.2.2 z (subset_closure (hcl_Ω hz))).2.1.ne').mul
      (hU.1.continuous.norm.pow 2).continuousOn).mono Metric.ball_subset_closedBall
  obtain ⟨r_h, hr_h, hr_h_sub, hzero_on_ball⟩ := hopf_strong_min_principle (O := Metric.ball z₀ r) Metric.isOpen_ball
    (hc.2.1.mul (contDiff_B hU)) hc1_cont hc2_cont hc0_cont
    (fun z hz => by
      dsimp [c₀]; have hcl := subset_closure (hcl_Ω (Metric.ball_subset_closedBall hz))
      exact mul_pos (div_pos (hc.2.2.2.2.2 z hcl).1 (hc.2.2.2.2.2 z hcl).2.1)
        (sq_pos_of_pos (norm_pos_iff.mpr (hcl_P z (Metric.ball_subset_closedBall hz)))))
    (fun z hz => hb_nn z (subset_closure (hcl_Ω (Metric.ball_subset_closedBall hz))))
    (fun z hz => b_pde_where_P_ne hΩ hc hH hU hel (hcl_Ω (Metric.ball_subset_closedBall hz))
      (hcl_P z (Metric.ball_subset_closedBall hz)))
    (show z₀ ∈ Metric.ball z₀ r from Metric.mem_ball_self hr) hb0
  obtain ⟨w, hw_b, hw_S⟩ := mem_closure_iff.mp hfr.1 (Metric.ball z₀ r_h) Metric.isOpen_ball (Metric.mem_ball_self hr_h)
  linarith only [hzero_on_ball w hw_b, hw_S.2]

/-! ### Part 3: Smoothness of radial line integrals and radial gauge construction -/

/-- `F(z) = ∫_{t ∈ (0,1]} g(t) * f(z₀ + t (z - z₀)) dt` is `C^n` for every `n : ℕ` when `f ∈ C^∞`. -/
private lemma radial_int_contDiff_nat (z₀ : ℂ) : ∀ (n : ℕ) {g : ℝ → ℝ} {f : ℂ → ℝ},
    ContinuousOn g (Set.Icc 0 1) → ContDiff ℝ smTop f →
    ContDiff ℝ (n : WithTop ℕ∞) (fun z : ℂ => ∫ t in Set.Ioc (0 : ℝ) 1, g t * f (z₀ + (t : ℂ) * (z - z₀))) := by
  intro n
  induction n with
  | zero =>
    intro g f hg hf
    rw [Nat.cast_zero, contDiff_zero]
    rw [continuous_iff_continuousAt]; intro z₁
    obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
    let K_im : Set ℂ := Metric.closedBall z₀ (‖z₁ - z₀‖ + 1)
    obtain ⟨Mf, hMf⟩ := (isCompact_closedBall z₀ (‖z₁ - z₀‖ + 1)).exists_bound_of_continuousOn hf.continuous.continuousOn
    let B : ℝ := max Mg 0 * max Mf 0
    have hc_seg : ∀ w : ℂ, Continuous (fun t : ℝ => z₀ + (t : ℂ) * (w - z₀)) := fun w =>
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hmeas : ∀ᶠ z in nhds z₁, AEStronglyMeasurable (fun t : ℝ => g t * f (z₀ + (t : ℂ) * (z - z₀)))
        (volume.restrict (Set.Ioc 0 1)) := Filter.Eventually.of_forall fun z =>
      ((hg.mono Set.Ioc_subset_Icc_self).mul (hf.continuous.comp (hc_seg z)).continuousOn).aestronglyMeasurable
        measurableSet_Ioc
    have hbd : ∀ᶠ z in nhds z₁, ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 1)),
        ‖g t * f (z₀ + (t : ℂ) * (z - z₀))‖ ≤ B :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds z₁ one_pos) fun z hz =>
        (ae_restrict_mem measurableSet_Ioc).mono fun t ht => by
          have hg1 : ‖g t‖ ≤ max Mg 0 := (hMg t (Set.Ioc_subset_Icc_self ht)).trans (le_max_left _ _)
          have hmem : z₀ + (t : ℂ) * (z - z₀) ∈ K_im := by
            rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul,
                Complex.norm_real, Real.norm_of_nonneg ht.1.le]
            have hzz : ‖z - z₀‖ ≤ ‖z₁ - z₀‖ + 1 := by
              have h1 := Metric.mem_ball.mp hz; rw [dist_eq_norm] at h1
              calc ‖z - z₀‖ = ‖(z - z₁) + (z₁ - z₀)‖ := by ring_nf
                _ ≤ ‖z - z₁‖ + ‖z₁ - z₀‖ := norm_add_le _ _
                _ ≤ ‖z₁ - z₀‖ + 1 := by linarith only [h1]
            exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hzz
          have hf1 : ‖f (z₀ + (t : ℂ) * (z - z₀))‖ ≤ max Mf 0 := (hMf _ hmem).trans (le_max_left _ _)
          rw [norm_mul]; exact mul_le_mul hg1 hf1 (norm_nonneg _) (le_max_right _ _)
    have hint : Integrable (fun _ : ℝ => B) (volume.restrict (Set.Ioc 0 1)) := by
      have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
      exact integrable_const B
    have hae_c : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 1)), ContinuousAt (fun z : ℂ => g t * f (z₀ + (t : ℂ) * (z - z₀))) z₁ :=
      Filter.Eventually.of_forall fun t =>
        continuousAt_const.mul (hf.continuous.continuousAt.comp
          (continuousAt_const.add (continuousAt_const.mul (continuousAt_id.sub continuousAt_const))))
    exact MeasureTheory.continuousAt_of_dominated hmeas hbd hint hae_c
  | succ k ih =>
    intro g f hg hf
    let F : ℂ → ℝ := fun z => ∫ t in Set.Ioc (0 : ℝ) 1, g t * f (z₀ + (t : ℂ) * (z - z₀))
    let Gx : ℂ → ℝ := fun z => ∫ t in Set.Ioc (0 : ℝ) 1, (t * g t) * dx f (z₀ + (t : ℂ) * (z - z₀))
    let Gy : ℂ → ℝ := fun z => ∫ t in Set.Ioc (0 : ℝ) 1, (t * g t) * dy f (z₀ + (t : ℂ) * (z - z₀))
    have hfd : ∀ z : ℂ, HasFDerivAt F (Gx z • Complex.reCLM + Gy z • Complex.imCLM) z := fun z₁ => by
      obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
      obtain ⟨Mdx, hMdx⟩ := (isCompact_closedBall z₀ (‖z₁ - z₀‖ + 1)).exists_bound_of_continuousOn (contDiff_dx hf).continuous.continuousOn
      obtain ⟨Mdy, hMdy⟩ := (isCompact_closedBall z₀ (‖z₁ - z₀‖ + 1)).exists_bound_of_continuousOn (contDiff_dy hf).continuous.continuousOn
      let B : ℝ := max Mg 0 * (max Mdx 0 + max Mdy 0)
      let f' : ℝ → ℂ → (ℂ →L[ℝ] ℝ) := fun t z =>
        (t * g t * dx f (z₀ + (t : ℂ) * (z - z₀))) • Complex.reCLM +
        (t * g t * dy f (z₀ + (t : ℂ) * (z - z₀))) • Complex.imCLM
      have hc_seg : ∀ w : ℂ, Continuous (fun t : ℝ => z₀ + (t : ℂ) * (w - z₀)) := fun w =>
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      have hfm : ∀ᶠ z in nhds z₁, AEStronglyMeasurable (fun t : ℝ => g t * f (z₀ + (t : ℂ) * (z - z₀)))
          (volume.restrict (Set.Ioc 0 1)) := Filter.Eventually.of_forall fun w =>
        ((hg.mono Set.Ioc_subset_Icc_self).mul (hf.continuous.comp (hc_seg w)).continuousOn).aestronglyMeasurable measurableSet_Ioc
      have hf_int : Integrable (fun t : ℝ => g t * f (z₀ + (t : ℂ) * (z₁ - z₀))) (volume.restrict (Set.Ioc 0 1)) :=
        ((hg.mul (hf.continuous.comp (hc_seg z₁)).continuousOn).integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
      have hfm' : AEStronglyMeasurable (fun t : ℝ => f' t z₁) (volume.restrict (Set.Ioc 0 1)) := by
        have h1 : ContinuousOn (fun t : ℝ => t * g t * dx f (z₀ + (t : ℂ) * (z₁ - z₀))) (Set.Icc 0 1) :=
          (continuousOn_id.mul hg).mul ((contDiff_dx hf).continuous.comp (hc_seg z₁)).continuousOn
        have h2 : ContinuousOn (fun t : ℝ => t * g t * dy f (z₀ + (t : ℂ) * (z₁ - z₀))) (Set.Icc 0 1) :=
          (continuousOn_id.mul hg).mul ((contDiff_dy hf).continuous.comp (hc_seg z₁)).continuousOn
        exact (((h1.smul continuousOn_const).add (h2.smul continuousOn_const)).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      have hbd : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 1)), ∀ z ∈ Metric.ball z₁ 1, ‖f' t z‖ ≤ B :=
        (ae_restrict_mem measurableSet_Ioc).mono fun t ht z hz => by
          have hg1 : ‖g t‖ ≤ max Mg 0 := (hMg t (Set.Ioc_subset_Icc_self ht)).trans (le_max_left _ _)
          have hmem : z₀ + (t : ℂ) * (z - z₀) ∈ Metric.closedBall z₀ (‖z₁ - z₀‖ + 1) := by
            rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul,
                Complex.norm_real, Real.norm_of_nonneg ht.1.le]
            have h1 := Metric.mem_ball.mp hz; rw [dist_eq_norm] at h1
            exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (by
              calc ‖z - z₀‖ = ‖(z - z₁) + (z₁ - z₀)‖ := by ring_nf
                _ ≤ ‖z - z₁‖ + ‖z₁ - z₀‖ := norm_add_le _ _
                _ ≤ ‖z₁ - z₀‖ + 1 := by linarith only [h1])
          have hdx1 : ‖dx f (z₀ + (t : ℂ) * (z - z₀))‖ ≤ max Mdx 0 := (hMdx _ hmem).trans (le_max_left _ _)
          have hdy1 : ‖dy f (z₀ + (t : ℂ) * (z - z₀))‖ ≤ max Mdy 0 := (hMdy _ hmem).trans (le_max_left _ _)
          refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
          dsimp [f']; simp only [add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
          have hvr : |v.re| ≤ ‖v‖ := Complex.abs_re_le_norm v
          have hvi : |v.im| ≤ ‖v‖ := Complex.abs_im_le_norm v
          have ht1 : |t| ≤ 1 := by rw [abs_of_pos ht.1]; exact ht.2
          rw [Real.norm_eq_abs] at hg1 hdx1 hdy1
          calc |t * g t * dx f (z₀ + (t : ℂ) * (z - z₀)) * v.re + t * g t * dy f (z₀ + (t : ℂ) * (z - z₀)) * v.im|
              ≤ |t * g t * dx f (z₀ + (t : ℂ) * (z - z₀)) * v.re| +
                |t * g t * dy f (z₀ + (t : ℂ) * (z - z₀)) * v.im| := abs_add_le _ _
            _ = |t * g t * dx f (z₀ + (t : ℂ) * (z - z₀))| * |v.re| +
                |t * g t * dy f (z₀ + (t : ℂ) * (z - z₀))| * |v.im| := by
                rw [abs_mul (t * g t * dx f (z₀ + (t : ℂ) * (z - z₀))) v.re,
                    abs_mul (t * g t * dy f (z₀ + (t : ℂ) * (z - z₀))) v.im]
            _ ≤ (1 * max Mg 0 * max Mdx 0) * ‖v‖ + (1 * max Mg 0 * max Mdy 0) * ‖v‖ := by
                have a1 : |t * g t * dx f (z₀ + (t : ℂ) * (z - z₀))| ≤ 1 * max Mg 0 * max Mdx 0 := by
                  rw [abs_mul, abs_mul]
                  exact mul_le_mul (mul_le_mul ht1 hg1 (abs_nonneg _) zero_le_one) hdx1 (abs_nonneg _) (by positivity)
                have a2 : |t * g t * dy f (z₀ + (t : ℂ) * (z - z₀))| ≤ 1 * max Mg 0 * max Mdy 0 := by
                  rw [abs_mul, abs_mul]
                  exact mul_le_mul (mul_le_mul ht1 hg1 (abs_nonneg _) zero_le_one) hdy1 (abs_nonneg _) (by positivity)
                exact add_le_add (mul_le_mul a1 hvr (abs_nonneg _) (by positivity))
                  (mul_le_mul a2 hvi (abs_nonneg _) (by positivity))
            _ = B * ‖v‖ := by dsimp [B]; ring
      have hhd : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 1)), ∀ z ∈ Metric.ball z₁ 1,
          HasFDerivAt (fun w : ℂ => g t * f (z₀ + (t : ℂ) * (w - z₀))) (f' t z) z :=
        Filter.Eventually.of_forall fun t z _ => by
          have hlin : HasFDerivAt (fun w : ℂ => z₀ + (t : ℂ) * (w - z₀))
              ((t : ℝ) • ContinuousLinearMap.id ℝ ℂ) z := by
            have h := (((hasFDerivAt_id (𝕜 := ℝ) z).sub_const z₀).const_smul t).const_add z₀
            exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => by
              simp [Complex.real_smul])).congr_fderiv (by ext v; simp)
          have hf_fd := ((hf.differentiable smTop_ne_zero (z₀ + (t : ℂ) * (z - z₀))).hasFDerivAt.comp z hlin).const_mul (g t)
          refine hf_fd.congr_fderiv ?_
          ext v
          have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by apply Complex.ext <;> simp
          have hfv : fderiv ℝ f (z₀ + (t : ℂ) * (z - z₀)) v =
              v.re * dx f (z₀ + (t : ℂ) * (z - z₀)) + v.im * dy f (z₀ + (t : ℂ) * (z - z₀)) := by
            conv_lhs => rw [hv]
            rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
                ← dx_eq_fderiv (hf.differentiable smTop_ne_zero _),
                ← dy_eq_fderiv (hf.differentiable smTop_ne_zero _)]
          simp only [ContinuousLinearMap.comp_apply, smul_apply, add_apply,
            ContinuousLinearMap.id_apply, Complex.reCLM_apply, Complex.imCLM_apply,
            smul_eq_mul, f']
          change g t * fderiv ℝ f (z₀ + (t : ℂ) * (z - z₀)) (t • v) = _
          rw [map_smul, smul_eq_mul, hfv]; ring
      have hres := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume.restrict (Set.Ioc 0 1))
        (Metric.ball_mem_nhds z₁ one_pos) hfm hf_int hfm' hbd (by
          have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
            ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
          exact integrable_const B) hhd
      have hi_gx : Integrable (fun t : ℝ => t * g t * dx f (z₀ + (t : ℂ) * (z₁ - z₀))) (volume.restrict (Set.Ioc 0 1)) :=
        (((continuousOn_id.mul hg).mul ((contDiff_dx hf).continuous.comp (hc_seg z₁)).continuousOn).integrableOn_compact
          isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
      have hi_gy : Integrable (fun t : ℝ => t * g t * dy f (z₀ + (t : ℂ) * (z₁ - z₀))) (volume.restrict (Set.Ioc 0 1)) :=
        (((continuousOn_id.mul hg).mul ((contDiff_dy hf).continuous.comp (hc_seg z₁)).continuousOn).integrableOn_compact
          isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
      have hi_gxL : Integrable (fun t : ℝ => (t * g t * dx f (z₀ + (t : ℂ) * (z₁ - z₀))) • Complex.reCLM)
          (volume.restrict (Set.Ioc 0 1)) := hi_gx.smul_const Complex.reCLM
      have hi_gyL : Integrable (fun t : ℝ => (t * g t * dy f (z₀ + (t : ℂ) * (z₁ - z₀))) • Complex.imCLM)
          (volume.restrict (Set.Ioc 0 1)) := hi_gy.smul_const Complex.imCLM
      refine hres.congr_fderiv ?_
      rw [integral_add hi_gxL hi_gyL, integral_smul_const, integral_smul_const]
    have hGx_cd : ContDiff ℝ (k : WithTop ℕ∞) Gx := ih (continuousOn_id.mul hg) (contDiff_dx hf)
    have hGy_cd : ContDiff ℝ (k : WithTop ℕ∞) Gy := ih (continuousOn_id.mul hg) (contDiff_dy hf)
    have hfd_eq : fderiv ℝ F = fun z => Gx z • Complex.reCLM + Gy z • Complex.imCLM :=
      funext fun z => (hfd z).fderiv
    have hsucc : ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 := by push_cast; rfl
    rw [hsucc, contDiff_succ_iff_fderiv]
    refine ⟨fun z => (hfd z).differentiableAt, ?_, ?_⟩
    · simp
    · rw [hfd_eq]
      exact (hGx_cd.smul contDiff_const).add (hGy_cd.smul contDiff_const)

lemma radial_int_smooth_deriv (z₀ : ℂ) {g : ℝ → ℝ} {f : ℂ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 1)) (hf : ContDiff ℝ smTop f) :
    let F : ℂ → ℝ := fun z => ∫ t in Set.Ioc (0 : ℝ) 1, g t * f (z₀ + (t : ℂ) * (z - z₀))
    ContDiff ℝ smTop F ∧
    (∀ z, dx F z = ∫ t in Set.Ioc (0 : ℝ) 1, (t * g t) * dx f (z₀ + (t : ℂ) * (z - z₀))) ∧
    (∀ z, dy F z = ∫ t in Set.Ioc (0 : ℝ) 1, (t * g t) * dy f (z₀ + (t : ℂ) * (z - z₀))) := by
  intro F
  have hF_cd : ContDiff ℝ smTop F := by
    have htop : ContDiff ℝ (⊤ : ℕ∞) F := contDiff_infty.mpr fun n => by
      simpa using radial_int_contDiff_nat z₀ n hg hf
    exact htop.of_le (by change WithTop.some (⊤ : WithTop ℕ) ≤ WithTop.some (⊤ : ℕ∞); rfl)
  have hF_diff : ∀ z : ℂ, fderiv ℝ F z =
      (∫ t in Set.Ioc (0 : ℝ) 1, (t * g t) * dx f (z₀ + (t : ℂ) * (z - z₀))) • Complex.reCLM +
      (∫ t in Set.Ioc (0 : ℝ) 1, (t * g t) * dy f (z₀ + (t : ℂ) * (z - z₀))) • Complex.imCLM := fun z₁ => by
    -- Compute directional derivatives along 1 and I using `hasDerivAt_integral_of_dominated_loc_of_deriv_le`
    have hdir : ∀ (e : ℂ) (df : ℂ → ℝ), (∀ w, fderiv ℝ f w e = df w) →
        ContDiff ℝ smTop df →
        fderiv ℝ F z₁ e = ∫ t in Set.Ioc (0 : ℝ) 1, (t * g t) * df (z₀ + (t : ℂ) * (z₁ - z₀)) :=
      fun e df hdfe hdf_cd => by
        obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
        obtain ⟨Mdf, hMdf⟩ := (isCompact_closedBall z₀ (‖z₁ - z₀‖ + ‖e‖ + 1)).exists_bound_of_continuousOn hdf_cd.continuous.continuousOn
        let B : ℝ := max Mg 0 * max Mdf 0
        have hc_line : ∀ s : ℝ, Continuous (fun t : ℝ => z₀ + (t : ℂ) * (z₁ + (s : ℂ) * e - z₀)) := fun _ =>
          continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
        have hfm : ∀ᶠ s : ℝ in nhds 0, AEStronglyMeasurable (fun t : ℝ => g t * f (z₀ + (t : ℂ) * (z₁ + (s : ℂ) * e - z₀)))
            (volume.restrict (Set.Ioc 0 1)) := Filter.Eventually.of_forall fun s =>
          ((hg.mono Set.Ioc_subset_Icc_self).mul (hf.continuous.comp (hc_line s)).continuousOn).aestronglyMeasurable measurableSet_Ioc
        have hf_int : Integrable (fun t : ℝ => g t * f (z₀ + (t : ℂ) * (z₁ - z₀))) (volume.restrict (Set.Ioc 0 1)) :=
          ((hg.mul (hf.continuous.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).continuousOn).integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
        have hfm' : AEStronglyMeasurable (fun t : ℝ => (t * g t) * df (z₀ + (t : ℂ) * (z₁ - z₀))) (volume.restrict (Set.Ioc 0 1)) :=
          (((continuousOn_id.mul hg).mul (hdf_cd.continuous.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).continuousOn).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
        have hbd : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 1)), ∀ s ∈ Metric.ball (0 : ℝ) 1,
            ‖(t * g t) * df (z₀ + (t : ℂ) * (z₁ + (s : ℂ) * e - z₀))‖ ≤ B :=
          (ae_restrict_mem measurableSet_Ioc).mono fun t ht s hs => by
            have hg1 : ‖g t‖ ≤ max Mg 0 := (hMg t (Set.Ioc_subset_Icc_self ht)).trans (le_max_left _ _)
            have hs1 : |s| ≤ 1 := by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs; exact hs.le
            have hmem : z₀ + (t : ℂ) * (z₁ + (s : ℂ) * e - z₀) ∈ Metric.closedBall z₀ (‖z₁ - z₀‖ + ‖e‖ + 1) := by
              rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul,
                  Complex.norm_real, Real.norm_of_nonneg ht.1.le]
              exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (by
                calc ‖z₁ + (s : ℂ) * e - z₀‖ = ‖(z₁ - z₀) + (s : ℂ) * e‖ := by ring_nf
                  _ ≤ ‖z₁ - z₀‖ + ‖(s : ℂ) * e‖ := norm_add_le _ _
                  _ = ‖z₁ - z₀‖ + |s| * ‖e‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
                  _ ≤ ‖z₁ - z₀‖ + ‖e‖ + 1 := by nlinarith only [hs1, norm_nonneg e])
            have hd1 : ‖df (z₀ + (t : ℂ) * (z₁ + (s : ℂ) * e - z₀))‖ ≤ max Mdf 0 := (hMdf _ hmem).trans (le_max_left _ _)
            rw [norm_mul, norm_mul, Real.norm_of_nonneg ht.1.le]
            exact mul_le_mul (mul_le_of_le_one_left (norm_nonneg _) ht.2 |>.trans hg1) hd1 (norm_nonneg _) (le_max_right _ _)
        have hhd : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 1)), ∀ s ∈ Metric.ball (0 : ℝ) 1,
            HasDerivAt (fun u : ℝ => g t * f (z₀ + (t : ℂ) * (z₁ + (u : ℂ) * e - z₀)))
              ((t * g t) * df (z₀ + (t : ℂ) * (z₁ + (s : ℂ) * e - z₀))) s :=
          Filter.Eventually.of_forall fun t s _ => by
            have hlin : HasDerivAt (fun u : ℝ => z₀ + (t : ℂ) * (z₁ + (u : ℂ) * e - z₀)) ((t : ℂ) * e) s := by
              have h1 : HasDerivAt (fun u : ℝ => (u : ℂ) * e) e s := by
                simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const e
              exact ((h1.const_add z₁).sub_const z₀).const_mul (t : ℂ) |>.const_add z₀
            have hcomp := ((hf.differentiable smTop_ne_zero _).hasFDerivAt.comp_hasDerivAt s hlin).const_mul (g t)
            refine hcomp.congr_deriv ?_
            change g t * fderiv ℝ f (z₀ + (t : ℂ) * (z₁ + (s : ℂ) * e - z₀)) (t • e) = _
            rw [map_smul, smul_eq_mul, hdfe]; ring
        have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Set.Ioc 0 1))
          (Metric.ball_mem_nhds (0 : ℝ) one_pos) hfm
          (by simpa only [Complex.ofReal_zero, zero_mul, add_zero] using hf_int)
          (by simpa only [Complex.ofReal_zero, zero_mul, add_zero] using hfm') hbd
          (by
            have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
              ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
            exact integrable_const B) hhd).2
        have hlin0 : HasDerivAt (fun u : ℝ => z₁ + (u : ℂ) * e) e 0 := by
          simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const e).const_add z₁
        have hlhs := (by simpa only [Complex.ofReal_zero, zero_mul, add_zero] using
          (hF_cd.differentiable smTop_ne_zero z₁).hasFDerivAt :
            HasFDerivAt F (fderiv ℝ F z₁) (z₁ + ((0 : ℝ) : ℂ) * e)).comp_hasDerivAt (0 : ℝ) hlin0
        have hres' : HasDerivAt (F ∘ fun u : ℝ => z₁ + (u : ℂ) * e)
            (∫ t in Set.Ioc (0 : ℝ) 1, (t * g t) * df (z₀ + (t : ℂ) * (z₁ - z₀))) 0 := by
          simpa only [Function.comp_def, Complex.ofReal_zero, zero_mul, add_zero] using hres
        exact hlhs.unique hres'
    ext v
    have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by apply Complex.ext <;> simp
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        hdir 1 (dx f) (fun w => (dx_eq_fderiv (hf.differentiable smTop_ne_zero w)).symm) (contDiff_dx hf),
        hdir Complex.I (dy f) (fun w => (dy_eq_fderiv (hf.differentiable smTop_ne_zero w)).symm) (contDiff_dy hf)]
    simp only [add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]; ring
  refine ⟨hF_cd, fun z => ?_, fun z => ?_⟩
  · rw [dx_eq_fderiv (hF_cd.differentiable smTop_ne_zero z), hF_diff z]; simp
  · rw [dy_eq_fderiv (hF_cd.differentiable smTop_ne_zero z), hF_diff z]; simp

private lemma radial_ftc_A (z₀ z : ℂ) {f : ℂ → ℝ} (hf : ContDiff ℝ smTop f) :
    ∫ t in Set.Ioc (0 : ℝ) 1, (f (z₀ + (t : ℂ) * (z - z₀)) +
      t * ((z - z₀).re * dx f (z₀ + (t : ℂ) * (z - z₀)) + (z - z₀).im * dy f (z₀ + (t : ℂ) * (z - z₀)))) = f z := by
  rw [← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun u : ℝ => u * f (z₀ + (u : ℂ) * (z - z₀)))
      (f (z₀ + (t : ℂ) * (z - z₀)) +
        t * ((z - z₀).re * dx f (z₀ + (t : ℂ) * (z - z₀)) + (z - z₀).im * dy f (z₀ + (t : ℂ) * (z - z₀)))) t :=
    fun t _ => by
      have hlin : HasDerivAt (fun u : ℝ => z₀ + (u : ℂ) * (z - z₀)) (z - z₀) t := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (z - z₀)).const_add z₀
      have hfd := (hf.differentiable smTop_ne_zero (z₀ + (t : ℂ) * (z - z₀))).hasFDerivAt.comp_hasDerivAt t hlin
      have hdec : fderiv ℝ f (z₀ + (t : ℂ) * (z - z₀)) (z - z₀) =
          (z - z₀).re * dx f (z₀ + (t : ℂ) * (z - z₀)) + (z - z₀).im * dy f (z₀ + (t : ℂ) * (z - z₀)) := by
        let w : ℂ := z₀ + (t : ℂ) * (z - z₀)
        have hv : z - z₀ = (z - z₀).re • (1 : ℂ) + (z - z₀).im • Complex.I := by apply Complex.ext <;> simp
        change fderiv ℝ f w (z - z₀) = (z - z₀).re * dx f w + (z - z₀).im * dy f w
        calc fderiv ℝ f w (z - z₀)
            = fderiv ℝ f w ((z - z₀).re • (1 : ℂ) + (z - z₀).im • Complex.I) := congrArg _ hv
          _ = (z - z₀).re * fderiv ℝ f w 1 + (z - z₀).im * fderiv ℝ f w Complex.I := by
              rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          _ = (z - z₀).re * dx f w + (z - z₀).im * dy f w := by
              rw [← dx_eq_fderiv (hf.differentiable smTop_ne_zero w),
                  ← dy_eq_fderiv (hf.differentiable smTop_ne_zero w)]
      exact ((hasDerivAt_id t).mul (hfd.congr_deriv hdec)).congr_deriv (by simp [id_eq])
  have hc_seg : Continuous (fun t : ℝ => z₀ + (t : ℂ) * (z - z₀)) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hcont : Continuous (fun t : ℝ => f (z₀ + (t : ℂ) * (z - z₀)) +
      t * ((z - z₀).re * dx f (z₀ + (t : ℂ) * (z - z₀)) + (z - z₀).im * dy f (z₀ + (t : ℂ) * (z - z₀)))) :=
    (hf.continuous.comp hc_seg).add (continuous_id.mul
      ((continuous_const.mul ((contDiff_dx hf).continuous.comp hc_seg)).add
        (continuous_const.mul ((contDiff_dy hf).continuous.comp hc_seg))))
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)

private lemma energy_phase_gauge {Ω : Set ℂ} {k a s q H : ℂ → ℝ} {U : Field}
    (hΩ : SmoothDom Ω) (hU : okS U) {ψ : ℂ → ℝ} (hψ_cd : ContDiff ℝ smTop ψ) :
    let U' : Field := (fun z => Complex.exp (-Complex.I * (ψ z : ℂ)) * U.1 z,
      fun z => U.2.1 z - dx ψ z, fun z => U.2.2 z - dy ψ z)
    okS U' ∧ (∀ z, ‖U'.1 z‖ = ‖U.1 z‖) ∧ (∀ z, B U' z = B U z) ∧
      energy Ω k a s q H U' = energy Ω k a s q H U := by
  intro U'
  have hU'_ok : okS U' :=
    ⟨(Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hψ_cd))).mul hU.1,
      hU.2.1.sub (contDiff_dx hψ_cd), hU.2.2.sub (contDiff_dy hψ_cd)⟩
  have hB_eq : ∀ z, B U' z = B U z := fun z => by
    have h1 := (hU.2.2.differentiable smTop_ne_zero z).hasFDerivAt.sub ((contDiff_dy hψ_cd).differentiable smTop_ne_zero z).hasFDerivAt
    have h2 := (hU.2.1.differentiable smTop_ne_zero z).hasFDerivAt.sub ((contDiff_dx hψ_cd).differentiable smTop_ne_zero z).hasFDerivAt
    dsimp [B, U']
    rw [show dx (fun w => U.2.2 w - dy ψ w) z = fderiv ℝ (U.2.2 - dy ψ) z 1 from dx_eq_fderiv h1.differentiableAt,
        h1.fderiv, sub_apply, ← dx_eq_fderiv (hU.2.2.differentiable smTop_ne_zero z),
        ← dx_eq_fderiv ((contDiff_dy hψ_cd).differentiable smTop_ne_zero z),
        show dy (fun w => U.2.1 w - dx ψ w) z = fderiv ℝ (U.2.1 - dx ψ) z Complex.I from dy_eq_fderiv h2.differentiableAt,
        h2.fderiv, sub_apply, ← dy_eq_fderiv (hU.2.1.differentiable smTop_ne_zero z),
        ← dy_eq_fderiv ((contDiff_dx hψ_cd).differentiable smTop_ne_zero z),
        dx_dy_comm hψ_cd z]; ring
  have hn_e : ∀ z, ‖Complex.exp (-Complex.I * (ψ z : ℂ))‖ = 1 := fun z => by
    rw [show -Complex.I * (ψ z : ℂ) = (-ψ z : ℝ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hnorm_eq : ∀ z, ‖U'.1 z‖ = ‖U.1 z‖ := fun z => by
    dsimp [U']; rw [norm_mul, hn_e z, one_mul]
  have hE_eq : energy Ω k a s q H U' = energy Ω k a s q H U := by
    refine setIntegral_congr_fun hΩ.1.measurableSet fun z _ => ?_
    let e : ℂ → ℂ := fun w => Complex.exp (-Complex.I * (ψ w : ℂ))
    have hψ_d : HasFDerivAt ψ (fderiv ℝ ψ z) z := (hψ_cd.differentiable smTop_ne_zero z).hasFDerivAt
    have he_fd : HasFDerivAt e (e z • ((-Complex.I) • (Complex.ofRealCLM.comp (fderiv ℝ ψ z)))) z := by
      have h1 : HasFDerivAt (fun w : ℂ => (-Complex.I) * (ψ w : ℂ))
          ((-Complex.I) • (Complex.ofRealCLM.comp (fderiv ℝ ψ z))) z :=
        (Complex.ofRealCLM.hasFDerivAt.comp z hψ_d).const_mul (-Complex.I)
      have h2 := (Complex.hasDerivAt_exp (-Complex.I * (ψ z : ℂ))).hasFDerivAt.restrictScalars ℝ
      refine (h2.comp z h1).congr_fderiv ?_
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.toSpanSingleton_apply, smul_apply, Complex.ofRealCLM_apply, smul_eq_mul]
      dsimp [e]; ring
    have hU1_d : HasFDerivAt U.1 (fderiv ℝ U.1 z) z := (hU.1.differentiable smTop_ne_zero z).hasFDerivAt
    have hmul_fd := he_fd.mul hU1_d
    have hcx : covX U' z = e z * covX U z := by
      dsimp [covX, U']
      rw [show deriv (fun t : ℝ => Complex.exp (-Complex.I * (ψ (z + (t : ℂ)) : ℂ)) * U.1 (z + (t : ℂ))) 0 =
            fderiv ℝ (e * U.1) z 1 from deriv_x_eq_fderiv hmul_fd.differentiableAt,
          hmul_fd.fderiv, deriv_x_eq_fderiv hU1_d.differentiableAt]
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
        smul_eq_mul, ← dx_eq_fderiv hψ_d.differentiableAt]
      dsimp [e]; push_cast; ring
    have hcy : covY U' z = e z * covY U z := by
      dsimp [covY, U']
      rw [show deriv (fun t : ℝ => Complex.exp (-Complex.I * (ψ (z + Complex.I * (t : ℂ)) : ℂ)) * U.1 (z + Complex.I * (t : ℂ))) 0 =
            fderiv ℝ (e * U.1) z Complex.I from deriv_y_eq_fderiv hmul_fd.differentiableAt,
          hmul_fd.fderiv, deriv_y_eq_fderiv hU1_d.differentiableAt]
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
        smul_eq_mul, ← dy_eq_fderiv hψ_d.differentiableAt]
      dsimp [e]; push_cast; ring
    dsimp [dens]; rw [hcx, hcy, norm_mul, norm_mul, hn_e z, one_mul, one_mul, hB_eq z, hnorm_eq z]
  exact ⟨hU'_ok, hnorm_eq, hB_eq, hE_eq⟩

private lemma radial_int_alg_x (z₀ z : ℂ) {A₁ A₂ : ℂ → ℝ}
    (hA1 : ContDiff ℝ smTop A₁) (hA2 : ContDiff ℝ smTop A₂) :
    (∫ t in Set.Ioc (0 : ℝ) 1, (1 : ℝ) * A₁ (z₀ + (t : ℂ) * (z - z₀))) +
    (z - z₀).re * (∫ t in Set.Ioc (0 : ℝ) 1, (t * 1) * dx A₁ (z₀ + (t : ℂ) * (z - z₀))) +
    (z - z₀).im * (∫ t in Set.Ioc (0 : ℝ) 1, (t * 1) * dx A₂ (z₀ + (t : ℂ) * (z - z₀))) =
    A₁ z + (z - z₀).im * ∫ t in Set.Ioc (0 : ℝ) 1, t * (dx A₂ (z₀ + (t : ℂ) * (z - z₀)) - dy A₁ (z₀ + (t : ℂ) * (z - z₀))) := by
  have hc_seg : Continuous (fun t : ℝ => z₀ + (t : ℂ) * (z - z₀)) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hint : ∀ {g : ℝ → ℝ} {f : ℂ → ℝ}, Continuous g → Continuous f →
      Integrable (fun t : ℝ => g t * f (z₀ + (t : ℂ) * (z - z₀))) (volume.restrict (Set.Ioc 0 1)) :=
    fun hg hf => ((hg.mul (hf.comp hc_seg)).continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have hi1 := hint (g := fun _ => (1 : ℝ)) continuous_const hA1.continuous
  have hi2 := hint (g := fun t => t * 1) (continuous_id.mul continuous_const) (contDiff_dx hA1).continuous
  have hi3 := hint (g := fun t => t * 1) (continuous_id.mul continuous_const) (contDiff_dx hA2).continuous
  have hi4 := hint (g := fun t => t * 1) (continuous_id.mul continuous_const) (contDiff_dy hA1).continuous
  have hiB : Integrable (fun t : ℝ => t * (dx A₂ (z₀ + (t : ℂ) * (z - z₀)) - dy A₁ (z₀ + (t : ℂ) * (z - z₀))))
      (volume.restrict (Set.Ioc 0 1)) :=
    ((continuous_id.mul (((contDiff_dx hA2).continuous.comp hc_seg).sub ((contDiff_dy hA1).continuous.comp hc_seg))).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have hi12 : Integrable (fun t : ℝ => 1 * A₁ (z₀ + (t : ℂ) * (z - z₀)) +
      (z - z₀).re * (t * 1 * dx A₁ (z₀ + (t : ℂ) * (z - z₀)))) (volume.restrict (Set.Ioc 0 1)) :=
    hi1.add (hi2.const_mul (z - z₀).re)
  have hL : (∫ t in Set.Ioc (0 : ℝ) 1, (1 : ℝ) * A₁ (z₀ + (t : ℂ) * (z - z₀))) +
      (z - z₀).re * (∫ t in Set.Ioc (0 : ℝ) 1, (t * 1) * dx A₁ (z₀ + (t : ℂ) * (z - z₀))) +
      (z - z₀).im * (∫ t in Set.Ioc (0 : ℝ) 1, (t * 1) * dx A₂ (z₀ + (t : ℂ) * (z - z₀))) =
      ∫ t in Set.Ioc (0 : ℝ) 1, (A₁ (z₀ + (t : ℂ) * (z - z₀)) +
        t * ((z - z₀).re * dx A₁ (z₀ + (t : ℂ) * (z - z₀)) + (z - z₀).im * dx A₂ (z₀ + (t : ℂ) * (z - z₀)))) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add hi1 (hi2.const_mul (z - z₀).re),
        ← integral_add hi12 (hi3.const_mul (z - z₀).im)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by dsimp only [Pi.add_apply]; ring)
  have hR : (∫ t in Set.Ioc (0 : ℝ) 1, (A₁ (z₀ + (t : ℂ) * (z - z₀)) +
        t * ((z - z₀).re * dx A₁ (z₀ + (t : ℂ) * (z - z₀)) + (z - z₀).im * dy A₁ (z₀ + (t : ℂ) * (z - z₀))))) +
      (z - z₀).im * ∫ t in Set.Ioc (0 : ℝ) 1, t * (dx A₂ (z₀ + (t : ℂ) * (z - z₀)) - dy A₁ (z₀ + (t : ℂ) * (z - z₀))) =
      ∫ t in Set.Ioc (0 : ℝ) 1, (A₁ (z₀ + (t : ℂ) * (z - z₀)) +
        t * ((z - z₀).re * dx A₁ (z₀ + (t : ℂ) * (z - z₀)) + (z - z₀).im * dx A₂ (z₀ + (t : ℂ) * (z - z₀)))) := by
    have hiA : Integrable (fun t : ℝ => A₁ (z₀ + (t : ℂ) * (z - z₀)) +
        t * ((z - z₀).re * dx A₁ (z₀ + (t : ℂ) * (z - z₀)) + (z - z₀).im * dy A₁ (z₀ + (t : ℂ) * (z - z₀))))
        (volume.restrict (Set.Ioc 0 1)) :=
      (hi1.add ((hi2.const_mul (z - z₀).re).add (hi4.const_mul (z - z₀).im))).congr
        (Filter.Eventually.of_forall fun _ => by dsimp only [Pi.add_apply]; ring)
    rw [← integral_const_mul, ← integral_add hiA (hiB.const_mul (z - z₀).im)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by dsimp only [Pi.add_apply]; ring)
  rw [← radial_ftc_A z₀ z hA1]; linarith only [hL, hR]

private lemma radial_int_alg_y (z₀ z : ℂ) {A₁ A₂ : ℂ → ℝ}
    (hA1 : ContDiff ℝ smTop A₁) (hA2 : ContDiff ℝ smTop A₂) :
    (∫ t in Set.Ioc (0 : ℝ) 1, (1 : ℝ) * A₂ (z₀ + (t : ℂ) * (z - z₀))) +
    (z - z₀).re * (∫ t in Set.Ioc (0 : ℝ) 1, (t * 1) * dy A₁ (z₀ + (t : ℂ) * (z - z₀))) +
    (z - z₀).im * (∫ t in Set.Ioc (0 : ℝ) 1, (t * 1) * dy A₂ (z₀ + (t : ℂ) * (z - z₀))) =
    A₂ z - (z - z₀).re * ∫ t in Set.Ioc (0 : ℝ) 1, t * (dx A₂ (z₀ + (t : ℂ) * (z - z₀)) - dy A₁ (z₀ + (t : ℂ) * (z - z₀))) := by
  have hc_seg : Continuous (fun t : ℝ => z₀ + (t : ℂ) * (z - z₀)) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hint : ∀ {g : ℝ → ℝ} {f : ℂ → ℝ}, Continuous g → Continuous f →
      Integrable (fun t : ℝ => g t * f (z₀ + (t : ℂ) * (z - z₀))) (volume.restrict (Set.Ioc 0 1)) :=
    fun hg hf => ((hg.mul (hf.comp hc_seg)).continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have hi1 := hint (g := fun _ => (1 : ℝ)) continuous_const hA2.continuous
  have hi2 := hint (g := fun t => t * 1) (continuous_id.mul continuous_const) (contDiff_dy hA1).continuous
  have hi3 := hint (g := fun t => t * 1) (continuous_id.mul continuous_const) (contDiff_dy hA2).continuous
  have hi4 := hint (g := fun t => t * 1) (continuous_id.mul continuous_const) (contDiff_dx hA2).continuous
  have hiB : Integrable (fun t : ℝ => t * (dx A₂ (z₀ + (t : ℂ) * (z - z₀)) - dy A₁ (z₀ + (t : ℂ) * (z - z₀))))
      (volume.restrict (Set.Ioc 0 1)) :=
    ((continuous_id.mul (((contDiff_dx hA2).continuous.comp hc_seg).sub ((contDiff_dy hA1).continuous.comp hc_seg))).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have hi12 : Integrable (fun t : ℝ => 1 * A₂ (z₀ + (t : ℂ) * (z - z₀)) +
      (z - z₀).re * (t * 1 * dy A₁ (z₀ + (t : ℂ) * (z - z₀)))) (volume.restrict (Set.Ioc 0 1)) :=
    hi1.add (hi2.const_mul (z - z₀).re)
  have hL : (∫ t in Set.Ioc (0 : ℝ) 1, (1 : ℝ) * A₂ (z₀ + (t : ℂ) * (z - z₀))) +
      (z - z₀).re * (∫ t in Set.Ioc (0 : ℝ) 1, (t * 1) * dy A₁ (z₀ + (t : ℂ) * (z - z₀))) +
      (z - z₀).im * (∫ t in Set.Ioc (0 : ℝ) 1, (t * 1) * dy A₂ (z₀ + (t : ℂ) * (z - z₀))) =
      ∫ t in Set.Ioc (0 : ℝ) 1, (A₂ (z₀ + (t : ℂ) * (z - z₀)) +
        t * ((z - z₀).re * dy A₁ (z₀ + (t : ℂ) * (z - z₀)) + (z - z₀).im * dy A₂ (z₀ + (t : ℂ) * (z - z₀)))) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add hi1 (hi2.const_mul (z - z₀).re),
        ← integral_add hi12 (hi3.const_mul (z - z₀).im)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by dsimp only [Pi.add_apply]; ring)
  have hR : (∫ t in Set.Ioc (0 : ℝ) 1, (A₂ (z₀ + (t : ℂ) * (z - z₀)) +
        t * ((z - z₀).re * dx A₂ (z₀ + (t : ℂ) * (z - z₀)) + (z - z₀).im * dy A₂ (z₀ + (t : ℂ) * (z - z₀))))) -
      (z - z₀).re * ∫ t in Set.Ioc (0 : ℝ) 1, t * (dx A₂ (z₀ + (t : ℂ) * (z - z₀)) - dy A₁ (z₀ + (t : ℂ) * (z - z₀))) =
      ∫ t in Set.Ioc (0 : ℝ) 1, (A₂ (z₀ + (t : ℂ) * (z - z₀)) +
        t * ((z - z₀).re * dy A₁ (z₀ + (t : ℂ) * (z - z₀)) + (z - z₀).im * dy A₂ (z₀ + (t : ℂ) * (z - z₀)))) := by
    have hiA : Integrable (fun t : ℝ => A₂ (z₀ + (t : ℂ) * (z - z₀)) +
        t * ((z - z₀).re * dx A₂ (z₀ + (t : ℂ) * (z - z₀)) + (z - z₀).im * dy A₂ (z₀ + (t : ℂ) * (z - z₀))))
        (volume.restrict (Set.Ioc 0 1)) :=
      (hi1.add ((hi4.const_mul (z - z₀).re).add (hi3.const_mul (z - z₀).im))).congr
        (Filter.Eventually.of_forall fun _ => by dsimp only [Pi.add_apply]; ring)
    rw [← integral_const_mul, ← integral_sub hiA (hiB.const_mul (z - z₀).re)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by dsimp only [Pi.sub_apply]; ring)
  rw [← radial_ftc_A z₀ z hA2]; linarith only [hL, hR]

private lemma radial_gauge_psi (z₀ : ℂ) {A₁ A₂ : ℂ → ℝ}
    (hA1 : ContDiff ℝ smTop A₁) (hA2 : ContDiff ℝ smTop A₂) :
    ∃ ψ : ℂ → ℝ, ContDiff ℝ smTop ψ ∧
      (∀ z, dx ψ z = A₁ z + (z - z₀).im * ∫ t in Set.Ioc (0 : ℝ) 1,
        t * (dx A₂ (z₀ + (t : ℂ) * (z - z₀)) - dy A₁ (z₀ + (t : ℂ) * (z - z₀)))) ∧
      (∀ z, dy ψ z = A₂ z - (z - z₀).re * ∫ t in Set.Ioc (0 : ℝ) 1,
        t * (dx A₂ (z₀ + (t : ℂ) * (z - z₀)) - dy A₁ (z₀ + (t : ℂ) * (z - z₀)))) := by
  let F₁ : ℂ → ℝ := fun z => ∫ t in Set.Ioc (0 : ℝ) 1, (1 : ℝ) * A₁ (z₀ + (t : ℂ) * (z - z₀))
  let F₂ : ℂ → ℝ := fun z => ∫ t in Set.Ioc (0 : ℝ) 1, (1 : ℝ) * A₂ (z₀ + (t : ℂ) * (z - z₀))
  let ψ : ℂ → ℝ := fun z => (z - z₀).re * F₁ z + (z - z₀).im * F₂ z
  obtain ⟨hF1_cd, hF1_x, hF1_y⟩ := radial_int_smooth_deriv z₀ (g := fun _ => (1 : ℝ)) continuousOn_const hA1
  obtain ⟨hF2_cd, hF2_x, hF2_y⟩ := radial_int_smooth_deriv z₀ (g := fun _ => (1 : ℝ)) continuousOn_const hA2
  have hψ_cd : ContDiff ℝ smTop ψ :=
    ((Complex.reCLM.contDiff.comp (contDiff_id.sub contDiff_const)).mul hF1_cd).add
    ((Complex.imCLM.contDiff.comp (contDiff_id.sub contDiff_const)).mul hF2_cd)
  have hψ_grad : ∀ z : ℂ,
      dx ψ z = F₁ z + (z - z₀).re * dx F₁ z + (z - z₀).im * dx F₂ z ∧
      dy ψ z = F₂ z + (z - z₀).re * dy F₁ z + (z - z₀).im * dy F₂ z := fun z => by
    have hd_re : HasFDerivAt (fun w : ℂ => (w - z₀).re) Complex.reCLM z := (Complex.reCLM.hasFDerivAt (x := z)).sub_const z₀.re
    have hd_im : HasFDerivAt (fun w : ℂ => (w - z₀).im) Complex.imCLM z := (Complex.imCLM.hasFDerivAt (x := z)).sub_const z₀.im
    have h1 := (hd_re.mul (hF1_cd.differentiable smTop_ne_zero z).hasFDerivAt).add
      (hd_im.mul (hF2_cd.differentiable smTop_ne_zero z).hasFDerivAt)
    constructor
    · rw [show dx ψ z = fderiv ℝ (((fun w : ℂ => (w - z₀).re) * F₁) + (fun w : ℂ => (w - z₀).im) * F₂) z 1 from
        dx_eq_fderiv h1.differentiableAt, h1.fderiv]
      change (z - z₀).re * fderiv ℝ F₁ z 1 + F₁ z * 1 + ((z - z₀).im * fderiv ℝ F₂ z 1 + F₂ z * 0) = _
      rw [← dx_eq_fderiv (hF1_cd.differentiable smTop_ne_zero z),
          ← dx_eq_fderiv (hF2_cd.differentiable smTop_ne_zero z)]; ring
    · rw [show dy ψ z = fderiv ℝ (((fun w : ℂ => (w - z₀).re) * F₁) + (fun w : ℂ => (w - z₀).im) * F₂) z Complex.I from
        dy_eq_fderiv h1.differentiableAt, h1.fderiv]
      change (z - z₀).re * fderiv ℝ F₁ z Complex.I + F₁ z * 0 + ((z - z₀).im * fderiv ℝ F₂ z Complex.I + F₂ z * 1) = _
      rw [← dy_eq_fderiv (hF1_cd.differentiable smTop_ne_zero z),
          ← dy_eq_fderiv (hF2_cd.differentiable smTop_ne_zero z)]; ring
  refine ⟨ψ, hψ_cd, fun z => ?_, fun z => ?_⟩
  · rw [(hψ_grad z).1, hF1_x z, hF2_x z]; exact radial_int_alg_x z₀ z hA1 hA2
  · rw [(hψ_grad z).2, hF1_y z, hF2_y z]; exact radial_int_alg_y z₀ z hA1 hA2

/-- Central radial gauge transformation centered at `z₀`: produces a smooth gauge-equivalent
    minimizer `U'` with exact Biot–Savart radial formula `A₁' = -w.im ∫ t B(z₀ + t w) dt`,
    `A₂' = w.re ∫ t B(z₀ + t w) dt`! -/
lemma radial_gauge_shift {Ω : Set ℂ} {k a s q H : ℂ → ℝ} {U : Field}
    (hΩ : SmoothDom Ω) (_hc : CoeffsOk Ω k a s q H) (hU : okS U)
    (hel : LocalEL Ω k a s q H U) (z₀ : ℂ) :
    ∃ U' : Field, okS U' ∧
      LocalEL Ω k a s q H U' ∧
      (∀ z, ‖U'.1 z‖ = ‖U.1 z‖) ∧
      (∀ z, B U' z = B U z) ∧
      (∀ z, U'.2.1 z = -(z - z₀).im * ∫ t in Set.Ioc (0 : ℝ) 1, t * B U (z₀ + (t : ℂ) * (z - z₀))) ∧
      (∀ z, U'.2.2 z = (z - z₀).re * ∫ t in Set.Ioc (0 : ℝ) 1, t * B U (z₀ + (t : ℂ) * (z - z₀))) := by
  obtain ⟨ψ, hψ_cd, hψ_x, hψ_y⟩ := radial_gauge_psi z₀ hU.2.1 hU.2.2
  let U' : Field := (fun z => Complex.exp (-Complex.I * (ψ z : ℂ)) * U.1 z,
    fun z => U.2.1 z - dx ψ z, fun z => U.2.2 z - dy ψ z)
  obtain ⟨hU'_ok, hnorm_eq, hB_eq, _⟩ := energy_phase_gauge (k := k) (a := a) (s := s) (q := q) (H := H) hΩ hU hψ_cd
  refine ⟨U', hU'_ok, hel.phase_gauge hΩ.1 hU hψ_cd, hnorm_eq, hB_eq,
    fun z => by change U.2.1 z - dx ψ z = _; rw [hψ_x z]; dsimp [B]; ring,
    fun z => by change U.2.2 z - dy ψ z = _; rw [hψ_y z]; dsimp [B]; ring⟩

end StrictPos
end GeoFreeBdy

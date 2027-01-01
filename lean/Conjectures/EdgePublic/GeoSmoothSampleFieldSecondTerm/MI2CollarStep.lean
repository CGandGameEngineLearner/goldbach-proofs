import Mathlib
import Conjectures.EdgePublic.GeoSmoothSampleFieldSecondTerm.MI2CollarFill

open MeasureTheory Filter Topology

namespace GeoSampleMI1

open GeoFreeBdy GeoFreeBdy.IntReg GeoMovingDisc

/-!
# Module 3c-1: Single Contraction Step for Large-Disc Energy Bound `(MI2)`

Constructs the smooth zero-`if` competitor `P_glob` with unchanged magnetic potential `radA Bs`
and proves the `2⁻⁸` geometric contraction step `mi2_single_step`.
-/

private lemma norm_le_smNorm' (w : ℂ) : ‖w‖ ≤ smNorm' w := by
  dsimp [smNorm']
  have hns : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hrc : 0 ≤ radCut (1 / 4) (3 / 8) w := (radCut_mem_Icc (1 / 4) (3 / 8) w).1
  rw [hns]
  calc ‖w‖ = Real.sqrt (‖w‖ ^ 2) := (Real.sqrt_sq (norm_nonneg w)).symm
    _ ≤ Real.sqrt (‖w‖ ^ 2 + 1 / 16 * radCut (1 / 4) (3 / 8) w) :=
        Real.sqrt_le_sqrt (by linarith only [hrc])

private lemma norm_smUnit_le_one (w : ℂ) : ‖smUnit w‖ ≤ 1 := by
  dsimp [smUnit]
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (smNorm'_pos w).le, div_le_one (smNorm'_pos w)]
  exact norm_le_smNorm' w

private lemma norm_powUnit_le_one (k : ℤ) (w : ℂ) : ‖powUnit k w‖ ≤ 1 := by
  dsimp [powUnit]
  split_ifs
  · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (norm_smUnit_le_one w)
  · rw [norm_pow, Complex.norm_conj]; exact pow_le_one₀ (norm_nonneg _) (norm_smUnit_le_one w)

lemma integral_ball_rescale_mi2 {z₀ : ℂ} {r t : ℝ} (hr : 0 < r) (_ht : 0 ≤ t) (f : ℂ → ℝ) :
    ∫ z in Metric.ball z₀ (t * r), f z = r ^ 2 * ∫ w in Metric.ball (0 : ℂ) t, f (z₀ + (r : ℂ) * w) := by
  have h1 : ∫ z in Metric.ball z₀ (t * r), f z = ∫ w in Metric.ball (0 : ℂ) (t * r), f (z₀ + w) := by
    rw [← integral_indicator Metric.isOpen_ball.measurableSet, ← integral_indicator Metric.isOpen_ball.measurableSet,
        ← MeasureTheory.integral_add_left_eq_self (fun z => (Metric.ball z₀ (t * r)).indicator f z) z₀]
    congr 1; ext w
    have hm : z₀ + w ∈ Metric.ball z₀ (t * r) ↔ w ∈ Metric.ball (0 : ℂ) (t * r) := by
      simp [Metric.mem_ball, dist_eq_norm]
    by_cases h : w ∈ Metric.ball (0 : ℂ) (t * r)
    · rw [Set.indicator_of_mem (hm.mpr h), Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem (mt hm.mp h), Set.indicator_of_notMem h]
  rw [h1, ← integral_indicator Metric.isOpen_ball.measurableSet, ← integral_indicator Metric.isOpen_ball.measurableSet]
  have hsm := MeasureTheory.Measure.integral_comp_smul volume
    (fun w : ℂ => (Metric.ball (0 : ℂ) (t * r)).indicator (fun y => f (z₀ + y)) w) r
  rw [Complex.finrank_real_complex, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hr))] at hsm
  have hmul : ∫ y : ℂ, (Metric.ball (0 : ℂ) (t * r)).indicator (fun y => f (z₀ + y)) y =
      r ^ 2 * ∫ w : ℂ, (Metric.ball (0 : ℂ) (t * r)).indicator (fun y => f (z₀ + y)) (r • w) := by
    have := congrArg (fun x => r ^ 2 * x) hsm
    rw [smul_eq_mul, ← mul_assoc, show r ^ 2 * (r ^ 2)⁻¹ = 1 by field_simp [hr.ne'], one_mul] at this
    exact this.symm
  rw [hmul]; congr 2; ext w
  have hm : r • w ∈ Metric.ball (0 : ℂ) (t * r) ↔ w ∈ Metric.ball (0 : ℂ) t := by
    simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.le]
    constructor <;> intro h <;> nlinarith only [h, hr]
  by_cases h : w ∈ Metric.ball (0 : ℂ) t
  · rw [Set.indicator_of_mem (hm.mpr h), Set.indicator_of_mem h, Complex.real_smul]
  · rw [Set.indicator_of_notMem (mt hm.mp h), Set.indicator_of_notMem h]

lemma cov_phase_neg {Ps : ℂ → ℂ} {A1 A2 a1 a2 φ : ℂ → ℝ}
    (hPs : ContDiff ℝ smTop Ps) (hφ : ContDiff ℝ smTop φ) {w : ℂ}
    (hdxφ : dx φ w = A1 w - a1 w) (hdyφ : dy φ w = A2 w - a2 w) :
    let Pg : ℂ → ℂ := fun z => Ps z * Complex.exp (-Complex.I * (φ z : ℂ))
    covX (Pg, a1, a2) w = covX (Ps, A1, A2) w * Complex.exp (-Complex.I * (φ w : ℂ)) ∧
    covY (Pg, a1, a2) w = covY (Ps, A1, A2) w * Complex.exp (-Complex.I * (φ w : ℂ)) := by
  intro Pg
  have hneg := cov_phase_mul (P := Ps) (A1 := A1) (A2 := A2) (φ := fun z => -φ z) hPs hφ.neg w
  have hpg : (fun z => Ps z * Complex.exp (Complex.I * ((-φ z : ℝ) : ℂ))) = Pg :=
    funext fun z => by dsimp [Pg]; congr 2; push_cast; ring
  have hdx_neg : dx (fun z => -φ z) w = -dx φ w := by dsimp [dx]; exact deriv.neg
  have hdy_neg : dy (fun z => -φ z) w = -dy φ w := by dsimp [dy]; exact deriv.neg
  have h1 : A1 w + dx (fun z => -φ z) w = a1 w := by rw [hdx_neg, hdxφ]; ring
  have h2 : A2 w + dy (fun z => -φ z) w = a2 w := by rw [hdy_neg, hdyφ]; ring
  rw [hpg] at hneg
  constructor
  · have := hneg.1
    dsimp only [covX] at this ⊢
    rw [h1] at this
    simpa [show Complex.I * ((-φ w : ℝ) : ℂ) = -Complex.I * (φ w : ℂ) by push_cast; ring] using this
  · have := hneg.2
    dsimp only [covY] at this ⊢
    rw [h2] at this
    simpa [show Complex.I * ((-φ w : ℝ) : ℂ) = -Complex.I * (φ w : ℂ) by push_cast; ring] using this

/-- Full covariant energy density at unit magnetic scale (`Q = K / √h`). -/
noncomputable def covDens (Q : ℝ) (P : ℂ → ℂ) (A1 A2 : ℂ → ℝ) (w : ℂ) : ℝ :=
  ‖covX (P, A1, A2) w‖ ^ 2 + ‖covY (P, A1, A2) w‖ ^ 2 + Q ^ 2 * (1 - ‖P w‖ ^ 2) ^ 2

/-- Half-potential covariant energy density matching `2 r² hDens` (without magnetic term). -/
noncomputable def covDensH (Q : ℝ) (P : ℂ → ℂ) (A1 A2 : ℂ → ℝ) (w : ℂ) : ℝ :=
  ‖covX (P, A1, A2) w‖ ^ 2 + ‖covY (P, A1, A2) w‖ ^ 2 + Q ^ 2 * (1 - ‖P w‖ ^ 2) ^ 2 / 4

lemma cont_covDens {Q : ℝ} {P : ℂ → ℂ} {A1 A2 : ℂ → ℝ}
    (hP : ContDiff ℝ smTop P) (hA1 : ContDiff ℝ smTop A1) (hA2 : ContDiff ℝ smTop A2) :
    Continuous (covDens Q P A1 A2) :=
  (((contDiff_covX (U := (P, A1, A2)) ⟨hP, hA1, hA2⟩).continuous.norm.pow 2).add
    ((contDiff_covY (U := (P, A1, A2)) ⟨hP, hA1, hA2⟩).continuous.norm.pow 2)).add
    (continuous_const.mul ((continuous_const.sub (hP.continuous.norm.pow 2)).pow 2))

lemma cont_covDensH {Q : ℝ} {P : ℂ → ℂ} {A1 A2 : ℂ → ℝ}
    (hP : ContDiff ℝ smTop P) (hA1 : ContDiff ℝ smTop A1) (hA2 : ContDiff ℝ smTop A2) :
    Continuous (covDensH Q P A1 A2) :=
  (((contDiff_covX (U := (P, A1, A2)) ⟨hP, hA1, hA2⟩).continuous.norm.pow 2).add
    ((contDiff_covY (U := (P, A1, A2)) ⟨hP, hA1, hA2⟩).continuous.norm.pow 2)).add
    ((continuous_const.mul ((continuous_const.sub (hP.continuous.norm.pow 2)).pow 2)).div_const 4)

lemma covDens_nonneg (Q : ℝ) (P : ℂ → ℂ) (A1 A2 : ℂ → ℝ) (w : ℂ) :
    0 ≤ covDens Q P A1 A2 w := by
  dsimp [covDens]; positivity

private lemma quarter_covDens_le_covDensH (Q : ℝ) (P : ℂ → ℂ) (A1 A2 : ℂ → ℝ) (w : ℂ) :
    covDens Q P A1 A2 w / 4 ≤ covDensH Q P A1 A2 w := by
  dsimp [covDens, covDensH]
  linarith only [sq_nonneg ‖covX (P, A1, A2) w‖, sq_nonneg ‖covY (P, A1, A2) w‖]

private lemma covDensH_le_covDens (Q : ℝ) (P : ℂ → ℂ) (A1 A2 : ℂ → ℝ) (w : ℂ) :
    covDensH Q P A1 A2 w ≤ covDens Q P A1 A2 w := by
  dsimp [covDens, covDensH]
  linarith only [mul_nonneg (sq_nonneg Q) (sq_nonneg (1 - ‖P w‖ ^ 2))]

lemma log_le_four_fourth_root_mi2 {Q : ℝ} (hQ : 1 ≤ Q) :
    Real.log Q ≤ 4 * Real.sqrt (Real.sqrt Q) := by
  have hQ_pos : 0 < Q := lt_of_lt_of_le one_pos hQ
  have h1 : Real.log (Real.sqrt (Real.sqrt Q)) ≤ Real.sqrt (Real.sqrt Q) - 1 :=
    Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hQ_pos))
  rw [Real.log_sqrt (Real.sqrt_nonneg Q), Real.log_sqrt hQ_pos.le] at h1
  linarith only [h1]

lemma log_sq_le_self {Q : ℝ} (hQ : 256 ≤ Q) : Real.log Q ^ 2 ≤ Q := by
  have h1 := log_le_four_fourth_root_mi2 (by linarith only [hQ] : 1 ≤ Q)
  have hlog_nn : 0 ≤ Real.log Q := Real.log_nonneg (by linarith only [hQ])
  have h2 := pow_le_pow_left₀ hlog_nn h1 2
  rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg Q)] at h2
  have h3 : 16 * Real.sqrt Q ≤ Q := by
    have hsq : 16 ≤ Real.sqrt Q := by
      rw [show (16 : ℝ) = Real.sqrt 256 by norm_num]; exact Real.sqrt_le_sqrt hQ
    have hmul := mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg Q)
    rwa [Real.mul_self_sqrt (by linarith only [hQ])] at hmul
  linarith only [h2, h3]

lemma sixteen_sqrt_log_le_self {Q : ℝ} (hQ : 256 ≤ Q) :
    16 * Real.sqrt (Real.log Q) ≤ Q := by
  have hQ_pos : 0 < Q := by linarith only [hQ]
  have hlog_nn : 0 ≤ Real.log Q := Real.log_nonneg (by linarith only [hQ])
  have hlog_le_sq : Real.log Q ≤ Real.sqrt Q := by
    have h := Real.sqrt_le_sqrt (log_sq_le_self hQ)
    rwa [Real.sqrt_sq hlog_nn] at h
  have hsq_le : Real.sqrt (Real.log Q) ≤ Real.log Q := by
    have h1 : 1 ≤ Real.log Q := by
      have he : Real.exp 1 < 256 := by
        have : Real.exp 1 < 3 := by linarith only [Real.exp_one_lt_d9]
        linarith only [this]
      exact (Real.log_exp 1) ▸ (Real.log_lt_log (Real.exp_pos 1) (he.trans_le hQ)).le
    have := Real.sqrt_le_sqrt (show Real.log Q ≤ Real.log Q ^ 2 by nlinarith only [h1])
    rwa [Real.sqrt_sq hlog_nn] at this
  have h16 : 16 * Real.sqrt Q ≤ Q := by
    have hsq : 16 ≤ Real.sqrt Q := by
      rw [show (16 : ℝ) = Real.sqrt 256 by norm_num]; exact Real.sqrt_le_sqrt hQ
    have hmul := mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg Q)
    rwa [Real.mul_self_sqrt hQ_pos.le] at hmul
  linarith only [hsq_le, hlog_le_sq, h16]

/-- Exact covariant derivative of `P * powUnit k` under `aLatSym b` on `‖w‖ > 3/8`. -/
private lemma cov_mul_powUnit (b : ℝ) (k : ℤ) {P : ℂ → ℂ} (hP : ContDiff ℝ smTop P)
    {w : ℂ} (hw : 3 / 8 < ‖w‖) :
    covX (fun z => P z * powUnit k z, aLatSym1 b, aLatSym2 b) w =
      covX (P, aCol1 b k, aCol2 b k) w * powUnit k w ∧
    covY (fun z => P z * powUnit k z, aLatSym1 b, aLatSym2 b) w =
      covY (P, aCol1 b k, aCol2 b k) w * powUnit k w := by
  obtain ⟨hpx, hpy⟩ := powUnit_derivs k hw
  have hPdx : HasDerivAt (fun s : ℝ => P (w + (s : ℂ))) (cdx P w) 0 :=
    (hasDerivAt_x_comp (hP.differentiable smTop_ne_zero w)).congr_deriv
      (deriv_x_eq_fderiv (hP.differentiable smTop_ne_zero w)).symm
  have hPdy : HasDerivAt (fun s : ℝ => P (w + Complex.I * (s : ℂ))) (cdy P w) 0 :=
    (hasDerivAt_y_comp (hP.differentiable smTop_ne_zero w)).congr_deriv
      (deriv_y_eq_fderiv (hP.differentiable smTop_ne_zero w)).symm
  have hUdx : HasDerivAt (fun s : ℝ => powUnit k (w + (s : ℂ))) (cdx (powUnit k) w) 0 :=
    (hasDerivAt_x_comp ((contDiff_powUnit k).differentiable smTop_ne_zero w)).congr_deriv
      (deriv_x_eq_fderiv ((contDiff_powUnit k).differentiable smTop_ne_zero w)).symm
  have hUdy : HasDerivAt (fun s : ℝ => powUnit k (w + Complex.I * (s : ℂ))) (cdy (powUnit k) w) 0 :=
    (hasDerivAt_y_comp ((contDiff_powUnit k).differentiable smTop_ne_zero w)).congr_deriv
      (deriv_y_eq_fderiv ((contDiff_powUnit k).differentiable smTop_ne_zero w)).symm
  constructor
  · have hm : deriv (fun s : ℝ => P (w + (s : ℂ)) * powUnit k (w + (s : ℂ))) 0 =
        cdx P w * powUnit k w + P w * cdx (powUnit k) w := by
      have hfn : (fun s : ℝ => P (w + (s : ℂ)) * powUnit k (w + (s : ℂ))) =
          (fun s : ℝ => P (w + (s : ℂ))) * (fun s : ℝ => powUnit k (w + (s : ℂ))) := rfl
      rw [hfn]
      simpa only [Complex.ofReal_zero, add_zero] using (hPdx.mul hUdx).deriv
    dsimp only [covX, aLatSym1, aCol1, cdx] at hm hpx ⊢
    rw [hm, hpx]; push_cast; ring
  · have hm : deriv (fun s : ℝ => P (w + Complex.I * (s : ℂ)) * powUnit k (w + Complex.I * (s : ℂ))) 0 =
        cdy P w * powUnit k w + P w * cdy (powUnit k) w := by
      have hfn : (fun s : ℝ => P (w + Complex.I * (s : ℂ)) * powUnit k (w + Complex.I * (s : ℂ))) =
          (fun s : ℝ => P (w + Complex.I * (s : ℂ))) * (fun s : ℝ => powUnit k (w + Complex.I * (s : ℂ))) := rfl
      rw [hfn]
      simpa only [Complex.ofReal_zero, mul_zero, add_zero] using (hPdy.mul hUdy).deriv
    dsimp only [covY, aLatSym2, aCol2, cdy] at hm hpy ⊢
    rw [hm, hpy]; push_cast; ring

/-- Comparing `covDens` of `P * powUnit k` under `(A1, A2)` against `pgDens` of `P`. -/
private lemma covDens_mul_powUnit_le_pgDens {b Q M : ℝ} (k : ℤ) {P : ℂ → ℂ} (hP : ContDiff ℝ smTop P)
    {A1 A2 : ℂ → ℝ} {w : ℂ} (hw : 3 / 8 < ‖w‖) (hP1 : ‖P w‖ ≤ 1) (_hM : 0 ≤ M)
    (hm1 : |aCol1 b k w| + |A1 w - aLatSym1 b w| ≤ M)
    (hm2 : |aCol2 b k w| + |A2 w - aLatSym2 b w| ≤ M) :
    covDens Q (fun z => P z * powUnit k z) A1 A2 w ≤ 2 * pgDens Q P w + 4 * M ^ 2 := by
  obtain ⟨hcx, hcy⟩ := cov_mul_powUnit b k hP hw
  have he1 : ‖powUnit k w‖ = 1 := powUnit_norm_eq_one k hw.le
  have hpe1 : ‖P w * powUnit k w‖ = ‖P w‖ := by rw [norm_mul, he1, mul_one]
  have hx : ‖covX (fun z => P z * powUnit k z, A1, A2) w‖ ≤ ‖cdx P w‖ + M := by
    have hsplit : covX (fun z => P z * powUnit k z, A1, A2) w =
        covX (P, aCol1 b k, aCol2 b k) w * powUnit k w -
        Complex.I * ((A1 w - aLatSym1 b w : ℝ) : ℂ) * (P w * powUnit k w) := by
      rw [← hcx]; dsimp [covX]; push_cast; ring
    have h1 : ‖covX (P, aCol1 b k, aCol2 b k) w‖ ≤ ‖cdx P w‖ + |aCol1 b k w| := by
      dsimp [covX, cdx]; refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) hP1
    have h2 : ‖Complex.I * ((A1 w - aLatSym1 b w : ℝ) : ℂ) * (P w * powUnit k w)‖ ≤ |A1 w - aLatSym1 b w| := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, hpe1]
      exact mul_le_of_le_one_right (abs_nonneg _) hP1
    rw [hsplit]
    calc _ ≤ ‖covX (P, aCol1 b k, aCol2 b k) w * powUnit k w‖ +
              ‖Complex.I * ((A1 w - aLatSym1 b w : ℝ) : ℂ) * (P w * powUnit k w)‖ := norm_sub_le _ _
      _ = ‖covX (P, aCol1 b k, aCol2 b k) w‖ + _ := by rw [norm_mul, he1, mul_one]
      _ ≤ (‖cdx P w‖ + |aCol1 b k w|) + |A1 w - aLatSym1 b w| := add_le_add h1 h2
      _ ≤ ‖cdx P w‖ + M := by linarith only [hm1]
  have hy : ‖covY (fun z => P z * powUnit k z, A1, A2) w‖ ≤ ‖cdy P w‖ + M := by
    have hsplit : covY (fun z => P z * powUnit k z, A1, A2) w =
        covY (P, aCol1 b k, aCol2 b k) w * powUnit k w -
        Complex.I * ((A2 w - aLatSym2 b w : ℝ) : ℂ) * (P w * powUnit k w) := by
      rw [← hcy]; dsimp [covY]; push_cast; ring
    have h1 : ‖covY (P, aCol1 b k, aCol2 b k) w‖ ≤ ‖cdy P w‖ + |aCol2 b k w| := by
      dsimp [covY, cdy]; refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) hP1
    have h2 : ‖Complex.I * ((A2 w - aLatSym2 b w : ℝ) : ℂ) * (P w * powUnit k w)‖ ≤ |A2 w - aLatSym2 b w| := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, hpe1]
      exact mul_le_of_le_one_right (abs_nonneg _) hP1
    rw [hsplit]
    calc _ ≤ ‖covY (P, aCol1 b k, aCol2 b k) w * powUnit k w‖ +
              ‖Complex.I * ((A2 w - aLatSym2 b w : ℝ) : ℂ) * (P w * powUnit k w)‖ := norm_sub_le _ _
      _ = ‖covY (P, aCol1 b k, aCol2 b k) w‖ + _ := by rw [norm_mul, he1, mul_one]
      _ ≤ (‖cdy P w‖ + |aCol2 b k w|) + |A2 w - aLatSym2 b w| := add_le_add h1 h2
      _ ≤ ‖cdy P w‖ + M := by linarith only [hm2]
  have hx2 : ‖covX (fun z => P z * powUnit k z, A1, A2) w‖ ^ 2 ≤ 2 * ‖cdx P w‖ ^ 2 + 2 * M ^ 2 := by
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hx 2, sq_nonneg (‖cdx P w‖ - M)]
  have hy2 : ‖covY (fun z => P z * powUnit k z, A1, A2) w‖ ^ 2 ≤ 2 * ‖cdy P w‖ ^ 2 + 2 * M ^ 2 := by
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hy 2, sq_nonneg (‖cdy P w‖ - M)]
  dsimp only [covDens, pgDens]; rw [hpe1]
  linarith only [hx2, hy2, mul_nonneg (sq_nonneg Q) (sq_nonneg (1 - ‖P w‖ ^ 2))]

/-- Reverse comparison: `pgDens` of `P * powUnit (-k)` vs `covDens` of `(P, A1, A2)` on `‖w‖ > 3/8`. -/
private lemma pgDens_mul_powUnit_neg_le_covDens {b Q M : ℝ} (k : ℤ) {P : ℂ → ℂ} (hP : ContDiff ℝ smTop P)
    {A1 A2 : ℂ → ℝ} {w : ℂ} (hw : 3 / 8 < ‖w‖) (hP1 : ‖P w‖ ≤ 1) (_hM : 0 ≤ M)
    (hm1 : |aCol1 b k w| + |A1 w - aLatSym1 b w| ≤ M)
    (hm2 : |aCol2 b k w| + |A2 w - aLatSym2 b w| ≤ M) :
    pgDens Q (fun z => P z * powUnit (-k) z) w ≤ 2 * covDens Q P A1 A2 w + 4 * M ^ 2 := by
  let P_out : ℂ → ℂ := fun z => P z * powUnit (-k) z
  have hPout_cd : ContDiff ℝ smTop P_out := hP.mul (contDiff_powUnit (-k))
  have hev : (fun z => P_out z * powUnit k z) =ᶠ[𝓝 w] P :=
    Filter.eventually_of_mem ((isOpen_lt (continuous_const (y := (3 / 8 : ℝ))) continuous_norm).mem_nhds hw) fun z hz => by
      have hz' : 3 / 8 < ‖z‖ := hz
      dsimp only [P_out]; rw [mul_assoc, mul_comm (powUnit (-k) z), powUnit_mul_neg k hz'.le, mul_one]
  have htx : Tendsto (fun s : ℝ => w + (s : ℂ)) (𝓝 0) (𝓝 w) := by
    have hc : ContinuousAt (fun s : ℝ => w + (s : ℂ)) 0 := (continuous_const.add Complex.continuous_ofReal).continuousAt
    simpa only [Complex.ofReal_zero, add_zero] using hc.tendsto
  have hty : Tendsto (fun s : ℝ => w + Complex.I * (s : ℂ)) (𝓝 0) (𝓝 w) := by
    have hc : ContinuousAt (fun s : ℝ => w + Complex.I * (s : ℂ)) 0 :=
      (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousAt
    simpa only [Complex.ofReal_zero, mul_zero, add_zero] using hc.tendsto
  obtain ⟨hcx, hcy⟩ := cov_mul_powUnit b k hPout_cd hw
  have hval_eq : P_out w * powUnit k w = P w := hev.self_of_nhds
  have hcx_eq : covX (fun z => P_out z * powUnit k z, aLatSym1 b, aLatSym2 b) w =
      covX (P, aLatSym1 b, aLatSym2 b) w := by
    dsimp only [covX]
    rw [(show (fun s : ℝ => P_out (w + (s : ℂ)) * powUnit k (w + (s : ℂ))) =ᶠ[𝓝 (0 : ℝ)] fun s => P (w + (s : ℂ)) from
          htx.eventually hev).deriv_eq, hval_eq]
  have hcy_eq : covY (fun z => P_out z * powUnit k z, aLatSym1 b, aLatSym2 b) w =
      covY (P, aLatSym1 b, aLatSym2 b) w := by
    dsimp only [covY]
    rw [(show (fun s : ℝ => P_out (w + Complex.I * (s : ℂ)) * powUnit k (w + Complex.I * (s : ℂ))) =ᶠ[𝓝 (0 : ℝ)] fun s => P (w + Complex.I * (s : ℂ)) from
          hty.eventually hev).deriv_eq, hval_eq]
  have he1 : ‖powUnit k w‖ = 1 := powUnit_norm_eq_one k hw.le
  have heinv1 : ‖powUnit (-k) w‖ = 1 := powUnit_norm_eq_one (-k) hw.le
  have hpout_n : ‖P_out w‖ = ‖P w‖ := by dsimp [P_out]; rw [norm_mul, heinv1, mul_one]
  have hx : ‖cdx P_out w‖ ≤ ‖covX (P, A1, A2) w‖ + M := by
    have h1 : ‖cdx P_out w‖ ≤ ‖covX (P_out, aCol1 b k, aCol2 b k) w‖ + |aCol1 b k w| := by
      have heq : cdx P_out w = covX (P_out, aCol1 b k, aCol2 b k) w + Complex.I * (aCol1 b k w : ℂ) * P_out w := by
        dsimp [covX, cdx]; ring
      rw [heq]; refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, hpout_n]
      exact mul_le_of_le_one_right (abs_nonneg _) hP1
    have h2 : ‖covX (P_out, aCol1 b k, aCol2 b k) w‖ = ‖covX (P, aLatSym1 b, aLatSym2 b) w‖ := by
      rw [← hcx_eq, hcx, norm_mul, he1, mul_one]
    have h3 : ‖covX (P, aLatSym1 b, aLatSym2 b) w‖ ≤ ‖covX (P, A1, A2) w‖ + |A1 w - aLatSym1 b w| := by
      have heq : covX (P, aLatSym1 b, aLatSym2 b) w =
          covX (P, A1, A2) w + Complex.I * ((A1 w - aLatSym1 b w : ℝ) : ℂ) * P w := by
        dsimp [covX]; push_cast; ring
      rw [heq]; refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) hP1
    linarith only [h1, h2, h3, hm1]
  have hy : ‖cdy P_out w‖ ≤ ‖covY (P, A1, A2) w‖ + M := by
    have h1 : ‖cdy P_out w‖ ≤ ‖covY (P_out, aCol1 b k, aCol2 b k) w‖ + |aCol2 b k w| := by
      have heq : cdy P_out w = covY (P_out, aCol1 b k, aCol2 b k) w + Complex.I * (aCol2 b k w : ℂ) * P_out w := by
        dsimp [covY, cdy]; ring
      rw [heq]; refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, hpout_n]
      exact mul_le_of_le_one_right (abs_nonneg _) hP1
    have h2 : ‖covY (P_out, aCol1 b k, aCol2 b k) w‖ = ‖covY (P, aLatSym1 b, aLatSym2 b) w‖ := by
      rw [← hcy_eq, hcy, norm_mul, he1, mul_one]
    have h3 : ‖covY (P, aLatSym1 b, aLatSym2 b) w‖ ≤ ‖covY (P, A1, A2) w‖ + |A2 w - aLatSym2 b w| := by
      have heq : covY (P, aLatSym1 b, aLatSym2 b) w =
          covY (P, A1, A2) w + Complex.I * ((A2 w - aLatSym2 b w : ℝ) : ℂ) * P w := by
        dsimp [covY]; push_cast; ring
      rw [heq]; refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) hP1
    linarith only [h1, h2, h3, hm2]
  have hx2 : ‖cdx P_out w‖ ^ 2 ≤ 2 * ‖covX (P, A1, A2) w‖ ^ 2 + 2 * M ^ 2 := by
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hx 2, sq_nonneg (‖covX (P, A1, A2) w‖ - M)]
  have hy2 : ‖cdy P_out w‖ ^ 2 ≤ 2 * ‖covY (P, A1, A2) w‖ ^ 2 + 2 * M ^ 2 := by
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hy 2, sq_nonneg (‖covY (P, A1, A2) w‖ - M)]
  dsimp only [pgDens, covDens]; rw [hpout_n]
  linarith only [hx2, hy2, mul_nonneg (sq_nonneg Q) (sq_nonneg (1 - ‖P w‖ ^ 2))]

/-- Changing the vector potential in `covDens` by at most `M` when `‖P w‖ ≤ 1`. -/
private lemma covDens_change_A_le {Q M : ℝ} {P : ℂ → ℂ} {A1 A2 B1 B2 : ℂ → ℝ} {w : ℂ}
    (hP1 : ‖P w‖ ≤ 1) (_hM : 0 ≤ M) (h1 : |A1 w - B1 w| ≤ M) (h2 : |A2 w - B2 w| ≤ M) :
    covDens Q P A1 A2 w ≤ 2 * covDens Q P B1 B2 w + 4 * M ^ 2 := by
  have hx : ‖covX (P, A1, A2) w‖ ≤ ‖covX (P, B1, B2) w‖ + M := by
    have heq : covX (P, A1, A2) w = covX (P, B1, B2) w - Complex.I * ((A1 w - B1 w : ℝ) : ℂ) * P w := by
      dsimp [covX]; push_cast; ring
    rw [heq]; refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) hP1).trans h1
  have hy : ‖covY (P, A1, A2) w‖ ≤ ‖covY (P, B1, B2) w‖ + M := by
    have heq : covY (P, A1, A2) w = covY (P, B1, B2) w - Complex.I * ((A2 w - B2 w : ℝ) : ℂ) * P w := by
      dsimp [covY]; push_cast; ring
    rw [heq]; refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) hP1).trans h2
  have hx2 : ‖covX (P, A1, A2) w‖ ^ 2 ≤ 2 * ‖covX (P, B1, B2) w‖ ^ 2 + 2 * M ^ 2 := by
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hx 2, sq_nonneg (‖covX (P, B1, B2) w‖ - M)]
  have hy2 : ‖covY (P, A1, A2) w‖ ^ 2 ≤ 2 * ‖covY (P, B1, B2) w‖ ^ 2 + 2 * M ^ 2 := by
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hy 2, sq_nonneg (‖covY (P, B1, B2) w‖ - M)]
  dsimp only [covDens]
  linarith only [hx2, hy2, mul_nonneg (sq_nonneg Q) (sq_nonneg (1 - ‖P w‖ ^ 2))]

/-- Bound `|radA Bs w - aLatSym b w| ≤ ‖w‖ * δ / 2` from `|Bs u - b| ≤ δ` on `closedBall 0 R`. -/
lemma radA_sub_aLatSym_bound {Bs : ℂ → ℝ} (hBs : Continuous Bs) {R b δ : ℝ}
    (_hR : 0 ≤ R) (_hδ : 0 ≤ δ) (hosc : ∀ u ∈ Metric.closedBall (0 : ℂ) R, |Bs u - b| ≤ δ)
    {w : ℂ} (hw : w ∈ Metric.closedBall (0 : ℂ) R) :
    |radA1 Bs w - aLatSym1 b w| ≤ ‖w‖ * δ / 2 ∧ |radA2 Bs w - aLatSym2 b w| ≤ ‖w‖ * δ / 2 := by
  have hwn : ‖w‖ ≤ R := by simpa [Metric.mem_closedBall] using hw
  have hI1 : IntegrableOn (fun t : ℝ => t * Bs ((t : ℂ) * w)) (Set.Ioc 0 1) :=
    ((continuous_id.mul (hBs.comp (Complex.continuous_ofReal.mul (continuous_const (y := w))))).continuousOn.integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have hI2 : IntegrableOn (fun t : ℝ => t * b) (Set.Ioc 0 1) :=
    ((continuous_id.mul continuous_const).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hI3 : IntegrableOn (fun t : ℝ => t * δ) (Set.Ioc 0 1) :=
    ((continuous_id.mul continuous_const).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have htb : ∫ t in Set.Ioc (0 : ℝ) 1, t * b = b / 2 := by
    rw [← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1), intervalIntegral.integral_mul_const, integral_id]
    ring
  have htδ : ∫ t in Set.Ioc (0 : ℝ) 1, t * δ = δ / 2 := by
    rw [← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1), intervalIntegral.integral_mul_const, integral_id]
    ring
  have hphi : |radPhi Bs w - b / 2| ≤ δ / 2 := by
    dsimp [radPhi]; rw [← htb, ← integral_sub hI1 hI2]
    calc |∫ t in Set.Ioc (0 : ℝ) 1, (t * Bs ((t : ℂ) * w) - t * b)|
        ≤ ∫ t in Set.Ioc (0 : ℝ) 1, |t * Bs ((t : ℂ) * w) - t * b| := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun t : ℝ => t * Bs ((t : ℂ) * w) - t * b)
      _ ≤ ∫ t in Set.Ioc (0 : ℝ) 1, t * δ := by
          refine setIntegral_mono_on (hI1.sub hI2).norm hI3 measurableSet_Ioc fun t ht => ?_
          rw [show t * Bs ((t : ℂ) * w) - t * b = t * (Bs ((t : ℂ) * w) - b) by ring, abs_mul, abs_of_pos ht.1]
          have hmem : (t : ℂ) * w ∈ Metric.closedBall (0 : ℂ) R := by
            simp only [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_of_nonneg ht.1.le]
            exact (mul_le_of_le_one_left (norm_nonneg w) ht.2).trans hwn
          exact mul_le_mul_of_nonneg_left (hosc _ hmem) ht.1.le
      _ = δ / 2 := htδ
  constructor
  · have heq : radA1 Bs w - aLatSym1 b w = -w.im * (radPhi Bs w - b / 2) := by
      dsimp [radA1, aLatSym1]; ring
    rw [heq, abs_mul, abs_neg]
    calc |w.im| * |radPhi Bs w - b / 2| ≤ ‖w‖ * (δ / 2) :=
          mul_le_mul (Complex.abs_im_le_norm w) hphi (abs_nonneg _) (norm_nonneg w)
      _ = ‖w‖ * δ / 2 := by ring
  · have heq : radA2 Bs w - aLatSym2 b w = w.re * (radPhi Bs w - b / 2) := by
      dsimp [radA2, aLatSym2]; ring
    rw [heq, abs_mul]
    calc |w.re| * |radPhi Bs w - b / 2| ≤ ‖w‖ * (δ / 2) :=
          mul_le_mul (Complex.abs_re_le_norm w) hphi (abs_nonneg _) (norm_nonneg w)
      _ = ‖w‖ * δ / 2 := by ring

/-- Pure algebra step for `mi2_single_step` (factored out to stay well under heartbeat limits). -/
private lemma mi2_step_algebra {C_col C_t K_a M_in_c Q t₀ Δ ρ r₅ Eb : ℝ}
    (hCcol : 1 ≤ C_col) (hCt : 1 ≤ C_t) (_hKa : 0 < K_a) (hMin_c : 0 < M_in_c)
    (hQ : 256 ≤ Q) (ht₀ : 1 ≤ t₀) (ht₀_hi : t₀ ≤ C_t * Real.sqrt (Real.log Q))
    (hΔ_pos : 0 < Δ) (hΔ_le : Δ ≤ t₀) (hΔ : (2 ^ 18 * C_col) * Real.log Q / Q ≤ Δ)
    (hρ_pos : 0 < ρ) (hρ_le2t : ρ ≤ 2 * t₀) (hr5_pos : 0 < r₅) (hr5_le_ρ : r₅ ≤ ρ) (hEb_nn : 0 ≤ Eb) :
    let c₁ : ℝ := 1 / (2 ^ 18 * C_col)
    let δ_in : ℝ := 1 / (16 * Real.sqrt (Real.log Q))
    let δ_out : ℝ := min δ_in (c₁ * Δ / Real.log Q)
    let M_out : ℝ := (64 / (3 * Δ)) * Eb + 8 * Real.pi * K_a ^ 2 * Real.log Q * ρ
    let M_in : ℝ := M_in_c * Real.log Q * r₅
    8 * (C_col * ((Real.log Q / Q + δ_out * Real.log Q) * M_out + (ρ / δ_out) * Real.log Q + ρ * Real.log Q)) +
    8 * (C_col * ((Real.log Q / Q + δ_in * Real.log Q) * M_in + (r₅ / δ_in) * Real.log Q + r₅ * Real.log Q)) ≤
      (2 : ℝ)⁻¹ ^ 8 * Eb +
      (128 * Real.pi * K_a ^ 2 * C_col + 16 * Real.pi * C_t * K_a ^ 2 * C_col + 256 * C_t * C_col +
       16 * C_col / c₁ + 24 * C_col * M_in_c + 272 * C_col) *
      (Real.log Q * t₀ ^ 2 + (t₀ / Δ) * Real.log Q ^ 2) := by
  intro c₁ δ_in δ_out M_out M_in
  let C₁ : ℝ := 2 ^ 18 * C_col
  have hQ_pos : 0 < Q := by linarith only [hQ]
  have hlog2 : 2 < Real.log Q := by
    have h1 : Real.exp 2 < 256 := by
      have : Real.exp 1 < 3 := by linarith only [Real.exp_one_lt_d9]
      rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]; nlinarith only [this, Real.exp_pos 1]
    exact (Real.log_exp 2) ▸ Real.log_lt_log (Real.exp_pos 2) (h1.trans_le hQ)
  have hlog_gt1 : 1 < Real.log Q := by linarith only [hlog2]
  have hlog_pos : 0 < Real.log Q := by linarith only [hlog_gt1]
  have hsqrt_pos : 0 < Real.sqrt (Real.log Q) := Real.sqrt_pos.mpr hlog_pos
  have ht0_div_ge1 : 1 ≤ t₀ / Δ := (one_le_div hΔ_pos).mpr hΔ_le
  have hδi_pos : 0 < δ_in := by dsimp [δ_in]; positivity
  have hδo_le_di : δ_out ≤ δ_in := min_le_left _ _
  have hδo_c1 : δ_out ≤ c₁ * Δ / Real.log Q := min_le_right _ _
  have hρ_le_t2 : ρ ≤ 2 * t₀ ^ 2 := by nlinarith only [ht₀, hρ_le2t]
  have hρ_log : ρ * Real.log Q ≤ 2 * Real.log Q * t₀ ^ 2 := by nlinarith only [hρ_le_t2, hlog_pos]
  have hr5_log : r₅ * Real.log Q ≤ 2 * Real.log Q * t₀ ^ 2 := by nlinarith only [hr5_le_ρ, hρ_le_t2, hlog_pos]
  have hρ_sqlog : ρ ≤ 2 * C_t * Real.sqrt (Real.log Q) := by linarith only [hρ_le2t, ht₀_hi]
  have hEout : 8 * (C_col * ((Real.log Q / Q + δ_out * Real.log Q) * M_out + (ρ / δ_out) * Real.log Q + ρ * Real.log Q)) ≤
      (2 : ℝ)⁻¹ ^ 8 * Eb +
      (128 * Real.pi * K_a ^ 2 * C_col + 16 * Real.pi * C_t * K_a ^ 2 * C_col + 256 * C_t * C_col +
       16 * C_col / c₁ + 16 * C_col) * (Real.log Q * t₀ ^ 2 + (t₀ / Δ) * Real.log Q ^ 2) := by
    have hcoef_le : Real.log Q / Q + δ_out * Real.log Q ≤ (1 / C₁ + c₁) * Δ := by
      have h1 : Real.log Q / Q ≤ (1 / C₁) * Δ := by
        have hC1_pos : 0 < C₁ := by dsimp [C₁]; positivity
        have h : C₁⁻¹ * (C₁ * Real.log Q / Q) ≤ C₁⁻¹ * Δ := mul_le_mul_of_nonneg_left hΔ (inv_pos.mpr hC1_pos).le
        have hl : C₁⁻¹ * (C₁ * Real.log Q / Q) = Real.log Q / Q := by field_simp [hC1_pos.ne', hQ_pos.ne']
        have hr : C₁⁻¹ * Δ = 1 / C₁ * Δ := by ring
        linarith only [h, hl, hr]
      have h2 : δ_out * Real.log Q ≤ c₁ * Δ := by
        have h := mul_le_mul_of_nonneg_right hδo_c1 hlog_pos.le
        rwa [div_mul_cancel₀ _ hlog_pos.ne'] at h
      linarith only [h1, h2]
    have hpart_Eb : 8 * C_col * ((Real.log Q / Q + δ_out * Real.log Q) * ((64 / (3 * Δ)) * Eb)) ≤ (2 : ℝ)⁻¹ ^ 8 * Eb := by
      have h1 := mul_le_mul_of_nonneg_right hcoef_le (by positivity : 0 ≤ (64 / (3 * Δ)) * Eb)
      have h2 : (1 / C₁ + c₁) * Δ * ((64 / (3 * Δ)) * Eb) = (1 / C₁ + c₁) * (64 / 3) * Eb := by field_simp [hΔ_pos.ne']
      have h3 : 8 * C_col * ((1 / C₁ + c₁) * (64 / 3)) ≤ (2 : ℝ)⁻¹ ^ 8 := by
        dsimp [C₁, c₁]
        have hCcol_ne : C_col ≠ 0 := (by linarith only [hCcol] : 0 < C_col).ne'
        have heq : 8 * C_col * ((1 / (2 ^ 18 * C_col) + 1 / (2 ^ 18 * C_col)) * (64 / 3)) = 1 / (3 * 2 ^ 8) := by
          field_simp [hCcol_ne]; ring
        rw [heq]; norm_num
      have h4 := mul_le_mul_of_nonneg_left (h1.trans_eq h2) (by positivity : 0 ≤ 8 * C_col)
      have h5 := mul_le_mul_of_nonneg_right h3 hEb_nn
      linarith only [h4, h5, show 8 * C_col * ((1 / C₁ + c₁) * (64 / 3) * Eb) =
        8 * C_col * ((1 / C₁ + c₁) * (64 / 3)) * Eb by ring]
    have hpart_ρ1 : 8 * C_col * ((Real.log Q / Q) * (8 * Real.pi * K_a ^ 2 * Real.log Q * ρ)) ≤
        128 * Real.pi * K_a ^ 2 * C_col * (Real.log Q * t₀ ^ 2) := by
      have hlq : Real.log Q ^ 2 / Q ≤ 1 := (div_le_one hQ_pos).mpr (log_sq_le_self hQ)
      rw [show (Real.log Q / Q) * (8 * Real.pi * K_a ^ 2 * Real.log Q * ρ) =
          8 * Real.pi * K_a ^ 2 * (Real.log Q ^ 2 / Q) * ρ by ring]
      have h1 : 8 * Real.pi * K_a ^ 2 * (Real.log Q ^ 2 / Q) * ρ ≤ 8 * Real.pi * K_a ^ 2 * ρ := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlq (by positivity : 0 ≤ 8 * Real.pi * K_a ^ 2)) hρ_pos.le
        linarith only [this]
      have h2 : ρ ≤ 2 * (Real.log Q * t₀ ^ 2) := by nlinarith only [hρ_le_t2, hlog_gt1, hρ_pos]
      have h2' := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 8 * Real.pi * K_a ^ 2)
      have h3 := mul_le_mul_of_nonneg_left (h1.trans h2') (by positivity : 0 ≤ 8 * C_col)
      linarith only [h3, show 8 * C_col * (8 * Real.pi * K_a ^ 2 * (2 * (Real.log Q * t₀ ^ 2))) =
        128 * Real.pi * K_a ^ 2 * C_col * (Real.log Q * t₀ ^ 2) by ring]
    have hpart_ρ2 : 8 * C_col * ((δ_out * Real.log Q) * (8 * Real.pi * K_a ^ 2 * Real.log Q * ρ)) ≤
        16 * Real.pi * C_t * K_a ^ 2 * C_col * ((t₀ / Δ) * Real.log Q ^ 2) := by
      have hδρ : δ_out * ρ ≤ C_t / 8 := by
        have h1 := mul_le_mul hδo_le_di hρ_sqlog hρ_pos.le hδi_pos.le
        have h2 : δ_in * (2 * C_t * Real.sqrt (Real.log Q)) = C_t / 8 := by
          dsimp [δ_in]; field_simp [hsqrt_pos.ne']; ring
        linarith only [h1, h2]
      rw [show (δ_out * Real.log Q) * (8 * Real.pi * K_a ^ 2 * Real.log Q * ρ) =
          8 * Real.pi * K_a ^ 2 * (δ_out * ρ) * Real.log Q ^ 2 by ring]
      have h1 : 8 * Real.pi * K_a ^ 2 * (δ_out * ρ) * Real.log Q ^ 2 ≤ Real.pi * C_t * K_a ^ 2 * Real.log Q ^ 2 := by
        have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδρ (by positivity : 0 ≤ 8 * Real.pi * K_a ^ 2))
          (sq_nonneg (Real.log Q))
        linarith only [h]
      have h2 : Real.log Q ^ 2 ≤ (t₀ / Δ) * Real.log Q ^ 2 := le_mul_of_one_le_left (sq_nonneg _) ht0_div_ge1
      have h3 := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
        (by positivity : 0 ≤ 8 * C_col)
      have hnn : 0 ≤ 8 * Real.pi * C_t * K_a ^ 2 * C_col * ((t₀ / Δ) * Real.log Q ^ 2) := by positivity
      linarith only [h3, hnn]
    have hpart_δ : 8 * C_col * ((ρ / δ_out) * Real.log Q + ρ * Real.log Q) ≤
        16 * C_col * (Real.log Q * t₀ ^ 2) + (256 * C_t * C_col + 16 * C_col / c₁) * ((t₀ / Δ) * Real.log Q ^ 2) := by
      have hinv_δ : (ρ / δ_out) * Real.log Q ≤ (32 * C_t + 2 / c₁) * ((t₀ / Δ) * Real.log Q ^ 2) := by
        by_cases hmin : δ_in ≤ c₁ * Δ / Real.log Q
        · rw [show δ_out = δ_in from min_eq_left hmin]
          rw [show (ρ / δ_in) * Real.log Q = 16 * ρ * Real.sqrt (Real.log Q) * Real.log Q by
            dsimp [δ_in]; field_simp [hsqrt_pos.ne']]
          have h2 : 16 * ρ * Real.sqrt (Real.log Q) * Real.log Q ≤ 32 * C_t * Real.log Q ^ 2 := by
            have h := mul_le_mul_of_nonneg_right hρ_sqlog (by positivity : 0 ≤ 16 * Real.sqrt (Real.log Q) * Real.log Q)
            have hsq : Real.sqrt (Real.log Q) * Real.sqrt (Real.log Q) = Real.log Q := Real.mul_self_sqrt hlog_pos.le
            have hr : 2 * C_t * Real.sqrt (Real.log Q) * (16 * Real.sqrt (Real.log Q) * Real.log Q) =
                32 * C_t * (Real.sqrt (Real.log Q) * Real.sqrt (Real.log Q)) * Real.log Q := by ring
            rw [hr, hsq] at h
            linarith only [h, show ρ * (16 * Real.sqrt (Real.log Q) * Real.log Q) = 16 * ρ * Real.sqrt (Real.log Q) * Real.log Q by ring,
              show 32 * C_t * Real.log Q * Real.log Q = 32 * C_t * Real.log Q ^ 2 by ring]
          have h3 : Real.log Q ^ 2 ≤ (t₀ / Δ) * Real.log Q ^ 2 := le_mul_of_one_le_left (sq_nonneg _) ht0_div_ge1
          have h4 := h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 32 * C_t))
          have hnn : 0 ≤ (2 / c₁) * ((t₀ / Δ) * Real.log Q ^ 2) := by positivity
          linarith only [h4, hnn]
        · rw [show δ_out = c₁ * Δ / Real.log Q from min_eq_right (le_of_not_ge hmin)]
          have hc1_pos : 0 < c₁ := by dsimp [c₁]; positivity
          rw [show (ρ / (c₁ * Δ / Real.log Q)) * Real.log Q = (ρ / (c₁ * Δ)) * Real.log Q ^ 2 by
            field_simp [hc1_pos.ne', hΔ_pos.ne', hlog_pos.ne']]
          have h2 : ρ / (c₁ * Δ) ≤ (2 / c₁) * (t₀ / Δ) := by
            have h := div_le_div_of_nonneg_right hρ_le2t (by positivity : 0 ≤ c₁ * Δ)
            linarith only [h, show 2 * t₀ / (c₁ * Δ) = (2 / c₁) * (t₀ / Δ) by field_simp [hc1_pos.ne', hΔ_pos.ne']]
          have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (Real.log Q))
          have hnn : 0 ≤ 32 * C_t * ((t₀ / Δ) * Real.log Q ^ 2) := by positivity
          linarith only [h3, hnn]
      have h1 := mul_le_mul_of_nonneg_left (add_le_add hinv_δ hρ_log) (by positivity : 0 ≤ 8 * C_col)
      linarith only [h1, show 8 * C_col * ((32 * C_t + 2 / c₁) * (t₀ / Δ * Real.log Q ^ 2) + 2 * Real.log Q * t₀ ^ 2) =
        16 * C_col * (Real.log Q * t₀ ^ 2) + (256 * C_t * C_col + 16 * C_col / c₁) * ((t₀ / Δ) * Real.log Q ^ 2) by ring]
    have hMsplit : (Real.log Q / Q + δ_out * Real.log Q) * M_out =
        (Real.log Q / Q + δ_out * Real.log Q) * ((64 / (3 * Δ)) * Eb) +
        (Real.log Q / Q) * (8 * Real.pi * K_a ^ 2 * Real.log Q * ρ) +
        (δ_out * Real.log Q) * (8 * Real.pi * K_a ^ 2 * Real.log Q * ρ) := by dsimp [M_out]; ring
    rw [hMsplit]
    have hnn1 : 0 ≤ (128 * Real.pi * K_a ^ 2 * C_col + 16 * C_col) * ((t₀ / Δ) * Real.log Q ^ 2) := by positivity
    have hnn2 : 0 ≤ (16 * Real.pi * C_t * K_a ^ 2 * C_col + 256 * C_t * C_col + 16 * C_col / c₁) * (Real.log Q * t₀ ^ 2) := by positivity
    linarith only [hpart_Eb, hpart_ρ1, hpart_ρ2, hpart_δ, hnn1, hnn2]
  have hEin : 8 * (C_col * ((Real.log Q / Q + δ_in * Real.log Q) * M_in + (r₅ / δ_in) * Real.log Q + r₅ * Real.log Q)) ≤
      (24 * C_col * M_in_c + 256 * C_col) * (Real.log Q * t₀ ^ 2 + (t₀ / Δ) * Real.log Q ^ 2) := by
    have hamgm : r₅ * (Real.log Q * Real.sqrt (Real.log Q)) ≤ Real.log Q * t₀ ^ 2 + (t₀ / Δ) * Real.log Q ^ 2 := by
      have h1 : 2 * (t₀ * Real.sqrt (Real.log Q)) * Real.log Q ≤ (t₀ * Real.sqrt (Real.log Q)) ^ 2 + Real.log Q ^ 2 := by
        nlinarith only [sq_nonneg (t₀ * Real.sqrt (Real.log Q) - Real.log Q)]
      have h2 : (t₀ * Real.sqrt (Real.log Q)) ^ 2 = Real.log Q * t₀ ^ 2 := by rw [mul_pow, Real.sq_sqrt hlog_pos.le]; ring
      have h3 : r₅ * (Real.log Q * Real.sqrt (Real.log Q)) ≤ 2 * (t₀ * Real.sqrt (Real.log Q)) * Real.log Q := by
        have h := mul_le_mul_of_nonneg_right (hr5_le_ρ.trans hρ_le2t) (by positivity : 0 ≤ Real.log Q * Real.sqrt (Real.log Q))
        linarith only [h]
      have h4 : Real.log Q ^ 2 ≤ (t₀ / Δ) * Real.log Q ^ 2 := le_mul_of_one_le_left (sq_nonneg _) ht0_div_ge1
      linarith only [h1, h2, h3, h4]
    have hq_term : (Real.log Q / Q) * M_in ≤ M_in_c * (2 * Real.log Q * t₀ ^ 2) := by
      have hlq : Real.log Q ^ 2 / Q ≤ 1 := (div_le_one hQ_pos).mpr (log_sq_le_self hQ)
      rw [show (Real.log Q / Q) * M_in = M_in_c * (Real.log Q ^ 2 / Q) * r₅ by dsimp [M_in]; ring]
      have h1 : M_in_c * (Real.log Q ^ 2 / Q) * r₅ ≤ M_in_c * 1 * r₅ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlq (by positivity)) hr5_pos.le
      have h2 : r₅ ≤ 2 * Real.log Q * t₀ ^ 2 := by nlinarith only [hr5_le_ρ.trans hρ_le_t2, hlog_gt1, hr5_pos]
      linarith only [h1, mul_le_mul_of_nonneg_left h2 hMin_c.le]
    have hdi_term : (δ_in * Real.log Q) * M_in ≤ M_in_c * (Real.log Q * t₀ ^ 2 + (t₀ / Δ) * Real.log Q ^ 2) := by
      have hrew : (δ_in * Real.log Q) * M_in = (M_in_c / 16) * (r₅ * (Real.log Q * Real.sqrt (Real.log Q))) := by
        dsimp [δ_in, M_in]
        have hsq : Real.sqrt (Real.log Q) * Real.sqrt (Real.log Q) = Real.log Q := Real.mul_self_sqrt hlog_pos.le
        field_simp [hsqrt_pos.ne']; nlinarith only [hsq]
      rw [hrew]
      have h1 := mul_le_mul_of_nonneg_left hamgm (by positivity : 0 ≤ M_in_c / 16)
      have hnn : 0 ≤ M_in_c * (Real.log Q * t₀ ^ 2 + (t₀ / Δ) * Real.log Q ^ 2) := by positivity
      linarith only [h1, hnn]
    have hr5_di : (r₅ / δ_in) * Real.log Q ≤ 16 * (Real.log Q * t₀ ^ 2 + (t₀ / Δ) * Real.log Q ^ 2) := by
      rw [show (r₅ / δ_in) * Real.log Q = 16 * (r₅ * (Real.log Q * Real.sqrt (Real.log Q))) by
            dsimp [δ_in]; field_simp [hsqrt_pos.ne']]
      linarith only [hamgm]
    have hsum_in : (Real.log Q / Q + δ_in * Real.log Q) * M_in + (r₅ / δ_in) * Real.log Q + r₅ * Real.log Q ≤
        (3 * M_in_c + 32) * (Real.log Q * t₀ ^ 2 + (t₀ / Δ) * Real.log Q ^ 2) := by
      have hnn1 : 0 ≤ M_in_c * ((t₀ / Δ) * Real.log Q ^ 2) := by positivity
      have hnn2 : 0 ≤ (t₀ / Δ) * Real.log Q ^ 2 := by positivity
      have hnn3 : 0 ≤ Real.log Q * t₀ ^ 2 := by positivity
      have hsp : (Real.log Q / Q + δ_in * Real.log Q) * M_in = (Real.log Q / Q) * M_in + (δ_in * Real.log Q) * M_in := by ring
      linarith only [hsp, hq_term, hdi_term, hr5_di, hr5_log, hnn1, hnn2, hnn3]
    have hmul := mul_le_mul_of_nonneg_left hsum_in (by positivity : 0 ≤ 8 * C_col)
    linarith only [hmul, show 8 * C_col * ((3 * M_in_c + 32) * (Real.log Q * t₀ ^ 2 + (t₀ / Δ) * Real.log Q ^ 2)) =
      (24 * C_col * M_in_c + 256 * C_col) * (Real.log Q * t₀ ^ 2 + (t₀ / Δ) * Real.log Q ^ 2) by ring]
  linarith only [hEout, hEin]

/-- Region-by-region integral bound on `ball 0 ρ = D_in ∪ A_in ∪ A_out` for `P_glob`. -/
private lemma mi2_collar_regions_bound {Q t₀ b_avg C_a K_a C_lat r₅ r₃ ρ : ℝ}
    {ra1 ra2 : ℂ → ℝ} {P_in_fill P_out_fill P_glob : ℂ → ℂ} {v : ℂ} {k : ℤ}
    (hQ_pos : 0 < Q) (hlog_pos : 0 < Real.log Q) (hCa : 0 ≤ C_a) (hKa : 0 < K_a)
    (hr5_lo : 3 / 4 ≤ r₅) (hr5_lt_r3 : r₅ < r₃) (hr3_hi : r₃ ≤ ρ) (hρ_le2t : ρ ≤ 2 * t₀)
    (hra1_cd : ContDiff ℝ smTop ra1) (hra2_cd : ContDiff ℝ smTop ra2)
    (hPin_f_cd : ContDiff ℝ smTop P_in_fill) (hPout_f_cd : ContDiff ℝ smTop P_out_fill)
    (hPglob_cd : ContDiff ℝ smTop P_glob)
    (hA_diff : ∀ w ∈ Metric.closedBall (0 : ℂ) (2 * t₀),
      |ra1 w - aLatSym1 b_avg w| ≤ C_a * Real.sqrt (Real.log Q) ∧
      |ra2 w - aLatSym2 b_avg w| ≤ C_a * Real.sqrt (Real.log Q))
    (hsum_a : ∀ w : ℂ, r₅ ≤ ‖w‖ → ‖w‖ ≤ ρ →
      |aCol1 b_avg k w| + |ra1 w - aLatSym1 b_avg w| ≤ K_a * Real.sqrt (Real.log Q) ∧
      |aCol2 b_avg k w| + |ra2 w - aLatSym2 b_avg w| ≤ K_a * Real.sqrt (Real.log Q))
    (hv_disk : ∫ w in Metric.closedBall (0 : ℂ) r₅, latDens Q b_avg (w - v) ≤ C_lat * Real.log Q * r₅ ^ 2)
    (hPglob_Din : ∀ w ∈ Metric.ball (0 : ℂ) r₅, P_glob w = pLatSym Q b_avg v w)
    (hPglob_Ain : ∀ w, r₅ < ‖w‖ → ‖w‖ < r₃ → P_glob w = P_in_fill w * powUnit k w)
    (hPglob_Aout : ∀ w, r₃ < ‖w‖ → ‖w‖ < ρ → P_glob w = P_out_fill w * powUnit k w)
    (hPin_f1 : ∀ w, r₅ < ‖w‖ → ‖w‖ < r₃ → ‖P_in_fill w‖ ≤ 1)
    (hPout_f1 : ∀ w, r₃ < ‖w‖ → ‖w‖ < ρ → ‖P_out_fill w‖ ≤ 1) :
    let A_in : Set ℂ := {w : ℂ | r₅ < ‖w‖ ∧ ‖w‖ ≤ r₃}
    let A_out : Set ℂ := {w : ℂ | r₃ < ‖w‖ ∧ ‖w‖ ≤ ρ}
    ∫ w in Metric.ball (0 : ℂ) ρ, covDensH Q P_glob ra1 ra2 w ≤
      2 * (C_lat * Real.log Q * r₅ ^ 2) + 4 * C_a ^ 2 * Real.log Q * (Real.pi * r₅ ^ 2) +
      2 * (∫ w in A_in, pgDens Q P_in_fill w) + 2 * (∫ w in A_out, pgDens Q P_out_fill w) +
      4 * K_a ^ 2 * Real.log Q * ((volume A_in).toReal + (volume A_out).toReal) := by
  intro A_in A_out
  let D_in : Set ℂ := Metric.ball (0 : ℂ) r₅
  have hr5_pos : 0 < r₅ := by linarith only [hr5_lo]
  have hr5_le_ρ : r₅ ≤ ρ := hr5_lt_r3.le.trans hr3_hi
  have hr3_lo : 3 / 4 ≤ r₃ := by linarith only [hr5_lo, hr5_lt_r3]
  have hMa_nn : 0 ≤ K_a * Real.sqrt (Real.log Q) := by positivity
  have hMa_sq : 4 * (K_a * Real.sqrt (Real.log Q)) ^ 2 = 4 * K_a ^ 2 * Real.log Q := by
    rw [mul_pow, Real.sq_sqrt hlog_pos.le]; ring
  have hmeas_ann : ∀ r₁ r₂ : ℝ, MeasurableSet {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ ≤ r₂} := fun r₁ r₂ =>
    (measurableSet_lt measurable_const continuous_norm.measurable).inter
      (measurableSet_le continuous_norm.measurable measurable_const)
  have hreg1 : ∫ w in D_in, covDensH Q P_glob ra1 ra2 w ≤
      2 * (C_lat * Real.log Q * r₅ ^ 2) + 4 * C_a ^ 2 * Real.log Q * (Real.pi * r₅ ^ 2) := by
    have hsub_c : D_in ⊆ Metric.closedBall (0 : ℂ) r₅ := Metric.ball_subset_closedBall
    have hdom_i : IntegrableOn (fun w : ℂ => 2 * latDens Q b_avg (w - v) + 4 * C_a ^ 2 * Real.log Q) D_in :=
      ((((cont_latDens hQ_pos).comp (continuous_id.sub continuous_const)).const_mul 2).add continuous_const
        |>.continuousOn.integrableOn_compact (isCompact_closedBall 0 r₅)).mono_set hsub_c
    have hmono := setIntegral_mono_on
      (((cont_covDensH (Q := Q) hPglob_cd hra1_cd hra2_cd).continuousOn.integrableOn_compact (isCompact_closedBall 0 r₅)).mono_set hsub_c)
      hdom_i Metric.isOpen_ball.measurableSet fun w hw => by
        have hev : P_glob =ᶠ[𝓝 w] pLatSym Q b_avg v := Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hw) hPglob_Din
        have htx : Tendsto (fun s : ℝ => w + (s : ℂ)) (𝓝 0) (𝓝 w) := by
          have hc : ContinuousAt (fun s : ℝ => w + (s : ℂ)) 0 := (continuous_const.add Complex.continuous_ofReal).continuousAt
          simpa only [Complex.ofReal_zero, add_zero] using hc.tendsto
        have hty : Tendsto (fun s : ℝ => w + Complex.I * (s : ℂ)) (𝓝 0) (𝓝 w) := by
          have hc : ContinuousAt (fun s : ℝ => w + Complex.I * (s : ℂ)) 0 :=
            (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousAt
          simpa only [Complex.ofReal_zero, mul_zero, add_zero] using hc.tendsto
        have hceq : covDens Q P_glob ra1 ra2 w = covDens Q (pLatSym Q b_avg v) ra1 ra2 w := by
          dsimp only [covDens, covX, covY]
          rw [(show (fun s : ℝ => P_glob (w + (s : ℂ))) =ᶠ[𝓝 (0 : ℝ)] fun s => pLatSym Q b_avg v (w + (s : ℂ)) from htx.eventually hev).deriv_eq,
              (show (fun s : ℝ => P_glob (w + Complex.I * (s : ℂ))) =ᶠ[𝓝 (0 : ℝ)] fun s => pLatSym Q b_avg v (w + Complex.I * (s : ℂ)) from hty.eventually hev).deriv_eq,
              hev.self_of_nhds]
        have hwn : ‖w‖ ≤ 2 * t₀ := ((show ‖w‖ < r₅ by simpa [D_in, Metric.mem_ball] using hw).le.trans hr5_le_ρ).trans hρ_le2t
        obtain ⟨hd1, hd2⟩ := hA_diff w (by simpa [Metric.mem_closedBall] using hwn)
        have hle := covDens_change_A_le (Q := Q) (M := C_a * Real.sqrt (Real.log Q))
          (P := pLatSym Q b_avg v) (A1 := ra1) (A2 := ra2) (B1 := aLatSym1 b_avg) (B2 := aLatSym2 b_avg)
          (by rw [pLatSym_norm]; exact pLat_norm_le_one hQ_pos v w) (by positivity) hd1 hd2
        have hcov_lat : covDens Q (pLatSym Q b_avg v) (aLatSym1 b_avg) (aLatSym2 b_avg) w = latDens Q b_avg (w - v) :=
          pLatSym_cov_energy hQ_pos v w
        rw [hcov_lat, mul_pow, Real.sq_sqrt hlog_pos.le] at hle
        exact (covDensH_le_covDens Q P_glob ra1 ra2 w).trans (by rw [hceq]; linarith only [hle])
    have hi1 : IntegrableOn (fun w => 2 * latDens Q b_avg (w - v)) D_in :=
      ((((cont_latDens hQ_pos).comp (continuous_id.sub continuous_const)).const_mul 2).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 r₅)).mono_set hsub_c
    have hi2 : IntegrableOn (fun _ : ℂ => 4 * C_a ^ 2 * Real.log Q) D_in :=
      integrableOn_const ((measure_mono hsub_c).trans_lt measure_closedBall_lt_top).ne
    rw [integral_add hi1 hi2, integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real] at hmono
    have hvol_D : (volume D_in).toReal = Real.pi * r₅ ^ 2 := by
      dsimp [D_in]; rw [Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal hr5_pos.le, ENNReal.coe_toReal]
      change r₅ ^ 2 * Real.pi = Real.pi * r₅ ^ 2; ring
    rw [hvol_D] at hmono
    have hlat_le : ∫ w in D_in, latDens Q b_avg (w - v) ≤ C_lat * Real.log Q * r₅ ^ 2 :=
      (setIntegral_mono_set (((cont_latDens hQ_pos).comp (continuous_id.sub continuous_const)).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 r₅)) (Eventually.of_forall fun _ => latDens_nonneg _ _ _)
        (Eventually.of_forall hsub_c)).trans hv_disk
    linarith only [hmono, hlat_le, show 4 * C_a ^ 2 * Real.log Q * (Real.pi * r₅ ^ 2) =
      (Real.pi * r₅ ^ 2) * (4 * C_a ^ 2 * Real.log Q) by ring]
  have hreg2 : ∫ w in A_in, covDensH Q P_glob ra1 ra2 w ≤
      2 * (∫ w in A_in, pgDens Q P_in_fill w) + 4 * K_a ^ 2 * Real.log Q * (volume A_in).toReal := by
    let A_ino : Set ℂ := {w : ℂ | r₅ < ‖w‖ ∧ ‖w‖ < r₃}
    have hopen : IsOpen A_ino := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    have hsub_c : A_in ⊆ Metric.closedBall (0 : ℂ) r₃ := fun w hw => by simpa [Metric.mem_closedBall] using hw.2
    have hsub_o : A_ino ⊆ Metric.closedBall (0 : ℂ) r₃ := fun w hw => by simpa [Metric.mem_closedBall] using hw.2.le
    have hae : (A_ino : Set ℂ) =ᵐ[volume] A_in := by
      have hsub : A_ino ⊆ A_in := fun w hw => ⟨hw.1, hw.2.le⟩
      have hd : A_in \ A_ino ⊆ Metric.sphere (0 : ℂ) r₃ := fun w hw => by
        simpa [Metric.mem_sphere] using le_antisymm hw.1.2 (not_lt.mp fun h => hw.2 ⟨hw.1.1, h⟩)
      exact MeasureTheory.ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty],
        measure_mono_null hd (MeasureTheory.Measure.addHaar_sphere volume 0 r₃)⟩
    have hdom_i : IntegrableOn (fun w : ℂ => 2 * pgDens Q P_in_fill w + 4 * K_a ^ 2 * Real.log Q) A_ino :=
      ((((cont_pgDens hPin_f_cd).const_mul 2).add continuous_const).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 r₃)).mono_set hsub_o
    have hmono := setIntegral_mono_on
      (((cont_covDensH (Q := Q) hPglob_cd hra1_cd hra2_cd).continuousOn.integrableOn_compact (isCompact_closedBall 0 r₃)).mono_set hsub_o)
      hdom_i hopen.measurableSet fun w hw => by
        have hev_p : P_glob =ᶠ[𝓝 w] fun z => P_in_fill z * powUnit k z :=
          Filter.eventually_of_mem (hopen.mem_nhds hw) fun z hz => hPglob_Ain z hz.1 hz.2
        have htx : Tendsto (fun s : ℝ => w + (s : ℂ)) (𝓝 0) (𝓝 w) := by
          have hc : ContinuousAt (fun s : ℝ => w + (s : ℂ)) 0 := (continuous_const.add Complex.continuous_ofReal).continuousAt
          simpa only [Complex.ofReal_zero, add_zero] using hc.tendsto
        have hty : Tendsto (fun s : ℝ => w + Complex.I * (s : ℂ)) (𝓝 0) (𝓝 w) := by
          have hc : ContinuousAt (fun s : ℝ => w + Complex.I * (s : ℂ)) 0 :=
            (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousAt
          simpa only [Complex.ofReal_zero, mul_zero, add_zero] using hc.tendsto
        have hceq : covDens Q P_glob ra1 ra2 w = covDens Q (fun z => P_in_fill z * powUnit k z) ra1 ra2 w := by
          dsimp only [covDens, covX, covY]
          rw [(show (fun s : ℝ => P_glob (w + (s : ℂ))) =ᶠ[𝓝 (0 : ℝ)] fun s => P_in_fill (w + (s : ℂ)) * powUnit k (w + (s : ℂ)) from htx.eventually hev_p).deriv_eq,
              (show (fun s : ℝ => P_glob (w + Complex.I * (s : ℂ))) =ᶠ[𝓝 (0 : ℝ)] fun s => P_in_fill (w + Complex.I * (s : ℂ)) * powUnit k (w + Complex.I * (s : ℂ)) from hty.eventually hev_p).deriv_eq,
              hev_p.self_of_nhds]
        obtain ⟨hm1, hm2⟩ := hsum_a w hw.1.le (hw.2.le.trans hr3_hi)
        have hle := covDens_mul_powUnit_le_pgDens (b := b_avg) (Q := Q) k hPin_f_cd (by linarith only [hr5_lo, hw.1])
          (hPin_f1 w hw.1 hw.2) hMa_nn hm1 hm2
        rw [hMa_sq] at hle
        exact (covDensH_le_covDens Q P_glob ra1 ra2 w).trans (hceq ▸ hle)
    simp_rw [setIntegral_congr_set hae] at hmono
    have hi1 : IntegrableOn (fun w => 2 * pgDens Q P_in_fill w) A_in :=
      (((cont_pgDens hPin_f_cd).const_mul 2).continuousOn.integrableOn_compact (isCompact_closedBall 0 r₃)).mono_set hsub_c
    have hi2 : IntegrableOn (fun _ : ℂ => 4 * K_a ^ 2 * Real.log Q) A_in :=
      integrableOn_const ((measure_mono hsub_c).trans_lt measure_closedBall_lt_top).ne
    rw [integral_add hi1 hi2, integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real] at hmono
    linarith only [hmono, show (volume A_in).toReal * (4 * K_a ^ 2 * Real.log Q) =
      4 * K_a ^ 2 * Real.log Q * (volume A_in).toReal by ring]
  have hreg3 : ∫ w in A_out, covDensH Q P_glob ra1 ra2 w ≤
      2 * (∫ w in A_out, pgDens Q P_out_fill w) + 4 * K_a ^ 2 * Real.log Q * (volume A_out).toReal := by
    let A_outo : Set ℂ := {w : ℂ | r₃ < ‖w‖ ∧ ‖w‖ < ρ}
    have hopen : IsOpen A_outo := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    have hsub_c : A_out ⊆ Metric.closedBall (0 : ℂ) ρ := fun w hw => by simpa [Metric.mem_closedBall] using hw.2
    have hsub_o : A_outo ⊆ Metric.closedBall (0 : ℂ) ρ := fun w hw => by simpa [Metric.mem_closedBall] using hw.2.le
    have hae : (A_outo : Set ℂ) =ᵐ[volume] A_out := by
      have hsub : A_outo ⊆ A_out := fun w hw => ⟨hw.1, hw.2.le⟩
      have hd : A_out \ A_outo ⊆ Metric.sphere (0 : ℂ) ρ := fun w hw => by
        simpa [Metric.mem_sphere] using le_antisymm hw.1.2 (not_lt.mp fun h => hw.2 ⟨hw.1.1, h⟩)
      exact MeasureTheory.ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty],
        measure_mono_null hd (MeasureTheory.Measure.addHaar_sphere volume 0 ρ)⟩
    have hdom_i : IntegrableOn (fun w : ℂ => 2 * pgDens Q P_out_fill w + 4 * K_a ^ 2 * Real.log Q) A_outo :=
      ((((cont_pgDens hPout_f_cd).const_mul 2).add continuous_const).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 ρ)).mono_set hsub_o
    have hmono := setIntegral_mono_on
      (((cont_covDensH (Q := Q) hPglob_cd hra1_cd hra2_cd).continuousOn.integrableOn_compact (isCompact_closedBall 0 ρ)).mono_set hsub_o)
      hdom_i hopen.measurableSet fun w hw => by
        have hev_p : P_glob =ᶠ[𝓝 w] fun z => P_out_fill z * powUnit k z :=
          Filter.eventually_of_mem (hopen.mem_nhds hw) fun z hz => hPglob_Aout z hz.1 hz.2
        have htx : Tendsto (fun s : ℝ => w + (s : ℂ)) (𝓝 0) (𝓝 w) := by
          have hc : ContinuousAt (fun s : ℝ => w + (s : ℂ)) 0 := (continuous_const.add Complex.continuous_ofReal).continuousAt
          simpa only [Complex.ofReal_zero, add_zero] using hc.tendsto
        have hty : Tendsto (fun s : ℝ => w + Complex.I * (s : ℂ)) (𝓝 0) (𝓝 w) := by
          have hc : ContinuousAt (fun s : ℝ => w + Complex.I * (s : ℂ)) 0 :=
            (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousAt
          simpa only [Complex.ofReal_zero, mul_zero, add_zero] using hc.tendsto
        have hceq : covDens Q P_glob ra1 ra2 w = covDens Q (fun z => P_out_fill z * powUnit k z) ra1 ra2 w := by
          dsimp only [covDens, covX, covY]
          rw [(show (fun s : ℝ => P_glob (w + (s : ℂ))) =ᶠ[𝓝 (0 : ℝ)] fun s => P_out_fill (w + (s : ℂ)) * powUnit k (w + (s : ℂ)) from htx.eventually hev_p).deriv_eq,
              (show (fun s : ℝ => P_glob (w + Complex.I * (s : ℂ))) =ᶠ[𝓝 (0 : ℝ)] fun s => P_out_fill (w + Complex.I * (s : ℂ)) * powUnit k (w + Complex.I * (s : ℂ)) from hty.eventually hev_p).deriv_eq,
              hev_p.self_of_nhds]
        obtain ⟨hm1, hm2⟩ := hsum_a w (hr5_lt_r3.le.trans hw.1.le) hw.2.le
        have hle := covDens_mul_powUnit_le_pgDens (b := b_avg) (Q := Q) k hPout_f_cd (by linarith only [hr3_lo, hw.1])
          (hPout_f1 w hw.1 hw.2) hMa_nn hm1 hm2
        rw [hMa_sq] at hle
        exact (covDensH_le_covDens Q P_glob ra1 ra2 w).trans (hceq ▸ hle)
    simp_rw [setIntegral_congr_set hae] at hmono
    have hi1 : IntegrableOn (fun w => 2 * pgDens Q P_out_fill w) A_out :=
      (((cont_pgDens hPout_f_cd).const_mul 2).continuousOn.integrableOn_compact (isCompact_closedBall 0 ρ)).mono_set hsub_c
    have hi2 : IntegrableOn (fun _ : ℂ => 4 * K_a ^ 2 * Real.log Q) A_out :=
      integrableOn_const ((measure_mono hsub_c).trans_lt measure_closedBall_lt_top).ne
    rw [integral_add hi1 hi2, integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real] at hmono
    linarith only [hmono, show (volume A_out).toReal * (4 * K_a ^ 2 * Real.log Q) =
      4 * K_a ^ 2 * Real.log Q * (volume A_out).toReal by ring]
  have hsplit_glob : ∫ w in Metric.ball (0 : ℂ) ρ, covDensH Q P_glob ra1 ra2 w =
      (∫ w in D_in, covDensH Q P_glob ra1 ra2 w) +
      (∫ w in A_in, covDensH Q P_glob ra1 ra2 w) +
      (∫ w in A_out, covDensH Q P_glob ra1 ra2 w) := by
    have hae_ρ : (Metric.ball (0 : ℂ) ρ : Set ℂ) =ᵐ[volume] Metric.closedBall (0 : ℂ) ρ := by
      have hd : Metric.closedBall (0 : ℂ) ρ \ Metric.ball (0 : ℂ) ρ ⊆ Metric.sphere (0 : ℂ) ρ := fun w hw => by
        have h1 : ‖w‖ ≤ ρ := by simpa [Metric.mem_closedBall] using hw.1
        have h2 : ¬‖w‖ < ρ := by simpa [Metric.mem_ball] using hw.2
        simpa [Metric.mem_sphere] using le_antisymm h1 (not_lt.mp h2)
      exact MeasureTheory.ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr Metric.ball_subset_closedBall, measure_empty],
        measure_mono_null hd (MeasureTheory.Measure.addHaar_sphere volume 0 ρ)⟩
    have hae_r5 : (D_in : Set ℂ) =ᵐ[volume] Metric.closedBall (0 : ℂ) r₅ := by
      have hd : Metric.closedBall (0 : ℂ) r₅ \ D_in ⊆ Metric.sphere (0 : ℂ) r₅ := fun w hw => by
        have h1 : ‖w‖ ≤ r₅ := by simpa [Metric.mem_closedBall] using hw.1
        have h2 : ¬‖w‖ < r₅ := by simpa [D_in, Metric.mem_ball] using hw.2
        simpa [Metric.mem_sphere] using le_antisymm h1 (not_lt.mp h2)
      exact MeasureTheory.ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr Metric.ball_subset_closedBall, measure_empty],
        measure_mono_null hd (MeasureTheory.Measure.addHaar_sphere volume 0 r₅)⟩
    have hunion : Metric.closedBall (0 : ℂ) ρ = Metric.closedBall (0 : ℂ) r₅ ∪ A_in ∪ A_out := by
      ext w; simp only [A_in, A_out, Set.mem_union, Metric.mem_closedBall, dist_zero_right, Set.mem_ofPred_eq]
      constructor
      · intro hw; by_cases h1 : r₃ < ‖w‖
        · exact Or.inr ⟨h1, hw⟩
        · by_cases h2 : r₅ < ‖w‖
          · exact Or.inl (Or.inr ⟨h2, not_lt.mp h1⟩)
          · exact Or.inl (Or.inl (not_lt.mp h2))
      · rintro ((h1 | ⟨_, h2⟩) | ⟨_, h3⟩)
        · exact h1.trans hr5_le_ρ
        · exact h2.trans hr3_hi
        · exact h3
    have hd1 : Disjoint (Metric.closedBall (0 : ℂ) r₅) A_in := Set.disjoint_left.mpr fun w h1 h2 => by
      have h1' : ‖w‖ ≤ r₅ := by simpa [Metric.mem_closedBall] using h1
      linarith only [h1', h2.1]
    have hd2 : Disjoint (Metric.closedBall (0 : ℂ) r₅ ∪ A_in) A_out := Set.disjoint_left.mpr fun w h12 h3 => by
      rcases h12 with h1 | h2
      · have h1' : ‖w‖ ≤ r₅ := by simpa [Metric.mem_closedBall] using h1
        linarith only [h1', hr5_lt_r3, h3.1]
      · linarith only [h2.2, h3.1]
    have hI : IntegrableOn (covDensH Q P_glob ra1 ra2) (Metric.closedBall (0 : ℂ) ρ) :=
      (cont_covDensH (Q := Q) hPglob_cd hra1_cd hra2_cd).continuousOn.integrableOn_compact (isCompact_closedBall 0 ρ)
    rw [setIntegral_congr_set hae_ρ, setIntegral_congr_set hae_r5, hunion,
        setIntegral_union hd2 (hmeas_ann r₃ ρ)
          ((hI.mono_set (Metric.closedBall_subset_closedBall hr5_le_ρ)).union (hI.mono_set fun w hw => by simpa [Metric.mem_closedBall] using hw.2.trans hr3_hi))
          (hI.mono_set fun w hw => by simpa [Metric.mem_closedBall] using hw.2),
        setIntegral_union hd1 (hmeas_ann r₅ r₃)
          (hI.mono_set (Metric.closedBall_subset_closedBall hr5_le_ρ))
          (hI.mono_set fun w hw => by simpa [Metric.mem_closedBall] using hw.2.trans hr3_hi)]
  rw [hsplit_glob]; linarith only [hreg1, hreg2, hreg3]

/-- Single contraction step at unit magnetic scale with unchanged magnetic potential `radA Bs`. -/
lemma mi2_single_step {C_r C_t C_a : ℝ} (hCr_pos : 0 < C_r) (hCr : ∀ u, |deriv ramp u| ≤ C_r)
    (hCt : 1 ≤ C_t) (hCa : 1 ≤ C_a) :
    ∃ C₁ C_add : ℝ, 16 ≤ C₁ ∧ 0 < C_add ∧
      ∀ {Q t₀ a b b_avg : ℝ} {Bs : ℂ → ℝ} {Pg : ℂ → ℂ},
        256 ≤ Q → 1 ≤ t₀ → t₀ ≤ C_t * Real.sqrt (Real.log Q) →
        t₀ ≤ a → a < b → b ≤ 2 * t₀ → C₁ * Real.log Q / Q ≤ b - a →
        ContDiff ℝ smTop Bs → ContDiff ℝ smTop Pg →
        1 / 2 ≤ b_avg → b_avg ≤ 2 →
        (∀ w ∈ Metric.closedBall (0 : ℂ) (2 * t₀),
          |radA1 Bs w - aLatSym1 b_avg w| ≤ C_a * Real.sqrt (Real.log Q) ∧
          |radA2 Bs w - aLatSym2 b_avg w| ≤ C_a * Real.sqrt (Real.log Q)) →
        (∀ w ∈ Metric.closedBall (0 : ℂ) (2 * t₀), ‖Pg w‖ ≤ 1) →
        (∀ (ρ : ℝ) (P_c : ℂ → ℂ),
          a ≤ ρ → ρ ≤ b → ContDiff ℝ smTop P_c →
          (∀ w, ρ ≤ ‖w‖ → P_c w = Pg w) →
          ∫ w in Metric.ball (0 : ℂ) ρ, covDensH Q Pg (radA1 Bs) (radA2 Bs) w ≤
            ∫ w in Metric.ball (0 : ℂ) ρ, covDensH Q P_c (radA1 Bs) (radA2 Bs) w) →
        ∫ w in Metric.closedBall (0 : ℂ) a, covDens Q Pg (radA1 Bs) (radA2 Bs) w ≤
          (2 : ℝ)⁻¹ ^ 8 * (∫ w in Metric.closedBall (0 : ℂ) b, covDens Q Pg (radA1 Bs) (radA2 Bs) w) +
          C_add * (Real.log Q * t₀ ^ 2 + (t₀ / (b - a)) * Real.log Q ^ 2) := by
  obtain ⟨C_col, hCcol_ge1, hcollar⟩ := collarP_energy_bound hCr_pos hCr
  obtain ⟨C_lat, hClat_pos, hlat_shift⟩ := exists_good_lattice_shift_collar
  let C₁ : ℝ := 2 ^ 18 * C_col
  let c₁ : ℝ := 1 / (2 ^ 18 * C_col)
  let K_a : ℝ := 5 + C_a
  let M_in_c : ℝ := 2 * C_lat + 200 * Real.pi
  let C_add : ℝ :=
    32 * C_lat + 64 * Real.pi * C_a ^ 2 + 32 * Real.pi * C_t * K_a ^ 2 +
    128 * Real.pi * K_a ^ 2 * C_col + 16 * Real.pi * C_t * K_a ^ 2 * C_col +
    256 * C_t * C_col + 16 * C_col / c₁ + 24 * C_col * M_in_c + 272 * C_col
  have hKa_pos : 0 < K_a := by dsimp [K_a]; linarith only [hCa]
  refine ⟨C₁, C_add, by dsimp [C₁]; linarith only [hCcol_ge1], by positivity, ?_⟩
  intro Q t₀ a b b_avg Bs Pg hQ ht₀ ht₀_hi ha hab hb hΔ hBs_cd hPg_cd hb1 hb2 hA_diff hPg1 hmin_res
  have hQ_pos : 0 < Q := by linarith only [hQ]
  have hQ16 : 16 ≤ Q := by linarith only [hQ]
  have hQ4 : 4 ≤ Q := by linarith only [hQ]
  have hlog2 : 2 < Real.log Q := by
    have h1 : Real.exp 2 < 256 := by
      have : Real.exp 1 < 3 := by linarith only [Real.exp_one_lt_d9]
      rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]; nlinarith only [this, Real.exp_pos 1]
    exact (Real.log_exp 2) ▸ Real.log_lt_log (Real.exp_pos 2) (h1.trans_le hQ)
  have hlog_gt1 : 1 < Real.log Q := by linarith only [hlog2]
  have hlog_pos : 0 < Real.log Q := by linarith only [hlog_gt1]
  have hsqrt_gt1 : 1 < Real.sqrt (Real.log Q) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]; exact Real.sqrt_lt_sqrt zero_le_one hlog_gt1
  have hsqrt_pos : 0 < Real.sqrt (Real.log Q) := by linarith only [hsqrt_gt1]
  have h1Q : 1 / Q ≤ 1 / 256 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hQ
  have h1Q_pos : (0 : ℝ) < 1 / Q := by positivity
  have h2Q_eq : 2 / Q = 2 * (1 / Q) := by ring
  set Δ := b - a
  have hΔ_pos : 0 < Δ := sub_pos.mpr hab
  have hΔ_le : Δ ≤ t₀ := by dsimp [Δ]; linarith only [ha, hb]
  have h16Q : 16 / Q ≤ Δ := by
    have h1 : 16 ≤ C₁ * Real.log Q := by nlinarith only [hCcol_ge1, hlog_gt1, show C₁ = 2 ^ 18 * C_col from rfl]
    exact (div_le_div_of_nonneg_right h1 hQ_pos.le).trans hΔ
  let ra1 := radA1 Bs; let ra2 := radA2 Bs
  have hra1_cd : ContDiff ℝ smTop ra1 := contDiff_radA1 hBs_cd
  have hra2_cd : ContDiff ℝ smTop ra2 := contDiff_radA2 hBs_cd
  let cdens := covDens Q Pg ra1 ra2
  have hcd_c : Continuous cdens := cont_covDens hPg_cd hra1_cd hra2_cd
  let E : ℝ → ℝ := fun r => ∫ w in Metric.closedBall (0 : ℂ) r, cdens w
  have hE_nn : ∀ r, 0 ≤ E r := fun r => setIntegral_nonneg measurableSet_closedBall fun _ _ => covDens_nonneg _ _ _ _ _
  -- Step 1: pick good radius `ρ ∈ [a + 5Δ/8, b]` via `mq3_exists_good_radius`!
  have hpol_c : Continuous (fun p : ℝ × ℝ => Complex.polarCoord.symm p) := by
    have heq : (fun p : ℝ × ℝ => Complex.polarCoord.symm p) =
        fun p => (p.1 : ℂ) * ((Real.cos p.2 : ℂ) + (Real.sin p.2 : ℂ) * Complex.I) :=
      funext fun p => Complex.polarCoord_symm_apply p
    rw [heq]; fun_prop
  let g_cov : ℝ → ℝ := fun s => s * ∫ θ in (-Real.pi)..Real.pi, cdens (Complex.polarCoord.symm (s, θ))
  have hg_c : Continuous g_cov := continuous_id.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun s θ => cdens (Complex.polarCoord.symm (s, θ))) (hcd_c.comp hpol_c) (-Real.pi) Real.pi)
  have hg_nn : ∀ s, 0 ≤ s → 0 ≤ g_cov s := fun s hs =>
    mul_nonneg hs (intervalIntegral.integral_nonneg (by linarith only [Real.pi_pos]) fun _ _ => covDens_nonneg _ _ _ _ _)
  let g_cov_pos : ℝ → ℝ := fun s => max 0 (g_cov s)
  have hg_pos_c : Continuous g_cov_pos := continuous_const.max hg_c
  obtain ⟨ρ, hρ_mem, hρ_sl, hρ_col⟩ := mq3_exists_good_radius hQ_pos h16Q hg_pos_c (fun _ => le_max_left _ _)
  have hρ_ge_a : a ≤ ρ := by linarith only [hρ_mem.1, hΔ_pos]
  have hρ_le_b : ρ ≤ b := hρ_mem.2
  have hρ_ge1 : 1 ≤ ρ := by linarith only [ht₀, ha, hρ_ge_a]
  have hρ_le2t : ρ ≤ 2 * t₀ := hρ_le_b.trans hb
  have hρ_pos : 0 < ρ := by linarith only [hρ_ge1]
  have hI_eb : ∫ s in (a + Δ / 2)..b, g_cov_pos s ≤ E b := by
    have hlo : 0 ≤ a + Δ / 2 := by linarith only [ht₀, ha, hΔ_pos]
    have hle : a + Δ / 2 ≤ b := by dsimp [Δ]; linarith only [hΔ_pos]
    have hcongr : ∫ s in (a + Δ / 2)..b, g_cov_pos s = ∫ s in (a + Δ / 2)..b, g_cov s :=
      intervalIntegral.integral_congr fun s hs => by
        rw [Set.uIcc_of_le hle] at hs; exact max_eq_right (hg_nn s (hlo.trans hs.1))
    rw [hcongr, ← mq3_polar_annulus hlo hle hcd_c]
    exact setIntegral_mono_set (hcd_c.continuousOn.integrableOn_compact (isCompact_closedBall 0 b))
      (Eventually.of_forall fun _ => covDens_nonneg _ _ _ _ _)
      (Eventually.of_forall fun w hw => by simpa [Metric.mem_closedBall] using hw.2)
  have hρ_sl' : ρ * ∫ θ in (-Real.pi)..Real.pi, cdens (Complex.polarCoord.symm (ρ, θ)) ≤ (16 / (3 * Δ)) * E b := by
    rw [← show g_cov_pos ρ = ρ * ∫ θ in (-Real.pi)..Real.pi, cdens (Complex.polarCoord.symm (ρ, θ)) from
      max_eq_right (hg_nn ρ hρ_pos.le)]
    exact hρ_sl.trans (mul_le_mul_of_nonneg_left hI_eb (by positivity))
  have hρ_col' : ρ * ∫ s in (ρ - 1 / Q)..ρ, ∫ θ in (-Real.pi)..Real.pi, cdens (Complex.polarCoord.symm (s, θ)) ≤
      (32 / (3 * Δ * Q)) * E b := by
    have hlo : ρ / 2 ≤ ρ - 1 / Q := by linarith only [hρ_ge1, h1Q]
    have hle : ρ - 1 / Q ≤ ρ := by linarith only [h1Q_pos]
    have h1 : (ρ / 2) * ∫ s in (ρ - 1 / Q)..ρ, ∫ θ in (-Real.pi)..Real.pi, cdens (Complex.polarCoord.symm (s, θ)) ≤
        ∫ s in (ρ - 1 / Q)..ρ, g_cov_pos s := by
      rw [← intervalIntegral.integral_const_mul]
      have hfc : Continuous (fun s => ∫ θ in (-Real.pi)..Real.pi, cdens (Complex.polarCoord.symm (s, θ))) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun s θ => cdens (Complex.polarCoord.symm (s, θ))) (hcd_c.comp hpol_c) (-Real.pi) Real.pi
      exact intervalIntegral.integral_mono_on hle ((continuous_const.mul hfc).intervalIntegrable _ _)
        (hg_pos_c.intervalIntegrable _ _) fun s hs => by
          have hs_nn : 0 ≤ s := by linarith only [hlo, hs.1, hρ_pos]
          rw [show g_cov_pos s = g_cov s from max_eq_right (hg_nn s hs_nn)]
          exact mul_le_mul_of_nonneg_right (hlo.trans hs.1)
            (intervalIntegral.integral_nonneg (by linarith only [Real.pi_pos]) fun _ _ => covDens_nonneg _ _ _ _ _)
    have h2 : ∫ s in (ρ - 1 / Q)..ρ, g_cov_pos s ≤ (16 / (3 * Δ * Q)) * E b :=
      hρ_col.trans (mul_le_mul_of_nonneg_left hI_eb (by positivity))
    linarith only [h1, h2, show 2 * ((16 / (3 * Δ * Q)) * E b) = (32 / (3 * Δ * Q)) * E b by ring]
  -- Step 2: collar geometry.
  let δ_in : ℝ := 1 / (16 * Real.sqrt (Real.log Q))
  have hδi_pos : 0 < δ_in := by positivity
  have hδi_le : δ_in ≤ 1 / 16 := by
    dsimp [δ_in]; rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 16)]; linarith only [hsqrt_gt1]
  let δ_out : ℝ := min δ_in (c₁ * Δ / Real.log Q)
  have hδo_pos : 0 < δ_out := lt_min hδi_pos (by positivity)
  have hδo_le_di : δ_out ≤ δ_in := min_le_left _ _
  have hδo_le : δ_out ≤ 1 / 16 := hδo_le_di.trans hδi_le
  let r₃ : ℝ := ρ - 2 / Q - δ_out
  have hr3_lo : 7 / 8 ≤ r₃ := by dsimp [r₃]; linarith only [hρ_ge1, h1Q, h2Q_eq, hδo_le]
  have hr3_hi : r₃ ≤ ρ := by dsimp [r₃]; linarith only [h1Q_pos, h2Q_eq, hδo_pos]
  let k : ℤ := ⌊b_avg * r₃ ^ 2 / 2⌋
  let r₅ : ℝ := r₃ - 2 / Q - δ_in
  have hr5_lo : 3 / 4 ≤ r₅ := by dsimp [r₅]; linarith only [hr3_lo, h1Q, h2Q_eq, hδi_le]
  have hr5_lt_r3 : r₅ < r₃ := by dsimp [r₅]; linarith only [h1Q_pos, h2Q_eq, hδi_pos]
  have hr5_le_ρ : r₅ ≤ ρ := hr5_lt_r3.le.trans hr3_hi
  have hr5_pos : 0 < r₅ := by linarith only [hr5_lo]
  have hr3_eq_r5 : r₅ + 2 / Q + δ_in = r₃ := by dsimp [r₅]; ring
  have haCol_col : ∀ w : ℂ, r₅ ≤ ‖w‖ → ‖w‖ ≤ ρ → |aCol1 b_avg k w| ≤ 5 ∧ |aCol2 b_avg k w| ≤ 5 := fun w hw1 hw2 =>
    aCol_bound hb1 hb2 (by linarith only [hr3_lo]) (by linarith only [hr5_lo, hw1])
      (abs_le.mpr ⟨by dsimp [r₅] at hw1; linarith only [hw1, h1Q, h2Q_eq, hδi_le],
                   by dsimp [r₃]; linarith only [hw2, h1Q, h2Q_eq, hδo_le]⟩)
  let M_a : ℝ := K_a * Real.sqrt (Real.log Q)
  have hMa_nn : 0 ≤ M_a := by positivity
  have hMa_sq : 4 * M_a ^ 2 = 4 * K_a ^ 2 * Real.log Q := by
    dsimp [M_a]; rw [mul_pow, Real.sq_sqrt hlog_pos.le]; ring
  have hsum_a : ∀ w : ℂ, r₅ ≤ ‖w‖ → ‖w‖ ≤ ρ →
      |aCol1 b_avg k w| + |ra1 w - aLatSym1 b_avg w| ≤ M_a ∧
      |aCol2 b_avg k w| + |ra2 w - aLatSym2 b_avg w| ≤ M_a := fun w hw1 hw2 => by
    obtain ⟨hac1, hac2⟩ := haCol_col w hw1 hw2
    obtain ⟨hd1, hd2⟩ := hA_diff w (by simpa [Metric.mem_closedBall] using hw2.trans hρ_le2t)
    dsimp only [M_a, K_a]; constructor <;> nlinarith only [hac1, hac2, hd1, hd2, hsqrt_gt1]
  -- Step 3: outer collar `P_out_fill` (`σ = 1`)!
  let P_out : ℂ → ℂ := fun w => Pg w * powUnit (-k) w
  have hPout_cd : ContDiff ℝ smTop P_out := hPg_cd.mul (contDiff_powUnit (-k))
  have hPout_1 : ∀ w, ‖w‖ ≤ max ρ (ρ - 1 * (2 / Q + δ_out)) → ‖P_out w‖ ≤ 1 := fun w hw => by
    rw [max_eq_left (by linarith only [h1Q_pos, h2Q_eq, hδo_pos])] at hw
    dsimp [P_out]; rw [norm_mul]
    calc ‖Pg w‖ * ‖powUnit (-k) w‖ ≤ 1 * 1 :=
          mul_le_mul (hPg1 w (by simpa [Metric.mem_closedBall] using hw.trans hρ_le2t))
            (norm_powUnit_le_one (-k) w) (norm_nonneg _) zero_le_one
      _ = 1 := mul_one 1
  have hPout_pt : ∀ w : ℂ, ρ - 1 / Q ≤ ‖w‖ → ‖w‖ ≤ ρ →
      pgDens Q P_out w ≤ 2 * cdens w + 4 * K_a ^ 2 * Real.log Q := fun w hw1 hw2 => by
    have hge_r5 : r₅ ≤ ‖w‖ := by dsimp [r₅, r₃]; linarith only [hw1, h1Q_pos, h2Q_eq, hδo_pos, hδi_pos]
    obtain ⟨hm1, hm2⟩ := hsum_a w hge_r5 hw2
    rw [← hMa_sq]
    exact pgDens_mul_powUnit_neg_le_covDens (b := b_avg) k hPg_cd (by linarith only [hr5_lo, hge_r5])
      (hPg1 w (by simpa [Metric.mem_closedBall] using hw2.trans hρ_le2t)) hMa_nn hm1 hm2
  let M_out : ℝ := (64 / (3 * Δ)) * E b + 8 * Real.pi * K_a ^ 2 * Real.log Q * ρ
  have hMout_pos : 0 < M_out := by
    have h1 : 0 ≤ (64 / (3 * Δ)) * E b := mul_nonneg (by positivity) (hE_nn b)
    have h2 : 0 < 8 * Real.pi * K_a ^ 2 * Real.log Q * ρ := by positivity
    linarith only [h1, h2]
  have hPout_ft : ρ * ∫ θ in (-Real.pi)..Real.pi, pgDens Q P_out (Complex.polarCoord.symm (ρ, θ)) ≤ M_out := by
    have hpc : Continuous (fun θ : ℝ => Complex.polarCoord.symm (ρ, θ)) :=
      hpol_c.comp ((continuous_const (y := ρ)).prodMk continuous_id)
    have hI2 : IntervalIntegrable (fun θ => 2 * cdens (Complex.polarCoord.symm (ρ, θ))) volume (-Real.pi) Real.pi :=
      ((hcd_c.comp hpc).const_mul 2).intervalIntegrable _ _
    have hθ := intervalIntegral.integral_mono_on (μ := volume) (by linarith only [Real.pi_pos] : -Real.pi ≤ Real.pi)
      (((cont_pgDens hPout_cd).comp hpc).intervalIntegrable _ _)
      (hI2.add (intervalIntegrable_const (c := 4 * K_a ^ 2 * Real.log Q))) fun θ _ => by
        have hn : ‖Complex.polarCoord.symm (ρ, θ)‖ = ρ := by simp [Complex.polarCoord_symm_apply, abs_of_pos hρ_pos]
        exact hPout_pt _ (by linarith only [hn, h1Q_pos]) hn.le
    dsimp only [Function.comp_apply] at hθ
    rw [intervalIntegral.integral_add hI2 intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hθ
    have hm := mul_le_mul_of_nonneg_left hθ hρ_pos.le
    have hEb_nn := hE_nn b
    dsimp only [M_out]
    linarith only [hm, hρ_sl', show ρ * (2 * (∫ θ in (-Real.pi)..Real.pi, cdens (Complex.polarCoord.symm (ρ, θ))) +
        (Real.pi - -Real.pi) * (4 * K_a ^ 2 * Real.log Q)) =
      2 * (ρ * ∫ θ in (-Real.pi)..Real.pi, cdens (Complex.polarCoord.symm (ρ, θ))) +
      8 * Real.pi * K_a ^ 2 * Real.log Q * ρ by ring,
      show 2 * ((16 / (3 * Δ)) * E b) = (32 / (3 * Δ)) * E b by ring,
      show (32 / (3 * Δ)) * E b + (32 / (3 * Δ)) * E b = (64 / (3 * Δ)) * E b by ring,
      show (0 : ℝ) ≤ (32 / (3 * Δ)) * E b by positivity]
  have hPout_col : ρ * ∫ s in (min ρ (ρ - 1 / Q))..(max ρ (ρ - 1 / Q)),
      ∫ θ in (-Real.pi)..Real.pi, pgDens Q P_out (Complex.polarCoord.symm (s, θ)) ≤ M_out / Q := by
    rw [min_eq_right (by linarith only [h1Q_pos]), max_eq_left (by linarith only [h1Q_pos])]
    have hf1 : Continuous (fun s => ∫ θ in (-Real.pi)..Real.pi, pgDens Q P_out (Complex.polarCoord.symm (s, θ))) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun s θ => pgDens Q P_out (Complex.polarCoord.symm (s, θ))) ((cont_pgDens hPout_cd).comp hpol_c) _ _
    have hf2 : Continuous (fun s => ∫ θ in (-Real.pi)..Real.pi, cdens (Complex.polarCoord.symm (s, θ))) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun s θ => cdens (Complex.polarCoord.symm (s, θ))) (hcd_c.comp hpol_c) _ _
    have hIs2 : IntervalIntegrable (fun s => 2 * ∫ θ in (-Real.pi)..Real.pi, cdens (Complex.polarCoord.symm (s, θ))) volume (ρ - 1 / Q) ρ :=
      (hf2.const_mul 2).intervalIntegrable _ _
    have hs := intervalIntegral.integral_mono_on (μ := volume) (by linarith only [h1Q_pos] : ρ - 1 / Q ≤ ρ)
      (hf1.intervalIntegrable _ _) (hIs2.add (intervalIntegrable_const (c := 8 * Real.pi * K_a ^ 2 * Real.log Q))) fun s hs => by
        have hs_pos : 0 < s := by linarith only [hs.1, hρ_ge1, h1Q]
        have hpc : Continuous (fun θ : ℝ => Complex.polarCoord.symm (s, θ)) :=
          hpol_c.comp ((continuous_const (y := s)).prodMk continuous_id)
        have hI2 : IntervalIntegrable (fun θ => 2 * cdens (Complex.polarCoord.symm (s, θ))) volume (-Real.pi) Real.pi :=
          ((hcd_c.comp hpc).const_mul 2).intervalIntegrable _ _
        have hθ := intervalIntegral.integral_mono_on (μ := volume) (by linarith only [Real.pi_pos] : -Real.pi ≤ Real.pi)
          (((cont_pgDens hPout_cd).comp hpc).intervalIntegrable _ _)
          (hI2.add (intervalIntegrable_const (c := 4 * K_a ^ 2 * Real.log Q))) fun θ _ => by
            have hn : ‖Complex.polarCoord.symm (s, θ)‖ = s := by simp [Complex.polarCoord_symm_apply, abs_of_pos hs_pos]
            exact hPout_pt _ (by linarith only [hn, hs.1]) (by linarith only [hn, hs.2])
        rw [intervalIntegral.integral_add hI2 intervalIntegrable_const,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hθ
        have hpi : (Real.pi - -Real.pi) * (4 * K_a ^ 2 * Real.log Q) = 8 * Real.pi * K_a ^ 2 * Real.log Q := by ring
        rw [hpi] at hθ; exact hθ
    rw [intervalIntegral.integral_add hIs2 intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hs
    have hm := mul_le_mul_of_nonneg_left hs hρ_pos.le
    dsimp only [M_out]
    linarith only [hm, hρ_col',
      show ρ * (2 * (∫ s in (ρ - 1 / Q)..ρ, ∫ θ in (-Real.pi)..Real.pi, cdens (Complex.polarCoord.symm (s, θ))) +
          (ρ - (ρ - 1 / Q)) * (8 * Real.pi * K_a ^ 2 * Real.log Q)) =
        2 * (ρ * ∫ s in (ρ - 1 / Q)..ρ, ∫ θ in (-Real.pi)..Real.pi, cdens (Complex.polarCoord.symm (s, θ))) +
        8 * Real.pi * K_a ^ 2 * Real.log Q * ρ / Q by ring,
      show 2 * ((32 / (3 * Δ * Q)) * E b) + 8 * Real.pi * K_a ^ 2 * Real.log Q * ρ / Q =
        ((64 / (3 * Δ)) * E b + 8 * Real.pi * K_a ^ 2 * Real.log Q * ρ) / Q by field_simp [hΔ_pos.ne', hQ_pos.ne']; ring]
  obtain ⟨α_out, hαo_mem, hαo_bd⟩ := hcollar hQ16 (Or.inl rfl) (by linarith only [hρ_ge1])
    hδo_pos hδo_le hMout_pos hPout_cd hPout_1 hPout_ft hPout_col
  have hαon : ‖α_out‖ ≤ 1 / 4 := by simpa [Metric.mem_closedBall] using hαo_mem
  have hAout_eq : {w : ℂ | min ρ (ρ - 1 * (2 / Q + δ_out)) < ‖w‖ ∧ ‖w‖ ≤ max ρ (ρ - 1 * (2 / Q + δ_out))} =
      {w : ℂ | r₃ < ‖w‖ ∧ ‖w‖ ≤ ρ} := by
    rw [show ρ - 1 * (2 / Q + δ_out) = r₃ by dsimp [r₃]; ring, min_eq_right hr3_hi, max_eq_left hr3_hi]
  rw [hAout_eq] at hαo_bd
  -- Step 4: good lattice shift `v` at `r₅` and inner collar `P_in_fill` (`σ = -1`)!
  obtain ⟨v, hv_disk, hv_circ, hv_strip⟩ := hlat_shift (r₅ := r₅) hQ4 hb1 hb2 (by linarith only [hr5_lo])
  let P_in : ℂ → ℂ := fun w => pLatSym Q b_avg v w * powUnit (-k) w
  have hPin_cd : ContDiff ℝ smTop P_in := (contDiff_pLatSym hQ_pos v).mul (contDiff_powUnit (-k))
  have hPin_1 : ∀ w, ‖P_in w‖ ≤ 1 := fun w => by
    dsimp [P_in]; rw [norm_mul, pLatSym_norm]
    calc ‖pLat Q b_avg v w‖ * ‖powUnit (-k) w‖ ≤ 1 * 1 :=
          mul_le_mul (pLat_norm_le_one hQ_pos v w) (norm_powUnit_le_one (-k) w) (norm_nonneg _) zero_le_one
      _ = 1 := mul_one 1
  have hPin_pt : ∀ w : ℂ, r₅ ≤ ‖w‖ → ‖w‖ ≤ ρ → pgDens Q P_in w ≤ 2 * latDens Q b_avg (w - v) + 100 := fun w hw1 hw2 => by
    obtain ⟨hac1, hac2⟩ := haCol_col w hw1 hw2
    have hle := pgDens_mul_powUnit_neg_le_covDens (b := b_avg) (Q := Q) (A1 := aLatSym1 b_avg) (A2 := aLatSym2 b_avg) (M := 5) (w := w)
      k (contDiff_pLatSym (b := b_avg) hQ_pos v) (by linarith only [hr5_lo, hw1])
      (by rw [pLatSym_norm]; exact pLat_norm_le_one (b := b_avg) hQ_pos v w) (by norm_num)
      (by rw [sub_self, abs_zero, add_zero]; exact hac1) (by rw [sub_self, abs_zero, add_zero]; exact hac2)
    have hcov_lat : covDens Q (pLatSym Q b_avg v) (aLatSym1 b_avg) (aLatSym2 b_avg) w = latDens Q b_avg (w - v) :=
      pLatSym_cov_energy hQ_pos v w
    rw [hcov_lat] at hle; dsimp only [P_in]; linarith only [hle]
  let M_in : ℝ := M_in_c * Real.log Q * r₅
  have hMin_pos : 0 < M_in := by positivity
  have hPin_ft : r₅ * ∫ θ in (-Real.pi)..Real.pi, pgDens Q P_in (Complex.polarCoord.symm (r₅, θ)) ≤ M_in := by
    have hpc : Continuous (fun θ : ℝ => Complex.polarCoord.symm (r₅, θ)) :=
      hpol_c.comp ((continuous_const (y := r₅)).prodMk continuous_id)
    have hI2 : IntervalIntegrable (fun θ => 2 * latDens Q b_avg (Complex.polarCoord.symm (r₅, θ) - v)) volume (-Real.pi) Real.pi :=
      (((cont_latDens hQ_pos).comp (hpc.sub continuous_const)).const_mul 2).intervalIntegrable _ _
    have hθ := intervalIntegral.integral_mono_on (μ := volume) (by linarith only [Real.pi_pos] : -Real.pi ≤ Real.pi)
      (((cont_pgDens hPin_cd).comp hpc).intervalIntegrable _ _)
      (hI2.add (intervalIntegrable_const (c := (100 : ℝ)))) fun θ _ => by
        have hn : ‖Complex.polarCoord.symm (r₅, θ)‖ = r₅ := by simp [Complex.polarCoord_symm_apply, abs_of_pos hr5_pos]
        exact hPin_pt _ hn.ge (hn.le.trans hr5_le_ρ)
    dsimp only [Function.comp_apply] at hθ
    rw [intervalIntegral.integral_add hI2 intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hθ
    have hm := mul_le_mul_of_nonneg_left hθ hr5_pos.le
    have hpi_le : 200 * Real.pi * r₅ ≤ 200 * Real.pi * Real.log Q * r₅ := by
      calc 200 * Real.pi * r₅ = 200 * Real.pi * 1 * r₅ := by ring
        _ ≤ 200 * Real.pi * Real.log Q * r₅ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_gt1.le (by positivity)) hr5_pos.le
    dsimp only [M_in, M_in_c]
    linarith only [hm, hv_circ, hpi_le,
      show r₅ * (2 * (∫ θ in (-Real.pi)..Real.pi, latDens Q b_avg (Complex.polarCoord.symm (r₅, θ) - v)) +
          (Real.pi - -Real.pi) * 100) =
        2 * ((∫ θ in (-Real.pi)..Real.pi, latDens Q b_avg (Complex.polarCoord.symm (r₅, θ) - v)) * r₅) +
        200 * Real.pi * r₅ by ring]
  have hPin_col : r₅ * ∫ s in (min r₅ (r₅ - (-1) / Q))..(max r₅ (r₅ - (-1) / Q)),
      ∫ θ in (-Real.pi)..Real.pi, pgDens Q P_in (Complex.polarCoord.symm (s, θ)) ≤ M_in / Q := by
    rw [show r₅ - (-1 : ℝ) / Q = r₅ + 1 / Q by ring, min_eq_left (by linarith only [h1Q_pos]), max_eq_right (by linarith only [h1Q_pos])]
    have hf1 : Continuous (fun s => ∫ θ in (-Real.pi)..Real.pi, pgDens Q P_in (Complex.polarCoord.symm (s, θ))) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun s θ => pgDens Q P_in (Complex.polarCoord.symm (s, θ))) ((cont_pgDens hPin_cd).comp hpol_c) _ _
    have hf2 : Continuous (fun s => ∫ θ in (-Real.pi)..Real.pi, latDens Q b_avg (Complex.polarCoord.symm (s, θ) - v)) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun s θ => latDens Q b_avg (Complex.polarCoord.symm (s, θ) - v))
        ((cont_latDens hQ_pos).comp (hpol_c.sub continuous_const)) _ _
    have hIs2 : IntervalIntegrable (fun s => 2 * ∫ θ in (-Real.pi)..Real.pi, latDens Q b_avg (Complex.polarCoord.symm (s, θ) - v)) volume r₅ (r₅ + 1 / Q) :=
      (hf2.const_mul 2).intervalIntegrable _ _
    have hs := intervalIntegral.integral_mono_on (μ := volume) (by linarith only [h1Q_pos] : r₅ ≤ r₅ + 1 / Q)
      (hf1.intervalIntegrable _ _) (hIs2.add (intervalIntegrable_const (c := 200 * Real.pi))) fun s hs => by
        have hs_pos : 0 < s := by linarith only [hs.1, hr5_pos]
        have hs_le_ρ : s ≤ ρ := by dsimp [r₅, r₃] at hs ⊢; linarith only [hs.2, h1Q_pos, h2Q_eq, hδo_pos, hδi_pos]
        have hpc : Continuous (fun θ : ℝ => Complex.polarCoord.symm (s, θ)) :=
          hpol_c.comp ((continuous_const (y := s)).prodMk continuous_id)
        have hI2 : IntervalIntegrable (fun θ => 2 * latDens Q b_avg (Complex.polarCoord.symm (s, θ) - v)) volume (-Real.pi) Real.pi :=
          (((cont_latDens hQ_pos).comp (hpc.sub continuous_const)).const_mul 2).intervalIntegrable _ _
        have hθ := intervalIntegral.integral_mono_on (μ := volume) (by linarith only [Real.pi_pos] : -Real.pi ≤ Real.pi)
          (((cont_pgDens hPin_cd).comp hpc).intervalIntegrable _ _)
          (hI2.add (intervalIntegrable_const (c := (100 : ℝ)))) fun θ _ => by
            have hn : ‖Complex.polarCoord.symm (s, θ)‖ = s := by simp [Complex.polarCoord_symm_apply, abs_of_pos hs_pos]
            exact hPin_pt _ (by linarith only [hn, hs.1]) (by linarith only [hn, hs_le_ρ])
        rw [intervalIntegral.integral_add hI2 intervalIntegrable_const,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hθ
        have hpi : (Real.pi - -Real.pi) * 100 = 200 * Real.pi := by ring
        rw [hpi] at hθ; exact hθ
    rw [intervalIntegral.integral_add hIs2 intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hs
    have hm := mul_le_mul_of_nonneg_left hs hr5_pos.le
    have hstrip' : r₅ * ∫ s in r₅..(r₅ + 1 / Q), ∫ θ in (-Real.pi)..Real.pi,
        latDens Q b_avg (Complex.polarCoord.symm (s, θ) - v) ≤ C_lat * Real.log Q * r₅ / Q := by
      have hsub : r₅ ≤ r₅ + 1 / Q := by linarith only [h1Q_pos]
      have h1 : r₅ * ∫ s in r₅..(r₅ + 1 / Q), ∫ θ in (-Real.pi)..Real.pi, latDens Q b_avg (Complex.polarCoord.symm (s, θ) - v) ≤
          ∫ s in r₅..(r₅ + 1 / Q), s * ∫ θ in (-Real.pi)..Real.pi, latDens Q b_avg (Complex.polarCoord.symm (s, θ) - v) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_mono_on hsub ((continuous_const.mul hf2).intervalIntegrable _ _)
          ((continuous_id.mul hf2).intervalIntegrable _ _) fun s hs =>
            mul_le_mul_of_nonneg_right hs.1 (intervalIntegral.integral_nonneg (by linarith only [Real.pi_pos]) fun _ _ => latDens_nonneg _ _ _)
      have hpol_lat := mq3_polar_annulus hr5_pos.le hsub (f := fun w => latDens Q b_avg (w - v))
        ((cont_latDens hQ_pos).comp (continuous_id.sub continuous_const))
      rw [← hpol_lat] at h1
      exact h1.trans (hv_strip.trans_eq (by ring))
    have hpi_le : 200 * Real.pi * r₅ / Q ≤ 200 * Real.pi * Real.log Q * r₅ / Q :=
      div_le_div_of_nonneg_right (by
        calc 200 * Real.pi * r₅ = 200 * Real.pi * 1 * r₅ := by ring
          _ ≤ 200 * Real.pi * Real.log Q * r₅ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_gt1.le (by positivity)) hr5_pos.le)
        hQ_pos.le
    dsimp only [M_in, M_in_c]
    linarith only [hm, hstrip', hpi_le,
      show r₅ * (2 * (∫ s in r₅..(r₅ + 1 / Q), ∫ θ in (-Real.pi)..Real.pi, latDens Q b_avg (Complex.polarCoord.symm (s, θ) - v)) +
          (r₅ + 1 / Q - r₅) * (200 * Real.pi)) =
        2 * (r₅ * ∫ s in r₅..(r₅ + 1 / Q), ∫ θ in (-Real.pi)..Real.pi, latDens Q b_avg (Complex.polarCoord.symm (s, θ) - v)) +
        200 * Real.pi * r₅ / Q by ring,
      show 2 * (C_lat * Real.log Q * r₅ / Q) + 200 * Real.pi * Real.log Q * r₅ / Q =
        (2 * C_lat + 200 * Real.pi) * Real.log Q * r₅ / Q by ring]
  obtain ⟨α_in, hαi_mem, hαi_bd⟩ := hcollar hQ16 (Or.inr rfl) (by linarith only [hr5_lo])
    hδi_pos hδi_le hMin_pos hPin_cd (fun w _ => hPin_1 w) hPin_ft hPin_col
  have hαin : ‖α_in‖ ≤ 1 / 4 := by simpa [Metric.mem_closedBall] using hαi_mem
  have hAin_eq : {w : ℂ | min r₅ (r₅ - (-1) * (2 / Q + δ_in)) < ‖w‖ ∧ ‖w‖ ≤ max r₅ (r₅ - (-1) * (2 / Q + δ_in))} =
      {w : ℂ | r₅ < ‖w‖ ∧ ‖w‖ ≤ r₃} := by
    rw [show r₅ - (-1) * (2 / Q + δ_in) = r₃ by dsimp [r₅]; ring, min_eq_left hr5_lt_r3.le, max_eq_right hr5_lt_r3.le]
  rw [hAin_eq] at hαi_bd
  -- Step 5: assemble zero-`if` smooth competitor `P_glob` and apply `mi2_collar_regions_bound`!
  let P_out_fill := collarP 1 P_out ρ Q δ_out α_out
  let P_in_fill := collarP (-1) P_in r₅ Q δ_in α_in
  have hPout_f_cd : ContDiff ℝ smTop P_out_fill := contDiff_collarP hPout_cd hQ_pos hαon
  have hPin_f_cd : ContDiff ℝ smTop P_in_fill := contDiff_collarP hPin_cd hQ_pos hαin
  let P_col : ℂ → ℂ := fun w => P_in_fill w * P_out_fill w * powUnit k w
  let P_glob : ℂ → ℂ := fun w =>
    ((1 - radCut (3 / 8) (7 / 16) w : ℝ) : ℂ) * P_col w +
    (radCut (3 / 8) (7 / 16) w : ℂ) * pLatSym Q b_avg v w
  have hPglob_cd : ContDiff ℝ smTop P_glob :=
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub (contDiff_radCut (3 / 8) (7 / 16)))).mul
      ((hPin_f_cd.mul hPout_f_cd).mul (contDiff_powUnit k))).add
      ((Complex.ofRealCLM.contDiff.comp (contDiff_radCut (3 / 8) (7 / 16))).mul (contDiff_pLatSym hQ_pos v))
  have hPglob_match : ∀ w, ρ ≤ ‖w‖ → P_glob w = Pg w := fun w hw => by
    have hrc0 : radCut (3 / 8) (7 / 16) w = 0 := radCut_zero_of_ge (by norm_num) (by norm_num) (by linarith only [hρ_ge1, hw])
    have hin1 : P_in_fill w = 1 :=
      collarP_eq_one_inner hQ4 hδi_pos (by linarith only [hr5_lo]) hαin (by rw [hr3_eq_r5]; exact hr3_hi.trans hw)
    have houtp : P_out_fill w = P_out w := collarP_eq_P_outer hQ_pos (by linarith only [hρ_ge1]) hw
    dsimp [P_glob, P_col]
    rw [hrc0, hin1, houtp]; dsimp [P_out]
    simp only [sub_zero, Complex.ofReal_one, one_mul, zero_mul, add_zero, mul_assoc]
    rw [mul_comm (powUnit (-k) w), powUnit_mul_neg k (by linarith only [hρ_ge1, hw]), mul_one]
  have hmin_ball := hmin_res ρ P_glob hρ_ge_a hρ_le_b hPglob_cd hPglob_match
  have hPglob_Din : ∀ w ∈ Metric.ball (0 : ℂ) r₅, P_glob w = pLatSym Q b_avg v w := fun w hw => by
    have hwn : ‖w‖ < r₅ := by simpa [Metric.mem_ball] using hw
    by_cases h38 : ‖w‖ ≤ 3 / 8
    · have hrc1 : radCut (3 / 8) (7 / 16) w = 1 := radCut_one_of_le (by norm_num) (by norm_num) h38
      dsimp [P_glob]; rw [hrc1]; simp
    · have hgt38 : 3 / 8 < ‖w‖ := not_le.mp h38
      have hout1 : P_out_fill w = 1 :=
        collarP_eq_one_outer hQ4 hδo_pos (by linarith only [hr3_lo]) hαon (hwn.le.trans hr5_lt_r3.le)
      have hinp : P_in_fill w = P_in w := collarP_eq_P_inner hQ_pos (by linarith only [hr5_lo]) hwn.le
      have hcol_eq : P_col w = pLatSym Q b_avg v w := by
        dsimp [P_col]; rw [hinp, hout1]; dsimp [P_in]
        rw [mul_one, mul_assoc, mul_comm (powUnit (-k) w), powUnit_mul_neg k hgt38.le, mul_one]
      dsimp [P_glob]; rw [hcol_eq]; push_cast; ring
  have hPglob_Ain : ∀ w, r₅ < ‖w‖ → ‖w‖ < r₃ → P_glob w = P_in_fill w * powUnit k w := fun w h1 h2 => by
    have hrc0 : radCut (3 / 8) (7 / 16) w = 0 := radCut_zero_of_ge (by norm_num) (by norm_num) (by linarith only [hr5_lo, h1])
    have hout1 : P_out_fill w = 1 := collarP_eq_one_outer hQ4 hδo_pos (by linarith only [hr3_lo]) hαon h2.le
    dsimp [P_glob, P_col]; rw [hrc0, hout1]; simp
  have hPglob_Aout : ∀ w, r₃ < ‖w‖ → ‖w‖ < ρ → P_glob w = P_out_fill w * powUnit k w := fun w h1 _ => by
    have hrc0 : radCut (3 / 8) (7 / 16) w = 0 := radCut_zero_of_ge (by norm_num) (by norm_num) (by linarith only [hr3_lo, h1])
    have hin1 : P_in_fill w = 1 :=
      collarP_eq_one_inner hQ4 hδi_pos (by linarith only [hr5_lo]) hαin (by rw [hr3_eq_r5]; exact h1.le)
    dsimp [P_glob, P_col]; rw [hrc0, hin1]; simp
  have hregs := mi2_collar_regions_bound hQ_pos hlog_pos (by linarith only [hCa]) hKa_pos
    hr5_lo hr5_lt_r3 hr3_hi hρ_le2t hra1_cd hra2_cd hPin_f_cd hPout_f_cd hPglob_cd
    hA_diff hsum_a hv_disk hPglob_Din hPglob_Ain hPglob_Aout
    (fun w _ _ => collarP_norm_le_one hr5_pos.le hαin (hPin_1 w) (fun z _ => hPin_1 z))
    (fun w _ h2 => collarP_norm_le_one hρ_pos.le hαon
      (hPout_1 w (by rw [max_eq_left (by linarith only [h1Q_pos, h2Q_eq, hδo_pos])]; exact h2.le))
      (fun z hz => hPout_1 z (by rw [max_eq_left (by linarith only [h1Q_pos, h2Q_eq, hδo_pos])]; exact hz)))
  let A_in : Set ℂ := {w : ℂ | r₅ < ‖w‖ ∧ ‖w‖ ≤ r₃}
  let A_out : Set ℂ := {w : ℂ | r₃ < ‖w‖ ∧ ‖w‖ ≤ ρ}
  have hmeas_ann : ∀ r₁ r₂ : ℝ, MeasurableSet {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ ≤ r₂} := fun r₁ r₂ =>
    (measurableSet_lt measurable_const continuous_norm.measurable).inter
      (measurableSet_le continuous_norm.measurable measurable_const)
  have hEa_le : E a / 4 ≤ ∫ w in Metric.ball (0 : ℂ) ρ, covDensH Q Pg ra1 ra2 w := by
    have h1 : E a ≤ E ρ := setIntegral_mono_set (hcd_c.continuousOn.integrableOn_compact (isCompact_closedBall 0 ρ))
      (Eventually.of_forall fun _ => covDens_nonneg _ _ _ _ _) (Eventually.of_forall (Metric.closedBall_subset_closedBall hρ_ge_a))
    have hae_ρ : (Metric.ball (0 : ℂ) ρ : Set ℂ) =ᵐ[volume] Metric.closedBall (0 : ℂ) ρ := by
      have hd : Metric.closedBall (0 : ℂ) ρ \ Metric.ball (0 : ℂ) ρ ⊆ Metric.sphere (0 : ℂ) ρ := fun w hw => by
        have h1 : ‖w‖ ≤ ρ := by simpa [Metric.mem_closedBall] using hw.1
        have h2 : ¬‖w‖ < ρ := by simpa [Metric.mem_ball] using hw.2
        simpa [Metric.mem_sphere] using le_antisymm h1 (not_lt.mp h2)
      exact MeasureTheory.ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr Metric.ball_subset_closedBall, measure_empty],
        measure_mono_null hd (MeasureTheory.Measure.addHaar_sphere volume 0 ρ)⟩
    have h2 : E ρ / 4 ≤ ∫ w in Metric.closedBall (0 : ℂ) ρ, covDensH Q Pg ra1 ra2 w := by
      dsimp only [E]; rw [← integral_div]
      exact setIntegral_mono_on ((hcd_c.continuousOn.integrableOn_compact (isCompact_closedBall 0 ρ)).div_const 4)
        ((cont_covDensH hPg_cd hra1_cd hra2_cd).continuousOn.integrableOn_compact (isCompact_closedBall 0 ρ))
        measurableSet_closedBall fun w _ => quarter_covDens_le_covDensH Q Pg ra1 ra2 w
    rw [setIntegral_congr_set hae_ρ]; linarith only [h1, h2]
  have hvol_ann : (volume A_in).toReal + (volume A_out).toReal ≤ 2 * Real.pi * C_t := by
    have hdisj : Disjoint A_in A_out := Set.disjoint_left.mpr fun w h1 h2 => by linarith only [h1.2, h2.1]
    have hvol_sub : (volume A_in).toReal + (volume A_out).toReal = (volume (A_in ∪ A_out)).toReal := by
      have hsub1 : A_in ⊆ Metric.closedBall (0 : ℂ) ρ := fun w hw => by simpa [Metric.mem_closedBall] using hw.2.trans hr3_hi
      have hsub2 : A_out ⊆ Metric.closedBall (0 : ℂ) ρ := fun w hw => by simpa [Metric.mem_closedBall] using hw.2
      rw [measure_union hdisj (hmeas_ann r₃ ρ),
          ENNReal.toReal_add ((measure_mono hsub1).trans_lt measure_closedBall_lt_top).ne
            ((measure_mono hsub2).trans_lt measure_closedBall_lt_top).ne]
    rw [hvol_sub]
    have heq_u : A_in ∪ A_out = {w : ℂ | r₅ < ‖w‖ ∧ ‖w‖ ≤ ρ} := by
      ext w; simp only [A_in, A_out, Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, h2.trans hr3_hi⟩
        · exact ⟨hr5_lt_r3.trans h1, h2⟩
      · intro ⟨h1, h2⟩; by_cases h3 : r₃ < ‖w‖
        · exact Or.inr ⟨h3, h2⟩
        · exact Or.inl ⟨h1, not_lt.mp h3⟩
    rw [heq_u]
    have hpol := mq3_polar_annulus hr5_pos.le hr5_le_ρ (f := fun _ => (1 : ℝ)) continuous_const
    have hl : ∫ _w in {w : ℂ | r₅ < ‖w‖ ∧ ‖w‖ ≤ ρ}, (1 : ℝ) = (volume {w : ℂ | r₅ < ‖w‖ ∧ ‖w‖ ≤ ρ}).toReal := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real]
    have hr : ∫ s in r₅..ρ, s * ∫ _θ in (-Real.pi)..Real.pi, (1 : ℝ) = Real.pi * (ρ ^ 2 - r₅ ^ 2) := by
      simp_rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
      rw [show (fun s : ℝ => s * (Real.pi - -Real.pi)) = fun s => (2 * Real.pi) * s from funext fun s => by ring,
          intervalIntegral.integral_const_mul, integral_id]; ring
    rw [hl, hr] at hpol; rw [hpol]
    have h1Q_di : 1 / Q ≤ δ_in := by
      dsimp [δ_in]; exact div_le_div_of_nonneg_left zero_le_one (by positivity) (sixteen_sqrt_log_le_self hQ)
    have hgap : ρ - r₅ ≤ 6 * δ_in := by dsimp [r₅, r₃]; linarith only [h1Q_di, h2Q_eq, hδo_le_di]
    have hsum_r : ρ + r₅ ≤ 4 * C_t * Real.sqrt (Real.log Q) := by linarith only [hr5_le_ρ, hρ_le2t, ht₀_hi]
    have hprod : (ρ - r₅) * (ρ + r₅) ≤ 2 * C_t := by
      have h1 := mul_le_mul hgap hsum_r (by positivity) (by positivity)
      have h2 : 6 * δ_in * (4 * C_t * Real.sqrt (Real.log Q)) = (3 / 2) * C_t := by
        dsimp [δ_in]; field_simp [hsqrt_pos.ne']; ring
      linarith only [h1, h2, hCt]
    rw [show ρ ^ 2 - r₅ ^ 2 = (ρ - r₅) * (ρ + r₅) by ring]
    exact (mul_le_mul_of_nonneg_left hprod Real.pi_pos.le).trans_eq (by ring)
  have hMinc_pos : 0 < M_in_c := by dsimp [M_in_c]; positivity
  have halg := mi2_step_algebra hCcol_ge1 hCt hKa_pos hMinc_pos
    hQ ht₀ ht₀_hi hΔ_pos hΔ_le hΔ hρ_pos hρ_le2t hr5_pos hr5_le_ρ (hE_nn b)
  have hr5_sq : r₅ ^ 2 ≤ 4 * t₀ ^ 2 := by
    have := pow_le_pow_left₀ hr5_pos.le (hr5_le_ρ.trans hρ_le2t) 2; linarith only [this]
  have h2 : 4 * (2 * (C_lat * Real.log Q * r₅ ^ 2) + 4 * C_a ^ 2 * Real.log Q * (Real.pi * r₅ ^ 2)) ≤
      (32 * C_lat + 64 * Real.pi * C_a ^ 2) * (Real.log Q * t₀ ^ 2) := by
    have h := mul_le_mul_of_nonneg_left hr5_sq (by positivity : 0 ≤ (8 * C_lat + 16 * Real.pi * C_a ^ 2) * Real.log Q)
    linarith only [h]
  have h3 : 4 * (4 * K_a ^ 2 * Real.log Q * ((volume A_in).toReal + (volume A_out).toReal)) ≤
      32 * Real.pi * C_t * K_a ^ 2 * (Real.log Q * t₀ ^ 2) := by
    have h := mul_le_mul_of_nonneg_left hvol_ann (by positivity : 0 ≤ 16 * K_a ^ 2 * Real.log Q)
    have h2' := mul_le_mul_of_nonneg_left (one_le_pow₀ ht₀ : 1 ≤ t₀ ^ 2) (by positivity : 0 ≤ 32 * Real.pi * C_t * K_a ^ 2 * Real.log Q)
    linarith only [h, h2']
  have h5 := mul_le_mul_of_nonneg_left hαo_bd (by norm_num : (0 : ℝ) ≤ 8)
  have h6 := mul_le_mul_of_nonneg_left hαi_bd (by norm_num : (0 : ℝ) ≤ 8)
  have hnn_extra : 0 ≤ (32 * C_lat + 64 * Real.pi * C_a ^ 2 + 32 * Real.pi * C_t * K_a ^ 2) * ((t₀ / Δ) * Real.log Q ^ 2) := by positivity
  dsimp only [E, ra1, ra2, A_in, A_out, P_in_fill, P_out_fill, c₁, δ_in, δ_out, M_out, M_in, C_add] at hEa_le hmin_ball hregs h2 h3 h5 h6 halg ⊢
  linarith only [hEa_le, hmin_ball, hregs, h2, h3, h5, h6, halg, hnn_extra]

end GeoSampleMI1

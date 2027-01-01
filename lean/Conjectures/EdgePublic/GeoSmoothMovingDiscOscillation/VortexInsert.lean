import Mathlib
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.HomogDefs

open MeasureTheory Filter Topology

namespace GeoMovingDisc

open GeoFreeBdy

/-- Smooth radial ramp: `0` on `u ≤ 0`, `1` on `u ≥ 1`, `0 ≤ ramp u ≤ 1`, `0 ≤ deriv ramp u ≤ 4`. -/
noncomputable def ramp (u : ℝ) : ℝ :=
  expNegInvGlue u / (expNegInvGlue u + expNegInvGlue (1 - u))

lemma ramp_den_pos (u : ℝ) : 0 < expNegInvGlue u + expNegInvGlue (1 - u) := by
  by_cases h : u ≤ 0
  · linarith only [expNegInvGlue.nonneg u, expNegInvGlue.pos_of_pos (show 0 < 1 - u by linarith only [h])]
  · push Not at h
    linarith only [expNegInvGlue.pos_of_pos h, expNegInvGlue.nonneg (1 - u)]

lemma contDiff_ramp : ContDiff ℝ smTop ramp :=
  (((expNegInvGlue.contDiff (n := ⊤)).of_le (WithTop.coe_le_coe.mpr le_top)).div
    (((expNegInvGlue.contDiff (n := ⊤)).of_le (WithTop.coe_le_coe.mpr le_top)).add
      ((expNegInvGlue.contDiff (n := ⊤)).of_le (WithTop.coe_le_coe.mpr le_top) |>.comp (contDiff_const.sub contDiff_id)))
    fun u => (ramp_den_pos u).ne')

lemma ramp_zero_of_nonpos {u : ℝ} (hu : u ≤ 0) : ramp u = 0 := by
  simp [ramp, expNegInvGlue.zero_of_nonpos hu]

lemma ramp_one_of_ge_one {u : ℝ} (hu : 1 ≤ u) : ramp u = 1 := by
  have h1 : expNegInvGlue (1 - u) = 0 := expNegInvGlue.zero_of_nonpos (by linarith only [hu])
  have hp : 0 < expNegInvGlue u := expNegInvGlue.pos_of_pos (by linarith only [hu])
  simp [ramp, h1, hp.ne']

lemma ramp_mem_Icc (u : ℝ) : 0 ≤ ramp u ∧ ramp u ≤ 1 := by
  have hd := ramp_den_pos u
  exact ⟨div_nonneg (expNegInvGlue.nonneg u) hd.le,
    (div_le_one hd).mpr (by linarith only [expNegInvGlue.nonneg (1 - u)])⟩

lemma exists_ramp_deriv_bound : ∃ C_r : ℝ, 0 < C_r ∧ ∀ u : ℝ, |deriv ramp u| ≤ C_r := by
  have hcont : Continuous (deriv ramp) := contDiff_ramp.continuous_deriv one_le_smTop
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn (s := Set.Icc (0 : ℝ) 1)
  refine ⟨max M 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun u => ?_⟩
  by_cases h0 : u < 0
  · have heq : ramp =ᶠ[𝓝 u] fun _ => 0 :=
      Filter.eventually_of_mem (Iio_mem_nhds h0) fun v hv => ramp_zero_of_nonpos hv.le
    rw [heq.deriv_eq, deriv_const, abs_zero]; positivity
  · by_cases h1 : 1 < u
    · have heq : ramp =ᶠ[𝓝 u] fun _ => 1 :=
        Filter.eventually_of_mem (Ioi_mem_nhds h1) fun v hv => ramp_one_of_ge_one hv.le
      rw [heq.deriv_eq, deriv_const, abs_zero]; positivity
    · push Not at h0 h1
      have hb := hM u ⟨h0, h1⟩
      rw [Real.norm_eq_abs] at hb
      exact hb.trans (le_max_left _ _)

/-- Smooth core cutoff vanishing on `‖z - x‖ ≤ 1 / (2 K)` and equal to `1` on `‖z - x‖ ≥ 1 / K`. -/
noncomputable def coreCut (K : ℝ) (x z : ℂ) : ℝ :=
  ramp ((‖z - x‖ ^ 2 - (1 / (2 * K)) ^ 2) / ((1 / K) ^ 2 - (1 / (2 * K)) ^ 2))

lemma contDiff_coreCut {K : ℝ} (_hK : 0 < K) (x : ℂ) : ContDiff ℝ smTop (coreCut K x) := by
  have hns : ContDiff ℝ smTop (fun z : ℂ => ‖z - x‖ ^ 2) := by
    have : (fun z : ℂ => ‖z - x‖ ^ 2) = fun z => (z.re - x.re) ^ 2 + (z.im - x.im) ^ 2 := funext fun z => by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
    rw [this]
    exact ((Complex.reCLM.contDiff.sub contDiff_const).pow 2).add ((Complex.imCLM.contDiff.sub contDiff_const).pow 2)
  exact contDiff_ramp.comp ((hns.sub contDiff_const).div_const _)

lemma coreCut_zero_of_le {K : ℝ} (hK : 0 < K) (x z : ℂ) (hz : ‖z - x‖ ≤ 1 / (2 * K)) :
    coreCut K x z = 0 := by
  apply ramp_zero_of_nonpos
  have hden : 0 < (1 / K) ^ 2 - (1 / (2 * K)) ^ 2 := by
    have : (1 / (2 * K)) ^ 2 < (1 / K) ^ 2 := by
      have : 1 / (2 * K) < 1 / K := by field_simp [hK.ne']; norm_num
      exact pow_lt_pow_left₀ this (by positivity) (by norm_num)
    linarith only [this]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg _) hz 2)) hden.le

lemma coreCut_one_of_ge {K : ℝ} (hK : 0 < K) (x z : ℂ) (hz : 1 / K ≤ ‖z - x‖) :
    coreCut K x z = 1 := by
  apply ramp_one_of_ge_one
  have hden : 0 < (1 / K) ^ 2 - (1 / (2 * K)) ^ 2 := by
    have : 1 / (2 * K) < 1 / K := by field_simp [hK.ne']; norm_num
    have hsq := pow_lt_pow_left₀ this (by positivity : 0 ≤ 1 / (2 * K)) (by norm_num : 2 ≠ 0)
    linarith only [hsq]
  rw [one_le_div hden]
  linarith only [pow_le_pow_left₀ (by positivity) hz 2]

lemma coreCut_mem_Icc (K : ℝ) (x z : ℂ) : 0 ≤ coreCut K x z ∧ coreCut K x z ≤ 1 := ramp_mem_Icc _

private lemma hasDerivAt_add_sq (a : ℝ) : HasDerivAt (fun t : ℝ => (a + t) ^ 2) (2 * a) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => a + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add a
  have h2 := h1.mul h1
  have h3 : HasDerivAt (fun t : ℝ => (a + t) * (a + t)) (2 * a) 0 :=
    h2.congr_deriv (by ring)
  simpa only [sq] using h3

private lemma hasDerivAt_ramp_comp {f : ℝ → ℝ} {df : ℝ} (hf : HasDerivAt f df 0) :
    HasDerivAt (fun t : ℝ => ramp (f t)) (deriv ramp (f 0) * df) 0 :=
  ((contDiff_ramp.differentiable smTop_ne_zero (f 0)).hasDerivAt).comp (0 : ℝ) hf

lemma coreCut_grad_bound {C_r K : ℝ} (hK : 0 < K) (hCr : ∀ u, |deriv ramp u| ≤ C_r) (x z : ℂ) :
    |dx (coreCut K x) z| ≤ 4 * C_r * K ∧ |dy (coreCut K x) z| ≤ 4 * C_r * K := by
  let a : ℝ := (1 / (2 * K)) ^ 2
  let d : ℝ := (1 / K) ^ 2 - a
  have hd_eq : d = 3 / (4 * K ^ 2) := by dsimp [d, a]; field_simp [hK.ne']; ring
  have hd_pos : 0 < d := by rw [hd_eq]; positivity
  by_cases hgt : 1 / K < ‖z - x‖
  · have heq : coreCut K x =ᶠ[𝓝 z] fun _ => 1 :=
      Filter.eventually_of_mem ((isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds hgt)
        fun w hw => coreCut_one_of_ge hK x w hw.le
    have hdx0 : dx (coreCut K x) z = 0 := by
      have ht : Tendsto (fun t : ℝ => z + (t : ℂ)) (𝓝 0) (𝓝 z) := by
        simpa only [Complex.ofReal_zero, add_zero] using (tendsto_const_nhds (x := z)).add (Complex.continuous_ofReal.tendsto 0)
      have h1 : (fun t : ℝ => coreCut K x (z + (t : ℂ))) =ᶠ[𝓝 0] fun _ => (1 : ℝ) := ht.eventually heq
      dsimp [dx]; rw [h1.deriv_eq, deriv_const]
    have hdy0 : dy (coreCut K x) z = 0 := by
      have ht : Tendsto (fun t : ℝ => z + Complex.I * (t : ℂ)) (𝓝 0) (𝓝 z) := by
        simpa only [Complex.ofReal_zero, mul_zero, add_zero] using
          (tendsto_const_nhds (x := z)).add ((tendsto_const_nhds (x := Complex.I)).mul (Complex.continuous_ofReal.tendsto 0))
      have h1 : (fun t : ℝ => coreCut K x (z + Complex.I * (t : ℂ))) =ᶠ[𝓝 0] fun _ => (1 : ℝ) := ht.eventually heq
      dsimp [dy]; rw [h1.deriv_eq, deriv_const]
    rw [hdx0, hdy0, abs_zero]
    have hCr_nn : 0 ≤ C_r := (abs_nonneg _).trans (hCr 0)
    exact ⟨by positivity, by positivity⟩
  · push Not at hgt
    have hdx_eq : dx (coreCut K x) z = deriv ramp ((‖z - x‖ ^ 2 - a) / d) * (2 * (z.re - x.re) / d) := by
      have h1 : (fun t : ℝ => (‖z + (t : ℂ) - x‖ ^ 2 - a) / d) =
          fun t : ℝ => (((z.re - x.re + t) ^ 2 + (z.im - x.im) ^ 2) - a) / d := funext fun t => by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]; ring
      have hd1 : HasDerivAt (fun t : ℝ => (((z.re - x.re + t) ^ 2 + (z.im - x.im) ^ 2) - a) / d)
          (2 * (z.re - x.re) / d) 0 :=
        (((hasDerivAt_add_sq (z.re - x.re)).add_const _).sub_const _).div_const d
      have hcomp := hasDerivAt_ramp_comp hd1
      have hfun : (fun t : ℝ => ramp ((‖z + (t : ℂ) - x‖ ^ 2 - a) / d)) =
          fun t : ℝ => ramp ((((z.re - x.re + t) ^ 2 + (z.im - x.im) ^ 2) - a) / d) :=
        funext fun t => congrArg ramp (congrFun h1 t)
      dsimp [dx, coreCut]; rw [hfun, hcomp.deriv]
      congr 2; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
    have hdy_eq : dy (coreCut K x) z = deriv ramp ((‖z - x‖ ^ 2 - a) / d) * (2 * (z.im - x.im) / d) := by
      have h1 : (fun t : ℝ => (‖z + Complex.I * (t : ℂ) - x‖ ^ 2 - a) / d) =
          fun t : ℝ => ((z.re - x.re) ^ 2 + (z.im - x.im + t) ^ 2 - a) / d := funext fun t => by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]; ring
      have hd1 : HasDerivAt (fun t : ℝ => ((z.re - x.re) ^ 2 + (z.im - x.im + t) ^ 2 - a) / d)
          (2 * (z.im - x.im) / d) 0 :=
        (((hasDerivAt_add_sq (z.im - x.im)).const_add _).sub_const _).div_const d
      have hcomp := hasDerivAt_ramp_comp hd1
      have hfun : (fun t : ℝ => ramp ((‖z + Complex.I * (t : ℂ) - x‖ ^ 2 - a) / d)) =
          fun t : ℝ => ramp (((z.re - x.re) ^ 2 + (z.im - x.im + t) ^ 2 - a) / d) :=
        funext fun t => congrArg ramp (congrFun h1 t)
      dsimp [dy, coreCut]; rw [hfun, hcomp.deriv]
      congr 2; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
    have hCr_nn : 0 ≤ C_r := (abs_nonneg _).trans (hCr 0)
    have hre : |z.re - x.re| ≤ 1 / K := (Complex.abs_re_le_norm (z - x)).trans hgt
    have him : |z.im - x.im| ≤ 1 / K := (Complex.abs_im_le_norm (z - x)).trans hgt
    have hfac : 2 * (1 / K) / d ≤ 4 * K := by rw [hd_eq]; field_simp [hK.ne']; norm_num
    constructor
    · rw [hdx_eq, abs_mul, abs_div, abs_of_pos hd_pos, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact (mul_le_mul (hCr _) (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hre (by norm_num)) hd_pos.le)
        (by positivity) hCr_nn).trans ((mul_le_mul_of_nonneg_left hfac hCr_nn).trans_eq (by ring))
    · rw [hdy_eq, abs_mul, abs_div, abs_of_pos hd_pos, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact (mul_le_mul (hCr _) (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left him (by norm_num)) hd_pos.le)
        (by positivity) hCr_nn).trans ((mul_le_mul_of_nonneg_left hfac hCr_nn).trans_eq (by ring))

/-- Smooth single-vortex multiplier `g(z) * (z - x) / ‖z - x‖` (zero on `B(x, 1/(2K))`). -/
noncomputable def wPt (K : ℝ) (x z : ℂ) : ℂ :=
  if z = x then 0 else (coreCut K x z : ℂ) * ((z - x) / (‖z - x‖ : ℂ))

lemma norm_wPt (K : ℝ) (x z : ℂ) : ‖wPt K x z‖ = coreCut K x z := by
  dsimp [wPt]; split_ifs with h
  · rw [h, norm_zero]
    by_cases hK : 0 < K
    · exact (coreCut_zero_of_le hK x x (by simp; positivity)).symm
    · simp only [coreCut]
      exact (ramp_zero_of_nonpos (by
        have : ‖x - x‖ = 0 := by simp
        simp only [this, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_sub]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by
          have : (1 / K) ^ 2 - (1 / (2 * K)) ^ 2 = 3 / (4 * K ^ 2) := by
            by_cases h0 : K = 0
            · simp [h0]
            · field_simp [h0]; ring
          rw [this]; positivity))).symm
  · rw [norm_mul, Complex.norm_of_nonneg (coreCut_mem_Icc K x z).1, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)), mul_one]

lemma contDiff_wPt {K : ℝ} (hK : 0 < K) (x : ℂ) : ContDiff ℝ smTop (wPt K x) := by
  rw [contDiff_iff_contDiffAt]; intro z
  by_cases h : ‖z - x‖ < 1 / (2 * K)
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).mem_nhds h] with w hw
    dsimp [wPt]; split_ifs with heq
    · rfl
    · rw [coreCut_zero_of_le hK x w hw.le]; simp
  · push Not at h
    have hne : z - x ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) h)
    have hsub_ne : ∀ᶠ w in 𝓝 z, w ≠ x :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds z (show (0 : ℝ) < 1 / (4 * K) by positivity))
        fun w hw heq => by
          have h1 : ‖w - z‖ < 1 / (4 * K) := by simpa [Metric.mem_ball, dist_eq_norm] using hw
          rw [heq, norm_sub_rev] at h1
          linarith only [h1, h, show 1 / (4 * K) < 1 / (2 * K) by field_simp [hK.ne']; norm_num]
    have hns_cd : ContDiffAt ℝ smTop (fun w : ℂ => ‖w - x‖ ^ 2) z := by
      have : (fun w : ℂ => ‖w - x‖ ^ 2) = fun w => (w.re - x.re) ^ 2 + (w.im - x.im) ^ 2 := funext fun w => by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
      rw [this]
      exact (((Complex.reCLM.contDiff.sub contDiff_const).pow 2).add
        ((Complex.imCLM.contDiff.sub contDiff_const).pow 2)).contDiffAt
    have hnorm_cd : ContDiffAt ℝ smTop (fun w : ℂ => ‖w - x‖) z := by
      have hsq_pos : ‖z - x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
      have := (Real.contDiffAt_sqrt (n := smTop) hsq_pos).comp z hns_cd
      simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using this
    have hinv_cd : ContDiffAt ℝ smTop (fun w : ℂ => (w - x) / (‖w - x‖ : ℂ)) z :=
      ContDiffAt.mul (contDiffAt_id.sub contDiffAt_const)
        ((Complex.ofRealCLM.contDiff.contDiffAt.comp z hnorm_cd).inv
          (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hne)))
    have hcd : ContDiffAt ℝ smTop (fun w => (coreCut K x w : ℂ) * ((w - x) / (‖w - x‖ : ℂ))) z :=
      (Complex.ofRealCLM.contDiff.contDiffAt.comp z (contDiff_coreCut hK x).contDiffAt).mul hinv_cd
    exact hcd.congr_of_eventuallyEq (hsub_ne.mono fun w hw => by dsimp [wPt]; exact ite_eq_right hw)

/-- Vortex angular 1-form components `η_x = (-(y-y₀)/r², (x-x₀)/r²) = ∇⊥ log |z - x|`. -/
noncomputable def etaX (x z : ℂ) : ℝ := -(z.im - x.im) / ‖z - x‖ ^ 2
noncomputable def etaY (x z : ℂ) : ℝ := (z.re - x.re) / ‖z - x‖ ^ 2

/-- Logarithmic derivative of `wPt`: `∂_x wPt = (dx g / g + i η_x) wPt`, `∂_y wPt = (dy g / g + i η_y) wPt`. -/
lemma deriv_wPt_x {K : ℝ} (hK : 0 < K) (x z : ℂ) :
    deriv (fun t : ℝ => wPt K x (z + (t : ℂ))) 0 =
      (if z = x then 0 else ((dx (coreCut K x) z : ℂ) * ((z - x) / (‖z - x‖ : ℂ)) +
        Complex.I * (etaX x z : ℂ) * wPt K x z)) := by
  by_cases h : ‖z - x‖ < 1 / (2 * K)
  · have hq : wPt K x =ᶠ[𝓝 z] fun _ => 0 :=
      Filter.eventually_of_mem ((isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).mem_nhds h)
        fun w hw => by
          dsimp [wPt]; split_ifs; rfl; rw [coreCut_zero_of_le hK x w hw.le]; simp
    have ht : Tendsto (fun t : ℝ => z + (t : ℂ)) (𝓝 0) (𝓝 z) := by
      simpa only [Complex.ofReal_zero, add_zero] using (tendsto_const_nhds (x := z)).add (Complex.continuous_ofReal.tendsto 0)
    have h1 : (fun t : ℝ => wPt K x (z + (t : ℂ))) =ᶠ[𝓝 0] fun _ => (0 : ℂ) := hq.comp_tendsto ht
    have hd0 : deriv (fun t : ℝ => wPt K x (z + (t : ℂ))) 0 = 0 := by
      have := h1.deriv_eq; simpa [Function.comp_def] using this
    rw [hd0]
    split_ifs with heq
    · rfl
    · have hdx0 : dx (coreCut K x) z = 0 := by
        have hq' : coreCut K x =ᶠ[𝓝 z] fun _ => 0 :=
          Filter.eventually_of_mem ((isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).mem_nhds h)
            fun w hw => coreCut_zero_of_le hK x w hw.le
        dsimp [dx]
        have h0' : deriv (fun t : ℝ => coreCut K x (z + (t : ℂ))) 0 = 0 := by
          have := (hq'.comp_tendsto ht).deriv_eq; simpa [Function.comp_def] using this
        rw [h0']
      rw [hdx0, show wPt K x z = 0 from by dsimp [wPt]; rw [ite_eq_right heq, coreCut_zero_of_le hK x z h.le]; simp]
      simp
  · push Not at h
    have hne : z ≠ x := fun heq => by rw [heq, sub_self, norm_zero] at h; linarith only [h, show (0 : ℝ) < 1 / (2 * K) by positivity]
    rw [ite_eq_right hne]
    have ht : Tendsto (fun t : ℝ => z + (t : ℂ)) (𝓝 0) (𝓝 z) := by
      simpa only [Complex.ofReal_zero, add_zero] using (tendsto_const_nhds (x := z)).add (Complex.continuous_ofReal.tendsto 0)
    have hev : (fun t : ℝ => wPt K x (z + (t : ℂ))) =ᶠ[𝓝 0]
        fun t : ℝ => (coreCut K x (z + (t : ℂ)) : ℂ) * ((z + (t : ℂ) - x) / (‖z + (t : ℂ) - x‖ : ℂ)) :=
      (ht.eventually (isOpen_ne.mem_nhds hne)).mono fun t hne_t => by dsimp [wPt]; exact ite_eq_right hne_t
    rw [hev.deriv_eq]
    have hdg : HasDerivAt (fun t : ℝ => coreCut K x (z + (t : ℂ))) (dx (coreCut K x) z) 0 := by
      have hlin : HasDerivAt (fun t : ℝ => z + (t : ℂ)) (1 : ℂ) 0 := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add z
      have hfd : HasFDerivAt (coreCut K x) (fderiv ℝ (coreCut K x) z) (z + ((0 : ℝ) : ℂ)) := by
        simpa using ((contDiff_coreCut hK x).differentiable smTop_ne_zero z).hasFDerivAt
      exact (HasFDerivAt.comp_hasDerivAt (0 : ℝ) hfd hlin).congr_deriv
        (dx_eq_fderiv ((contDiff_coreCut hK x).differentiable smTop_ne_zero z)).symm
    have hr_pos : 0 < ‖z - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hd_nsq : HasDerivAt (fun t : ℝ => ‖z + (t : ℂ) - x‖ ^ 2) (2 * (z.re - x.re)) 0 := by
      have h1 : (fun t : ℝ => ‖z + (t : ℂ) - x‖ ^ 2) = fun t => (z.re - x.re + t) ^ 2 + (z.im - x.im) ^ 2 :=
        funext fun t => by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]; ring
      rw [h1]; exact (hasDerivAt_add_sq (z.re - x.re)).add_const ((z.im - x.im) ^ 2)
    have hd_n : HasDerivAt (fun t : ℝ => ‖z + (t : ℂ) - x‖) ((z.re - x.re) / ‖z - x‖) 0 := by
      have h1 : (fun t : ℝ => ‖z + (t : ℂ) - x‖) = fun t : ℝ => Real.sqrt (‖z + (t : ℂ) - x‖ ^ 2) :=
        funext fun t : ℝ => (Real.sqrt_sq (norm_nonneg _)).symm
      rw [h1]
      have hs := hd_nsq.sqrt (by simpa using pow_ne_zero 2 hr_pos.ne')
      exact hs.congr_deriv (by simp only [Complex.ofReal_zero, add_zero, Real.sqrt_sq hr_pos.le]; field_simp [hr_pos.ne'])
    have hd_lin : HasDerivAt (fun t : ℝ => z + (t : ℂ) - x) 1 0 := by
      simpa using ((hasDerivAt_const (0 : ℝ) z).add (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_id 0))).sub_const x
    have hd_u : HasDerivAt (fun t : ℝ => (z + (t : ℂ) - x) / (‖z + (t : ℂ) - x‖ : ℂ))
        ((1 * (‖z - x‖ : ℂ) - (z - x) * (((z.re - x.re) / ‖z - x‖ : ℝ) : ℂ)) / ((‖z - x‖ : ℂ) ^ 2)) 0 := by
      have h0 := hd_lin.div hd_n.ofReal_comp (by simp only [Complex.ofReal_zero, add_zero]; exact Complex.ofReal_ne_zero.mpr hr_pos.ne')
      have h0' : HasDerivAt (fun t : ℝ => (z + (t : ℂ) - x) / (‖z + (t : ℂ) - x‖ : ℂ))
          ((1 * (‖z + ((0 : ℝ) : ℂ) - x‖ : ℂ) - (z + ((0 : ℝ) : ℂ) - x) * (((z.re - x.re) / ‖z - x‖ : ℝ) : ℂ)) /
            ((‖z + ((0 : ℝ) : ℂ) - x‖ : ℂ) ^ 2)) 0 := h0
      exact h0'.congr_deriv (by simp only [Complex.ofReal_zero, add_zero])
    have hd_prod := (hdg.ofReal_comp.mul hd_u).deriv
    change deriv (fun t : ℝ => (coreCut K x (z + (t : ℂ)) : ℂ) * ((z + (t : ℂ) - x) / (‖z + (t : ℂ) - x‖ : ℂ))) 0 = _ at hd_prod
    rw [hd_prod]
    simp only [Complex.ofReal_zero, add_zero, wPt, ite_eq_right hne, etaX]
    have hns : (z.re - x.re) ^ 2 + (z.im - x.im) ^ 2 = ‖z - x‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
    have hrc : (‖z - x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    have hkey : (1 * (‖z - x‖ : ℂ) - (z - x) * (((z.re - x.re) / ‖z - x‖ : ℝ) : ℂ)) / ((‖z - x‖ : ℂ) ^ 2) =
        Complex.I * ((-(z.im - x.im) / ‖z - x‖ ^ 2 : ℝ) : ℂ) * ((z - x) / (‖z - x‖ : ℂ)) := by
      have hnum : (‖z - x‖ : ℂ) ^ 2 - (z - x) * ((z.re - x.re : ℝ) : ℂ) =
          -((z - x) * Complex.I * ((z.im - x.im : ℝ) : ℂ)) := by
        apply Complex.ext <;> simp [← Complex.ofReal_pow, Complex.mul_re, Complex.mul_im] <;> nlinarith only [hns]
      simp only [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_sub]
      field_simp [hrc]
      simp only [Complex.ofReal_sub] at hnum
      exact hnum
    rw [hkey]; ring

lemma deriv_wPt_y {K : ℝ} (hK : 0 < K) (x z : ℂ) :
    deriv (fun t : ℝ => wPt K x (z + Complex.I * (t : ℂ))) 0 =
      (if z = x then 0 else ((dy (coreCut K x) z : ℂ) * ((z - x) / (‖z - x‖ : ℂ)) +
        Complex.I * (etaY x z : ℂ) * wPt K x z)) := by
  by_cases h : ‖z - x‖ < 1 / (2 * K)
  · have hq : wPt K x =ᶠ[𝓝 z] fun _ => 0 :=
      Filter.eventually_of_mem ((isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).mem_nhds h)
        fun w hw => by
          dsimp [wPt]; split_ifs; rfl; rw [coreCut_zero_of_le hK x w hw.le]; simp
    have ht : Tendsto (fun t : ℝ => z + Complex.I * (t : ℂ)) (𝓝 0) (𝓝 z) := by
      simpa only [Complex.ofReal_zero, mul_zero, add_zero] using
        (tendsto_const_nhds (x := z)).add ((tendsto_const_nhds (x := Complex.I)).mul (Complex.continuous_ofReal.tendsto 0))
    have h1 : (fun t : ℝ => wPt K x (z + Complex.I * (t : ℂ))) =ᶠ[𝓝 0] fun _ => (0 : ℂ) := hq.comp_tendsto ht
    have hd0 : deriv (fun t : ℝ => wPt K x (z + Complex.I * (t : ℂ))) 0 = 0 := by
      have := h1.deriv_eq; simpa [Function.comp_def] using this
    rw [hd0]
    split_ifs with heq
    · rfl
    · have hdy0 : dy (coreCut K x) z = 0 := by
        have hq' : coreCut K x =ᶠ[𝓝 z] fun _ => 0 :=
          Filter.eventually_of_mem ((isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).mem_nhds h)
            fun w hw => coreCut_zero_of_le hK x w hw.le
        dsimp [dy]
        have h0' : deriv (fun t : ℝ => coreCut K x (z + Complex.I * (t : ℂ))) 0 = 0 := by
          have := (hq'.comp_tendsto ht).deriv_eq; simpa [Function.comp_def] using this
        rw [h0']
      rw [hdy0, show wPt K x z = 0 from by dsimp [wPt]; rw [ite_eq_right heq, coreCut_zero_of_le hK x z h.le]; simp]
      simp
  · push Not at h
    have hne : z ≠ x := fun heq => by rw [heq, sub_self, norm_zero] at h; linarith only [h, show (0 : ℝ) < 1 / (2 * K) by positivity]
    rw [ite_eq_right hne]
    have ht : Tendsto (fun t : ℝ => z + Complex.I * (t : ℂ)) (𝓝 0) (𝓝 z) := by
      simpa only [Complex.ofReal_zero, mul_zero, add_zero] using
        (tendsto_const_nhds (x := z)).add ((tendsto_const_nhds (x := Complex.I)).mul (Complex.continuous_ofReal.tendsto 0))
    have hev : (fun t : ℝ => wPt K x (z + Complex.I * (t : ℂ))) =ᶠ[𝓝 0]
        fun t : ℝ => (coreCut K x (z + Complex.I * (t : ℂ)) : ℂ) * ((z + Complex.I * (t : ℂ) - x) / (‖z + Complex.I * (t : ℂ) - x‖ : ℂ)) :=
      (ht.eventually (isOpen_ne.mem_nhds hne)).mono fun t hne_t => by dsimp [wPt]; exact ite_eq_right hne_t
    rw [hev.deriv_eq]
    have hdg : HasDerivAt (fun t : ℝ => coreCut K x (z + Complex.I * (t : ℂ))) (dy (coreCut K x) z) 0 := by
      have hlin : HasDerivAt (fun t : ℝ => z + Complex.I * (t : ℂ)) Complex.I 0 := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul Complex.I).const_add z
      have hfd : HasFDerivAt (coreCut K x) (fderiv ℝ (coreCut K x) z) (z + Complex.I * ((0 : ℝ) : ℂ)) := by
        simpa using ((contDiff_coreCut hK x).differentiable smTop_ne_zero z).hasFDerivAt
      exact (HasFDerivAt.comp_hasDerivAt (0 : ℝ) hfd hlin).congr_deriv
        (dy_eq_fderiv ((contDiff_coreCut hK x).differentiable smTop_ne_zero z)).symm
    have hr_pos : 0 < ‖z - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hd_nsq : HasDerivAt (fun t : ℝ => ‖z + Complex.I * (t : ℂ) - x‖ ^ 2) (2 * (z.im - x.im)) 0 := by
      have h1 : (fun t : ℝ => ‖z + Complex.I * (t : ℂ) - x‖ ^ 2) = fun t => (z.re - x.re) ^ 2 + (z.im - x.im + t) ^ 2 :=
        funext fun t => by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]; ring
      rw [h1]; exact (hasDerivAt_add_sq (z.im - x.im)).const_add ((z.re - x.re) ^ 2)
    have hd_n : HasDerivAt (fun t : ℝ => ‖z + Complex.I * (t : ℂ) - x‖) ((z.im - x.im) / ‖z - x‖) 0 := by
      have h1 : (fun t : ℝ => ‖z + Complex.I * (t : ℂ) - x‖) = fun t : ℝ => Real.sqrt (‖z + Complex.I * (t : ℂ) - x‖ ^ 2) :=
        funext fun t : ℝ => (Real.sqrt_sq (norm_nonneg _)).symm
      rw [h1]
      have hs := hd_nsq.sqrt (by simpa using pow_ne_zero 2 hr_pos.ne')
      exact hs.congr_deriv (by simp only [Complex.ofReal_zero, mul_zero, add_zero, Real.sqrt_sq hr_pos.le]; field_simp [hr_pos.ne'])
    have hd_lin : HasDerivAt (fun t : ℝ => z + Complex.I * (t : ℂ) - x) Complex.I 0 := by
      simpa using ((hasDerivAt_const (0 : ℝ) z).add ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_id 0)).const_mul Complex.I)).sub_const x
    have hd_u : HasDerivAt (fun t : ℝ => (z + Complex.I * (t : ℂ) - x) / (‖z + Complex.I * (t : ℂ) - x‖ : ℂ))
        ((Complex.I * (‖z - x‖ : ℂ) - (z - x) * (((z.im - x.im) / ‖z - x‖ : ℝ) : ℂ)) / ((‖z - x‖ : ℂ) ^ 2)) 0 := by
      have h0 := hd_lin.div hd_n.ofReal_comp (by simp only [Complex.ofReal_zero, mul_zero, add_zero]; exact Complex.ofReal_ne_zero.mpr hr_pos.ne')
      have h0' : HasDerivAt (fun t : ℝ => (z + Complex.I * (t : ℂ) - x) / (‖z + Complex.I * (t : ℂ) - x‖ : ℂ))
          ((Complex.I * (‖z + Complex.I * ((0 : ℝ) : ℂ) - x‖ : ℂ) -
            (z + Complex.I * ((0 : ℝ) : ℂ) - x) * (((z.im - x.im) / ‖z - x‖ : ℝ) : ℂ)) /
            ((‖z + Complex.I * ((0 : ℝ) : ℂ) - x‖ : ℂ) ^ 2)) 0 := h0
      exact h0'.congr_deriv (by simp only [Complex.ofReal_zero, mul_zero, add_zero])
    have hd_prod := (hdg.ofReal_comp.mul hd_u).deriv
    change deriv (fun t : ℝ => (coreCut K x (z + Complex.I * (t : ℂ)) : ℂ) * ((z + Complex.I * (t : ℂ) - x) / (‖z + Complex.I * (t : ℂ) - x‖ : ℂ))) 0 = _ at hd_prod
    rw [hd_prod]
    simp only [Complex.ofReal_zero, mul_zero, add_zero, wPt, ite_eq_right hne, etaY]
    have hns : (z.re - x.re) ^ 2 + (z.im - x.im) ^ 2 = ‖z - x‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
    have hrc : (‖z - x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    have hkey : (Complex.I * (‖z - x‖ : ℂ) - (z - x) * (((z.im - x.im) / ‖z - x‖ : ℝ) : ℂ)) / ((‖z - x‖ : ℂ) ^ 2) =
        Complex.I * (((z.re - x.re) / ‖z - x‖ ^ 2 : ℝ) : ℂ) * ((z - x) / (‖z - x‖ : ℂ)) := by
      have hnum : Complex.I * (‖z - x‖ : ℂ) ^ 2 - (z - x) * ((z.im - x.im : ℝ) : ℂ) =
          Complex.I * (z - x) * ((z.re - x.re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [← Complex.ofReal_pow, Complex.mul_re, Complex.mul_im] <;> nlinarith only [hns]
      simp only [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_sub]
      field_simp [hrc]
      simp only [Complex.ofReal_sub] at hnum
      exact hnum
    rw [hkey]; ring

/-- Magnetic cross-term integration by parts against `Y = B U - h` (which vanishes on `frontier Ω`). -/
lemma ibp_vortex_cross {Ω : Set ℂ} (hΩ : SmoothDom Ω) {K h : ℝ} (hK : 0 < K)
    {U : Field} (hm : hMin Ω K h U) {v₁ v₂ : ℂ → ℝ}
    (hv₁ : ContDiff ℝ smTop v₁) (hv₂ : ContDiff ℝ smTop v₂) :
    ∫ z in Ω, ((starRingEnd ℂ (U.1 z) * covX U z).im * v₁ z +
      (starRingEnd ℂ (U.1 z) * covY U z).im * v₂ z) =
    ∫ z in Ω, (B U z - h) * (dx v₂ z - dy v₁ z) := by
  have hY_cd : ContDiff ℝ smTop (fun z => B U z - h) := (contDiff_B hm.1).sub contDiff_const
  have hY_fr : ∀ z ∈ frontier Ω, B U z - h = 0 := fun z hz => by linarith only [hB_frontier hΩ hK hm z hz]
  have h1 := EL.integral_mul_dy_eq_neg hΩ hY_cd hv₁ (fun z hz => by rw [hY_fr z hz, zero_mul])
  have h2 := EL.integral_mul_dx_eq_neg hΩ hY_cd hv₂ (fun z hz => by rw [hY_fr z hz, zero_mul])
  have hdy : ∀ z ∈ Ω, dy (fun w => B U w - h) z = (starRingEnd ℂ (U.1 z) * covX U z).im := fun z hz => by
    rw [show dy (fun w => B U w - h) z = dy (B U) z from by dsimp [dy]; exact deriv_sub_const h]
    exact hdy_B hΩ hK hm z (subset_closure hz)
  have hdx : ∀ z ∈ Ω, dx (fun w => B U w - h) z = -(starRingEnd ℂ (U.1 z) * covY U z).im := fun z hz => by
    rw [show dx (fun w => B U w - h) z = dx (B U) z from by dsimp [dx]; exact deriv_sub_const h]
    exact hdx_B hΩ hK hm z (subset_closure hz)
  have hi1 : IntegrableOn (fun z => (starRingEnd ℂ (U.1 z) * covX U z).im * v₁ z) Ω :=
    intOn_of_contOn_compact hΩ.2.2.1 ((Complex.continuous_im.comp ((Complex.continuous_conj.comp hm.1.1.continuous).mul (contDiff_covX hm.1).continuous)).mul hv₁.continuous).continuousOn
  have hi2 : IntegrableOn (fun z => (starRingEnd ℂ (U.1 z) * covY U z).im * v₂ z) Ω :=
    intOn_of_contOn_compact hΩ.2.2.1 ((Complex.continuous_im.comp ((Complex.continuous_conj.comp hm.1.1.continuous).mul (contDiff_covY hm.1).continuous)).mul hv₂.continuous).continuousOn
  have hj1 : IntegrableOn (fun z => (B U z - h) * dx v₂ z) Ω :=
    intOn_of_contOn_compact hΩ.2.2.1 (hY_cd.continuous.mul (contDiff_dx hv₂).continuous).continuousOn
  have hj2 : IntegrableOn (fun z => (B U z - h) * dy v₁ z) Ω :=
    intOn_of_contOn_compact hΩ.2.2.1 (hY_cd.continuous.mul (contDiff_dy hv₁).continuous).continuousOn
  rw [MeasureTheory.integral_add hi1 hi2]
  have heq1 : ∫ z in Ω, (starRingEnd ℂ (U.1 z) * covX U z).im * v₁ z =
      -∫ z in Ω, (B U z - h) * dy v₁ z := by
    rw [show ∫ z in Ω, (starRingEnd ℂ (U.1 z) * covX U z).im * v₁ z =
        ∫ z in Ω, dy (fun w => B U w - h) z * v₁ z from
      setIntegral_congr_fun hΩ.1.measurableSet fun z hz => by rw [hdy z hz]]
    linarith only [h1]
  have heq2 : ∫ z in Ω, (starRingEnd ℂ (U.1 z) * covY U z).im * v₂ z =
      ∫ z in Ω, (B U z - h) * dx v₂ z := by
    rw [show ∫ z in Ω, (starRingEnd ℂ (U.1 z) * covY U z).im * v₂ z =
        -∫ z in Ω, dx (fun w => B U w - h) z * v₂ z from by
      rw [← MeasureTheory.integral_neg]
      exact setIntegral_congr_fun hΩ.1.measurableSet fun z hz => by rw [hdx z hz]; ring]
    linarith only [h2]
  rw [heq1, heq2, show ∫ z in Ω, (B U z - h) * (dx v₂ z - dy v₁ z) =
      ∫ z in Ω, ((B U z - h) * dx v₂ z - (B U z - h) * dy v₁ z) from
    setIntegral_congr_fun hΩ.1.measurableSet fun _ _ => by ring,
    MeasureTheory.integral_sub hj1 hj2]
  ring

end GeoMovingDisc

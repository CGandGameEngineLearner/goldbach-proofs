import Mathlib
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.DomainAndBessel
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.DiskIBP
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.EulerLagrange
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.EulerLagrangePDE
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.EulerLagrangeStrong
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.PhaseAndCoulomb
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.DirichletGreen
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.DirichletGreenBase
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.DirichletGreenPDE
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.GreenLowerBound

namespace SingleWellRefute

open Set MeasureTheory Filter Topology Metric
open scoped ContDiff

/-- Bounds on quinticCut, quinticCut1, quinticCut2. -/
lemma quinticCut_mem_Icc (t : ℝ) : 0 ≤ quinticCut t ∧ quinticCut t ≤ 1 := by
  unfold quinticCut
  split_ifs with h1 h2
  · exact ⟨by norm_num, le_refl _⟩
  · exact ⟨le_refl _, by norm_num⟩
  · have hu0 : 0 < (t - 1) / 3 := by linarith
    have hu1 : (t - 1) / 3 < 1 := by linarith
    set u := (t - 1) / 3
    have hlo : 1 - 10 * u ^ 3 + 15 * u ^ 4 - 6 * u ^ 5 = (1 - u) ^ 3 * (1 + 3 * u + 6 * u ^ 2) := by ring
    have hhi : 1 - (1 - 10 * u ^ 3 + 15 * u ^ 4 - 6 * u ^ 5) = u ^ 3 * (6 * (u - 5 / 4) ^ 2 + 5 / 8) := by ring
    exact ⟨by rw [hlo]; positivity, by linarith [show 0 ≤ u ^ 3 * (6 * (u - 5 / 4) ^ 2 + 5 / 8) by positivity]⟩

lemma quinticCut1_abs_le_one (t : ℝ) : |quinticCut1 t| ≤ 1 := by
  unfold quinticCut1
  split_ifs with h1 h2
  · simp
  · simp
  · set u := (t - 1) / 3
    have hu0 : 0 < u := by unfold u; linarith
    have hu1 : u < 1 := by unfold u; linarith
    have hp : u * (1 - u) ≤ 1 / 4 := by nlinarith [sq_nonneg (u - 1 / 2)]
    have hp0 : 0 ≤ u * (1 - u) := by positivity
    rw [show -10 * u ^ 2 * (1 - u) ^ 2 = -(10 * (u * (1 - u)) ^ 2) by ring, abs_neg,
        abs_of_nonneg (by positivity)]
    nlinarith [sq_nonneg (u * (1 - u))]

lemma quinticCut2_abs_le_two (t : ℝ) : |quinticCut2 t| ≤ 2 := by
  unfold quinticCut2
  split_ifs with h1 h2
  · simp
  · simp
  · set u := (t - 1) / 3
    have hu0 : 0 < u := by unfold u; linarith
    have hu1 : u < 1 := by unfold u; linarith
    have hp : u * (1 - u) ≤ 1 / 4 := by nlinarith [sq_nonneg (u - 1 / 2)]
    have hp0 : 0 ≤ u * (1 - u) := by positivity
    have h12 : |1 - 2 * u| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    calc |(-20 / 3 : ℝ) * u * (1 - u) * (1 - 2 * u)|
        = (20 / 3 : ℝ) * (u * (1 - u)) * |1 - 2 * u| := by
            rw [show (-20 / 3 : ℝ) * u * (1 - u) * (1 - 2 * u) = -((20 / 3 : ℝ) * (u * (1 - u)) * (1 - 2 * u)) by ring,
                abs_neg, abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ (20 / 3 : ℝ) * (1 / 4) * 1 := by gcongr
      _ ≤ 2 := by norm_num

lemma bumpC2_mem_Icc (z₀ : ℂ) (r : ℝ) (w : ℂ) : 0 ≤ bumpC2 z₀ r w ∧ bumpC2 z₀ r w ≤ 1 :=
  quinticCut_mem_Icc _

lemma bumpC2_deriv_bounds {z₀ : ℂ} {r : ℝ} (hr : 0 < r) (w : ℂ) :
    |dx (bumpC2 z₀ r) w| ≤ 4 / r ∧ |dy (bumpC2 z₀ r) w| ≤ 4 / r ∧ |lap (bumpC2 z₀ r) w| ≤ 36 / r ^ 2 := by
  set η := bumpC2 z₀ r
  have hdx_eq : ∀ u : ℂ, dx η u = 2 * (u.re - z₀.re) / r ^ 2 * quinticCut1 (‖u - z₀‖ ^ 2 / r ^ 2) := fun u => by
    unfold η bumpC2 dx
    have h1 : HasDerivAt (fun t : ℝ => ‖u + (t : ℂ) - z₀‖ ^ 2 / r ^ 2) (2 * (u.re - z₀.re) / r ^ 2) 0 := by
      rw [show (fun t : ℝ => ‖u + (t : ℂ) - z₀‖ ^ 2 / r ^ 2) = fun t => (((u.re - z₀.re) + t) ^ 2 + (u.im - z₀.im) ^ 2) / r ^ 2 from
        funext fun t => by rw [norm_sq_eq_re_im]; simp; ring]
      exact ((((((hasDerivAt_id (0 : ℝ)).const_add (u.re - z₀.re)).pow 2).add_const _)).div_const _).congr_deriv (by simp only [id_eq]; ring)
    exact (((quinticCut_hasDerivAt _).comp 0 h1).congr_deriv (by simp; ring)).deriv
  have hdy_eq : ∀ u : ℂ, dy η u = 2 * (u.im - z₀.im) / r ^ 2 * quinticCut1 (‖u - z₀‖ ^ 2 / r ^ 2) := fun u => by
    unfold η bumpC2 dy
    have h1 : HasDerivAt (fun t : ℝ => ‖u + Complex.I * (t : ℂ) - z₀‖ ^ 2 / r ^ 2) (2 * (u.im - z₀.im) / r ^ 2) 0 := by
      rw [show (fun t : ℝ => ‖u + Complex.I * (t : ℂ) - z₀‖ ^ 2 / r ^ 2) = fun t => ((u.re - z₀.re) ^ 2 + ((u.im - z₀.im) + t) ^ 2) / r ^ 2 from
        funext fun t => by rw [norm_sq_eq_re_im]; simp; ring]
      exact (((((((hasDerivAt_id (0 : ℝ)).const_add (u.im - z₀.im)).pow 2).const_add _)).div_const _)).congr_deriv (by simp only [id_eq]; ring)
    exact (((quinticCut_hasDerivAt _).comp 0 h1).congr_deriv (by simp; ring)).deriv
  have hdxx_eq : dx (dx η) w = 2 / r ^ 2 * quinticCut1 (‖w - z₀‖ ^ 2 / r ^ 2) +
      4 * (w.re - z₀.re) ^ 2 / r ^ 4 * quinticCut2 (‖w - z₀‖ ^ 2 / r ^ 2) := by
    rw [show dx η = fun u => 2 * (u.re - z₀.re) / r ^ 2 * quinticCut1 (‖u - z₀‖ ^ 2 / r ^ 2) from funext hdx_eq]
    unfold dx
    have ha : HasDerivAt (fun t : ℝ => 2 * ((w + (t : ℂ)).re - z₀.re) / r ^ 2) (2 / r ^ 2) 0 := by
      rw [show (fun t : ℝ => 2 * ((w + (t : ℂ)).re - z₀.re) / r ^ 2) = fun t => 2 * ((w.re - z₀.re) + t) / r ^ 2 from
        funext fun t => by simp; ring]
      exact ((((hasDerivAt_id (0 : ℝ)).const_add (w.re - z₀.re)).const_mul 2).div_const _).congr_deriv (by ring)
    have harg : HasDerivAt (fun t : ℝ => ‖w + (t : ℂ) - z₀‖ ^ 2 / r ^ 2) (2 * (w.re - z₀.re) / r ^ 2) 0 := by
      rw [show (fun t : ℝ => ‖w + (t : ℂ) - z₀‖ ^ 2 / r ^ 2) = fun t => (((w.re - z₀.re) + t) ^ 2 + (w.im - z₀.im) ^ 2) / r ^ 2 from
        funext fun t => by rw [norm_sq_eq_re_im]; simp; ring]
      exact ((((((hasDerivAt_id (0 : ℝ)).const_add (w.re - z₀.re)).pow 2).add_const _)).div_const _).congr_deriv (by simp only [id_eq]; ring)
    exact ((ha.mul ((quinticCut1_hasDerivAt _).comp 0 harg)).congr_deriv (by simp; ring)).deriv
  have hdyy_eq : dy (dy η) w = 2 / r ^ 2 * quinticCut1 (‖w - z₀‖ ^ 2 / r ^ 2) +
      4 * (w.im - z₀.im) ^ 2 / r ^ 4 * quinticCut2 (‖w - z₀‖ ^ 2 / r ^ 2) := by
    rw [show dy η = fun u => 2 * (u.im - z₀.im) / r ^ 2 * quinticCut1 (‖u - z₀‖ ^ 2 / r ^ 2) from funext hdy_eq]
    unfold dy
    have ha : HasDerivAt (fun t : ℝ => 2 * ((w + Complex.I * (t : ℂ)).im - z₀.im) / r ^ 2) (2 / r ^ 2) 0 := by
      rw [show (fun t : ℝ => 2 * ((w + Complex.I * (t : ℂ)).im - z₀.im) / r ^ 2) = fun t => 2 * ((w.im - z₀.im) + t) / r ^ 2 from
        funext fun t => by simp; ring]
      exact ((((hasDerivAt_id (0 : ℝ)).const_add (w.im - z₀.im)).const_mul 2).div_const _).congr_deriv (by ring)
    have harg : HasDerivAt (fun t : ℝ => ‖w + Complex.I * (t : ℂ) - z₀‖ ^ 2 / r ^ 2) (2 * (w.im - z₀.im) / r ^ 2) 0 := by
      rw [show (fun t : ℝ => ‖w + Complex.I * (t : ℂ) - z₀‖ ^ 2 / r ^ 2) = fun t => ((w.re - z₀.re) ^ 2 + ((w.im - z₀.im) + t) ^ 2) / r ^ 2 from
        funext fun t => by rw [norm_sq_eq_re_im]; simp; ring]
      exact (((((((hasDerivAt_id (0 : ℝ)).const_add (w.im - z₀.im)).pow 2).const_add _)).div_const _)).congr_deriv (by simp only [id_eq]; ring)
    exact ((ha.mul ((quinticCut1_hasDerivAt _).comp 0 harg)).congr_deriv (by simp; ring)).deriv
  by_cases hbig : 2 * r ≤ ‖w - z₀‖
  · have harg : 4 ≤ ‖w - z₀‖ ^ 2 / r ^ 2 := (le_div_iff₀ (sq_pos_of_pos hr)).2 (by nlinarith [norm_nonneg (w - z₀)])
    have hq1 : quinticCut1 (‖w - z₀‖ ^ 2 / r ^ 2) = 0 := by unfold quinticCut1; rw [ite_eq_right (by linarith), ite_eq_left harg]
    have hq2 : quinticCut2 (‖w - z₀‖ ^ 2 / r ^ 2) = 0 := by unfold quinticCut2; rw [ite_eq_right (by linarith), ite_eq_left harg]
    refine ⟨?_, ?_, ?_⟩
    · rw [hdx_eq w, hq1, mul_zero, abs_zero]; positivity
    · rw [hdy_eq w, hq1, mul_zero, abs_zero]; positivity
    · unfold lap; rw [hdxx_eq, hdyy_eq, hq1, hq2]; simp; positivity
  · push Not at hbig
    have hre : |w.re - z₀.re| ≤ 2 * r := (by simpa using Complex.abs_re_le_norm (w - z₀) : |w.re - z₀.re| ≤ ‖w - z₀‖).trans hbig.le
    have him : |w.im - z₀.im| ≤ 2 * r := (by simpa using Complex.abs_im_le_norm (w - z₀) : |w.im - z₀.im| ≤ ‖w - z₀‖).trans hbig.le
    have hq1 := quinticCut1_abs_le_one (‖w - z₀‖ ^ 2 / r ^ 2)
    have hq2 := quinticCut2_abs_le_two (‖w - z₀‖ ^ 2 / r ^ 2)
    have hnsq : ‖w - z₀‖ ^ 2 ≤ 4 * r ^ 2 := by nlinarith [norm_nonneg (w - z₀)]
    refine ⟨?_, ?_, ?_⟩
    · rw [hdx_eq w, abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hr), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc 2 * |w.re - z₀.re| / r ^ 2 * |quinticCut1 _| ≤ 2 * (2 * r) / r ^ 2 * 1 := by gcongr
        _ = 4 / r := by field_simp [hr.ne']; ring
    · rw [hdy_eq w, abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hr), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc 2 * |w.im - z₀.im| / r ^ 2 * |quinticCut1 _| ≤ 2 * (2 * r) / r ^ 2 * 1 := by gcongr
        _ = 4 / r := by field_simp [hr.ne']; ring
    · unfold lap
      have hsq : (w.re - z₀.re) ^ 2 + (w.im - z₀.im) ^ 2 = ‖w - z₀‖ ^ 2 := by
        rw [norm_sq_eq_re_im]; simp
      set t := ‖w - z₀‖ ^ 2 / r ^ 2
      have hlap_eq : dx (dx η) w + dy (dy η) w =
          4 / r ^ 2 * quinticCut1 t + 4 * ‖w - z₀‖ ^ 2 / r ^ 4 * quinticCut2 t := by
        rw [hdxx_eq, hdyy_eq]
        rw [show 2 / r ^ 2 * quinticCut1 t + 4 * (w.re - z₀.re) ^ 2 / r ^ 4 * quinticCut2 t +
            (2 / r ^ 2 * quinticCut1 t + 4 * (w.im - z₀.im) ^ 2 / r ^ 4 * quinticCut2 t) =
            4 / r ^ 2 * quinticCut1 t + 4 * ((w.re - z₀.re) ^ 2 + (w.im - z₀.im) ^ 2) / r ^ 4 * quinticCut2 t by ring, hsq]
      rw [hlap_eq]
      calc |4 / r ^ 2 * quinticCut1 t + 4 * ‖w - z₀‖ ^ 2 / r ^ 4 * quinticCut2 t|
          ≤ |4 / r ^ 2 * quinticCut1 t| + |4 * ‖w - z₀‖ ^ 2 / r ^ 4 * quinticCut2 t| := abs_add_le _ _
        _ = 4 / r ^ 2 * |quinticCut1 t| + 4 * ‖w - z₀‖ ^ 2 / r ^ 4 * |quinticCut2 t| := by
            rw [abs_mul, abs_of_pos (by positivity : 0 < 4 / r ^ 2), abs_mul,
                abs_of_nonneg (show 0 ≤ 4 * ‖w - z₀‖ ^ 2 / r ^ 4 by positivity)]
        _ ≤ 4 / r ^ 2 * 1 + 4 * (4 * r ^ 2) / r ^ 4 * 2 := by gcongr
        _ = 36 / r ^ 2 := by field_simp [hr.ne']; ring

/-- Smooth radial cutoff equal to 1 on closedBall 0 r and 0 outside ball 0 s (for 0 < r < s). -/
noncomputable def cutDiskIn (r s : ℝ) (w : ℂ) : ℝ :=
  quinticCut (1 + 3 * (w.re ^ 2 + w.im ^ 2 - r ^ 2) / (s ^ 2 - r ^ 2))

lemma cutDiskIn_contDiff (r s : ℝ) : ContDiff ℝ 2 (cutDiskIn r s) := by
  unfold cutDiskIn
  exact quinticCut_contDiff.comp (contDiff_const.add
    ((contDiff_const.mul (((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)).sub contDiff_const)).div_const _))

lemma cutDiskIn_eq_one {r s : ℝ} (hrs : r < s) (hr : 0 < r) {w : ℂ} (hw : ‖w‖ ≤ r) :
    cutDiskIn r s w = 1 := by
  unfold cutDiskIn; apply quinticCut_eq_one
  have hd : 0 < s ^ 2 - r ^ 2 := by nlinarith
  have hsq : w.re ^ 2 + w.im ^ 2 ≤ r ^ 2 := by rw [← norm_sq_eq_re_im]; nlinarith [norm_nonneg w]
  linarith [div_nonpos_of_nonpos_of_nonneg (by linarith : 3 * (w.re ^ 2 + w.im ^ 2 - r ^ 2) ≤ 0) hd.le]

lemma cutDiskIn_eq_zero {r s : ℝ} (hrs : r < s) (hr : 0 < r) {w : ℂ} (hw : s ≤ ‖w‖) :
    cutDiskIn r s w = 0 := by
  unfold cutDiskIn; apply quinticCut_eq_zero
  have hd : 0 < s ^ 2 - r ^ 2 := by nlinarith
  have hsq : s ^ 2 ≤ w.re ^ 2 + w.im ^ 2 := by rw [← norm_sq_eq_re_im]; nlinarith [norm_nonneg w]
  have : 3 ≤ 3 * (w.re ^ 2 + w.im ^ 2 - r ^ 2) / (s ^ 2 - r ^ 2) := (le_div_iff₀ hd).2 (by linarith)
  linarith

/-- Smooth radial cutoff equal to 1 for ‖w‖ ≥ r₁ and 0 for ‖w‖ ≤ r₀ (for 0 < r₀ < r₁). -/
noncomputable def cutDiskOut (r₀ r₁ : ℝ) (w : ℂ) : ℝ :=
  quinticCut (1 + 3 * (r₁ ^ 2 - (w.re ^ 2 + w.im ^ 2)) / (r₁ ^ 2 - r₀ ^ 2))

lemma cutDiskOut_contDiff (r₀ r₁ : ℝ) : ContDiff ℝ 2 (cutDiskOut r₀ r₁) := by
  unfold cutDiskOut
  exact quinticCut_contDiff.comp (contDiff_const.add
    ((contDiff_const.mul (contDiff_const.sub ((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)))).div_const _))

lemma cutDiskOut_eq_one {r₀ r₁ : ℝ} (h01 : r₀ < r₁) (hr₀ : 0 < r₀) {w : ℂ} (hw : r₁ ≤ ‖w‖) :
    cutDiskOut r₀ r₁ w = 1 := by
  unfold cutDiskOut; apply quinticCut_eq_one
  have hd : 0 < r₁ ^ 2 - r₀ ^ 2 := by nlinarith
  have hsq : r₁ ^ 2 ≤ w.re ^ 2 + w.im ^ 2 := by rw [← norm_sq_eq_re_im]; nlinarith [norm_nonneg w]
  linarith [div_nonpos_of_nonpos_of_nonneg (by linarith : 3 * (r₁ ^ 2 - (w.re ^ 2 + w.im ^ 2)) ≤ 0) hd.le]

lemma cutDiskOut_eq_zero {r₀ r₁ : ℝ} (h01 : r₀ < r₁) (hr₀ : 0 < r₀) {w : ℂ} (hw : ‖w‖ ≤ r₀) :
    cutDiskOut r₀ r₁ w = 0 := by
  unfold cutDiskOut; apply quinticCut_eq_zero
  have hd : 0 < r₁ ^ 2 - r₀ ^ 2 := by nlinarith
  have hsq : w.re ^ 2 + w.im ^ 2 ≤ r₀ ^ 2 := by rw [← norm_sq_eq_re_im]; nlinarith [norm_nonneg w]
  have : 3 ≤ 3 * (r₁ ^ 2 - (w.re ^ 2 + w.im ^ 2)) / (r₁ ^ 2 - r₀ ^ 2) := (le_div_iff₀ hd).2 (by linarith)
  linarith

private lemma contDiff_cutDiskIn_mul {r₁ r₂ : ℝ} (hr1 : 0 < r₁) (h12 : r₁ < r₂) (hr2 : r₂ < 1) {f : ℂ → ℝ}
    (hf : ContDiffOn ℝ 2 f unitDisk) :
    ContDiff ℝ 2 (fun w => cutDiskIn r₁ r₂ w * f w) := by
  rw [contDiff_iff_contDiffAt]; intro w
  by_cases hw : ‖w‖ < 1
  · exact (cutDiskIn_contDiff r₁ r₂).contDiffAt.mul
      (hf.contDiffAt (unitDisk_isOpen.mem_nhds (by simpa [unitDisk, mem_ball_zero_iff] using hw)))
  · push Not at hw
    have hev : (fun u : ℂ => cutDiskIn r₁ r₂ u * f u) =ᶠ[𝓝 w] fun _ => 0 :=
      Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds (lt_of_lt_of_le hr2 hw))
        fun u (hu : r₂ < ‖u‖) => by dsimp only; rw [cutDiskIn_eq_zero h12 hr1 hu.le, zero_mul]
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev

private lemma contDiff_cutDiskOut_mul {r₀ r₁ : ℝ} (hr0 : 1 < r₀) (h01 : r₀ < r₁) {f : ℂ → ℝ}
    (hf : ContDiffOn ℝ 2 f (ball (0 : ℂ) 3 \ closedBall (0 : ℂ) 1))
    (hsupp : ∀ w : ℂ, 2 ≤ ‖w‖ → f w = 0) :
    ContDiff ℝ 2 (fun w => cutDiskOut r₀ r₁ w * f w) := by
  rw [contDiff_iff_contDiffAt]; intro w
  by_cases hlow : ‖w‖ < r₀
  · have hev : (fun u : ℂ => cutDiskOut r₀ r₁ u * f u) =ᶠ[𝓝 w] fun _ => 0 :=
      Filter.eventually_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds hlow)
        fun u (hu : ‖u‖ < r₀) => by dsimp only; rw [cutDiskOut_eq_zero h01 (by linarith) hu.le, zero_mul]
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev
  · push Not at hlow
    by_cases hhi : 2 < ‖w‖
    · have hev : (fun u : ℂ => cutDiskOut r₀ r₁ u * f u) =ᶠ[𝓝 w] fun _ => 0 :=
        Filter.eventually_of_mem ((isOpen_lt (continuous_const (y := (2 : ℝ))) continuous_norm).mem_nhds hhi)
          fun u hu => by
            have hu' : 2 < ‖u‖ := hu
            dsimp only; rw [hsupp u hu'.le, mul_zero]
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev
    · push Not at hhi
      have hmem : w ∈ ball (0 : ℂ) 3 \ closedBall (0 : ℂ) 1 :=
        ⟨by rw [mem_ball_zero_iff]; linarith, by rw [mem_closedBall_zero_iff]; linarith⟩
      exact (cutDiskOut_contDiff r₀ r₁).contDiffAt.mul
        (hf.contDiffAt ((isOpen_ball.sdiff isClosed_closedBall).mem_nhds hmem))

private lemma green_cutoff_id_ball {g η φ : ℂ → ℝ} {r : ℝ} (hr : 0 < r)
    (hg : ContDiff ℝ 2 g) (hη : ContDiff ℝ 2 η) (hφ : ContDiff ℝ 2 φ) :
    ∫ w in ball (0 : ℂ) r,
      (η w * φ w * lap g w - g w * η w * lap φ w +
        φ w * (2 * (dx g w * dx η w + dy g w * dy η w) + g w * lap η w)) =
      r * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (let w := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
         η w * φ w * (dx g w * Real.cos θ + dy g w * Real.sin θ) -
         g w * η w * (dx φ w * Real.cos θ + dy φ w * Real.sin θ) +
         g w * φ w * (dx η w * Real.cos θ + dy η w * Real.sin θ)) := by
  have hg_d : ∀ w, DifferentiableAt ℝ g w := fun w => (hg.differentiable (by norm_num)).differentiableAt
  have hη_d : ∀ w, DifferentiableAt ℝ η w := fun w => (hη.differentiable (by norm_num)).differentiableAt
  have hφ_d : ∀ w, DifferentiableAt ℝ φ w := fun w => (hφ.differentiable (by norm_num)).differentiableAt
  have hηx := contDiff_dx (n := 1) hη; have hηy := contDiff_dy (n := 1) hη
  have hφx := contDiff_dx (n := 1) hφ; have hφy := contDiff_dy (n := 1) hφ
  have hgx := contDiff_dx (n := 1) hg; have hgy := contDiff_dy (n := 1) hg
  have hlap_prod : ∀ w, lap (fun u => η u * φ u) w =
      η w * lap φ w + 2 * (dx η w * dx φ w + dy η w * dy φ w) + φ w * lap η w := fun w => by
    have hdx_p : dx (fun u => η u * φ u) = fun u => dx η u * φ u + η u * dx φ u :=
      funext fun u => dx_mul (hη_d u) (hφ_d u)
    have hdy_p : dy (fun u => η u * φ u) = fun u => dy η u * φ u + η u * dy φ u :=
      funext fun u => dy_mul (hη_d u) (hφ_d u)
    have hd_ηx : DifferentiableAt ℝ (dx η) w := (hηx.differentiable (by norm_num)).differentiableAt
    have hd_ηy : DifferentiableAt ℝ (dy η) w := (hηy.differentiable (by norm_num)).differentiableAt
    have hd_φx : DifferentiableAt ℝ (dx φ) w := (hφx.differentiable (by norm_num)).differentiableAt
    have hd_φy : DifferentiableAt ℝ (dy φ) w := (hφy.differentiable (by norm_num)).differentiableAt
    unfold lap; rw [hdx_p, hdy_p,
      dx_add (f := fun u => dx η u * φ u) (g := fun u => η u * dx φ u) (hd_ηx.mul (hφ_d w)) ((hη_d w).mul hd_φx),
      dy_add (f := fun u => dy η u * φ u) (g := fun u => η u * dy φ u) (hd_ηy.mul (hφ_d w)) ((hη_d w).mul hd_φy),
      dx_mul hd_ηx (hφ_d w), dx_mul (hη_d w) hd_φx,
      dy_mul hd_ηy (hφ_d w), dy_mul (hη_d w) hd_φy]
    ring
  have hgid := green_second_id_ball hr (hη.mul hφ) hg
  have hix := ibp_dx_ball hr ((hg.mul hφ).of_le (by norm_num)) hηx
  have hiy := ibp_dy_ball hr ((hg.mul hφ).of_le (by norm_num)) hηy
  have hic : ∀ {p : ℂ → ℝ}, Continuous p → IntegrableOn p (ball (0 : ℂ) r) volume := fun hp =>
    (hp.continuousOn.integrableOn_compact (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall
  have hgx_c := hgx.continuous; have hgy_c := hgy.continuous
  have hηx_c := hηx.continuous; have hηy_c := hηy.continuous
  have hφx_c := hφx.continuous; have hφy_c := hφy.continuous
  have hlap_g_c : Continuous (lap g) :=
    (contDiff_dx (n := 0) hgx).continuous.add (contDiff_dy (n := 0) hgy).continuous
  have hlap_η_c : Continuous (lap η) :=
    (contDiff_dx (n := 0) hηx).continuous.add (contDiff_dy (n := 0) hηy).continuous
  have hlap_φ_c : Continuous (lap φ) :=
    (contDiff_dx (n := 0) hφx).continuous.add (contDiff_dy (n := 0) hφy).continuous
  have hi_g := hic (p := fun w => η w * φ w * lap g w - g w *
    (η w * lap φ w + 2 * (dx η w * dx φ w + dy η w * dy φ w) + φ w * lap η w))
    (((hη.continuous.mul hφ.continuous).mul hlap_g_c).sub (hg.continuous.mul
    (((hη.continuous.mul hlap_φ_c).add (continuous_const.mul ((hηx_c.mul hφx_c).add (hηy_c.mul hφy_c)))).add
      (hφ.continuous.mul hlap_η_c))))
  have hi_x := hic (((hg.continuous.mul hφ.continuous).mul (contDiff_dx (n := 0) hηx).continuous).add
    (((hgx_c.mul hφ.continuous).add (hg.continuous.mul hφx_c)).mul hηx_c))
  have hi_y := hic (((hg.continuous.mul hφ.continuous).mul (contDiff_dy (n := 0) hηy).continuous).add
    (((hgy_c.mul hφ.continuous).add (hg.continuous.mul hφy_c)).mul hηy_c))
  have hrew_L : ∫ w in ball (0 : ℂ) r,
      (η w * φ w * lap g w - g w * η w * lap φ w +
        φ w * (2 * (dx g w * dx η w + dy g w * dy η w) + g w * lap η w)) =
      (∫ w in ball (0 : ℂ) r, (η w * φ w * lap g w - g w * lap (fun u => η u * φ u) w)) +
      2 * ((∫ w in ball (0 : ℂ) r, (g w * φ w * dx (dx η) w + dx (fun u => g u * φ u) w * dx η w)) +
           (∫ w in ball (0 : ℂ) r, (g w * φ w * dy (dy η) w + dy (fun u => g u * φ u) w * dy η w))) := by
    have hdx_gp : ∀ w, dx (fun u => g u * φ u) w = dx g w * φ w + g w * dx φ w := fun w => dx_mul (hg_d w) (hφ_d w)
    have hdy_gp : ∀ w, dy (fun u => g u * φ u) w = dy g w * φ w + g w * dy φ w := fun w => dy_mul (hg_d w) (hφ_d w)
    have hi_g' : IntegrableOn (fun w => η w * φ w * lap g w - g w * lap (fun u => η u * φ u) w) (ball (0 : ℂ) r) volume :=
      hi_g.congr_fun (fun w _ => by rw [hlap_prod w]) measurableSet_ball
    have hi_x' : IntegrableOn (fun w => g w * φ w * dx (dx η) w + dx (fun u => g u * φ u) w * dx η w) (ball (0 : ℂ) r) volume :=
      hi_x.congr_fun (fun w _ => by dsimp only [Pi.add_apply, Pi.mul_apply]; rw [hdx_gp w]) measurableSet_ball
    have hi_y' : IntegrableOn (fun w => g w * φ w * dy (dy η) w + dy (fun u => g u * φ u) w * dy η w) (ball (0 : ℂ) r) volume :=
      hi_y.congr_fun (fun w _ => by dsimp only [Pi.add_apply, Pi.mul_apply]; rw [hdy_gp w]) measurableSet_ball
    have hi_xy : IntegrableOn (fun w => 2 * ((g w * φ w * dx (dx η) w + dx (fun u => g u * φ u) w * dx η w) +
        (g w * φ w * dy (dy η) w + dy (fun u => g u * φ u) w * dy η w))) (ball (0 : ℂ) r) volume :=
      (hi_x'.add hi_y').const_mul 2
    rw [← integral_add hi_x' hi_y', ← integral_const_mul, ← integral_add hi_g' hi_xy]
    refine setIntegral_congr_fun measurableSet_ball fun w _ => ?_
    rw [hlap_prod w, hdx_gp w, hdy_gp w]; unfold lap; ring
  rw [hrew_L, hgid, hix, hiy]
  have hce : Continuous (fun θ : ℝ => (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
    continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
  have hbd1 : IntervalIntegrable (fun θ : ℝ =>
      let w := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
      η w * φ w * (dx g w * Real.cos θ + dy g w * Real.sin θ) -
      g w * (dx (fun u => η u * φ u) w * Real.cos θ + dy (fun u => η u * φ u) w * Real.sin θ)) volume 0 (2 * Real.pi) :=
    ((((hη.continuous.mul hφ.continuous).comp hce).mul (((hgx_c.comp hce).mul Real.continuous_cos).add ((hgy_c.comp hce).mul Real.continuous_sin))).sub
      ((hg.continuous.comp hce).mul ((((contDiff_dx (n := 1) (hη.mul hφ)).continuous.comp hce).mul Real.continuous_cos).add
        (((contDiff_dy (n := 1) (hη.mul hφ)).continuous.comp hce).mul Real.continuous_sin)))).intervalIntegrable _ _
  have hbd2 : IntervalIntegrable (fun θ : ℝ =>
      let w := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
      g w * φ w * dx η w * Real.cos θ) volume 0 (2 * Real.pi) :=
    ((((hg.continuous.mul hφ.continuous).mul hηx_c).comp hce).mul Real.continuous_cos).intervalIntegrable _ _
  have hbd3 : IntervalIntegrable (fun θ : ℝ =>
      let w := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
      g w * φ w * dy η w * Real.sin θ) volume 0 (2 * Real.pi) :=
    ((((hg.continuous.mul hφ.continuous).mul hηy_c).comp hce).mul Real.continuous_sin).intervalIntegrable _ _
  set I1 := ∫ θ in (0 : ℝ)..(2 * Real.pi),
    (let w := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
     η w * φ w * (dx g w * Real.cos θ + dy g w * Real.sin θ) -
     g w * (dx (fun u => η u * φ u) w * Real.cos θ + dy (fun u => η u * φ u) w * Real.sin θ))
  set I2 := ∫ θ in (0 : ℝ)..(2 * Real.pi),
    (let w := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
     g w * φ w * dx η w * Real.cos θ)
  set I3 := ∫ θ in (0 : ℝ)..(2 * Real.pi),
    (let w := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
     g w * φ w * dy η w * Real.sin θ)
  have h23 : 2 * (I2 + I3) = ∫ θ in (0 : ℝ)..(2 * Real.pi),
      2 * ((let w := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I); g w * φ w * dx η w * Real.cos θ) +
           (let w := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I); g w * φ w * dy η w * Real.sin θ)) := by
    rw [← intervalIntegral.integral_add hbd2 hbd3, ← intervalIntegral.integral_const_mul]
  rw [show r * I1 + 2 * (r * I2 + r * I3) = r * (I1 + 2 * (I2 + I3)) by ring, h23,
      ← intervalIntegral.integral_add hbd1 ((hbd2.add hbd3).const_mul 2)]
  congr 1; refine intervalIntegral.integral_congr fun θ _ => ?_
  dsimp only; rw [dx_mul (hη_d _) (hφ_d _), dy_mul (hη_d _) (hφ_d _)]; ring

/-- Helper: if h is continuous on closure unitDisk, its Kelvin extension is continuous on closedBall 0 3. -/
private lemma continuousOn_kelvin_ext {h : ℂ → ℝ} (hh : ContinuousOn h (closure unitDisk)) :
    ContinuousOn (fun w : ℂ => if ‖w‖ ≤ 1 then h w else h (kelvin w)) (closedBall (0 : ℂ) 3) := by
  have h_in : ContinuousOn (fun w : ℂ => if ‖w‖ ≤ 1 then h w else h (kelvin w)) (closedBall (0 : ℂ) 1) :=
    (hh.mono (by rw [unitDisk_closure])).congr fun w hw => by
      simp [show ‖w‖ ≤ 1 by simpa [mem_closedBall_zero_iff] using hw]
  have h_out : ContinuousOn (fun w : ℂ => if ‖w‖ ≤ 1 then h w else h (kelvin w)) (closedBall (0 : ℂ) 3 \ ball (0 : ℂ) 1) := by
    have hk_c : ContinuousOn kelvin (closedBall (0 : ℂ) 3 \ ball (0 : ℂ) 1) := fun w hw =>
      (kelvin_contDiffAt (by
        intro h0; have : 1 ≤ ‖w‖ := by simpa [mem_ball_zero_iff, not_lt] using hw.2
        rw [h0, norm_zero] at this; linarith)).continuousAt.continuousWithinAt
    have hk_maps : MapsTo kelvin (closedBall (0 : ℂ) 3 \ ball (0 : ℂ) 1) (closure unitDisk) := fun w hw => by
      rw [unitDisk_closure, mem_closedBall_zero_iff, kelvin_norm]
      have : 1 ≤ ‖w‖ := by simpa [mem_ball_zero_iff, not_lt] using hw.2
      exact inv_le_one_of_one_le₀ this
    exact (hh.comp hk_c hk_maps).congr fun w hw => by
      have hw1 : 1 ≤ ‖w‖ := by simpa [mem_ball_zero_iff, not_lt] using hw.2
      split_ifs with hle
      · dsimp only [Function.comp_apply]; rw [kelvin_eq_self (le_antisymm hle hw1)]
      · rfl
  have hunion : closedBall (0 : ℂ) 3 = closedBall (0 : ℂ) 1 ∪ (closedBall (0 : ℂ) 3 \ ball (0 : ℂ) 1) := by
    ext w; simp only [mem_union, Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt]
    constructor
    · intro hw
      by_cases h1 : ‖w‖ ≤ 1
      · exact Or.inl h1
      · exact Or.inr ⟨hw, by linarith⟩
    · rintro (h1 | ⟨h3, _⟩)
      · linarith
      · exact h3
  rw [hunion]
  exact h_in.union_of_isClosed h_out isClosed_closedBall (isClosed_closedBall.sdiff isOpen_ball)

/-- Local equality implies equality of dx, dy, and lap. -/
private lemma deriv_eq_of_eventuallyEq {f g : ℂ → ℝ} {w : ℂ} (h : f =ᶠ[𝓝 w] g) :
    dx f w = dx g w ∧ dy f w = dy g w :=
  ⟨Filter.EventuallyEq.deriv_eq ((by simpa using (Complex.continuous_ofReal.continuousAt.tendsto (x := (0 : ℝ))).const_add w :
      Tendsto (fun t : ℝ => w + (t : ℂ)) (𝓝 0) (𝓝 w)).eventually h),
   Filter.EventuallyEq.deriv_eq ((by simpa using ((Complex.continuous_ofReal.continuousAt.tendsto (x := (0 : ℝ))).const_mul Complex.I).const_add w :
      Tendsto (fun t : ℝ => w + Complex.I * (t : ℂ)) (𝓝 0) (𝓝 w)).eventually h)⟩

private lemma lap_eq_of_eventuallyEq {f g : ℂ → ℝ} {w : ℂ} (h : f =ᶠ[𝓝 w] g) :
    lap f w = lap g w := by
  have hnb : ∀ᶠ u in 𝓝 w, f =ᶠ[𝓝 u] g := eventually_eventually_nhds.2 h
  have hx : dx f =ᶠ[𝓝 w] dx g := hnb.mono fun u hu => (deriv_eq_of_eventuallyEq hu).1
  have hy : dy f =ᶠ[𝓝 w] dy g := hnb.mono fun u hu => (deriv_eq_of_eventuallyEq hu).2
  unfold lap; rw [(deriv_eq_of_eventuallyEq hx).1, (deriv_eq_of_eventuallyEq hy).2]

private lemma green_repr_zero_in {z₀ : ℂ} {ρ r : ℝ} {φ φx φy φL g : ℂ → ℝ}
    (hrp : 0 < r) (hrlt : r < 1)
    (hφ_cd : ContDiffOn ℝ 2 φ unitDisk)
    (hφx_eq : ∀ w ∈ unitDisk, dx φ w = φx w) (hφy_eq : ∀ w ∈ unitDisk, dy φ w = φy w)
    (hφL_eq : ∀ w ∈ unitDisk, lap φ w = φL w)
    (hg : ContDiff ℝ 2 g) :
    let η := bumpC2 z₀ ρ
    let φStar := fun w : ℂ => if ‖w‖ ≤ 1 then φ w else φ (kelvin w)
    let lapStar := fun w : ℂ => if ‖w‖ ≤ 1 then φL w else ‖w‖⁻¹ ^ 4 * φL (kelvin w)
    let F := fun w : ℂ =>
      η w * φStar w * lap g w - g w * η w * lapStar w +
        φStar w * (2 * (dx g w * dx η w + dy g w * dy η w) + g w * lap η w)
    ∫ w in ball (0 : ℂ) r, F w =
      r * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (let w := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
         η w * φ w * (dx g w * Real.cos θ + dy g w * Real.sin θ) -
         g w * η w * (φx w * Real.cos θ + φy w * Real.sin θ) +
         g w * φ w * (dx η w * Real.cos θ + dy η w * Real.sin θ)) := by
  intro η φStar lapStar F
  have hη_cd : ContDiff ℝ 2 η := bumpC2_contDiff z₀ ρ
  set r₁ := (r + 1) / 2; set r₂ := (r + 3) / 4
  have hφ_g := contDiff_cutDiskIn_mul (r₁ := r₁) (r₂ := r₂) (by dsimp only [r₁]; linarith) (by dsimp only [r₁, r₂]; linarith) (by dsimp only [r₂]; linarith) hφ_cd
  set ψ_in : ℂ → ℝ := fun w => cutDiskIn r₁ r₂ w * φ w
  have hψ_in_eq : ∀ w ∈ ball (0 : ℂ) r₁, ψ_in w = φ w := fun w hw => by
    change cutDiskIn r₁ r₂ w * φ w = φ w
    rw [cutDiskIn_eq_one (by dsimp only [r₁, r₂]; linarith) (by dsimp only [r₁]; linarith) (le_of_lt (by simpa [mem_ball_zero_iff] using hw)), one_mul]
  have hin := green_cutoff_id_ball hrp hg hη_cd hφ_g
  have hL_in : ∫ w in ball (0 : ℂ) r, F w = ∫ w in ball (0 : ℂ) r,
      (η w * ψ_in w * lap g w - g w * η w * lap ψ_in w +
        ψ_in w * (2 * (dx g w * dx η w + dy g w * dy η w) + g w * lap η w)) :=
    setIntegral_congr_fun measurableSet_ball fun w hw => by
      have hwr : ‖w‖ < r := by simpa [mem_ball_zero_iff] using hw
      have hwr1 : w ∈ ball (0 : ℂ) r₁ := by rw [mem_ball_zero_iff]; dsimp only [r₁]; linarith
      have hev : ψ_in =ᶠ[𝓝 w] φ := Filter.eventually_of_mem (isOpen_ball.mem_nhds hwr1) fun u hu => hψ_in_eq u hu
      dsimp only [F]; simp only [φStar, lapStar, (show ‖w‖ ≤ 1 by linarith), ↓reduceIte,
        hψ_in_eq w hwr1, lap_eq_of_eventuallyEq hev, hφL_eq w (by rw [unitDisk, mem_ball_zero_iff]; linarith)]
  rw [hL_in, hin]; congr 1; refine intervalIntegral.integral_congr fun θ _ => ?_
  set w := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hwn : ‖w‖ = r := by dsimp only [w]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrp.le, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hwr1 : w ∈ ball (0 : ℂ) r₁ := by rw [mem_ball_zero_iff, hwn]; dsimp only [r₁]; linarith
  have hev : ψ_in =ᶠ[𝓝 w] φ := Filter.eventually_of_mem (isOpen_ball.mem_nhds hwr1) fun u hu => hψ_in_eq u hu
  obtain ⟨hdx_e, hdy_e⟩ := deriv_eq_of_eventuallyEq hev
  have hwd : w ∈ unitDisk := by rw [unitDisk, mem_ball_zero_iff, hwn]; exact hrlt
  dsimp only; rw [hψ_in_eq w hwr1, hdx_e, hdy_e, hφx_eq w hwd, hφy_eq w hwd]

private lemma contDiff_cut_annulus {s₀ s₁ : ℝ} {φExt : ℂ → ℝ}
    (hs0 : 0 < s₀) (hs01 : s₀ < s₁) (hs0_gt1 : 1 < s₀)
    (hφExt_cd : ContDiffOn ℝ 2 φExt (ball (0 : ℂ) 3 \ closedBall (0 : ℂ) 1)) :
    ContDiff ℝ 2 (fun w : ℂ => cutDiskOut s₀ s₁ w * (cutDiskIn (5 / 2) (11 / 4) w * φExt w)) := by
  rw [contDiff_iff_contDiffAt]; intro w
  by_cases hlow : ‖w‖ < s₀
  · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (Filter.eventually_of_mem ((isOpen_lt continuous_norm (continuous_const (y := s₀))).mem_nhds hlow) fun u (hu : ‖u‖ < s₀) => by
        simp [cutDiskOut_eq_zero (r₀ := s₀) (r₁ := s₁) hs01 hs0 hu.le])
  · push Not at hlow
    by_cases hhi : 11 / 4 < ‖w‖
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (Filter.eventually_of_mem ((isOpen_lt (continuous_const (y := (11 / 4 : ℝ))) continuous_norm).mem_nhds hhi) fun u (hu : 11 / 4 < ‖u‖) => by
          simp [cutDiskIn_eq_zero (r := 5 / 2) (s := 11 / 4) (by norm_num) (by norm_num) hu.le])
    · push Not at hhi
      have hmem : w ∈ ball (0 : ℂ) 3 \ closedBall (0 : ℂ) 1 :=
        ⟨by rw [mem_ball_zero_iff]; linarith, by rw [mem_closedBall_zero_iff]; linarith⟩
      exact (cutDiskOut_contDiff s₀ s₁).contDiffAt.mul ((cutDiskIn_contDiff (5 / 2) (11 / 4)).contDiffAt.mul
        (hφExt_cd.contDiffAt ((isOpen_ball.sdiff isClosed_closedBall).mem_nhds hmem)))

private lemma green_repr_zero_annulus_sub {r' : ℝ} {η g φ_mid : ℂ → ℝ}
    (hr'1 : 1 < r') (hr'2 : r' < 2)
    (hg : ContDiff ℝ 2 g) (hη_cd : ContDiff ℝ 2 η) (hφ_mid_cd : ContDiff ℝ 2 φ_mid)
    (h3_zero : ∀ w : ℂ, ‖w‖ = 3 → η w = 0 ∧ dx η w = 0 ∧ dy η w = 0) :
    let G_out : ℂ → ℝ := fun w =>
      η w * φ_mid w * lap g w - g w * η w * lap φ_mid w +
        φ_mid w * (2 * (dx g w * dx η w + dy g w * dy η w) + g w * lap η w)
    ∫ w in ball (0 : ℂ) 3 \ closedBall (0 : ℂ) r', G_out w =
      -(r' * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (let w := (r' : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
         η w * φ_mid w * (dx g w * Real.cos θ + dy g w * Real.sin θ) -
         g w * η w * (dx φ_mid w * Real.cos θ + dy φ_mid w * Real.sin θ) +
         g w * φ_mid w * (dx η w * Real.cos θ + dy η w * Real.sin θ))) := by
  intro G_out
  have hout_3 := green_cutoff_id_ball (by norm_num : (0 : ℝ) < 3) hg hη_cd hφ_mid_cd
  have hout_r' := green_cutoff_id_ball (by linarith : (0 : ℝ) < r') hg hη_cd hφ_mid_cd
  have h3_bd_zero : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (let w := ((3 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
       η w * φ_mid w * (dx g w * Real.cos θ + dy g w * Real.sin θ) -
       g w * η w * (dx φ_mid w * Real.cos θ + dy φ_mid w * Real.sin θ) +
       g w * φ_mid w * (dx η w * Real.cos θ + dy η w * Real.sin θ)) = 0 := by
    rw [intervalIntegral.integral_congr fun θ _ => ?_, intervalIntegral.integral_zero]
    set w := ((3 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    have hwn : ‖w‖ = 3 := by dsimp only [w]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num), Complex.norm_exp_ofReal_mul_I, mul_one]
    obtain ⟨h0, hx, hy⟩ := h3_zero w hwn
    dsimp only; rw [h0, hx, hy]; ring
  rw [h3_bd_zero, mul_zero] at hout_3
  have hgx_c := (contDiff_dx (n := 1) hg).continuous
  have hgy_c := (contDiff_dy (n := 1) hg).continuous
  have hηx_c := (contDiff_dx (n := 1) hη_cd).continuous
  have hηy_c := (contDiff_dy (n := 1) hη_cd).continuous
  have hlap_g_c : Continuous (lap g) :=
    (contDiff_dx (n := 0) (contDiff_dx (n := 1) hg)).continuous.add (contDiff_dy (n := 0) (contDiff_dy (n := 1) hg)).continuous
  have hlap_η_c : Continuous (lap η) :=
    (contDiff_dx (n := 0) (contDiff_dx (n := 1) hη_cd)).continuous.add (contDiff_dy (n := 0) (contDiff_dy (n := 1) hη_cd)).continuous
  have hG_out_int : IntegrableOn G_out (ball (0 : ℂ) 3) volume := by
    have hc : Continuous G_out :=
      (((hη_cd.continuous.mul hφ_mid_cd.continuous).mul hlap_g_c).sub
        ((hg.continuous.mul hη_cd.continuous).mul
          ((contDiff_dx (n := 0) (contDiff_dx (n := 1) hφ_mid_cd)).continuous.add
           (contDiff_dy (n := 0) (contDiff_dy (n := 1) hφ_mid_cd)).continuous))).add
      (hφ_mid_cd.continuous.mul ((continuous_const.mul ((hgx_c.mul hηx_c).add (hgy_c.mul hηy_c))).add
        (hg.continuous.mul hlap_η_c)))
    exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall 0 3)).mono_set ball_subset_closedBall
  have hmeas_eq : ∫ w in ball (0 : ℂ) 3 \ closedBall (0 : ℂ) r', G_out w =
      ∫ w in ball (0 : ℂ) 3 \ ball (0 : ℂ) r', G_out w := by
    refine setIntegral_congr_set ?_
    have hsub : ball (0 : ℂ) 3 \ closedBall (0 : ℂ) r' ⊆ ball (0 : ℂ) 3 \ ball (0 : ℂ) r' :=
      sdiff_subset_sdiff_right ball_subset_closedBall
    have hdiff : (ball (0 : ℂ) 3 \ ball (0 : ℂ) r') \ (ball (0 : ℂ) 3 \ closedBall (0 : ℂ) r') ⊆ sphere (0 : ℂ) r' := by
      intro w ⟨⟨hw3, hnb⟩, hnc⟩
      have hge : r' ≤ ‖w‖ := by simpa [mem_ball_zero_iff, not_lt] using hnb
      have hle : ‖w‖ ≤ r' := by
        by_contra hgt; push Not at hgt
        exact hnc ⟨hw3, by simpa [mem_closedBall_zero_iff, not_le] using hgt⟩
      rw [mem_sphere_zero_iff_norm]; exact le_antisymm hle hge
    exact ae_eq_set.2 ⟨measure_mono_null (fun w hw => absurd (hsub hw.1) hw.2) measure_empty,
      measure_mono_null hdiff (MeasureTheory.Measure.addHaar_sphere volume 0 r')⟩
  rw [hmeas_eq, setIntegral_sdiff measurableSet_ball hG_out_int (ball_subset_ball (by linarith)), hout_3, hout_r', zero_sub]

private lemma green_repr_zero_out_aux {r : ℝ} {η φ φx φy φL g : ℂ → ℝ}
    (hrp : 0 < r) (hrlt : r < 1) (hrpos2 : 1 / 2 < r)
    (hη_cd : ContDiff ℝ 2 η)
    (hη_zero_out : ∀ w : ℂ, 2 ≤ ‖w‖ → η w = 0 ∧ dx η w = 0 ∧ dy η w = 0 ∧ lap η w = 0)
    (hφExt_cd : ContDiffOn ℝ 2 (fun w => φ (kelvin w)) (ball (0 : ℂ) 3 \ closedBall (0 : ℂ) 1))
    (hφExt_lap : ∀ w : ℂ, 1 < ‖w‖ → lap (fun u => φ (kelvin u)) w = (if ‖w‖ ≤ 1 then φL w else ‖w‖⁻¹ ^ 4 * φL (kelvin w)))
    (hφExt_dr : ∀ (r' θ : ℝ), 1 < r' →
      let w := (r' : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
      let wk := (r'⁻¹ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
      dx (fun u => φ (kelvin u)) w * Real.cos θ + dy (fun u => φ (kelvin u)) w * Real.sin θ =
        -(r'⁻¹ ^ 2) * (φx wk * Real.cos θ + φy wk * Real.sin θ))
    (hg : ContDiff ℝ 2 g) :
    let φStar := fun w : ℂ => if ‖w‖ ≤ 1 then φ w else φ (kelvin w)
    let lapStar := fun w : ℂ => if ‖w‖ ≤ 1 then φL w else ‖w‖⁻¹ ^ 4 * φL (kelvin w)
    let F := fun w : ℂ =>
      η w * φStar w * lap g w - g w * η w * lapStar w +
        φStar w * (2 * (dx g w * dx η w + dy g w * dy η w) + g w * lap η w)
    ∫ w in ball (0 : ℂ) 3 \ closedBall (0 : ℂ) r⁻¹, F w =
      -(r⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (let w := ((r⁻¹ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
         let wk := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
         η w * φ wk * (dx g w * Real.cos θ + dy g w * Real.sin θ) -
         g w * η w * (-(r ^ 2) * (φx wk * Real.cos θ + φy wk * Real.sin θ)) +
         g w * φ wk * (dx η w * Real.cos θ + dy η w * Real.sin θ))) := by
  intro φStar lapStar F
  have hr'1 : 1 < r⁻¹ := (one_lt_inv₀ hrp).2 hrlt
  have hr'2 : r⁻¹ < 2 := by rw [inv_lt_comm₀ hrp (by norm_num)]; linarith
  set s₀ := (3 + r⁻¹) / 4; set s₁ := (1 + r⁻¹) / 2
  set φExt : ℂ → ℝ := fun w => φ (kelvin w)
  set φ_mid : ℂ → ℝ := fun w => cutDiskOut s₀ s₁ w * (cutDiskIn (5 / 2) (11 / 4) w * φExt w)
  have hφ_mid_cd : ContDiff ℝ 2 φ_mid :=
    contDiff_cut_annulus (by dsimp only [s₀]; linarith) (by dsimp only [s₀, s₁]; linarith) (by dsimp only [s₀]; linarith) hφExt_cd
  have hmid_ev : ∀ w : ℂ, s₁ < ‖w‖ → ‖w‖ < 5 / 2 → φ_mid =ᶠ[𝓝 w] φExt := fun w h1 h2 => by
    have ho : IsOpen {u : ℂ | s₁ < ‖u‖ ∧ ‖u‖ < 5 / 2} :=
      (isOpen_lt (continuous_const (y := s₁)) continuous_norm).inter
        (isOpen_lt continuous_norm (continuous_const (y := (5 / 2 : ℝ))))
    filter_upwards [ho.mem_nhds ⟨h1, h2⟩] with u hu
    dsimp only [φ_mid, φExt]
    rw [cutDiskOut_eq_one (by dsimp only [s₀, s₁]; linarith) (by dsimp only [s₀]; linarith) hu.1.le,
        cutDiskIn_eq_one (by norm_num) (by norm_num) hu.2.le, one_mul, one_mul]
  have hsub_eq := green_repr_zero_annulus_sub hr'1 hr'2 hg hη_cd hφ_mid_cd fun w hwn => by
    obtain ⟨h0, hx, hy, _⟩ := hη_zero_out w (by linarith); exact ⟨h0, hx, hy⟩
  have hout_eq_F : ∫ w in ball (0 : ℂ) 3 \ closedBall (0 : ℂ) r⁻¹, F w =
      ∫ w in ball (0 : ℂ) 3 \ closedBall (0 : ℂ) r⁻¹,
        (η w * φ_mid w * lap g w - g w * η w * lap φ_mid w +
          φ_mid w * (2 * (dx g w * dx η w + dy g w * dy η w) + g w * lap η w)) := by
    refine setIntegral_congr_fun (measurableSet_ball.diff isClosed_closedBall.measurableSet) fun w hw => ?_
    have hwr' : r⁻¹ < ‖w‖ := by simpa [mem_closedBall_zero_iff, not_le] using hw.2
    have hw1 : 1 < ‖w‖ := lt_trans hr'1 hwr'
    by_cases hbig : 2 ≤ ‖w‖
    · obtain ⟨hη0, hdx0, hdy0, hlap0⟩ := hη_zero_out w hbig
      dsimp only [F]; rw [hη0, hdx0, hdy0, hlap0]; ring
    · push Not at hbig
      have hev := hmid_ev w (by dsimp only [s₁]; linarith) (by linarith)
      dsimp only [F]
      rw [hev.eq_of_nhds, lap_eq_of_eventuallyEq hev, hφExt_lap w hw1]
      dsimp only [φStar, lapStar, φExt]
      rw [ite_eq_right (not_le.2 hw1)]
  have hbd_eq : ∀ θ : ℝ,
      let w := ((r⁻¹ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
      let wk := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
      η w * φ_mid w * (dx g w * Real.cos θ + dy g w * Real.sin θ) -
        g w * η w * (dx φ_mid w * Real.cos θ + dy φ_mid w * Real.sin θ) +
        g w * φ_mid w * (dx η w * Real.cos θ + dy η w * Real.sin θ) =
      η w * φ wk * (dx g w * Real.cos θ + dy g w * Real.sin θ) -
        g w * η w * (-(r ^ 2) * (φx wk * Real.cos θ + φy wk * Real.sin θ)) +
        g w * φ wk * (dx η w * Real.cos θ + dy η w * Real.sin θ) := fun θ => by
    intro w wk
    have hwn : ‖w‖ = r⁻¹ := by
      dsimp only [w]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hrp.le), Complex.norm_exp_ofReal_mul_I, mul_one]
    have hev := hmid_ev w (by rw [hwn]; dsimp only [s₁]; linarith) (by rw [hwn]; linarith)
    have hkw : kelvin w = wk := by
      unfold kelvin; dsimp only [w, wk]
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
          one_div, mul_inv, Complex.ofReal_inv, inv_inv, ← Complex.exp_neg, mul_neg, neg_neg]
    obtain ⟨hdx_e, hdy_e⟩ := deriv_eq_of_eventuallyEq hev
    have hdr : dx φExt w * Real.cos θ + dy φExt w * Real.sin θ =
        -(r ^ 2) * (φx wk * Real.cos θ + φy wk * Real.sin θ) := by
      have h0 := hφExt_dr r⁻¹ θ hr'1
      dsimp only at h0
      rw [inv_inv r, Complex.ofReal_inv, inv_inv (r : ℂ)] at h0
      simpa only [w, wk, Complex.ofReal_inv] using h0
    have hval : φ_mid w = φ wk := hev.eq_of_nhds.trans (by dsimp only [φExt]; rw [hkw])
    rw [hval, hdx_e, hdy_e, hdr]
  rw [hout_eq_F, hsub_eq]
  congr 1; congr 1
  exact intervalIntegral.integral_congr fun θ _ => hbd_eq θ

private lemma green_repr_zero_step {z₀ : ℂ} {ρ r : ℝ} {φ φx φy φL g : ℂ → ℝ}
    (hz01 : ‖z₀‖ ≤ 1) (hρ8 : ρ ≤ 1 / 8) (hrp : 0 < r) (hrlt : r < 1) (hrpos2 : 1 / 2 < r)
    (hφ_cd : ContDiffOn ℝ 2 φ unitDisk)
    (hφx_eq : ∀ w ∈ unitDisk, dx φ w = φx w) (hφy_eq : ∀ w ∈ unitDisk, dy φ w = φy w)
    (hφL_eq : ∀ w ∈ unitDisk, lap φ w = φL w)
    (hη_zero_out : ∀ w : ℂ, 5 / 4 ≤ ‖w‖ → bumpC2 z₀ ρ w = 0)
    (hη_grad_zero : ∀ w : ℂ, 2 * ρ < ‖w - z₀‖ → dx (bumpC2 z₀ ρ) w = 0 ∧ dy (bumpC2 z₀ ρ) w = 0 ∧ lap (bumpC2 z₀ ρ) w = 0)
    (hφExt_cd : ContDiffOn ℝ 2 (fun w => φ (kelvin w)) (ball (0 : ℂ) 3 \ closedBall (0 : ℂ) 1))
    (hφExt_lap : ∀ w : ℂ, 1 < ‖w‖ → lap (fun u => φ (kelvin u)) w = (if ‖w‖ ≤ 1 then φL w else ‖w‖⁻¹ ^ 4 * φL (kelvin w)))
    (hφExt_dr : ∀ (r' θ : ℝ), 1 < r' →
      let w := (r' : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
      let wk := (r'⁻¹ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
      dx (fun u => φ (kelvin u)) w * Real.cos θ + dy (fun u => φ (kelvin u)) w * Real.sin θ =
        -(r'⁻¹ ^ 2) * (φx wk * Real.cos θ + φy wk * Real.sin θ))
    (hg : ContDiff ℝ 2 g) :
    let η := bumpC2 z₀ ρ
    let φStar := fun w : ℂ => if ‖w‖ ≤ 1 then φ w else φ (kelvin w)
    let lapStar := fun w : ℂ => if ‖w‖ ≤ 1 then φL w else ‖w‖⁻¹ ^ 4 * φL (kelvin w)
    let F := fun w : ℂ =>
      η w * φStar w * lap g w - g w * η w * lapStar w +
        φStar w * (2 * (dx g w * dx η w + dy g w * dy η w) + g w * lap η w)
    (∫ w in ball (0 : ℂ) r, F w) + (∫ w in ball (0 : ℂ) 3 \ closedBall (0 : ℂ) r⁻¹, F w) =
      (r * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (let w := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
         η w * φ w * (dx g w * Real.cos θ + dy g w * Real.sin θ) -
         g w * η w * (φx w * Real.cos θ + φy w * Real.sin θ) +
         g w * φ w * (dx η w * Real.cos θ + dy η w * Real.sin θ))) -
      (r⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (let w := ((r⁻¹ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
         let wk := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
         η w * φ wk * (dx g w * Real.cos θ + dy g w * Real.sin θ) -
         g w * η w * (-(r ^ 2) * (φx wk * Real.cos θ + φy wk * Real.sin θ)) +
         g w * φ wk * (dx η w * Real.cos θ + dy η w * Real.sin θ))) := by
  intro η φStar lapStar F
  have h1 := green_repr_zero_in (z₀ := z₀) (ρ := ρ) hrp hrlt hφ_cd hφx_eq hφy_eq hφL_eq hg
  have h2 := green_repr_zero_out_aux (η := η) hrp hrlt hrpos2 (bumpC2_contDiff z₀ ρ)
    (fun w hw => ⟨hη_zero_out w (by linarith), hη_grad_zero w (by
      have htr : ‖w‖ ≤ ‖z₀‖ + ‖w - z₀‖ := by simpa using norm_add_le z₀ (w - z₀)
      linarith)⟩)
    hφExt_cd hφExt_lap hφExt_dr hg
  change (∫ w in ball (0 : ℂ) r, F w) = _ at h1
  change (∫ w in ball (0 : ℂ) 3 \ closedBall (0 : ℂ) r⁻¹, F w) = _ at h2
  rw [h1, h2, sub_eq_add_neg]

/-- Helper: global Green identity on ball 0 3 for the Kelvin-reflected φStar against any C^2 g. -/
private lemma green_repr_zero_ball {z₀ : ℂ} {ρ : ℝ} {φ φx φy φL g : ℂ → ℝ}
    (hz₀ : z₀ ∈ closure unitDisk) (hρ0 : 0 < ρ) (hρ8 : ρ ≤ 1 / 8)
    (hφ_cd : ContDiffOn ℝ 2 φ unitDisk) (hφ_c : ContinuousOn φ (closure unitDisk))
    (hφx_c : ContinuousOn φx (closure unitDisk)) (hφy_c : ContinuousOn φy (closure unitDisk))
    (hφx_eq : ∀ w ∈ unitDisk, dx φ w = φx w) (hφy_eq : ∀ w ∈ unitDisk, dy φ w = φy w)
    (hφL_eq : ∀ w ∈ unitDisk, lap φ w = φL w)
    (hbdry : ∀ w ∈ frontier unitDisk, w.re * φx w + w.im * φy w = 0)
    (hη_zero_out : ∀ w : ℂ, 5 / 4 ≤ ‖w‖ → bumpC2 z₀ ρ w = 0)
    (hη_grad_zero : ∀ w : ℂ, 2 * ρ < ‖w - z₀‖ → dx (bumpC2 z₀ ρ) w = 0 ∧ dy (bumpC2 z₀ ρ) w = 0 ∧ lap (bumpC2 z₀ ρ) w = 0)
    (hφS_c : ContinuousOn (fun w : ℂ => if ‖w‖ ≤ 1 then φ w else φ (kelvin w)) (closedBall (0 : ℂ) 3))
    (hLS_c : ContinuousOn (fun w : ℂ => if ‖w‖ ≤ 1 then φL w else ‖w‖⁻¹ ^ 4 * φL (kelvin w)) (closedBall (0 : ℂ) 3))
    (hφExt_cd : ContDiffOn ℝ 2 (fun w => φ (kelvin w)) (ball (0 : ℂ) 3 \ closedBall (0 : ℂ) 1))
    (hφExt_lap : ∀ w : ℂ, 1 < ‖w‖ → lap (fun u => φ (kelvin u)) w = (if ‖w‖ ≤ 1 then φL w else ‖w‖⁻¹ ^ 4 * φL (kelvin w)))
    (hφExt_dr : ∀ (r' θ : ℝ), 1 < r' →
      let w := (r' : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
      let wk := (r'⁻¹ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
      dx (fun u => φ (kelvin u)) w * Real.cos θ + dy (fun u => φ (kelvin u)) w * Real.sin θ =
        -(r'⁻¹ ^ 2) * (φx wk * Real.cos θ + φy wk * Real.sin θ))
    (hg : ContDiff ℝ 2 g) :
    let η := bumpC2 z₀ ρ
    let φStar := fun w : ℂ => if ‖w‖ ≤ 1 then φ w else φ (kelvin w)
    let lapStar := fun w : ℂ => if ‖w‖ ≤ 1 then φL w else ‖w‖⁻¹ ^ 4 * φL (kelvin w)
    ∫ w in ball (0 : ℂ) 3,
      (η w * φStar w * lap g w - g w * η w * lapStar w +
        φStar w * (2 * (dx g w * dx η w + dy g w * dy η w) + g w * lap η w)) = 0 := by
  intro η φStar lapStar
  have hz01 : ‖z₀‖ ≤ 1 := by simpa [unitDisk_closure, mem_closedBall_zero_iff] using hz₀
  have hη_cd : ContDiff ℝ 2 η := bumpC2_contDiff z₀ ρ
  set φExt : ℂ → ℝ := fun w => φ (kelvin w)
  have _ := hρ0; have _ := hρ8
  set F : ℂ → ℝ := fun w =>
    η w * φStar w * lap g w - g w * η w * lapStar w +
      φStar w * (2 * (dx g w * dx η w + dy g w * dy η w) + g w * lap η w)
  have hgx_c := (contDiff_dx (n := 1) hg).continuous
  have hgy_c := (contDiff_dy (n := 1) hg).continuous
  have hηx_c := (contDiff_dx (n := 1) hη_cd).continuous
  have hηy_c := (contDiff_dy (n := 1) hη_cd).continuous
  have hlap_g_c : Continuous (lap g) :=
    (contDiff_dx (n := 0) (contDiff_dx (n := 1) hg)).continuous.add (contDiff_dy (n := 0) (contDiff_dy (n := 1) hg)).continuous
  have hlap_η_c : Continuous (lap η) :=
    (contDiff_dx (n := 0) (contDiff_dx (n := 1) hη_cd)).continuous.add (contDiff_dy (n := 0) (contDiff_dy (n := 1) hη_cd)).continuous
  have hF_c : ContinuousOn F (closedBall (0 : ℂ) 3) :=
    (((hη_cd.continuous.continuousOn.mul hφS_c).mul hlap_g_c.continuousOn).sub
      ((hg.continuous.continuousOn.mul hη_cd.continuous.continuousOn).mul hLS_c)).add
    (hφS_c.mul (((continuousOn_const.mul ((hgx_c.mul hηx_c).add (hgy_c.mul hηy_c)).continuousOn).add
      (hg.continuous.continuousOn.mul hlap_η_c.continuousOn))))
  have hF_int : IntegrableOn F (ball (0 : ℂ) 3) volume :=
    (hF_c.integrableOn_compact (isCompact_closedBall 0 3)).mono_set ball_subset_closedBall
  set rn : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 4)
  have hrn_pos : ∀ n, 1 / 2 < rn n := fun n => by
    have : 1 / ((n : ℝ) + 4) < 1 / 2 := div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    unfold rn; linarith
  have hrn_lt1 : ∀ n, rn n < 1 := fun n => by unfold rn; linarith [show 0 < 1 / ((n : ℝ) + 4) by positivity]
  have hrn_tend : Tendsto rn atTop (𝓝 1) := by
    have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (4 : ℝ)))))
    simpa only [sub_zero] using ht
  have hinv_tend : Tendsto (fun n => (rn n)⁻¹) atTop (𝓝 1) := by
    simpa using hrn_tend.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
  have hstep_n : ∀ n : ℕ,
      (∫ w in ball (0 : ℂ) (rn n), F w) + (∫ w in ball (0 : ℂ) 3 \ closedBall (0 : ℂ) (rn n)⁻¹, F w) =
        (rn n * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (let w := (rn n : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
           η w * φ w * (dx g w * Real.cos θ + dy g w * Real.sin θ) -
           g w * η w * (φx w * Real.cos θ + φy w * Real.sin θ) +
           g w * φ w * (dx η w * Real.cos θ + dy η w * Real.sin θ))) -
        ((rn n)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (let w := (((rn n)⁻¹ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
           let wk := (rn n : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
           η w * φ wk * (dx g w * Real.cos θ + dy g w * Real.sin θ) -
           g w * η w * (-((rn n) ^ 2) * (φx wk * Real.cos θ + φy wk * Real.sin θ)) +
           g w * φ wk * (dx η w * Real.cos θ + dy η w * Real.sin θ))) := fun n =>
    green_repr_zero_step hz01 hρ8 (by linarith [hrn_pos n]) (hrn_lt1 n) (hrn_pos n)
      hφ_cd hφx_eq hφy_eq hφL_eq hη_zero_out hη_grad_zero hφExt_cd hφExt_lap hφExt_dr hg
  -- Send n → ∞ in hstep_n!
  have hL_tend : Tendsto (fun n : ℕ =>
      (∫ w in ball (0 : ℂ) (rn n), F w) + (∫ w in ball (0 : ℂ) 3 \ closedBall (0 : ℂ) (rn n)⁻¹, F w))
      atTop (𝓝 (∫ w in ball (0 : ℂ) 3, F w)) := by
    have hsum : ∀ n : ℕ,
        (∫ w in ball (0 : ℂ) (rn n), F w) + (∫ w in ball (0 : ℂ) 3 \ closedBall (0 : ℂ) (rn n)⁻¹, F w) =
        ∫ w in ball (0 : ℂ) 3, ((ball (0 : ℂ) (rn n)).indicator F w +
          (ball (0 : ℂ) 3 \ closedBall (0 : ℂ) (rn n)⁻¹).indicator F w) := fun n => by
      have hs1 : ball (0 : ℂ) (rn n) ⊆ ball (0 : ℂ) 3 := ball_subset_ball (by linarith [hrn_lt1 n])
      have hi1 : ∫ w in ball (0 : ℂ) 3, (ball (0 : ℂ) (rn n)).indicator F w = ∫ w in ball (0 : ℂ) (rn n), F w := by
        rw [setIntegral_indicator measurableSet_ball, inter_eq_self_of_subset_right hs1]
      have hi2 : ∫ w in ball (0 : ℂ) 3, (ball (0 : ℂ) 3 \ closedBall (0 : ℂ) (rn n)⁻¹).indicator F w =
          ∫ w in ball (0 : ℂ) 3 \ closedBall (0 : ℂ) (rn n)⁻¹, F w := by
        rw [setIntegral_indicator (measurableSet_ball.diff isClosed_closedBall.measurableSet), inter_eq_self_of_subset_right sdiff_subset]
      rw [← hi1, ← hi2, ← integral_add (hF_int.indicator measurableSet_ball) (hF_int.indicator (measurableSet_ball.diff isClosed_closedBall.measurableSet))]
    simp_rw [hsum]
    refine tendsto_integral_of_dominated_convergence (fun w => 2 * ‖F w‖) ?_ (hF_int.norm.const_mul 2) ?_ ?_
    · intro n
      exact (hF_int.aestronglyMeasurable.indicator measurableSet_ball).add
        (hF_int.aestronglyMeasurable.indicator (measurableSet_ball.diff isClosed_closedBall.measurableSet))
    · intro n; filter_upwards with w
      calc ‖(ball (0 : ℂ) (rn n)).indicator F w + (ball (0 : ℂ) 3 \ closedBall (0 : ℂ) (rn n)⁻¹).indicator F w‖
          ≤ ‖(ball (0 : ℂ) (rn n)).indicator F w‖ + ‖(ball (0 : ℂ) 3 \ closedBall (0 : ℂ) (rn n)⁻¹).indicator F w‖ := norm_add_le _ _
        _ ≤ ‖F w‖ + ‖F w‖ := add_le_add (norm_indicator_le_norm_self _ _) (norm_indicator_le_norm_self _ _)
        _ = 2 * ‖F w‖ := by ring
    · have hs0 : ∀ᵐ w ∂(volume.restrict (ball (0 : ℂ) 3)), w ∉ sphere (0 : ℂ) 1 := by
        refine ae_restrict_of_ae ?_
        rw [ae_iff, show {a : ℂ | ¬a ∉ sphere (0 : ℂ) 1} = sphere (0 : ℂ) 1 by ext a; simp]
        exact MeasureTheory.Measure.addHaar_sphere volume (0 : ℂ) 1
      filter_upwards [ae_restrict_mem measurableSet_ball, hs0] with w hw hns
      simp only [mem_sphere_zero_iff_norm] at hns
      by_cases hlt1 : ‖w‖ < 1
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [hrn_tend.eventually (Ioi_mem_nhds hlt1)] with n (hn : ‖w‖ < rn n)
        have h1 : w ∈ ball (0 : ℂ) (rn n) := by simpa [mem_ball_zero_iff] using hn
        have h2 : w ∉ ball (0 : ℂ) 3 \ closedBall (0 : ℂ) (rn n)⁻¹ := fun h => by
          have : (rn n)⁻¹ < ‖w‖ := by simpa [mem_closedBall_zero_iff, not_le] using h.2
          have : 1 < (rn n)⁻¹ := (one_lt_inv₀ (by linarith [hrn_pos n])).2 (hrn_lt1 n)
          linarith
        simp [indicator_of_mem h1, indicator_of_notMem h2]
      · have hgt1 : 1 < ‖w‖ := lt_of_le_of_ne (not_lt.1 hlt1) (Ne.symm hns)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hinv_tend.eventually (Iio_mem_nhds hgt1)] with n (hn : (rn n)⁻¹ < ‖w‖)
        have h1 : w ∉ ball (0 : ℂ) (rn n) := fun h => by
          have : ‖w‖ < rn n := by simpa [mem_ball_zero_iff] using h
          linarith [hrn_lt1 n]
        have h2 : w ∈ ball (0 : ℂ) 3 \ closedBall (0 : ℂ) (rn n)⁻¹ := ⟨hw, by rw [mem_closedBall_zero_iff]; linarith⟩
        simp [indicator_of_notMem h1, indicator_of_mem h2]
  -- Boundary terms both tend to the same limit B_lim (in fact the φx/φy term tends to 0!)
  set B_lim : ℝ := ∫ θ in (0 : ℝ)..(2 * Real.pi),
    (let w := Complex.exp ((θ : ℂ) * Complex.I)
     η w * φ w * (dx g w * Real.cos θ + dy g w * Real.sin θ) +
     g w * φ w * (dx η w * Real.cos θ + dy η w * Real.sin θ))
  have hbd_in_tend : Tendsto (fun n : ℕ =>
      rn n * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (let w := (rn n : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
         η w * φ w * (dx g w * Real.cos θ + dy g w * Real.sin θ) -
         g w * η w * (φx w * Real.cos θ + φy w * Real.sin θ) +
         g w * φ w * (dx η w * Real.cos θ + dy η w * Real.sin θ))) atTop (𝓝 B_lim) := by
    -- DCT on [0, 2π] with uniform bound from closedBall 0 3
    set Hin : ℝ → ℝ → ℝ := fun r θ =>
      let w := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
      η w * φ w * (dx g w * Real.cos θ + dy g w * Real.sin θ) -
      g w * η w * (φx w * Real.cos θ + φy w * Real.sin θ) +
      g w * φ w * (dx η w * Real.cos θ + dy η w * Real.sin θ)
    have hH_c : ContinuousOn (fun p : ℝ × ℝ => Hin p.1 p.2) (Icc (1 / 2 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := by
      have hmap : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) :=
        (Complex.continuous_ofReal.comp continuous_fst).mul
          (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
      have hmaps : MapsTo (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
          (Icc (1 / 2 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) (closure unitDisk) := fun p hp => by
        rw [unitDisk_closure, mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hp.1.1]),
            Complex.norm_exp_ofReal_mul_I, mul_one]; exact hp.1.2
      exact ((((hη_cd.continuous.continuousOn.comp hmap.continuousOn (mapsTo_univ _ _)).mul
          (hφ_c.comp hmap.continuousOn hmaps)).mul
          (((hgx_c.continuousOn.comp hmap.continuousOn (mapsTo_univ _ _)).mul (Real.continuous_cos.comp continuous_snd).continuousOn).add
           ((hgy_c.continuousOn.comp hmap.continuousOn (mapsTo_univ _ _)).mul (Real.continuous_sin.comp continuous_snd).continuousOn))).sub
        (((hg.continuous.continuousOn.comp hmap.continuousOn (mapsTo_univ _ _)).mul
          (hη_cd.continuous.continuousOn.comp hmap.continuousOn (mapsTo_univ _ _))).mul
          (((hφx_c.comp hmap.continuousOn hmaps).mul (Real.continuous_cos.comp continuous_snd).continuousOn).add
           ((hφy_c.comp hmap.continuousOn hmaps).mul (Real.continuous_sin.comp continuous_snd).continuousOn)))).add
        (((hg.continuous.continuousOn.comp hmap.continuousOn (mapsTo_univ _ _)).mul
          (hφ_c.comp hmap.continuousOn hmaps)).mul
          (((hηx_c.continuousOn.comp hmap.continuousOn (mapsTo_univ _ _)).mul (Real.continuous_cos.comp continuous_snd).continuousOn).add
           ((hηy_c.continuousOn.comp hmap.continuousOn (mapsTo_univ _ _)).mul (Real.continuous_sin.comp continuous_snd).continuousOn)))
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hH_c
    have ht_int : Tendsto (fun n : ℕ => ∫ θ in (0 : ℝ)..(2 * Real.pi), Hin (rn n) θ) atTop (𝓝 B_lim) := by
      rw [show (fun n => ∫ θ in (0 : ℝ)..(2 * Real.pi), Hin (rn n) θ) =
          fun n => ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), Hin (rn n) θ from
        funext fun n => intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
      rw [show B_lim = ∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
          (let w := Complex.exp ((θ : ℂ) * Complex.I)
           η w * φ w * (dx g w * Real.cos θ + dy g w * Real.sin θ) +
           g w * φ w * (dx η w * Real.cos θ + dy η w * Real.sin θ)) from
        intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
      have hfin : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
      refine tendsto_integral_of_dominated_convergence (fun _ => M) ?_ (integrable_const M) ?_ ?_
      · intro n
        exact (hH_c.comp (continuous_const.prodMk continuous_id).continuousOn fun (θ : ℝ) (hθ : θ ∈ Ioc (0 : ℝ) (2 * Real.pi)) =>
          ⟨⟨(hrn_pos n).le, (hrn_lt1 n).le⟩, ⟨hθ.1.le, hθ.2⟩⟩).aestronglyMeasurable measurableSet_Ioc
      · intro n; filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
        exact hM (rn n, θ) ⟨⟨(hrn_pos n).le, (hrn_lt1 n).le⟩, ⟨hθ.1.le, hθ.2⟩⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
        have hmem : ((1 : ℝ), θ) ∈ Icc (1 / 2 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi) := ⟨⟨by norm_num, le_refl _⟩, ⟨hθ.1.le, hθ.2⟩⟩
        have ht := (hH_c (1, θ) hmem).tendsto.comp
          ((tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hrn_tend.prodMk_nhds tendsto_const_nhds)
            (Eventually.of_forall fun n => ⟨⟨(hrn_pos n).le, (hrn_lt1 n).le⟩, ⟨hθ.1.le, hθ.2⟩⟩)))
        have hbd0 : φx (Complex.exp ((θ : ℂ) * Complex.I)) * Real.cos θ + φy (Complex.exp ((θ : ℂ) * Complex.I)) * Real.sin θ = 0 := by
          have hfr : Complex.exp ((θ : ℂ) * Complex.I) ∈ frontier unitDisk := by
            rw [unitDisk_frontier, mem_sphere_zero_iff_norm, Complex.norm_exp_ofReal_mul_I]
          have h0 := hbdry _ hfr
          have hre : (Complex.exp ((θ : ℂ) * Complex.I)).re = Real.cos θ := by rw [Complex.exp_mul_I]; simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
          have him : (Complex.exp ((θ : ℂ) * Complex.I)).im = Real.sin θ := by rw [Complex.exp_mul_I]; simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
          rw [hre, him] at h0; linarith
        have heq1 : Hin 1 θ = (let w := Complex.exp ((θ : ℂ) * Complex.I)
            η w * φ w * (dx g w * Real.cos θ + dy g w * Real.sin θ) +
            g w * φ w * (dx η w * Real.cos θ + dy η w * Real.sin θ)) := by
          dsimp only [Hin]; rw [Complex.ofReal_one, one_mul, hbd0]; ring
        rwa [heq1] at ht
    simpa using hrn_tend.mul ht_int
  have hbd_out_tend : Tendsto (fun n : ℕ =>
      (rn n)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (let w := (((rn n)⁻¹ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
         let wk := (rn n : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
         η w * φ wk * (dx g w * Real.cos θ + dy g w * Real.sin θ) -
         g w * η w * (-((rn n) ^ 2) * (φx wk * Real.cos θ + φy wk * Real.sin θ)) +
         g w * φ wk * (dx η w * Real.cos θ + dy η w * Real.sin θ))) atTop (𝓝 B_lim) := by
    set Hout : ℝ → ℝ → ℝ := fun r θ =>
      let w := ((r⁻¹ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
      let wk := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
      η w * φ wk * (dx g w * Real.cos θ + dy g w * Real.sin θ) -
      g w * η w * (-(r ^ 2) * (φx wk * Real.cos θ + φy wk * Real.sin θ)) +
      g w * φ wk * (dx η w * Real.cos θ + dy η w * Real.sin θ)
    have hH_c : ContinuousOn (fun p : ℝ × ℝ => Hout p.1 p.2) (Icc (1 / 2 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := by
      have hmap1 : ContinuousOn (fun p : ℝ × ℝ => (((p.1)⁻¹ : ℝ) : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
          (Icc (1 / 2 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
        ((Complex.continuous_ofReal.comp continuous_fst).continuousOn.inv₀ fun p hp => by
          dsimp only [Function.comp_apply]; exact Complex.ofReal_ne_zero.2 (by linarith [hp.1.1])).mul
          (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul (continuous_const : Continuous (fun _ : ℝ × ℝ => Complex.I)))).continuousOn |>.congr fun p _ => by
            simp only [Pi.mul_apply, Pi.inv_apply, Function.comp_apply, Complex.ofReal_inv]
      have hmap2 : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) :=
        (Complex.continuous_ofReal.comp continuous_fst).mul
          (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
      have hmaps2 : MapsTo (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
          (Icc (1 / 2 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) (closure unitDisk) := fun p hp => by
        rw [unitDisk_closure, mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hp.1.1]),
            Complex.norm_exp_ofReal_mul_I, mul_one]; exact hp.1.2
      exact ((((hη_cd.continuous.continuousOn.comp hmap1 (mapsTo_univ _ _)).mul
          (hφ_c.comp hmap2.continuousOn hmaps2)).mul
          (((hgx_c.continuousOn.comp hmap1 (mapsTo_univ _ _)).mul (Real.continuous_cos.comp continuous_snd).continuousOn).add
           ((hgy_c.continuousOn.comp hmap1 (mapsTo_univ _ _)).mul (Real.continuous_sin.comp continuous_snd).continuousOn))).sub
        (((hg.continuous.continuousOn.comp hmap1 (mapsTo_univ _ _)).mul
          (hη_cd.continuous.continuousOn.comp hmap1 (mapsTo_univ _ _))).mul
          (((continuous_fst.pow 2).neg).continuousOn.mul
            (((hφx_c.comp hmap2.continuousOn hmaps2).mul (Real.continuous_cos.comp continuous_snd).continuousOn).add
             ((hφy_c.comp hmap2.continuousOn hmaps2).mul (Real.continuous_sin.comp continuous_snd).continuousOn))))).add
        (((hg.continuous.continuousOn.comp hmap1 (mapsTo_univ _ _)).mul
          (hφ_c.comp hmap2.continuousOn hmaps2)).mul
          (((hηx_c.continuousOn.comp hmap1 (mapsTo_univ _ _)).mul (Real.continuous_cos.comp continuous_snd).continuousOn).add
           ((hηy_c.continuousOn.comp hmap1 (mapsTo_univ _ _)).mul (Real.continuous_sin.comp continuous_snd).continuousOn)))
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hH_c
    have ht_int : Tendsto (fun n : ℕ => ∫ θ in (0 : ℝ)..(2 * Real.pi), Hout (rn n) θ) atTop (𝓝 B_lim) := by
      rw [show (fun n => ∫ θ in (0 : ℝ)..(2 * Real.pi), Hout (rn n) θ) =
          fun n => ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), Hout (rn n) θ from
        funext fun n => intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
      rw [show B_lim = ∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
          (let w := Complex.exp ((θ : ℂ) * Complex.I)
           η w * φ w * (dx g w * Real.cos θ + dy g w * Real.sin θ) +
           g w * φ w * (dx η w * Real.cos θ + dy η w * Real.sin θ)) from
        intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
      have hfin : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
      refine tendsto_integral_of_dominated_convergence (fun _ => M) ?_ (integrable_const M) ?_ ?_
      · intro n
        exact (hH_c.comp (continuous_const.prodMk continuous_id).continuousOn fun (θ : ℝ) (hθ : θ ∈ Ioc (0 : ℝ) (2 * Real.pi)) =>
          ⟨⟨(hrn_pos n).le, (hrn_lt1 n).le⟩, ⟨hθ.1.le, hθ.2⟩⟩).aestronglyMeasurable measurableSet_Ioc
      · intro n; filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
        exact hM (rn n, θ) ⟨⟨(hrn_pos n).le, (hrn_lt1 n).le⟩, ⟨hθ.1.le, hθ.2⟩⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
        have hmem : ((1 : ℝ), θ) ∈ Icc (1 / 2 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi) := ⟨⟨by norm_num, le_refl _⟩, ⟨hθ.1.le, hθ.2⟩⟩
        have ht := (hH_c (1, θ) hmem).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hrn_tend.prodMk_nhds tendsto_const_nhds)
            (Eventually.of_forall fun n => ⟨⟨(hrn_pos n).le, (hrn_lt1 n).le⟩, ⟨hθ.1.le, hθ.2⟩⟩))
        have hbd0 : φx (Complex.exp ((θ : ℂ) * Complex.I)) * Real.cos θ + φy (Complex.exp ((θ : ℂ) * Complex.I)) * Real.sin θ = 0 := by
          have hfr : Complex.exp ((θ : ℂ) * Complex.I) ∈ frontier unitDisk := by
            rw [unitDisk_frontier, mem_sphere_zero_iff_norm, Complex.norm_exp_ofReal_mul_I]
          have h0 := hbdry _ hfr
          have hre : (Complex.exp ((θ : ℂ) * Complex.I)).re = Real.cos θ := by rw [Complex.exp_mul_I]; simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
          have him : (Complex.exp ((θ : ℂ) * Complex.I)).im = Real.sin θ := by rw [Complex.exp_mul_I]; simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
          rw [hre, him] at h0; linarith
        have heq1 : Hout 1 θ = (let w := Complex.exp ((θ : ℂ) * Complex.I)
            η w * φ w * (dx g w * Real.cos θ + dy g w * Real.sin θ) +
            g w * φ w * (dx η w * Real.cos θ + dy η w * Real.sin θ)) := by
          dsimp only [Hout]; simp only [inv_one, Complex.ofReal_one, one_mul, hbd0]; ring
        rwa [heq1] at ht
    refine (by simpa using hinv_tend.mul ht_int : Tendsto (fun n => (rn n)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), Hout (rn n) θ) atTop (𝓝 B_lim)).congr fun n => ?_
    dsimp only [Hout]
  have hR_tend := (hbd_in_tend.sub hbd_out_tend).congr fun n => (hstep_n n).symm
  rw [sub_self] at hR_tend
  exact tendsto_nhds_unique hL_tend hR_tend

private lemma logReg_shift_derivs {ε c : ℝ} (hε : 0 < ε) (ζ w : ℂ) :
    let g : ℂ → ℝ := fun u => logReg ε (u - ζ) - c
    dx g w = (w.re - ζ.re) / (‖w - ζ‖ ^ 2 + ε ^ 2) ∧
    dy g w = (w.im - ζ.im) / (‖w - ζ‖ ^ 2 + ε ^ 2) ∧
    lap g w = 2 * ε ^ 2 / (‖w - ζ‖ ^ 2 + ε ^ 2) ^ 2 := by
  intro g
  have hdx : ∀ u : ℂ, dx g u = dx (logReg ε) (u - ζ) := fun u => by
    change deriv (fun t : ℝ => logReg ε (u + (t : ℂ) - ζ) - c) 0 = deriv (fun t : ℝ => logReg ε (u - ζ + (t : ℂ))) 0
    rw [deriv_sub_const]; congr 1; funext t; congr 1; ring
  have hdy : ∀ u : ℂ, dy g u = dy (logReg ε) (u - ζ) := fun u => by
    change deriv (fun t : ℝ => logReg ε (u + Complex.I * (t : ℂ) - ζ) - c) 0 = deriv (fun t : ℝ => logReg ε (u - ζ + Complex.I * (t : ℂ))) 0
    rw [deriv_sub_const]; congr 1; funext t; congr 1; ring
  refine ⟨by rw [hdx, logReg_dx hε]; simp, by rw [hdy, logReg_dy hε]; simp, ?_⟩
  unfold lap
  rw [show dx g = fun u => dx (logReg ε) (u - ζ) from funext hdx,
      show dy g = fun u => dy (logReg ε) (u - ζ) from funext hdy]
  have hxx : dx (fun u => dx (logReg ε) (u - ζ)) w = dx (dx (logReg ε)) (w - ζ) := by
    change deriv (fun t : ℝ => dx (logReg ε) (w + (t : ℂ) - ζ)) 0 = deriv (fun t : ℝ => dx (logReg ε) (w - ζ + (t : ℂ))) 0
    congr 1; funext t; congr 1; ring
  have hyy : dy (fun u => dy (logReg ε) (u - ζ)) w = dy (dy (logReg ε)) (w - ζ) := by
    change deriv (fun t : ℝ => dy (logReg ε) (w + Complex.I * (t : ℂ) - ζ)) 0 = deriv (fun t : ℝ => dy (logReg ε) (w - ζ + Complex.I * (t : ℂ))) 0
    congr 1; funext t; congr 1; ring
  rw [hxx, hyy]; exact logReg_laplacian hε (w - ζ)

/-- Regularized Green representation formula with Kelvin reflection across frontier unitDisk. -/
private lemma green_repr_kelvin_RHS2 {z₀ ζ : ℂ} {ρ Mφ : ℝ} {φStar : ℂ → ℝ}
    (hρ0 : 0 < ρ) (hρ8 : ρ ≤ 1 / 8) (hζz : ‖ζ - z₀‖ < ρ / 2)
    (hcb_sub_3 : closedBall z₀ (2 * ρ) ⊆ closedBall (0 : ℂ) 3)
    (hφS_c : ContinuousOn φStar (closedBall (0 : ℂ) 3))
    (hMφ0 : 0 ≤ Mφ) (hMφ : ∀ x ∈ closedBall (0 : ℂ) 3, ‖φStar x‖ ≤ Mφ) :
    let η := bumpC2 z₀ ρ
    let gε : ℝ → ℂ → ℝ := fun ε w => logReg ε (w - ζ) - Real.log (2 * ρ)
    Tendsto (fun ε : ℝ => ∫ w in ball z₀ (2 * ρ), φStar w *
        (2 * (((w.re - ζ.re) / (‖w - ζ‖ ^ 2 + ε ^ 2)) * dx η w +
              ((w.im - ζ.im) / (‖w - ζ‖ ^ 2 + ε ^ 2)) * dy η w) + gε ε w * lap η w))
      (𝓝[>] 0) (𝓝 (∫ w in ball z₀ (2 * ρ), φStar w *
        (2 * (((w.re - ζ.re) / ‖w - ζ‖ ^ 2) * dx η w + ((w.im - ζ.im) / ‖w - ζ‖ ^ 2) * dy η w) -
          Real.log (2 * ρ / ‖w - ζ‖) * lap η w))) := by
  intro η gε
  have hη_cd : ContDiff ℝ 2 η := bumpC2_contDiff z₀ ρ
  have hηx_c : Continuous (dx η) := (contDiff_dx (n := 1) hη_cd).continuous
  have hηy_c : Continuous (dy η) := (contDiff_dy (n := 1) hη_cd).continuous
  have hlap_η_c : Continuous (lap η) :=
    (contDiff_dx (n := 0) (contDiff_dx (n := 1) hη_cd)).continuous.add (contDiff_dy (n := 0) (contDiff_dy (n := 1) hη_cd)).continuous
  have hfin_b : IsFiniteMeasure (volume.restrict (ball z₀ (2 * ρ))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_of_le_of_lt (measure_mono ball_subset_closedBall) (isCompact_closedBall z₀ (2 * ρ)).measure_lt_top⟩
  have hη_van : ∀ w ∈ ball z₀ ρ, dx η w = 0 ∧ dy η w = 0 ∧ lap η w = 0 := fun w hw => by
    have hev : η =ᶠ[𝓝 w] fun _ => 1 :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) fun u hu =>
        bumpC2_eq_one hρ0 (le_of_lt (by simpa [mem_ball, dist_eq_norm] using hu))
    obtain ⟨h1, h2⟩ := deriv_eq_of_eventuallyEq hev
    have h3 := lap_eq_of_eventuallyEq hev
    exact ⟨by simpa [dx] using h1, by simpa [dy] using h2, by simpa [lap, dx, dy] using h3⟩
  set B₂ : ℝ := Mφ * (2 * (2 / ρ * (4 / ρ) + 2 / ρ * (4 / ρ)) + (2 + 4 / ρ) * (36 / ρ ^ 2))
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => B₂) ?_ ?_ (integrable_const B₂) ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε2p : 0 < ε ^ 2 := sq_pos_of_pos hε
    have hgc : Continuous (gε ε) := ((logReg_contDiff hε).continuous.comp (continuous_id.sub continuous_const)).sub continuous_const
    have hgx : Continuous (fun w : ℂ => (w.re - ζ.re) / (‖w - ζ‖ ^ 2 + ε ^ 2)) :=
      (Complex.continuous_re.sub continuous_const).div (((continuous_id.sub continuous_const).norm.pow 2).add continuous_const)
        fun w => ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) hε2p)
    have hgy : Continuous (fun w : ℂ => (w.im - ζ.im) / (‖w - ζ‖ ^ 2 + ε ^ 2)) :=
      (Complex.continuous_im.sub continuous_const).div (((continuous_id.sub continuous_const).norm.pow 2).add continuous_const)
        fun w => ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) hε2p)
    exact ((hφS_c.mono hcb_sub_3).mul ((continuousOn_const.mul ((hgx.mul hηx_c).add (hgy.mul hηy_c)).continuousOn).add
      (hgc.continuousOn.mul hlap_η_c.continuousOn))).aestronglyMeasurable isClosed_closedBall.measurableSet |>.mono_measure
      (Measure.restrict_mono ball_subset_closedBall le_rfl)
  · filter_upwards [Ioo_mem_nhdsGT hρ0] with ε ⟨hε0, hερ⟩
    filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
    by_cases hin : w ∈ ball z₀ ρ
    · obtain ⟨h1, h2, h3⟩ := hη_van w hin; simp [h1, h2, h3]; positivity
    · have hge : ρ ≤ ‖w - z₀‖ := by simpa [mem_ball, dist_eq_norm, not_lt] using hin
      have hlt : ‖w - z₀‖ < 2 * ρ := by simpa [mem_ball, dist_eq_norm] using hw
      have hdw_lo : ρ / 2 ≤ ‖w - ζ‖ := by
        have := norm_sub_norm_le (w - z₀) (ζ - z₀)
        rw [show (w - z₀) - (ζ - z₀) = w - ζ by ring] at this; linarith
      have hdw_hi : ‖w - ζ‖ ≤ 3 * ρ := by
        calc ‖w - ζ‖ = ‖(w - z₀) - (ζ - z₀)‖ := by ring_nf
          _ ≤ ‖w - z₀‖ + ‖ζ - z₀‖ := norm_sub_le _ _
          _ ≤ 3 * ρ := by linarith
      have hden_p : 0 < ‖w - ζ‖ ^ 2 + ε ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε0)
      have hw_p : 0 < ‖w - ζ‖ := by linarith
      have hfx : |(w.re - ζ.re) / (‖w - ζ‖ ^ 2 + ε ^ 2)| ≤ 2 / ρ := by
        rw [abs_div, abs_of_pos hden_p]
        calc |w.re - ζ.re| / (‖w - ζ‖ ^ 2 + ε ^ 2)
            ≤ ‖w - ζ‖ / ‖w - ζ‖ ^ 2 := div_le_div₀ (norm_nonneg _) (by simpa using Complex.abs_re_le_norm (w - ζ)) (sq_pos_of_pos hw_p) (by linarith [sq_nonneg ε])
          _ = 1 / ‖w - ζ‖ := by field_simp [hw_p.ne']
          _ ≤ 1 / (ρ / 2) := one_div_le_one_div_of_le (by linarith) hdw_lo
          _ = 2 / ρ := by ring
      have hfy : |(w.im - ζ.im) / (‖w - ζ‖ ^ 2 + ε ^ 2)| ≤ 2 / ρ := by
        rw [abs_div, abs_of_pos hden_p]
        calc |w.im - ζ.im| / (‖w - ζ‖ ^ 2 + ε ^ 2)
            ≤ ‖w - ζ‖ / ‖w - ζ‖ ^ 2 := div_le_div₀ (norm_nonneg _) (by simpa using Complex.abs_im_le_norm (w - ζ)) (sq_pos_of_pos hw_p) (by linarith [sq_nonneg ε])
          _ = 1 / ‖w - ζ‖ := by field_simp [hw_p.ne']
          _ ≤ 1 / (ρ / 2) := one_div_le_one_div_of_le (by linarith) hdw_lo
          _ = 2 / ρ := by ring
      have hgb : |gε ε w| ≤ 2 + 4 / ρ := by
        have hg_eq : gε ε w = (1 / 2 : ℝ) * Real.log ((‖w - ζ‖ ^ 2 + ε ^ 2) / (2 * ρ) ^ 2) := by
          unfold gε logReg
          have hlr : Real.log (2 * ρ) = (1 / 2 : ℝ) * Real.log ((2 * ρ) ^ 2) := by rw [Real.log_pow]; push_cast; ring
          rw [hlr, ← mul_sub, ← Real.log_div hden_p.ne' (by positivity)]
        rw [hg_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have hhi : (‖w - ζ‖ ^ 2 + ε ^ 2) / (2 * ρ) ^ 2 ≤ Real.exp 4 := by
          have h1 : (‖w - ζ‖ ^ 2 + ε ^ 2) / (2 * ρ) ^ 2 ≤ 10 / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
          linarith [Real.add_one_le_exp (4 : ℝ)]
        have hlo : (1 / 4 : ℝ) ^ 2 ≤ (‖w - ζ‖ ^ 2 + ε ^ 2) / (2 * ρ) ^ 2 := by
          rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg ε]
        have hlog_hi : Real.log ((‖w - ζ‖ ^ 2 + ε ^ 2) / (2 * ρ) ^ 2) ≤ 4 :=
          (Real.log_le_log (by positivity) hhi).trans_eq (Real.log_exp 4)
        have hlog_lo : -4 ≤ Real.log ((‖w - ζ‖ ^ 2 + ε ^ 2) / (2 * ρ) ^ 2) := by
          have h1 := Real.log_le_log (by positivity) hlo
          have h2 : Real.log ((1 / 4 : ℝ) ^ 2) = -2 * Real.log 4 := by rw [Real.log_pow]; push_cast; rw [one_div, Real.log_inv]; ring
          have h3 : Real.log 4 ≤ 2 := by
            have h4e : (4 : ℝ) ≤ Real.exp 2 := by
              have he1 := Real.add_one_le_exp (1 : ℝ)
              rw [show (2 : ℝ) = 1 + 1 by ring, Real.exp_add]; nlinarith
            exact (Real.log_le_log (by norm_num) h4e).trans_eq (Real.log_exp 2)
          linarith
        have h4p : 0 ≤ 4 / ρ := by positivity
        rw [show (2 : ℝ) + 4 / ρ = 1 / 2 * (4 + 8 / ρ) by ring]
        refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith [show 0 ≤ 8 / ρ by positivity], by linarith [show 0 ≤ 8 / ρ by positivity]⟩) (by norm_num)
      have ⟨hηx_b, hηy_b, hηL_b⟩ := bumpC2_deriv_bounds (z₀ := z₀) hρ0 w
      rw [Real.norm_eq_abs, abs_mul]
      calc |φStar w| * |2 * (((w.re - ζ.re) / (‖w - ζ‖ ^ 2 + ε ^ 2)) * dx η w +
            ((w.im - ζ.im) / (‖w - ζ‖ ^ 2 + ε ^ 2)) * dy η w) + gε ε w * lap η w|
          ≤ Mφ * (2 * (|(w.re - ζ.re) / (‖w - ζ‖ ^ 2 + ε ^ 2)| * |dx η w| +
              |(w.im - ζ.im) / (‖w - ζ‖ ^ 2 + ε ^ 2)| * |dy η w|) + |gε ε w| * |lap η w|) := by
              refine mul_le_mul (by simpa [Real.norm_eq_abs] using hMφ w (hcb_sub_3 (ball_subset_closedBall hw))) ?_ (abs_nonneg _) hMφ0
              refine (abs_add_le _ _).trans (add_le_add ?_ (by rw [abs_mul]))
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add (by rw [abs_mul]) (by rw [abs_mul]))) (by norm_num)
        _ ≤ B₂ := by dsimp only [B₂]; gcongr
  · filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
    by_cases hin : w ∈ ball z₀ ρ
    · obtain ⟨h1, h2, h3⟩ := hη_van w hin; simp [h1, h2, h3]
    · have hge : ρ ≤ ‖w - z₀‖ := by simpa [mem_ball, dist_eq_norm, not_lt] using hin
      have hdw_lo : ρ / 2 ≤ ‖w - ζ‖ := by
        have := norm_sub_norm_le (w - z₀) (ζ - z₀)
        rw [show (w - z₀) - (ζ - z₀) = w - ζ by ring] at this; linarith
      have hwp : 0 < ‖w - ζ‖ := by linarith
      have hne0 : ‖w - ζ‖ ^ 2 + (0 : ℝ) ^ 2 ≠ 0 := ne_of_gt (by positivity)
      have hc : ContinuousAt (fun ε : ℝ => φStar w *
          (2 * (((w.re - ζ.re) / (‖w - ζ‖ ^ 2 + ε ^ 2)) * dx η w +
                ((w.im - ζ.im) / (‖w - ζ‖ ^ 2 + ε ^ 2)) * dy η w) +
            ((1 / 2 : ℝ) * Real.log (‖w - ζ‖ ^ 2 + ε ^ 2) - Real.log (2 * ρ)) * lap η w)) 0 :=
        continuousAt_const.mul ((continuousAt_const.mul
          (((continuousAt_const.div (continuousAt_const.add (continuousAt_id.pow 2)) hne0).mul continuousAt_const).add
           ((continuousAt_const.div (continuousAt_const.add (continuousAt_id.pow 2)) hne0).mul continuousAt_const))).add
          (((continuousAt_const.mul ((continuousAt_const.add (continuousAt_id.pow 2)).log hne0)).sub continuousAt_const).mul continuousAt_const))
      have h0 : φStar w *
          (2 * (((w.re - ζ.re) / (‖w - ζ‖ ^ 2 + (0 : ℝ) ^ 2)) * dx η w +
                ((w.im - ζ.im) / (‖w - ζ‖ ^ 2 + (0 : ℝ) ^ 2)) * dy η w) +
            ((1 / 2 : ℝ) * Real.log (‖w - ζ‖ ^ 2 + (0 : ℝ) ^ 2) - Real.log (2 * ρ)) * lap η w) =
        φStar w * (2 * (((w.re - ζ.re) / ‖w - ζ‖ ^ 2) * dx η w + ((w.im - ζ.im) / ‖w - ζ‖ ^ 2) * dy η w) -
          Real.log (2 * ρ / ‖w - ζ‖) * lap η w) := by
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.log_pow]
        push_cast; rw [Real.log_div (by positivity) hwp.ne']; ring
      have ht := hc.tendsto; rw [h0] at ht; exact ht.mono_left nhdsWithin_le_nhds

lemma green_repr_kelvin_ball {z₀ ζ : ℂ} {ρ : ℝ} {φ φx φy φL : ℂ → ℝ}
    (hz₀ : z₀ ∈ closure unitDisk) (hρ0 : 0 < ρ) (hρ8 : ρ ≤ 1 / 8)
    (hζ : ζ ∈ ball z₀ (ρ / 2))
    (hφ_cd : ContDiffOn ℝ 2 φ unitDisk)
    (hφ_c : ContinuousOn φ (closure unitDisk))
    (hφx_c : ContinuousOn φx (closure unitDisk))
    (hφy_c : ContinuousOn φy (closure unitDisk))
    (hφL_c : ContinuousOn φL (closure unitDisk))
    (hφx_eq : ∀ w ∈ unitDisk, dx φ w = φx w)
    (hφy_eq : ∀ w ∈ unitDisk, dy φ w = φy w)
    (hφL_eq : ∀ w ∈ unitDisk, lap φ w = φL w)
    (hbdry : ∀ w ∈ frontier unitDisk, w.re * φx w + w.im * φy w = 0) :
    let η := bumpC2 z₀ ρ
    let φStar := fun w : ℂ => if ‖w‖ ≤ 1 then φ w else φ (kelvin w)
    let lapStar := fun w : ℂ => if ‖w‖ ≤ 1 then φL w else ‖w‖⁻¹ ^ 4 * φL (kelvin w)
    2 * Real.pi * φStar ζ =
      (∫ w in ball z₀ (2 * ρ), Real.log (2 * ρ / ‖w - ζ‖) * (-(η w * lapStar w))) -
      (∫ w in ball z₀ (2 * ρ), φStar w *
        (2 * (((w.re - ζ.re) / ‖w - ζ‖ ^ 2) * dx η w + ((w.im - ζ.im) / ‖w - ζ‖ ^ 2) * dy η w) -
          Real.log (2 * ρ / ‖w - ζ‖) * lap η w)) := by
  intro η φStar lapStar
  have hz01 : ‖z₀‖ ≤ 1 := by simpa [unitDisk_closure, mem_closedBall_zero_iff] using hz₀
  have hη_cd : ContDiff ℝ 2 η := bumpC2_contDiff z₀ ρ
  have hη_supp : ∀ w : ℂ, 2 * ρ ≤ ‖w - z₀‖ → η w = 0 := fun w hw => bumpC2_eq_zero hρ0 hw
  have hη_zero_out : ∀ w : ℂ, 5 / 4 ≤ ‖w‖ → η w = 0 := fun w hw =>
    hη_supp w (by
      have htr : ‖w‖ ≤ ‖z₀‖ + ‖w - z₀‖ := by simpa using norm_add_le z₀ (w - z₀)
      linarith)
  have hη_grad_zero : ∀ w : ℂ, 2 * ρ < ‖w - z₀‖ → dx η w = 0 ∧ dy η w = 0 ∧ lap η w = 0 := by
    intro w hw
    have hev : η =ᶠ[𝓝 w] fun _ => 0 :=
      Filter.eventually_of_mem ((isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds hw)
        fun u hu => hη_supp u hu.le
    obtain ⟨h1, h2⟩ := deriv_eq_of_eventuallyEq hev
    have h3 := lap_eq_of_eventuallyEq hev
    refine ⟨by simpa [dx] using h1, by simpa [dy] using h2, by simpa [lap, dx, dy] using h3⟩
  have hball_sub_3 : ball z₀ (2 * ρ) ⊆ ball (0 : ℂ) 3 := fun w hw => by
    rw [mem_ball_zero_iff]
    have : ‖w - z₀‖ < 2 * ρ := by simpa [mem_ball, dist_eq_norm] using hw
    calc ‖w‖ ≤ ‖z₀‖ + ‖w - z₀‖ := by simpa using norm_add_le z₀ (w - z₀)
      _ < 3 := by linarith
  have hφS_c : ContinuousOn φStar (closedBall (0 : ℂ) 3) := continuousOn_kelvin_ext hφ_c
  have hLS_c : ContinuousOn lapStar (closedBall (0 : ℂ) 3) := by
    have hLext := continuousOn_kelvin_ext hφL_c
    have hsc : ContinuousOn (fun w : ℂ => if ‖w‖ ≤ 1 then (1 : ℝ) else ‖w‖⁻¹ ^ 4) (closedBall (0 : ℂ) 3) := by
      have h1 : ContinuousOn (fun w : ℂ => if ‖w‖ ≤ 1 then (1 : ℝ) else ‖w‖⁻¹ ^ 4) (closedBall (0 : ℂ) 1) :=
        continuousOn_const.congr fun w hw => by
          dsimp only; rw [ite_eq_left (by simpa [mem_closedBall_zero_iff] using hw)]
      have h2 : ContinuousOn (fun w : ℂ => if ‖w‖ ≤ 1 then (1 : ℝ) else ‖w‖⁻¹ ^ 4) (closedBall (0 : ℂ) 3 \ ball (0 : ℂ) 1) :=
        ((continuous_norm.continuousOn.inv₀ fun w hw => by
          intro h0; have : 1 ≤ ‖w‖ := by simpa [mem_ball_zero_iff, not_lt] using hw.2
          rw [h0] at this; norm_num at this).pow 4).congr fun w hw => by
          have hw1 : 1 ≤ ‖w‖ := by simpa [mem_ball_zero_iff, not_lt] using hw.2
          split_ifs with hle
          · change (1 : ℝ) = ‖w‖⁻¹ ^ 4; rw [le_antisymm hle hw1]; norm_num
          · rfl
      have hunion : closedBall (0 : ℂ) 3 = closedBall (0 : ℂ) 1 ∪ (closedBall (0 : ℂ) 3 \ ball (0 : ℂ) 1) := by
        ext w; simp only [mem_union, Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt]
        constructor
        · intro hw
          by_cases h : ‖w‖ ≤ 1
          · exact Or.inl h
          · exact Or.inr ⟨hw, by linarith⟩
        · rintro (h1 | ⟨h3, _⟩)
          · linarith
          · exact h3
      rw [hunion]; exact h1.union_of_isClosed h2 isClosed_closedBall (isClosed_closedBall.sdiff isOpen_ball)
    exact (hsc.mul hLext).congr fun w _ => by
      dsimp only [lapStar]; split_ifs with h <;> simp [h]
  set φExt : ℂ → ℝ := fun w => φ (kelvin w)
  have hφExt_cd : ContDiffOn ℝ 2 φExt (ball (0 : ℂ) 3 \ closedBall (0 : ℂ) 1) := fun w hw => by
    have hw1 : 1 < ‖w‖ := by simpa [mem_closedBall_zero_iff, not_le] using hw.2
    have hkw : kelvin w ∈ unitDisk := by rw [unitDisk, mem_ball_zero_iff, kelvin_norm]; exact inv_lt_one_of_one_lt₀ hw1
    exact ((hφ_cd.contDiffAt (unitDisk_isOpen.mem_nhds hkw)).comp w
      (kelvin_contDiffAt (fun h => by rw [h, norm_zero] at hw1; linarith))).contDiffWithinAt
  have hφExt_lap : ∀ w : ℂ, 1 < ‖w‖ → lap φExt w = lapStar w := fun w hw1 => by
    have hwn : w ≠ 0 := fun h => by rw [h, norm_zero] at hw1; linarith
    have hkw : kelvin w ∈ unitDisk := by rw [unitDisk, mem_ball_zero_iff, kelvin_norm]; exact inv_lt_one_of_one_lt₀ hw1
    rw [kelvin_laplacian hwn (hφ_cd.contDiffAt (unitDisk_isOpen.mem_nhds hkw)), hφL_eq _ hkw]
    simp [lapStar, not_le.2 hw1]
  have hφExt_dr : ∀ (r' : ℝ) (θ : ℝ), 1 < r' →
      let w := (r' : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
      let wk := (r'⁻¹ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
      dx φExt w * Real.cos θ + dy φExt w * Real.sin θ =
        -(r'⁻¹ ^ 2) * (φx wk * Real.cos θ + φy wk * Real.sin θ) := fun r' θ hr1 => by
    intro w wk
    have hrp : 0 < r' := by linarith
    have hkw : kelvin w = wk := by
      unfold kelvin; dsimp only [w, wk]
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
          one_div, mul_inv, ← Complex.exp_neg]; congr 1; ring_nf
    have hkw_mem : kelvin w ∈ unitDisk := by
      rw [unitDisk, mem_ball_zero_iff, hkw]; dsimp only [wk]
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hrp.le, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact inv_lt_one_of_one_lt₀ hr1
    have hwn : w ≠ 0 := fun h => by
      have := congrArg norm h; dsimp only [w] at this
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrp.le, Complex.norm_exp_ofReal_mul_I, mul_one, norm_zero] at this
      linarith
    have hφExt_d : DifferentiableAt ℝ φExt w :=
      ((hφ_cd.contDiffAt (unitDisk_isOpen.mem_nhds hkw_mem)).differentiableAt (by norm_num)).comp w
        ((kelvin_contDiffAt hwn).differentiableAt (by norm_num))
    have he_exp : Complex.exp ((θ : ℂ) * Complex.I) = Real.cos θ • (1 : ℂ) + Real.sin θ • Complex.I := by
      rw [Complex.exp_mul_I]; apply Complex.ext <;> simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have he_rad : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
        (Complex.exp ((θ : ℂ) * Complex.I)) r' := by
      rw [hasDerivAt_iff_isLittleO_nhds_zero]
      have : (fun s : ℝ => ((r' + s : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) -
          (r' : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - s • Complex.exp ((θ : ℂ) * Complex.I)) = fun _ => 0 := by
        funext s; rw [Complex.real_smul]; push_cast; ring
      rw [this]; exact Asymptotics.isLittleO_zero _ _
    have hL : HasDerivAt (fun t : ℝ => φExt ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
        (dx φExt w * Real.cos θ + dy φExt w * Real.sin θ) r' := by
      have h1 := hφExt_d.hasFDerivAt.comp_hasDerivAt r' he_rad
      refine h1.congr_deriv ?_
      calc (fderiv ℝ φExt w) (Complex.exp ((θ : ℂ) * Complex.I))
          = (fderiv ℝ φExt w) (Real.cos θ • (1 : ℂ) + Real.sin θ • Complex.I) := congrArg _ he_exp
        _ = dx φExt w * Real.cos θ + dy φExt w * Real.sin θ := by
            rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← dx_eq_fderiv hφExt_d, ← dy_eq_fderiv hφExt_d]; ring
    have he_inv : HasDerivAt (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
        (-(r'⁻¹ ^ 2 : ℝ) • Complex.exp ((θ : ℂ) * Complex.I)) r' := by
      have h0 : HasDerivAt (fun t : ℝ => t⁻¹) (-(r' ^ 2)⁻¹) r' := hasDerivAt_inv hrp.ne'
      have h1 := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r' h0).mul_const (Complex.exp ((θ : ℂ) * Complex.I))
      refine h1.congr_deriv ?_; simp [Complex.real_smul, inv_pow]
    have hφ_d : DifferentiableAt ℝ φ wk :=
      (hφ_cd.contDiffAt (unitDisk_isOpen.mem_nhds (by rwa [← hkw]))).differentiableAt (by norm_num)
    have hR : HasDerivAt (fun t : ℝ => φ (((t⁻¹ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
        (-(r'⁻¹ ^ 2) * (φx wk * Real.cos θ + φy wk * Real.sin θ)) r' := by
      have hφ_d' : DifferentiableAt ℝ φ (((r'⁻¹ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
        simpa [wk] using hφ_d
      have h1 := hφ_d'.hasFDerivAt.comp_hasDerivAt r' he_inv
      refine h1.congr_deriv ?_
      rw [map_smul, smul_eq_mul, show ((r'⁻¹ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) = wk by simp [wk]]
      calc -(r'⁻¹ ^ 2) * (fderiv ℝ φ wk) (Complex.exp ((θ : ℂ) * Complex.I))
          = -(r'⁻¹ ^ 2) * (fderiv ℝ φ wk) (Real.cos θ • (1 : ℂ) + Real.sin θ • Complex.I) := by rw [he_exp]
        _ = -(r'⁻¹ ^ 2) * (φx wk * Real.cos θ + φy wk * Real.sin θ) := by
            rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← dx_eq_fderiv hφ_d, ← dy_eq_fderiv hφ_d,
                hφx_eq wk (by rwa [← hkw]), hφy_eq wk (by rwa [← hkw])]; ring
    have hev_eq : (fun t : ℝ => φExt ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =ᶠ[𝓝 r']
        fun t : ℝ => φ (((t⁻¹ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
      filter_upwards [Ioi_mem_nhds hrp] with t (ht : 0 < t)
      unfold φExt kelvin; congr 1
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
          one_div, mul_inv, ← Complex.exp_neg]; push_cast; congr 1; ring_nf
    exact (hL.congr_of_eventuallyEq hev_eq.symm).unique hR
  have hgreen_zero : ∀ g : ℂ → ℝ, ContDiff ℝ 2 g →
      ∫ w in ball (0 : ℂ) 3,
        (η w * φStar w * lap g w - g w * η w * lapStar w +
          φStar w * (2 * (dx g w * dx η w + dy g w * dy η w) + g w * lap η w)) = 0 :=
    fun g hg => green_repr_zero_ball hz₀ hρ0 hρ8 hφ_cd hφ_c hφx_c hφy_c hφx_eq hφy_eq hφL_eq hbdry
      hη_zero_out hη_grad_zero hφS_c hLS_c hφExt_cd hφExt_lap hφExt_dr hg
  -- Apply hgreen_zero to g_ε(w) = logReg ε (w - ζ) - Real.log (2 * ρ), restrict to ball z₀ (2ρ), send ε → 0+!
  have hgreen_ball : ∀ g : ℂ → ℝ, ContDiff ℝ 2 g →
      ∫ w in ball z₀ (2 * ρ),
        (η w * φStar w * lap g w - g w * η w * lapStar w +
          φStar w * (2 * (dx g w * dx η w + dy g w * dy η w) + g w * lap η w)) = 0 := fun g hg => by
    rw [← hgreen_zero g hg]
    refine (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_ball.nullMeasurableSet hball_sub_3 ?_).symm
    have hs0 : ∀ᵐ w : ℂ, w ∉ sphere z₀ (2 * ρ) := by
      rw [ae_iff, show {a : ℂ | ¬a ∉ sphere z₀ (2 * ρ)} = sphere z₀ (2 * ρ) by ext a; simp]
      exact MeasureTheory.Measure.addHaar_sphere volume z₀ (2 * ρ)
    filter_upwards [hs0] with w hns hw
    have hw_out : 2 * ρ ≤ ‖w - z₀‖ := by simpa [mem_ball, dist_eq_norm, not_lt] using hw.2
    have hgt : 2 * ρ < ‖w - z₀‖ := lt_of_le_of_ne hw_out fun heq => hns (by simpa [mem_sphere, dist_eq_norm] using heq.symm)
    obtain ⟨h1, h2, h3⟩ := hη_grad_zero w hgt
    simp [hη_supp w hw_out, h1, h2, h3]
  set gε : ℝ → ℂ → ℝ := fun ε w => logReg ε (w - ζ) - Real.log (2 * ρ)
  have hζz : ‖ζ - z₀‖ < ρ / 2 := by simpa [mem_ball, dist_eq_norm] using hζ
  have hηx_c := (contDiff_dx (n := 1) hη_cd).continuous
  have hηy_c := (contDiff_dy (n := 1) hη_cd).continuous
  have hlap_η_c : Continuous (lap η) :=
    (contDiff_dx (n := 0) (contDiff_dx (n := 1) hη_cd)).continuous.add (contDiff_dy (n := 0) (contDiff_dy (n := 1) hη_cd)).continuous
  have hcb_sub_3 : closedBall z₀ (2 * ρ) ⊆ closedBall (0 : ℂ) 3 := fun w hw => by
    rw [mem_closedBall_zero_iff]
    have : ‖w - z₀‖ ≤ 2 * ρ := by simpa [mem_closedBall, dist_eq_norm] using hw
    calc ‖w‖ ≤ ‖z₀‖ + ‖w - z₀‖ := by simpa using norm_add_le z₀ (w - z₀)
      _ ≤ 3 := by linarith
  have hfin_b : IsFiniteMeasure (volume.restrict (ball z₀ (2 * ρ))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_of_le_of_lt (measure_mono ball_subset_closedBall) (isCompact_closedBall z₀ (2 * ρ)).measure_lt_top⟩
  have hstep_ε : ∀ ε : ℝ, 0 < ε →
      (∫ w in ball z₀ (2 * ρ), η w * φStar w * (2 * ε ^ 2 / (‖w - ζ‖ ^ 2 + ε ^ 2) ^ 2)) =
      (∫ w in ball z₀ (2 * ρ), gε ε w * (η w * lapStar w)) -
      (∫ w in ball z₀ (2 * ρ), φStar w *
        (2 * (((w.re - ζ.re) / (‖w - ζ‖ ^ 2 + ε ^ 2)) * dx η w +
              ((w.im - ζ.im) / (‖w - ζ‖ ^ 2 + ε ^ 2)) * dy η w) + gε ε w * lap η w)) := fun ε hε => by
    have hgc : ContDiff ℝ 2 (gε ε) := ((logReg_contDiff hε).comp (contDiff_id.sub contDiff_const)).sub contDiff_const
    have hdx_g : ∀ w, dx (gε ε) w = (w.re - ζ.re) / (‖w - ζ‖ ^ 2 + ε ^ 2) := fun w => (logReg_shift_derivs hε ζ w).1
    have hdy_g : ∀ w, dy (gε ε) w = (w.im - ζ.im) / (‖w - ζ‖ ^ 2 + ε ^ 2) := fun w => (logReg_shift_derivs hε ζ w).2.1
    have hlap_g : ∀ w, lap (gε ε) w = 2 * ε ^ 2 / (‖w - ζ‖ ^ 2 + ε ^ 2) ^ 2 := fun w => (logReg_shift_derivs hε ζ w).2.2
    have h0 := hgreen_ball (gε ε) hgc
    simp_rw [hlap_g, hdx_g, hdy_g] at h0
    have hε2p : 0 < ε ^ 2 := sq_pos_of_pos hε
    have hgx_c : Continuous (fun w : ℂ => (w.re - ζ.re) / (‖w - ζ‖ ^ 2 + ε ^ 2)) :=
      (Complex.continuous_re.sub continuous_const).div (((continuous_id.sub continuous_const).norm.pow 2).add continuous_const)
        fun w => ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) hε2p)
    have hgy_c : Continuous (fun w : ℂ => (w.im - ζ.im) / (‖w - ζ‖ ^ 2 + ε ^ 2)) :=
      (Complex.continuous_im.sub continuous_const).div (((continuous_id.sub continuous_const).norm.pow 2).add continuous_const)
        fun w => ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) hε2p)
    have hlap_gc : Continuous (fun w : ℂ => 2 * ε ^ 2 / (‖w - ζ‖ ^ 2 + ε ^ 2) ^ 2) :=
      continuous_const.div ((((continuous_id.sub continuous_const).norm.pow 2).add continuous_const).pow 2)
        fun w => ne_of_gt (sq_pos_of_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) hε2p))
    have hi1 : IntegrableOn (fun w => η w * φStar w * (2 * ε ^ 2 / (‖w - ζ‖ ^ 2 + ε ^ 2) ^ 2)) (ball z₀ (2 * ρ)) volume :=
      (((hη_cd.continuous.continuousOn.mul (hφS_c.mono hcb_sub_3)).mul hlap_gc.continuousOn).integrableOn_compact
        (isCompact_closedBall z₀ (2 * ρ))).mono_set ball_subset_closedBall
    have hi2 : IntegrableOn (fun w => gε ε w * (η w * lapStar w)) (ball z₀ (2 * ρ)) volume :=
      ((hgc.continuous.continuousOn.mul (hη_cd.continuous.continuousOn.mul (hLS_c.mono hcb_sub_3))).integrableOn_compact
        (isCompact_closedBall z₀ (2 * ρ))).mono_set ball_subset_closedBall
    have hi3 : IntegrableOn (fun w => φStar w *
        (2 * (((w.re - ζ.re) / (‖w - ζ‖ ^ 2 + ε ^ 2)) * dx η w +
              ((w.im - ζ.im) / (‖w - ζ‖ ^ 2 + ε ^ 2)) * dy η w) + gε ε w * lap η w)) (ball z₀ (2 * ρ)) volume :=
      (((hφS_c.mono hcb_sub_3).mul (((continuousOn_const.mul ((hgx_c.mul hηx_c).add (hgy_c.mul hηy_c)).continuousOn).add
        (hgc.continuous.continuousOn.mul hlap_η_c.continuousOn)))).integrableOn_compact
        (isCompact_closedBall z₀ (2 * ρ))).mono_set ball_subset_closedBall
    have heq : (fun w => η w * φStar w * (2 * ε ^ 2 / (‖w - ζ‖ ^ 2 + ε ^ 2) ^ 2) -
        gε ε w * η w * lapStar w +
        φStar w * (2 * (((w.re - ζ.re) / (‖w - ζ‖ ^ 2 + ε ^ 2)) * dx η w +
          ((w.im - ζ.im) / (‖w - ζ‖ ^ 2 + ε ^ 2)) * dy η w) + gε ε w * lap η w)) =
      fun w => (η w * φStar w * (2 * ε ^ 2 / (‖w - ζ‖ ^ 2 + ε ^ 2) ^ 2) - gε ε w * (η w * lapStar w)) +
        φStar w * (2 * (((w.re - ζ.re) / (‖w - ζ‖ ^ 2 + ε ^ 2)) * dx η w +
          ((w.im - ζ.im) / (‖w - ζ‖ ^ 2 + ε ^ 2)) * dy η w) + gε ε w * lap η w) := funext fun w => by ring
    have hi12 : IntegrableOn (fun w => η w * φStar w * (2 * ε ^ 2 / (‖w - ζ‖ ^ 2 + ε ^ 2) ^ 2) - gε ε w * (η w * lapStar w)) (ball z₀ (2 * ρ)) volume :=
      hi1.sub hi2
    rw [heq, integral_add hi12 hi3, integral_sub hi1 hi2] at h0
    linarith
  obtain ⟨Mφ, hMφ⟩ := (isCompact_closedBall (0 : ℂ) 3).exists_bound_of_continuousOn hφS_c
  obtain ⟨ML, hML⟩ := (isCompact_closedBall (0 : ℂ) 3).exists_bound_of_continuousOn hLS_c
  have hMφ0 : 0 ≤ Mφ := le_trans (norm_nonneg _) (hMφ 0 (mem_closedBall_self (by norm_num)))
  have hML0 : 0 ≤ ML := le_trans (norm_nonneg _) (hML 0 (mem_closedBall_self (by norm_num)))
  have hball_in : ball ζ (ρ / 2) ⊆ ball z₀ (2 * ρ) := fun w hw => by
    rw [mem_ball, dist_eq_norm]
    have h1 : ‖w - ζ‖ < ρ / 2 := by simpa [mem_ball, dist_eq_norm] using hw
    calc ‖w - z₀‖ = ‖(w - ζ) + (ζ - z₀)‖ := by ring_nf
      _ ≤ ‖w - ζ‖ + ‖ζ - z₀‖ := norm_add_le _ _
      _ < 2 * ρ := by linarith
  -- LHS → 2π φStar ζ
  have hLHS : Tendsto (fun ε : ℝ => ∫ w in ball z₀ (2 * ρ), η w * φStar w * (2 * ε ^ 2 / (‖w - ζ‖ ^ 2 + ε ^ 2) ^ 2))
      (𝓝[>] 0) (𝓝 (2 * Real.pi * φStar ζ)) := by
    have hin : Tendsto (fun ε : ℝ => ∫ w in ball ζ (ρ / 2), η w * φStar w * (2 * ε ^ 2 / (‖w - ζ‖ ^ 2 + ε ^ 2) ^ 2))
        (𝓝[>] 0) (𝓝 (2 * Real.pi * φStar ζ)) := by
      have hq_c : ContinuousOn (fun u : ℂ => φStar (ζ + u)) (closedBall (0 : ℂ) (ρ / 2)) :=
        hφS_c.comp (continuous_const.add continuous_id).continuousOn fun u hu => hcb_sub_3 (by
          rw [mem_closedBall, dist_eq_norm]
          have : ‖u‖ ≤ ρ / 2 := by simpa [mem_closedBall_zero_iff] using hu
          calc ‖ζ + u - z₀‖ = ‖(ζ - z₀) + u‖ := by ring_nf
            _ ≤ ‖ζ - z₀‖ + ‖u‖ := norm_add_le _ _
            _ ≤ 2 * ρ := by linarith)
      have hp := (tendsto_poisson_ball (R := ρ / 2) (by linarith) hq_c).const_mul (2 * Real.pi)
      have hlim_eq : 2 * Real.pi * φStar (ζ + 0) = 2 * Real.pi * φStar ζ := by rw [add_zero]
      rw [hlim_eq] at hp
      refine hp.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε _
      have hsh : ∫ u in ball (0 : ℂ) (ρ / 2), (2 * ε ^ 2 / (‖u‖ ^ 2 + ε ^ 2) ^ 2) * φStar (ζ + u) =
          ∫ w in ball ζ (ρ / 2), φStar w * (2 * ε ^ 2 / (‖w - ζ‖ ^ 2 + ε ^ 2) ^ 2) := by
        have hmp : MeasurePreserving (fun u : ℂ => ζ + u) volume volume := measurePreserving_add_left volume ζ
        have hpre : (fun u : ℂ => ζ + u) ⁻¹' ball ζ (ρ / 2) = ball (0 : ℂ) (ρ / 2) := by
          ext u; simp [mem_ball, dist_eq_norm]
        have he := hmp.setIntegral_preimage_emb (Homeomorph.addLeft ζ).measurableEmbedding
          (fun w : ℂ => φStar w * (2 * ε ^ 2 / (‖w - ζ‖ ^ 2 + ε ^ 2) ^ 2)) (ball ζ (ρ / 2))
        rw [hpre] at he; rw [← he]; congr 1; funext u; rw [add_sub_cancel_left]; ring
      rw [← mul_assoc, show 2 * Real.pi * (1 / (2 * Real.pi)) = 1 by field_simp [Real.pi_ne_zero], one_mul, hsh]
      refine setIntegral_congr_fun measurableSet_ball fun w hw => ?_
      have h1 : ‖w - ζ‖ < ρ / 2 := by simpa [mem_ball, dist_eq_norm] using hw
      have hη1 : η w = 1 := bumpC2_eq_one hρ0 (by
        calc ‖w - z₀‖ = ‖(w - ζ) + (ζ - z₀)‖ := by ring_nf
          _ ≤ ‖w - ζ‖ + ‖ζ - z₀‖ := norm_add_le _ _
          _ ≤ ρ := by linarith)
      rw [hη1, one_mul]
    have hfar : Tendsto (fun ε : ℝ => ∫ w in ball z₀ (2 * ρ) \ ball ζ (ρ / 2),
        η w * φStar w * (2 * ε ^ 2 / (‖w - ζ‖ ^ 2 + ε ^ 2) ^ 2)) (𝓝[>] 0) (𝓝 0) := by
      have hbd : ∀ ε : ℝ, 0 < ε →
          ‖∫ w in ball z₀ (2 * ρ) \ ball ζ (ρ / 2), η w * φStar w * (2 * ε ^ 2 / (‖w - ζ‖ ^ 2 + ε ^ 2) ^ 2)‖ ≤
            Mφ * (32 * ε ^ 2 / ρ ^ 4) * volume.real (ball z₀ (2 * ρ)) := fun ε hε => by
        have hpt : ∀ w ∈ ball z₀ (2 * ρ) \ ball ζ (ρ / 2),
            ‖η w * φStar w * (2 * ε ^ 2 / (‖w - ζ‖ ^ 2 + ε ^ 2) ^ 2)‖ ≤ Mφ * (32 * ε ^ 2 / ρ ^ 4) := fun w hw => by
          have hge : ρ / 2 ≤ ‖w - ζ‖ := by simpa [mem_ball, dist_eq_norm, not_lt] using hw.2
          have hηb := bumpC2_mem_Icc z₀ ρ w
          have hφb : ‖φStar w‖ ≤ Mφ := hMφ w (hcb_sub_3 (ball_subset_closedBall hw.1))
          have hden : (ρ / 2) ^ 4 ≤ (‖w - ζ‖ ^ 2 + ε ^ 2) ^ 2 := by
            have : (ρ / 2) ^ 2 ≤ ‖w - ζ‖ ^ 2 + ε ^ 2 := by nlinarith [sq_nonneg ε]
            nlinarith [sq_nonneg (ρ / 2)]
          have hker : 2 * ε ^ 2 / (‖w - ζ‖ ^ 2 + ε ^ 2) ^ 2 ≤ 32 * ε ^ 2 / ρ ^ 4 := by
            calc 2 * ε ^ 2 / (‖w - ζ‖ ^ 2 + ε ^ 2) ^ 2
                ≤ 2 * ε ^ 2 / (ρ / 2) ^ 4 := div_le_div_of_nonneg_left (by positivity) (by positivity) hden
              _ = 32 * ε ^ 2 / ρ ^ 4 := by field_simp [hρ0.ne']; ring
          have hη1 : 0 ≤ η w := (bumpC2_mem_Icc z₀ ρ w).1
          have hker_nn : 0 ≤ 2 * ε ^ 2 / (‖w - ζ‖ ^ 2 + ε ^ 2) ^ 2 :=
            div_nonneg (by positivity) (sq_nonneg _)
          rw [norm_mul, norm_mul, Real.norm_of_nonneg hη1, Real.norm_of_nonneg hker_nn]
          calc η w * ‖φStar w‖ * (2 * ε ^ 2 / (‖w - ζ‖ ^ 2 + ε ^ 2) ^ 2)
              ≤ 1 * Mφ * (32 * ε ^ 2 / ρ ^ 4) := by gcongr; exact hηb.2
            _ = Mφ * (32 * ε ^ 2 / ρ ^ 4) := by ring
        have : IsFiniteMeasure (volume.restrict (ball z₀ (2 * ρ) \ ball ζ (ρ / 2))) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact lt_of_le_of_lt (measure_mono (sdiff_subset.trans ball_subset_closedBall)) (isCompact_closedBall z₀ (2 * ρ)).measure_lt_top⟩
        calc ‖∫ w in ball z₀ (2 * ρ) \ ball ζ (ρ / 2), η w * φStar w * (2 * ε ^ 2 / (‖w - ζ‖ ^ 2 + ε ^ 2) ^ 2)‖
            ≤ ∫ w in ball z₀ (2 * ρ) \ ball ζ (ρ / 2), ‖η w * φStar w * (2 * ε ^ 2 / (‖w - ζ‖ ^ 2 + ε ^ 2) ^ 2)‖ :=
                norm_integral_le_integral_norm _
          _ ≤ ∫ _ in ball z₀ (2 * ρ) \ ball ζ (ρ / 2), Mφ * (32 * ε ^ 2 / ρ ^ 4) := by
                refine setIntegral_mono_on ?_ (integrable_const _) (measurableSet_ball.diff measurableSet_ball) hpt
                have hε2p : 0 < ε ^ 2 := sq_pos_of_pos hε
                exact (((((hη_cd.continuous.continuousOn.mul (hφS_c.mono hcb_sub_3)).mul
                  (continuous_const.div ((((continuous_id.sub continuous_const).norm.pow 2).add continuous_const).pow 2)
                    fun w => ne_of_gt (sq_pos_of_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) hε2p))).continuousOn).integrableOn_compact
                  (isCompact_closedBall z₀ (2 * ρ))).mono_set ball_subset_closedBall).mono_set sdiff_subset).norm
          _ = Mφ * (32 * ε ^ 2 / ρ ^ 4) * volume.real (ball z₀ (2 * ρ) \ ball ζ (ρ / 2)) := by
                rw [setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ Mφ * (32 * ε ^ 2 / ρ ^ 4) * volume.real (ball z₀ (2 * ρ)) :=
                mul_le_mul_of_nonneg_left (measureReal_mono sdiff_subset
                  (lt_of_le_of_lt (measure_mono ball_subset_closedBall) (isCompact_closedBall z₀ (2 * ρ)).measure_lt_top).ne)
                  (by positivity)
      refine squeeze_zero_norm' (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact hbd ε hε) ?_
      have hc : Continuous (fun ε : ℝ => Mφ * (32 * ε ^ 2 / ρ ^ 4) * volume.real (ball z₀ (2 * ρ))) :=
        (continuous_const.mul ((continuous_const.mul (continuous_id.pow 2)).div_const _)).mul continuous_const
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hsum_t : Tendsto (fun ε : ℝ =>
        (∫ w in ball ζ (ρ / 2), η w * φStar w * (2 * ε ^ 2 / (‖w - ζ‖ ^ 2 + ε ^ 2) ^ 2)) +
        (∫ w in ball z₀ (2 * ρ) \ ball ζ (ρ / 2), η w * φStar w * (2 * ε ^ 2 / (‖w - ζ‖ ^ 2 + ε ^ 2) ^ 2)))
        (𝓝[>] 0) (𝓝 (2 * Real.pi * φStar ζ)) := by
      simpa only [add_zero] using hin.add hfar
    refine hsum_t.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε2p : 0 < ε ^ 2 := sq_pos_of_pos hε
    have hint_all : IntegrableOn (fun w => η w * φStar w * (2 * ε ^ 2 / (‖w - ζ‖ ^ 2 + ε ^ 2) ^ 2)) (ball z₀ (2 * ρ)) volume :=
      (((hη_cd.continuous.continuousOn.mul (hφS_c.mono hcb_sub_3)).mul
        (continuous_const.div ((((continuous_id.sub continuous_const).norm.pow 2).add continuous_const).pow 2)
          fun w => ne_of_gt (sq_pos_of_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) hε2p))).continuousOn).integrableOn_compact
        (isCompact_closedBall z₀ (2 * ρ))).mono_set ball_subset_closedBall
    rw [← setIntegral_union (disjoint_sdiff_self_right) (measurableSet_ball.diff measurableSet_ball)
          (hint_all.mono_set hball_in) (hint_all.mono_set sdiff_subset),
        union_sdiff_cancel hball_in]
  -- RHS1 → ∫ log(2ρ / ‖w - ζ‖) * (-(η * lapStar))
  have hRHS1 : Tendsto (fun ε : ℝ => ∫ w in ball z₀ (2 * ρ), gε ε w * (η w * lapStar w))
      (𝓝[>] 0) (𝓝 (∫ w in ball z₀ (2 * ρ), Real.log (2 * ρ / ‖w - ζ‖) * (-(η w * lapStar w)))) := by
    have hball_3ρ : ball z₀ (2 * ρ) ⊆ ball ζ (3 * ρ) := fun w hw => by
      rw [mem_ball, dist_eq_norm]
      have h1 : ‖w - z₀‖ < 2 * ρ := by simpa [mem_ball, dist_eq_norm] using hw
      calc ‖w - ζ‖ = ‖(w - z₀) - (ζ - z₀)‖ := by ring_nf
        _ ≤ ‖w - z₀‖ + ‖ζ - z₀‖ := norm_sub_le _ _
        _ < 3 * ρ := by linarith
    have hne : ∀ᵐ w ∂(volume.restrict (ball z₀ (2 * ρ))), w ≠ ζ := by
      refine ae_restrict_of_ae ?_; rw [ae_iff]; simp [measure_singleton]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun w => (2 + 2 * ‖w - ζ‖⁻¹) * ML) ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hgc : Continuous (gε ε) := ((logReg_contDiff hε).continuous.comp (continuous_id.sub continuous_const)).sub continuous_const
      exact (hgc.continuousOn.mul (hη_cd.continuous.continuousOn.mul (hLS_c.mono hcb_sub_3))).aestronglyMeasurable isClosed_closedBall.measurableSet |>.mono_measure (Measure.restrict_mono ball_subset_closedBall le_rfl)
    · filter_upwards [Ioo_mem_nhdsGT hρ0] with ε ⟨hε0, hερ⟩
      filter_upwards [ae_restrict_mem measurableSet_ball, hne] with w hw hne'
      have hwp : 0 < ‖w - ζ‖ := norm_pos_iff.2 (sub_ne_zero.2 hne')
      have hw3 : ‖w - ζ‖ < 3 * ρ := by simpa [mem_ball, dist_eq_norm] using hball_3ρ hw
      have hg_eq : gε ε w = (1 / 2 : ℝ) * Real.log ((‖w - ζ‖ ^ 2 + ε ^ 2) / (2 * ρ) ^ 2) := by
        unfold gε logReg
        have hlr : Real.log (2 * ρ) = (1 / 2 : ℝ) * Real.log ((2 * ρ) ^ 2) := by rw [Real.log_pow]; push_cast; ring
        rw [hlr, ← mul_sub, ← Real.log_div (ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε0))) (by positivity)]
      have hg_bd : |gε ε w| ≤ 2 + 2 * ‖w - ζ‖⁻¹ := by
        rw [hg_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have hhi : (‖w - ζ‖ ^ 2 + ε ^ 2) / (2 * ρ) ^ 2 ≤ Real.exp 4 := by
          have h1 : (‖w - ζ‖ ^ 2 + ε ^ 2) / (2 * ρ) ^ 2 ≤ 10 / 4 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
          have h2 : (10 / 4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
          linarith
        have hlo : (‖w - ζ‖ / (2 * ρ)) ^ 2 ≤ (‖w - ζ‖ ^ 2 + ε ^ 2) / (2 * ρ) ^ 2 := by
          rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_nonneg ε]
        have hlog_hi : Real.log ((‖w - ζ‖ ^ 2 + ε ^ 2) / (2 * ρ) ^ 2) ≤ 4 := by
          calc Real.log _ ≤ Real.log (Real.exp 4) := Real.log_le_log (by positivity) hhi
            _ = 4 := Real.log_exp 4
        have hlog_lo : -(4 + 4 * ‖w - ζ‖⁻¹) ≤ Real.log ((‖w - ζ‖ ^ 2 + ε ^ 2) / (2 * ρ) ^ 2) := by
          have h1 := Real.log_le_log (by positivity) hlo
          rw [Real.log_pow] at h1; push_cast at h1
          have h2 : -Real.log (‖w - ζ‖ / (2 * ρ)) = Real.log (2 * ρ) - Real.log ‖w - ζ‖ := by
            rw [Real.log_div hwp.ne' (by positivity)]; ring
          have h3 : Real.log (2 * ρ) ≤ 0 := Real.log_nonpos (by positivity) (by linarith)
          have h4 : -Real.log ‖w - ζ‖ ≤ 2 * ‖w - ζ‖⁻¹ := by
            have := abs_log_le_two_inv hwp (by linarith : ‖w - ζ‖ ≤ 1)
            rw [abs_of_nonpos (Real.log_nonpos hwp.le (by linarith))] at this; exact this
          linarith
        rw [show (2 : ℝ) + 2 * ‖w - ζ‖⁻¹ = 1 / 2 * (4 + 4 * ‖w - ζ‖⁻¹) by ring]
        refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith [inv_nonneg.2 hwp.le]⟩) (by norm_num)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (bumpC2_mem_Icc z₀ ρ w).1]
      calc |gε ε w| * (η w * |lapStar w|)
          ≤ (2 + 2 * ‖w - ζ‖⁻¹) * (1 * ML) := mul_le_mul hg_bd
              (mul_le_mul (bumpC2_mem_Icc z₀ ρ w).2 (by simpa [Real.norm_eq_abs] using hML w (hcb_sub_3 (ball_subset_closedBall hw)))
                (abs_nonneg _) zero_le_one) (mul_nonneg (bumpC2_mem_Icc z₀ ρ w).1 (abs_nonneg _)) (by positivity)
        _ = (2 + 2 * ‖w - ζ‖⁻¹) * ML := by ring
    · exact ((integrable_const (2 : ℝ)).add (((integral_inv_norm_ball ζ (by linarith : 0 ≤ 3 * ρ)).1.mono_set hball_3ρ).const_mul 2)).mul_const ML
    · filter_upwards [hne] with w hne'
      have hwp : 0 < ‖w - ζ‖ := norm_pos_iff.2 (sub_ne_zero.2 hne')
      have hne0 : ‖w - ζ‖ ^ 2 + (0 : ℝ) ^ 2 ≠ 0 := ne_of_gt (by positivity)
      have hc : ContinuousAt (fun ε : ℝ => ((1 / 2 : ℝ) * Real.log (‖w - ζ‖ ^ 2 + ε ^ 2) - Real.log (2 * ρ)) * (η w * lapStar w)) 0 :=
        ((continuousAt_const.mul ((continuousAt_const.add (continuousAt_id.pow 2)).log hne0)).sub continuousAt_const).mul continuousAt_const
      have h0 : ((1 / 2 : ℝ) * Real.log (‖w - ζ‖ ^ 2 + (0 : ℝ) ^ 2) - Real.log (2 * ρ)) * (η w * lapStar w) =
          Real.log (2 * ρ / ‖w - ζ‖) * (-(η w * lapStar w)) := by
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.log_pow]
        push_cast; rw [Real.log_div (by positivity) hwp.ne']; ring
      have ht := hc.tendsto; rw [h0] at ht; exact ht.mono_left nhdsWithin_le_nhds
  -- RHS2 → ∫ φStar * (2 * ((w - ζ)/‖w - ζ‖^2 · ∇η) - log(2ρ / ‖w - ζ‖) * lap η)
  have hRHS2 := green_repr_kelvin_RHS2 hρ0 hρ8 hζz hcb_sub_3 hφS_c hMφ0 hMφ
  exact tendsto_nhds_unique hLHS ((hRHS1.sub hRHS2).congr' (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact (hstep_ε ε hε).symm))

end SingleWellRefute

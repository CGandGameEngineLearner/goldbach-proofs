import Mathlib
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.DomainAndBessel
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.DiskIBP
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.DirichletGreen
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.DirichletGreenBase
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.DirichletGreenPDE

namespace SingleWellRefute

open Set MeasureTheory Filter Topology Metric
open scoped ContDiff

/-- Integration by parts identity for greenPsi on ball 0 r (0 < r < 1). -/
private lemma greenA_ibp_ball {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∫ z in ball (0 : ℂ) r, (greenAx f z ^ 2 + greenAy f z ^ 2) =
      -(∫ z in ball (0 : ℂ) r, greenPsi f z * f z) +
      r * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        greenPsi f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        (greenAy f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Real.cos θ -
         greenAx f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Real.sin θ) := by
  have ⟨hc2, hdx, hdy, hlap, _, _⟩ := greenPsi_c2_and_pde hf
  set r₀ := (2 * r + 1) / 3
  set r₁ := (r + 2) / 3
  have hr₀_gt : r < r₀ := by unfold r₀; linarith
  have hr₁_gt : r₀ < r₁ := by unfold r₀ r₁; linarith
  have hr₁_lt : r₁ < 1 := by unfold r₁; linarith
  have hden_pos : 0 < r₁ ^ 2 - r₀ ^ 2 := by nlinarith
  set η : ℂ → ℝ := fun z => quinticCut (1 + 3 * (‖z‖ ^ 2 - r₀ ^ 2) / (r₁ ^ 2 - r₀ ^ 2))
  have hη_c2 : ContDiff ℝ 2 η := by
    have harg : ContDiff ℝ 2 (fun z : ℂ => 1 + 3 * ((z.re ^ 2 + z.im ^ 2) - r₀ ^ 2) / (r₁ ^ 2 - r₀ ^ 2)) :=
      contDiff_const.add ((contDiff_const.mul ((((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2))).sub contDiff_const)).div_const _)
    rw [show η = fun z => quinticCut (1 + 3 * ((z.re ^ 2 + z.im ^ 2) - r₀ ^ 2) / (r₁ ^ 2 - r₀ ^ 2)) from
      funext fun z => by unfold η; rw [norm_sq_eq_re_im]]
    exact quinticCut_contDiff.comp harg
  have hη_one : ∀ z : ℂ, ‖z‖ ≤ r₀ → η z = 1 := fun z hz =>
    quinticCut_eq_one (by
      have : ‖z‖ ^ 2 - r₀ ^ 2 ≤ 0 := by nlinarith [norm_nonneg z]
      have : 3 * (‖z‖ ^ 2 - r₀ ^ 2) / (r₁ ^ 2 - r₀ ^ 2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hden_pos.le
      linarith)
  have hη_zero : ∀ z : ℂ, r₁ ≤ ‖z‖ → η z = 0 := fun z hz =>
    quinticCut_eq_zero (by
      have : r₁ ^ 2 - r₀ ^ 2 ≤ ‖z‖ ^ 2 - r₀ ^ 2 := by nlinarith [norm_nonneg z]
      have : 3 ≤ 3 * (‖z‖ ^ 2 - r₀ ^ 2) / (r₁ ^ 2 - r₀ ^ 2) := (le_div_iff₀ hden_pos).2 (by linarith)
      linarith)
  set ψr : ℂ → ℝ := fun z => η z * greenPsi f z
  have hψr_c2 : ContDiff ℝ 2 ψr := by
    rw [contDiff_iff_contDiffAt]; intro z
    by_cases hz : z ∈ unitDisk
    · exact hη_c2.contDiffAt.mul (hc2.contDiffAt (unitDisk_isOpen.mem_nhds hz))
    · have hgt : r₁ < ‖z‖ := by
        have : 1 ≤ ‖z‖ := by simpa [unitDisk, mem_ball_zero_iff, not_lt] using hz
        linarith
      have hev : ψr =ᶠ[𝓝 z] fun _ => 0 :=
        Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hgt) fun w hw => by
          simp [ψr, hη_zero w hw.le]
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev
  have hψr_ev : ∀ z ∈ closedBall (0 : ℂ) r, ψr =ᶠ[𝓝 z] greenPsi f := fun z hz => by
    have hzr : ‖z‖ < r₀ := lt_of_le_of_lt (by simpa [mem_closedBall_zero_iff] using hz) hr₀_gt
    exact Filter.eventually_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds hzr) fun w hw => by
      simp [ψr, hη_one w hw.le]
  have hdx_ev : ∀ z ∈ closedBall (0 : ℂ) r, dx ψr z = greenAy f z := fun z hz => by
    have hzd : z ∈ unitDisk := by
      rw [unitDisk, mem_ball_zero_iff]; exact lt_of_le_of_lt (by simpa [mem_closedBall_zero_iff] using hz) hr1
    have ht : Tendsto (fun t : ℝ => z + (t : ℂ)) (𝓝 0) (𝓝 z) := by
      simpa using (Complex.continuous_ofReal.continuousAt.tendsto (x := (0 : ℝ))).const_add z
    have heq : (fun t : ℝ => ψr (z + (t : ℂ))) =ᶠ[𝓝 0] fun t : ℝ => greenPsi f (z + (t : ℂ)) :=
      ht.eventually (hψr_ev z hz)
    have h1 : dx ψr z = dx (greenPsi f) z := by unfold dx; exact heq.deriv_eq
    exact h1.trans (hdx z hzd)
  have hdy_ev : ∀ z ∈ closedBall (0 : ℂ) r, dy ψr z = -greenAx f z := fun z hz => by
    have hzd : z ∈ unitDisk := by
      rw [unitDisk, mem_ball_zero_iff]; exact lt_of_le_of_lt (by simpa [mem_closedBall_zero_iff] using hz) hr1
    have ht : Tendsto (fun t : ℝ => z + Complex.I * (t : ℂ)) (𝓝 0) (𝓝 z) := by
      simpa using ((Complex.continuous_ofReal.continuousAt.tendsto (x := (0 : ℝ))).const_mul Complex.I).const_add z
    have heq : (fun t : ℝ => ψr (z + Complex.I * (t : ℂ))) =ᶠ[𝓝 0] fun t : ℝ => greenPsi f (z + Complex.I * (t : ℂ)) :=
      ht.eventually (hψr_ev z hz)
    have h1 : dy ψr z = dy (greenPsi f) z := by unfold dy; exact heq.deriv_eq
    exact h1.trans (hdy z hzd)
  have hlap_ev : ∀ z ∈ ball (0 : ℂ) r, dx (dx ψr) z + dy (dy ψr) z = f z := fun z hz => by
    have hzd : z ∈ unitDisk := ball_subset_ball hr1.le hz
    have hx_ev : dx ψr =ᶠ[𝓝 z] dx (greenPsi f) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact (hdx_ev w (ball_subset_closedBall hw)).trans (hdx w (ball_subset_ball hr1.le hw)).symm
    have hy_ev : dy ψr =ᶠ[𝓝 z] dy (greenPsi f) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact (hdy_ev w (ball_subset_closedBall hw)).trans (hdy w (ball_subset_ball hr1.le hw)).symm
    have htx : Tendsto (fun t : ℝ => z + (t : ℂ)) (𝓝 0) (𝓝 z) := by
      simpa using (Complex.continuous_ofReal.continuousAt.tendsto (x := (0 : ℝ))).const_add z
    have hty : Tendsto (fun t : ℝ => z + Complex.I * (t : ℂ)) (𝓝 0) (𝓝 z) := by
      simpa using ((Complex.continuous_ofReal.continuousAt.tendsto (x := (0 : ℝ))).const_mul Complex.I).const_add z
    have heqx : (fun t : ℝ => dx ψr (z + (t : ℂ))) =ᶠ[𝓝 0] fun t : ℝ => dx (greenPsi f) (z + (t : ℂ)) :=
      htx.eventually hx_ev
    have heqy : (fun t : ℝ => dy ψr (z + Complex.I * (t : ℂ))) =ᶠ[𝓝 0] fun t : ℝ => dy (greenPsi f) (z + Complex.I * (t : ℂ)) :=
      hty.eventually hy_ev
    have h1 : dx (dx ψr) z = dx (dx (greenPsi f)) z := by unfold dx; exact heqx.deriv_eq
    have h2 : dy (dy ψr) z = dy (dy (greenPsi f)) z := by unfold dy; exact heqy.deriv_eq
    rw [h1, h2]; exact hlap z hzd
  have hx := ibp_dx_ball hr0 (hψr_c2.of_le (by norm_num)) (contDiff_dx (n := 1) hψr_c2)
  have hy := ibp_dy_ball hr0 (hψr_c2.of_le (by norm_num)) (contDiff_dy (n := 1) hψr_c2)
  have hi_x : IntegrableOn (fun z => ψr z * dx (dx ψr) z + dx ψr z * dx ψr z) (ball (0 : ℂ) r) volume :=
    (((hψr_c2.continuous.mul (contDiff_dx (n := 0) (contDiff_dx (n := 1) hψr_c2)).continuous).add
      ((contDiff_dx (n := 1) hψr_c2).continuous.mul (contDiff_dx (n := 1) hψr_c2).continuous)).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall
  have hi_y : IntegrableOn (fun z => ψr z * dy (dy ψr) z + dy ψr z * dy ψr z) (ball (0 : ℂ) r) volume :=
    (((hψr_c2.continuous.mul (contDiff_dy (n := 0) (contDiff_dy (n := 1) hψr_c2)).continuous).add
      ((contDiff_dy (n := 1) hψr_c2).continuous.mul (contDiff_dy (n := 1) hψr_c2).continuous)).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall
  have hsum := congrArg₂ (· + ·) hx hy
  rw [← integral_add hi_x hi_y] at hsum
  have hL_eq : ∫ z in ball (0 : ℂ) r, ((ψr z * dx (dx ψr) z + dx ψr z * dx ψr z) + (ψr z * dy (dy ψr) z + dy ψr z * dy ψr z)) =
      (∫ z in ball (0 : ℂ) r, greenPsi f z * f z) + ∫ z in ball (0 : ℂ) r, (greenAx f z ^ 2 + greenAy f z ^ 2) := by
    have hcb_sub : closedBall (0 : ℂ) r ⊆ closure unitDisk := by
      rw [unitDisk_closure]; exact closedBall_subset_closedBall hr1.le
    have h1 : IntegrableOn (fun z => greenPsi f z * f z) (ball (0 : ℂ) r) volume :=
      ((((greenPsi_continuousOn_closure hf.continuous.continuousOn).mono hcb_sub).mul
        hf.continuous.continuousOn).integrableOn_compact (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall
    have h2 : IntegrableOn (fun z => greenAx f z ^ 2 + greenAy f z ^ 2) (ball (0 : ℂ) r) volume :=
      (((((greenAx_continuousOn_closure hf.continuous.continuousOn).pow 2).add
        ((greenAy_continuousOn_closure hf.continuous.continuousOn).pow 2)).mono hcb_sub).integrableOn_compact
        (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall
    rw [← integral_add h1 h2]
    refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
    have hcb := ball_subset_closedBall hz
    rw [(hψr_ev z hcb).eq_of_nhds, hdx_ev z hcb, hdy_ev z hcb]
    have hl := hlap_ev z hz
    calc greenPsi f z * dx (dx ψr) z + greenAy f z * greenAy f z +
          (greenPsi f z * dy (dy ψr) z + -greenAx f z * -greenAx f z)
        = greenPsi f z * (dx (dx ψr) z + dy (dy ψr) z) + (greenAx f z ^ 2 + greenAy f z ^ 2) := by ring
      _ = greenPsi f z * f z + (greenAx f z ^ 2 + greenAy f z ^ 2) := by rw [hl]
  have hR_eq : (r * ∫ θ in (0 : ℝ)..(2 * Real.pi), ψr ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * dx ψr ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Real.cos θ) +
      (r * ∫ θ in (0 : ℝ)..(2 * Real.pi), ψr ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * dy ψr ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Real.sin θ) =
      r * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        greenPsi f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        (greenAy f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Real.cos θ -
         greenAx f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Real.sin θ) := by
    have hce : Continuous (fun θ : ℝ => (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
      continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
    have hi1 : IntervalIntegrable (fun θ : ℝ => ψr ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * dx ψr ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Real.cos θ) volume 0 (2 * Real.pi) :=
      ((((hψr_c2.continuous.mul (contDiff_dx (n := 1) hψr_c2).continuous).comp hce).mul Real.continuous_cos).intervalIntegrable _ _)
    have hi2 : IntervalIntegrable (fun θ : ℝ => ψr ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * dy ψr ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Real.sin θ) volume 0 (2 * Real.pi) :=
      ((((hψr_c2.continuous.mul (contDiff_dy (n := 1) hψr_c2).continuous).comp hce).mul Real.continuous_sin).intervalIntegrable _ _)
    rw [← mul_add, ← intervalIntegral.integral_add hi1 hi2]
    congr 1; refine intervalIntegral.integral_congr fun θ _ => ?_
    have hmem : (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ closedBall (0 : ℂ) r := by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [(hψr_ev _ hmem).eq_of_nhds, hdx_ev _ hmem, hdy_ev _ hmem]; ring
  linarith

/-- Boundary term in greenA_ibp_ball vanishes as r → 1⁻. -/
private lemma greenA_bdry_tendsto_zero {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) :
    Tendsto (fun r : ℝ => r * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      greenPsi f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
      (greenAy f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Real.cos θ -
       greenAx f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Real.sin θ)) (𝓝[<] 1) (𝓝 0) := by
  have hψ_c := greenPsi_continuousOn_closure hf.continuous.continuousOn
  have hax_c := greenAx_continuousOn_closure hf.continuous.continuousOn
  have hay_c := greenAy_continuousOn_closure hf.continuous.continuousOn
  obtain ⟨Mψ, hMψ⟩ := unitDisk_isCompact_closure.exists_bound_of_continuousOn hψ_c
  obtain ⟨Max, hMax⟩ := unitDisk_isCompact_closure.exists_bound_of_continuousOn hax_c
  obtain ⟨May, hMay⟩ := unitDisk_isCompact_closure.exists_bound_of_continuousOn hay_c
  have hMψ0 : 0 ≤ Mψ := le_trans (norm_nonneg _) (hMψ 0 (subset_closure (by simp [unitDisk])))
  have hMax0 : 0 ≤ Max := le_trans (norm_nonneg _) (hMax 0 (subset_closure (by simp [unitDisk])))
  have hMay0 : 0 ≤ May := le_trans (norm_nonneg _) (hMay 0 (subset_closure (by simp [unitDisk])))
  set G : ℝ → ℝ → ℝ := fun r θ =>
    greenPsi f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
    (greenAy f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Real.cos θ -
     greenAx f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Real.sin θ)
  have hmem_cl : ∀ {r : ℝ}, 0 ≤ r → r ≤ 1 → ∀ θ : ℝ,
      (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ closure unitDisk := fun hr0 hr1 θ => by
    rw [unitDisk_closure, mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr0, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr1
  have hpt_lim : ∀ θ : ℝ, Tendsto (fun r : ℝ => G r θ) (𝓝[<] 1) (𝓝 0) := fun θ => by
    have hce : Tendsto (fun r : ℝ => (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (𝓝[<] 1)
        (𝓝[closure unitDisk] Complex.exp ((θ : ℂ) * Complex.I)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : ContinuousAt (fun r : ℝ => (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) 1 :=
          Complex.continuous_ofReal.continuousAt.mul continuousAt_const
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r hr
        exact hmem_cl hr.1.le hr.2.le θ
    have hmem : Complex.exp ((θ : ℂ) * Complex.I) ∈ closure unitDisk := by
      rw [unitDisk_closure, mem_closedBall_zero_iff, Complex.norm_exp_ofReal_mul_I]
    have hlim_ψ := (hψ_c _ hmem).tendsto.comp hce
    rw [greenPsi_eq_zero_of_norm_eq_one f (Complex.norm_exp_ofReal_mul_I θ)] at hlim_ψ
    have hlim_y := (hay_c _ hmem).tendsto.comp hce
    have hlim_x := (hax_c _ hmem).tendsto.comp hce
    simpa [G] using hlim_ψ.mul ((hlim_y.mul tendsto_const_nhds).sub (hlim_x.mul tendsto_const_nhds))
  have hint_lim : Tendsto (fun r : ℝ => ∫ θ in (0 : ℝ)..(2 * Real.pi), G r θ) (𝓝[<] 1) (𝓝 0) := by
    have h0_eq : (0 : ℝ) = ∫ _ in (0 : ℝ)..(2 * Real.pi), (0 : ℝ) := by simp
    conv_rhs => rw [show 𝓝 (0 : ℝ) = 𝓝 (∫ _ in (0 : ℝ)..(2 * Real.pi), (0 : ℝ)) by rw [← h0_eq]]
    have hbd_int : IntervalIntegrable (fun _ : ℝ => Mψ * (May + Max)) volume 0 (2 * Real.pi) :=
      intervalIntegrable_const
    have hmeas : ∀ᶠ r in 𝓝[<] (1 : ℝ), AEStronglyMeasurable (G r) (volume.restrict (uIoc 0 (2 * Real.pi))) := by
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r hr
      have hc_p : Continuous (fun θ : ℝ => (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
        continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
      have hc_G : Continuous (G r) :=
        (hψ_c.comp_continuous hc_p (hmem_cl hr.1.le hr.2.le)).mul
          (((hay_c.comp_continuous hc_p (hmem_cl hr.1.le hr.2.le)).mul Real.continuous_cos).sub
           ((hax_c.comp_continuous hc_p (hmem_cl hr.1.le hr.2.le)).mul Real.continuous_sin))
      exact hc_G.aestronglyMeasurable
    have hbd : ∀ᶠ r in 𝓝[<] (1 : ℝ), ∀ᵐ θ ∂volume, θ ∈ uIoc 0 (2 * Real.pi) → ‖G r θ‖ ≤ Mψ * (May + Max) := by
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r hr
      refine Eventually.of_forall fun θ _ => ?_
      have hm := hmem_cl hr.1.le hr.2.le θ
      dsimp only [G]
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul (by simpa [Real.norm_eq_abs] using hMψ _ hm) ?_ (abs_nonneg _) hMψ0
      have h1 : |greenAy f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Real.cos θ| ≤ May := by
        rw [abs_mul]; exact (mul_le_mul (by simpa [Real.norm_eq_abs] using hMay _ hm) (Real.abs_cos_le_one θ) (abs_nonneg _) hMay0).trans_eq (mul_one _)
      have h2 : |greenAx f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Real.sin θ| ≤ Max := by
        rw [abs_mul]; exact (mul_le_mul (by simpa [Real.norm_eq_abs] using hMax _ hm) (Real.abs_sin_le_one θ) (abs_nonneg _) hMax0).trans_eq (mul_one _)
      linarith [abs_sub (greenAy f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Real.cos θ)
        (greenAx f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Real.sin θ)]
    have hlim_ae : ∀ᵐ θ ∂volume, θ ∈ uIoc 0 (2 * Real.pi) → Tendsto (fun r : ℝ => G r θ) (𝓝[<] 1) (𝓝 0) :=
      Eventually.of_forall fun θ _ => hpt_lim θ
    exact intervalIntegral.tendsto_integral_filter_of_dominated_convergence (F := G)
      (f := fun _ => (0 : ℝ)) (bound := fun _ => Mψ * (May + Max))
      hmeas hbd hbd_int hlim_ae
  have hr_lim : Tendsto (fun r : ℝ => r) (𝓝[<] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
  simpa [G] using hr_lim.mul hint_lim

/-- Global energy identity: ∫_{unitDisk} (greenAx f ^ 2 + greenAy f ^ 2) = -∫_{unitDisk} greenPsi f * f. -/
private lemma greenA_energy_eq {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) :
    ∫ z in unitDisk, (greenAx f z ^ 2 + greenAy f z ^ 2) =
      -(∫ z in unitDisk, greenPsi f z * f z) := by
  have hψ_c := greenPsi_continuousOn_closure hf.continuous.continuousOn
  have hax_c := greenAx_continuousOn_closure hf.continuous.continuousOn
  have hay_c := greenAy_continuousOn_closure hf.continuous.continuousOn
  have hfinD : IsFiniteMeasure (volume.restrict unitDisk) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_of_le_of_lt (measure_mono subset_closure) unitDisk_isCompact_closure.measure_lt_top⟩
  obtain ⟨Mψ, hMψ⟩ := unitDisk_isCompact_closure.exists_bound_of_continuousOn hψ_c
  obtain ⟨Max, hMax⟩ := unitDisk_isCompact_closure.exists_bound_of_continuousOn hax_c
  obtain ⟨May, hMay⟩ := unitDisk_isCompact_closure.exists_bound_of_continuousOn hay_c
  obtain ⟨Mf, hMf⟩ := unitDisk_isCompact_closure.exists_bound_of_continuousOn hf.continuous.continuousOn
  have hMψ0 : 0 ≤ Mψ := le_trans (norm_nonneg _) (hMψ 0 (subset_closure (by simp [unitDisk])))
  have hMf0 : 0 ≤ Mf := le_trans (norm_nonneg _) (hMf 0 (subset_closure (by simp [unitDisk])))
  have hL : Tendsto (fun r : ℝ => ∫ z in ball (0 : ℂ) r, (greenAx f z ^ 2 + greenAy f z ^ 2))
      (𝓝[<] 1) (𝓝 (∫ z in unitDisk, (greenAx f z ^ 2 + greenAy f z ^ 2))) := by
    have hrew : ∀ r : ℝ, r < 1 → ∫ z in ball (0 : ℂ) r, (greenAx f z ^ 2 + greenAy f z ^ 2) =
        ∫ z in unitDisk, (ball (0 : ℂ) r).indicator (fun w => greenAx f w ^ 2 + greenAy f w ^ 2) z := fun r hr => by
      rw [setIntegral_indicator measurableSet_ball,
          show unitDisk ∩ ball (0 : ℂ) r = ball (0 : ℂ) r from inter_eq_self_of_subset_right (ball_subset_ball hr.le)]
    refine (tendsto_integral_filter_of_dominated_convergence (fun _ => Max ^ 2 + May ^ 2) ?_ ?_ (integrable_const _) ?_).congr'
      (by filter_upwards [self_mem_nhdsWithin] with r hr; exact (hrew r hr).symm)
    · exact Eventually.of_forall fun r =>
        (((hax_c.mono subset_closure).pow 2).add ((hay_c.mono subset_closure).pow 2) |>.aestronglyMeasurable unitDisk_isOpen.measurableSet).indicator measurableSet_ball
    · filter_upwards [self_mem_nhdsWithin] with r _
      filter_upwards [ae_restrict_mem unitDisk_isOpen.measurableSet] with z hz
      rw [Real.norm_eq_abs]; by_cases hzb : z ∈ ball (0 : ℂ) r
      · rw [indicator_of_mem hzb, abs_of_nonneg (by positivity)]
        have h1 : |greenAx f z| ≤ Max := by simpa [Real.norm_eq_abs] using hMax z (subset_closure hz)
        have h2 : |greenAy f z| ≤ May := by simpa [Real.norm_eq_abs] using hMay z (subset_closure hz)
        nlinarith [sq_abs (greenAx f z), sq_abs (greenAy f z), abs_nonneg (greenAx f z), abs_nonneg (greenAy f z)]
      · rw [indicator_of_notMem hzb, abs_zero]; positivity
    · filter_upwards [ae_restrict_mem unitDisk_isOpen.measurableSet] with z hz
      have hzn : ‖z‖ < 1 := by simpa [unitDisk, mem_ball_zero_iff] using hz
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hzn] with r hr
      rw [indicator_of_mem (by rw [mem_ball_zero_iff]; exact hr.1)]
  have hR1 : Tendsto (fun r : ℝ => -(∫ z in ball (0 : ℂ) r, greenPsi f z * f z))
      (𝓝[<] 1) (𝓝 (-(∫ z in unitDisk, greenPsi f z * f z))) := by
    refine Tendsto.neg ?_
    have hrew : ∀ r : ℝ, r < 1 → ∫ z in ball (0 : ℂ) r, greenPsi f z * f z =
        ∫ z in unitDisk, (ball (0 : ℂ) r).indicator (fun w => greenPsi f w * f w) z := fun r hr => by
      rw [setIntegral_indicator measurableSet_ball,
          show unitDisk ∩ ball (0 : ℂ) r = ball (0 : ℂ) r from inter_eq_self_of_subset_right (ball_subset_ball hr.le)]
    refine (tendsto_integral_filter_of_dominated_convergence (fun _ => Mψ * Mf) ?_ ?_ (integrable_const _) ?_).congr'
      (by filter_upwards [self_mem_nhdsWithin] with r hr; exact (hrew r hr).symm)
    · exact Eventually.of_forall fun r =>
        (((hψ_c.mono subset_closure).mul (hf.continuous.continuousOn.mono subset_closure)).aestronglyMeasurable unitDisk_isOpen.measurableSet).indicator measurableSet_ball
    · filter_upwards [self_mem_nhdsWithin] with r _
      filter_upwards [ae_restrict_mem unitDisk_isOpen.measurableSet] with z hz
      rw [Real.norm_eq_abs]; by_cases hzb : z ∈ ball (0 : ℂ) r
      · rw [indicator_of_mem hzb, abs_mul]
        exact mul_le_mul (by simpa [Real.norm_eq_abs] using hMψ z (subset_closure hz))
          (by simpa [Real.norm_eq_abs] using hMf z (subset_closure hz)) (abs_nonneg _) hMψ0
      · rw [indicator_of_notMem hzb, abs_zero]; exact mul_nonneg hMψ0 hMf0
    · filter_upwards [ae_restrict_mem unitDisk_isOpen.measurableSet] with z hz
      have hzn : ‖z‖ < 1 := by simpa [unitDisk, mem_ball_zero_iff] using hz
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hzn] with r hr
      rw [indicator_of_mem (by rw [mem_ball_zero_iff]; exact hr.1)]
  have hR2 := greenA_bdry_tendsto_zero hf
  have hL' := (hR1.add hR2).congr' (by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r hr
    exact (greenA_ibp_ball hf hr.1 hr.2).symm)
  rw [add_zero] at hL'
  exact tendsto_nhds_unique hL hL'

/-- 1D Poincaré inequality on unitDisk for greenPsi. -/
private lemma greenPsi_poincare {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) :
    ∫ z in unitDisk, greenPsi f z ^ 2 ≤ 4 * ∫ z in unitDisk, greenAy f z ^ 2 := by
  have ⟨hc2, hdx, _, _, _, _⟩ := greenPsi_c2_and_pde hf
  have hψ_c := greenPsi_continuousOn_closure hf.continuous.continuousOn
  have hay_c := greenAy_continuousOn_closure hf.continuous.continuousOn
  have hvp := Complex.volume_preserving_equiv_real_prod.symm
  set S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1}
  have hSm : MeasurableSet S := (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).measurableSet
  have hpre : Complex.measurableEquivRealProd.symm ⁻¹' unitDisk = S := by
    ext p; simp only [mem_preimage, unitDisk, mem_ball_zero_iff, S, mem_ofPred_eq]
    have hn : ‖Complex.measurableEquivRealProd.symm p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by rw [norm_sq_eq_re_im]; rfl
    constructor <;> intro hp <;> nlinarith [norm_nonneg (Complex.measurableEquivRealProd.symm p)]
  have hmap : ∀ (q : ℂ → ℝ), ∫ z in unitDisk, q z =
      ∫ p : ℝ × ℝ, S.indicator (fun p => q ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) p ∂(volume.prod volume) := fun q => by
    rw [← hvp.setIntegral_preimage_emb Complex.measurableEquivRealProd.symm.measurableEmbedding, hpre, integral_indicator hSm]
    refine setIntegral_congr_fun hSm fun p _ => by congr 1; apply Complex.ext <;> simp
  have hi_ψ2 : Integrable (S.indicator (fun p : ℝ × ℝ => greenPsi f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ^ 2)) (volume.prod volume) := by
    have hi : IntegrableOn (fun z => greenPsi f z ^ 2) unitDisk volume :=
      ((hψ_c.pow 2).integrableOn_compact unitDisk_isCompact_closure).mono_set subset_closure
    rw [← hvp.integrableOn_comp_preimage Complex.measurableEquivRealProd.symm.measurableEmbedding, hpre] at hi
    refine (integrable_indicator_iff hSm).2 (hi.congr_fun (fun p _ => by
      dsimp only [Function.comp_def]; rw [show Complex.measurableEquivRealProd.symm p = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I by apply Complex.ext <;> simp]) hSm)
  have hi_ay2 : Integrable (S.indicator (fun p : ℝ × ℝ => greenAy f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ^ 2)) (volume.prod volume) := by
    have hi : IntegrableOn (fun z => greenAy f z ^ 2) unitDisk volume :=
      ((hay_c.pow 2).integrableOn_compact unitDisk_isCompact_closure).mono_set subset_closure
    rw [← hvp.integrableOn_comp_preimage Complex.measurableEquivRealProd.symm.measurableEmbedding, hpre] at hi
    refine (integrable_indicator_iff hSm).2 (hi.congr_fun (fun p _ => by
      dsimp only [Function.comp_def]; rw [show Complex.measurableEquivRealProd.symm p = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I by apply Complex.ext <;> simp]) hSm)
  rw [hmap, hmap, integral_prod_symm _ hi_ψ2, integral_prod_symm _ hi_ay2, ← integral_const_mul]
  refine integral_mono_ae hi_ψ2.integral_prod_right (hi_ay2.integral_prod_right.const_mul 4) (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ Ioo (-1 : ℝ) 1
  · set s := Real.sqrt (1 - y ^ 2)
    have hs0 : 0 < s := Real.sqrt_pos.2 (by nlinarith [hy.1, hy.2])
    have hs2 : s ^ 2 = 1 - y ^ 2 := Real.sq_sqrt (by nlinarith [hy.1, hy.2])
    have hsec : ∀ x : ℝ, (x, y) ∈ S ↔ x ∈ Ioo (-s) s := fun x => by
      simp only [S, mem_ofPred_eq, mem_Ioo]; constructor <;> intro hx
      · exact ⟨by nlinarith, by nlinarith⟩
      · nlinarith
    have hpt : ∀ x ∈ Ioo (-s) s, greenPsi f ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2 ≤
        2 * ∫ t in Ioo (-s) s, greenAy f ((t : ℂ) + (y : ℂ) * Complex.I) ^ 2 := fun x hx => by
      have hftc : greenPsi f ((x : ℂ) + (y : ℂ) * Complex.I) =
          ∫ t in (-s)..x, greenAy f ((t : ℂ) + (y : ℂ) * Complex.I) := by
        have hmem_cl : ∀ t ∈ Icc (-s) x, (t : ℂ) + (y : ℂ) * Complex.I ∈ closure unitDisk := fun t ht => by
          rw [unitDisk_closure, mem_closedBall_zero_iff]
          have : ‖(t : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 ≤ 1 := by
            rw [norm_sq_eq_re_im]; simp; nlinarith [ht.1, ht.2, hx.2]
          nlinarith [norm_nonneg ((t : ℂ) + (y : ℂ) * Complex.I)]
        have hc_ψ : ContinuousOn (fun t : ℝ => greenPsi f ((t : ℂ) + (y : ℂ) * Complex.I)) (Icc (-s) x) :=
          hψ_c.comp (Complex.continuous_ofReal.add continuous_const).continuousOn hmem_cl
        have hc_ay : ContinuousOn (fun t : ℝ => greenAy f ((t : ℂ) + (y : ℂ) * Complex.I)) (Icc (-s) x) :=
          hay_c.comp (Complex.continuous_ofReal.add continuous_const).continuousOn hmem_cl
        have hhd : ∀ t ∈ Ioo (-s) x, HasDerivAt (fun u : ℝ => greenPsi f ((u : ℂ) + (y : ℂ) * Complex.I))
            (greenAy f ((t : ℂ) + (y : ℂ) * Complex.I)) t := fun t ht => by
          have htd : (t : ℂ) + (y : ℂ) * Complex.I ∈ unitDisk := by
            rw [unitDisk, mem_ball_zero_iff]
            have : ‖(t : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 < 1 := by
              rw [norm_sq_eq_re_im]; simp; nlinarith [ht.1, ht.2, hx.2]
            nlinarith [norm_nonneg ((t : ℂ) + (y : ℂ) * Complex.I)]
          have hd := (hc2.contDiffAt (unitDisk_isOpen.mem_nhds htd)).differentiableAt (by norm_num)
          have hlin : HasDerivAt (fun u : ℝ => (u : ℂ) + (y : ℂ) * Complex.I) 1 t := by
            simpa using (hasDerivAt_id t).ofReal_comp.add_const ((y : ℂ) * Complex.I)
          exact (hd.hasFDerivAt.comp_hasDerivAt t hlin).congr_deriv ((dx_eq_fderiv hd).symm.trans (hdx _ htd))
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1.le hc_ψ hhd
          (hc_ay.intervalIntegrable_of_Icc hx.1.le)
        have hleft0 : greenPsi f (((-s : ℝ) : ℂ) + (y : ℂ) * Complex.I) = 0 := by
          apply greenPsi_eq_zero_of_norm_eq_one
          have : ‖((-s : ℝ) : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 = 1 := by rw [norm_sq_eq_re_im]; simp; linarith
          nlinarith [norm_nonneg (((-s : ℝ) : ℂ) + (y : ℂ) * Complex.I)]
        linarith
      rw [hftc, intervalIntegral.integral_of_le hx.1.le, integral_Ioc_eq_integral_Ioo]
      have hcs : (∫ t in Ioo (-s) x, greenAy f ((t : ℂ) + (y : ℂ) * Complex.I)) ^ 2 ≤
          (x - (-s)) * ∫ t in Ioo (-s) x, greenAy f ((t : ℂ) + (y : ℂ) * Complex.I) ^ 2 := by
        have hc_ay : ContinuousOn (fun t : ℝ => greenAy f ((t : ℂ) + (y : ℂ) * Complex.I)) (Icc (-s) x) :=
          hay_c.comp (Complex.continuous_ofReal.add continuous_const).continuousOn fun t ht => by
            rw [unitDisk_closure, mem_closedBall_zero_iff]
            have : ‖(t : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 ≤ 1 := by rw [norm_sq_eq_re_im]; simp; nlinarith [ht.1, ht.2, hx.2]
            nlinarith [norm_nonneg ((t : ℂ) + (y : ℂ) * Complex.I)]
        have hi1 : IntegrableOn (fun t : ℝ => greenAy f ((t : ℂ) + (y : ℂ) * Complex.I)) (Ioo (-s) x) volume :=
          (hc_ay.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
        have hi2 : IntegrableOn (fun t : ℝ => greenAy f ((t : ℂ) + (y : ℂ) * Complex.I) ^ 2) (Ioo (-s) x) volume :=
          ((hc_ay.pow 2).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
        have hfin : IsFiniteMeasure (volume.restrict (Ioo (-s) x)) :=
          ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
        set I := ∫ t in Ioo (-s) x, greenAy f ((t : ℂ) + (y : ℂ) * Complex.I)
        set L := x - (-s)
        have hL : 0 < L := by linarith [hx.1]
        have hnn : 0 ≤ ∫ t in Ioo (-s) x, (greenAy f ((t : ℂ) + (y : ℂ) * Complex.I) - I / L) ^ 2 :=
          setIntegral_nonneg measurableSet_Ioo fun _ _ => sq_nonneg _
        have hexp : ∫ t in Ioo (-s) x, (greenAy f ((t : ℂ) + (y : ℂ) * Complex.I) - I / L) ^ 2 =
            (∫ t in Ioo (-s) x, greenAy f ((t : ℂ) + (y : ℂ) * Complex.I) ^ 2) - 2 * (I / L) * I + (I / L) ^ 2 * L := by
          have hi_sub : IntegrableOn (fun t : ℝ => greenAy f ((t : ℂ) + (y : ℂ) * Complex.I) ^ 2 -
              2 * (I / L) * greenAy f ((t : ℂ) + (y : ℂ) * Complex.I)) (Ioo (-s) x) volume := hi2.sub (hi1.const_mul _)
          have hi_m : IntegrableOn (fun t : ℝ => 2 * (I / L) * greenAy f ((t : ℂ) + (y : ℂ) * Complex.I)) (Ioo (-s) x) volume := hi1.const_mul _
          rw [show (fun t : ℝ => (greenAy f ((t : ℂ) + (y : ℂ) * Complex.I) - I / L) ^ 2) =
              fun t : ℝ => (greenAy f ((t : ℂ) + (y : ℂ) * Complex.I) ^ 2 -
                2 * (I / L) * greenAy f ((t : ℂ) + (y : ℂ) * Complex.I)) + (I / L) ^ 2 from
              funext fun t => by ring,
              integral_add hi_sub (integrable_const _),
              integral_sub hi2 hi_m, integral_const_mul, setIntegral_const, smul_eq_mul,
              measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal hL.le, mul_comm L]
        rw [hexp] at hnn
        have : L * ((∫ t in Ioo (-s) x, greenAy f ((t : ℂ) + (y : ℂ) * Complex.I) ^ 2) - 2 * (I / L) * I + (I / L) ^ 2 * L) =
            L * (∫ t in Ioo (-s) x, greenAy f ((t : ℂ) + (y : ℂ) * Complex.I) ^ 2) - I ^ 2 := by
          field_simp [hL.ne']; ring
        nlinarith
      have hlen : x - (-s) ≤ 2 := by
        have hs1 : s ≤ 1 := by nlinarith [sq_nonneg y, hs2, hs0]
        linarith [hx.2]
      have hi_all : IntegrableOn (fun t : ℝ => greenAy f ((t : ℂ) + (y : ℂ) * Complex.I) ^ 2) (Ioo (-s) s) volume :=
        (((hay_c.comp (show ContinuousOn (fun t : ℝ => (t : ℂ) + (y : ℂ) * Complex.I) (Icc (-s) s) from
          (Complex.continuous_ofReal.add continuous_const).continuousOn) fun t ht => by
          change (t : ℂ) + (y : ℂ) * Complex.I ∈ closure unitDisk
          rw [unitDisk_closure, mem_closedBall_zero_iff]
          have : ‖(t : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 ≤ 1 := by
            rw [norm_sq_eq_re_im]; simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
              Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
              Complex.add_im, Complex.mul_im, zero_add]
            nlinarith [ht.1, ht.2, hs2]
          nlinarith [norm_nonneg ((t : ℂ) + (y : ℂ) * Complex.I)]).pow 2).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
      have hmono : ∫ t in Ioo (-s) x, greenAy f ((t : ℂ) + (y : ℂ) * Complex.I) ^ 2 ≤
          ∫ t in Ioo (-s) s, greenAy f ((t : ℂ) + (y : ℂ) * Complex.I) ^ 2 :=
        setIntegral_mono_set hi_all (Eventually.of_forall fun _ => sq_nonneg _)
          (Eventually.of_forall fun t ht => ⟨ht.1, lt_trans ht.2 hx.2⟩)
      calc (∫ t in Ioo (-s) x, greenAy f ((t : ℂ) + (y : ℂ) * Complex.I)) ^ 2
          ≤ (x - (-s)) * ∫ t in Ioo (-s) x, greenAy f ((t : ℂ) + (y : ℂ) * Complex.I) ^ 2 := hcs
        _ ≤ 2 * ∫ t in Ioo (-s) s, greenAy f ((t : ℂ) + (y : ℂ) * Complex.I) ^ 2 :=
              mul_le_mul hlen hmono (setIntegral_nonneg measurableSet_Ioo fun _ _ => sq_nonneg _) (by norm_num)
    have hrw1 : ∫ x : ℝ, S.indicator (fun p => greenPsi f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ^ 2) (x, y) =
        ∫ x in Ioo (-s) s, greenPsi f ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2 := by
      rw [← integral_indicator measurableSet_Ioo]; congr 1; funext x
      by_cases hx : x ∈ Ioo (-s) s
      · rw [indicator_of_mem ((hsec x).2 hx), indicator_of_mem hx]
      · rw [indicator_of_notMem (mt (hsec x).1 hx), indicator_of_notMem hx]
    have hrw2 : ∫ x : ℝ, S.indicator (fun p => greenAy f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ^ 2) (x, y) =
        ∫ x in Ioo (-s) s, greenAy f ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2 := by
      rw [← integral_indicator measurableSet_Ioo]; congr 1; funext x
      by_cases hx : x ∈ Ioo (-s) s
      · rw [indicator_of_mem ((hsec x).2 hx), indicator_of_mem hx]
      · rw [indicator_of_notMem (mt (hsec x).1 hx), indicator_of_notMem hx]
    dsimp only
    rw [hrw1, hrw2]
    have hfin_s : IsFiniteMeasure (volume.restrict (Ioo (-s) s)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    have hi_ψs : IntegrableOn (fun x : ℝ => greenPsi f ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2) (Ioo (-s) s) volume :=
      (((hψ_c.comp (show ContinuousOn (fun t : ℝ => (t : ℂ) + (y : ℂ) * Complex.I) (Icc (-s) s) from
        (Complex.continuous_ofReal.add continuous_const).continuousOn) fun t ht => by
        rw [unitDisk_closure, mem_closedBall_zero_iff]
        have : ‖(t : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 ≤ 1 := by
          rw [norm_sq_eq_re_im]; simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
            Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
            Complex.add_im, Complex.mul_im, zero_add]
          nlinarith [ht.1, ht.2, hs2]
        nlinarith [norm_nonneg ((t : ℂ) + (y : ℂ) * Complex.I)]).pow 2).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    calc ∫ x in Ioo (-s) s, greenPsi f ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2
        ≤ ∫ _ in Ioo (-s) s, (2 * ∫ t in Ioo (-s) s, greenAy f ((t : ℂ) + (y : ℂ) * Complex.I) ^ 2) :=
            setIntegral_mono_on hi_ψs (integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)) measurableSet_Ioo hpt
      _ = (2 * s) * (2 * ∫ t in Ioo (-s) s, greenAy f ((t : ℂ) + (y : ℂ) * Complex.I) ^ 2) := by
            rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo,
                ENNReal.toReal_ofReal (by linarith)]; ring
      _ ≤ 4 * ∫ t in Ioo (-s) s, greenAy f ((t : ℂ) + (y : ℂ) * Complex.I) ^ 2 := by
            have : s ≤ 1 := by nlinarith [sq_nonneg y]
            have hnn : 0 ≤ ∫ t in Ioo (-s) s, greenAy f ((t : ℂ) + (y : ℂ) * Complex.I) ^ 2 :=
              setIntegral_nonneg measurableSet_Ioo fun _ _ => sq_nonneg _
            nlinarith
  · have h0 : ∀ x : ℝ, (x, y) ∉ S := fun x hx => by
      have hlt : x ^ 2 + y ^ 2 < 1 := hx
      exact hy ⟨by nlinarith [sq_nonneg x], by nlinarith [sq_nonneg x]⟩
    simp [indicator_of_notMem (h0 _)]

/-- Explicit Coulomb L^2 bound: for C^2 f, ‖a‖_{L^2(unitDisk)} ≤ 2 * ‖f‖_{L^2(unitDisk)}. -/
theorem greenA_l2_bound {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) :
    ∫ z in unitDisk, (greenAx f z ^ 2 + greenAy f z ^ 2) ≤ 4 * ∫ z in unitDisk, f z ^ 2 := by
  have henergy_eq := greenA_energy_eq hf
  have hpoincare := greenPsi_poincare hf
  have hψ_c := greenPsi_continuousOn_closure hf.continuous.continuousOn
  have hax_c := greenAx_continuousOn_closure hf.continuous.continuousOn
  have hay_c := greenAy_continuousOn_closure hf.continuous.continuousOn
  set A2 := ∫ z in unitDisk, (greenAx f z ^ 2 + greenAy f z ^ 2)
  set F2 := ∫ z in unitDisk, f z ^ 2
  set P2 := ∫ z in unitDisk, greenPsi f z ^ 2
  have hA_nn : 0 ≤ A2 := setIntegral_nonneg unitDisk_isOpen.measurableSet fun _ _ => by positivity
  have hF_nn : 0 ≤ F2 := setIntegral_nonneg unitDisk_isOpen.measurableSet fun _ _ => sq_nonneg _
  have hP_nn : 0 ≤ P2 := setIntegral_nonneg unitDisk_isOpen.measurableSet fun _ _ => sq_nonneg _
  have hcs : (-∫ z in unitDisk, greenPsi f z * f z) ^ 2 ≤ P2 * F2 := by
    by_cases hF0 : F2 = 0
    · have hi_f2 : IntegrableOn (fun z => f z ^ 2) unitDisk volume :=
        ((hf.continuous.pow 2).continuousOn.integrableOn_compact unitDisk_isCompact_closure).mono_set subset_closure
      have hfz : ∀ z ∈ unitDisk, f z = 0 := fun z hz => by
        by_contra hne
        have hp : 0 < f z ^ 2 := sq_pos_of_ne_zero hne
        obtain ⟨ρ, hρ0, hρ⟩ := Metric.eventually_nhds_iff.1
          (((isOpen_lt (continuous_const (y := f z ^ 2 / 2)) (hf.continuous.pow 2)).inter unitDisk_isOpen).mem_nhds ⟨show f z ^ 2 / 2 < f z ^ 2 by linarith, hz⟩)
        have hsub : ball z (ρ / 2) ⊆ unitDisk := fun w hw => (hρ (lt_trans hw (half_lt_self hρ0))).2
        have hfin : IsFiniteMeasure (volume.restrict (ball z (ρ / 2))) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact lt_of_le_of_lt (measure_mono (hsub.trans subset_closure)) unitDisk_isCompact_closure.measure_lt_top⟩
        have h1 := setIntegral_mono_set hi_f2 (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ h => hsub h)
        have h2 := setIntegral_mono_on (integrable_const (f z ^ 2 / 2)) (hi_f2.mono_set hsub) measurableSet_ball
          fun w hw => (hρ (lt_trans hw (half_lt_self hρ0))).1.le
        rw [setIntegral_const, smul_eq_mul, mul_comm] at h2
        have hvp : 0 < volume.real (ball z (ρ / 2)) := by
          rw [measureReal_def]; exact ENNReal.toReal_pos (isOpen_ball.measure_pos volume ⟨z, mem_ball_self (by positivity)⟩).ne'
            (lt_of_le_of_lt (measure_mono (hsub.trans subset_closure)) unitDisk_isCompact_closure.measure_lt_top).ne
        have : 0 < f z ^ 2 / 2 * volume.real (ball z (ρ / 2)) := by positivity
        linarith
      have h0 : ∫ z in unitDisk, greenPsi f z * f z = 0 := by
        rw [setIntegral_congr_fun (g := fun _ => (0 : ℝ)) unitDisk_isOpen.measurableSet fun z hz => by simp [hfz z hz]]; simp
      rw [h0, neg_zero, hF0]; simp
    · have hFp : 0 < F2 := lt_of_le_of_ne hF_nn (Ne.symm hF0)
      set I := ∫ z in unitDisk, greenPsi f z * f z
      have hi_pf : IntegrableOn (fun z => greenPsi f z * f z) unitDisk volume :=
        ((hψ_c.mul hf.continuous.continuousOn).integrableOn_compact unitDisk_isCompact_closure).mono_set subset_closure
      have hi_p2 : IntegrableOn (fun z => greenPsi f z ^ 2) unitDisk volume :=
        ((hψ_c.pow 2).integrableOn_compact unitDisk_isCompact_closure).mono_set subset_closure
      have hi_f2 : IntegrableOn (fun z => f z ^ 2) unitDisk volume :=
        ((hf.continuous.pow 2).continuousOn.integrableOn_compact unitDisk_isCompact_closure).mono_set subset_closure
      have hnn : 0 ≤ ∫ z in unitDisk, (greenPsi f z - (I / F2) * f z) ^ 2 :=
        setIntegral_nonneg unitDisk_isOpen.measurableSet fun _ _ => sq_nonneg _
      have hexp : ∫ z in unitDisk, (greenPsi f z - (I / F2) * f z) ^ 2 = P2 - 2 * (I / F2) * I + (I / F2) ^ 2 * F2 := by
        have hi_sub : IntegrableOn (fun z => greenPsi f z ^ 2 - 2 * (I / F2) * (greenPsi f z * f z)) unitDisk volume := hi_p2.sub (hi_pf.const_mul _)
        have hi_c1 : IntegrableOn (fun z => 2 * (I / F2) * (greenPsi f z * f z)) unitDisk volume := hi_pf.const_mul _
        have hi_c2 : IntegrableOn (fun z => (I / F2) ^ 2 * f z ^ 2) unitDisk volume := hi_f2.const_mul _
        rw [show (fun z => (greenPsi f z - (I / F2) * f z) ^ 2) =
            fun z => (greenPsi f z ^ 2 - 2 * (I / F2) * (greenPsi f z * f z)) + (I / F2) ^ 2 * f z ^ 2 from
            funext fun z => by ring,
            integral_add hi_sub hi_c2,
            integral_sub hi_p2 hi_c1, integral_const_mul, integral_const_mul]
      rw [hexp] at hnn
      have : F2 * (P2 - 2 * (I / F2) * I + (I / F2) ^ 2 * F2) = P2 * F2 - I ^ 2 := by field_simp [hFp.ne']; ring
      nlinarith
  have hP_le : P2 ≤ 4 * A2 := by
    have hay_le : ∫ z in unitDisk, greenAy f z ^ 2 ≤ A2 := by
      refine setIntegral_mono_on
        (((hay_c.pow 2).integrableOn_compact unitDisk_isCompact_closure).mono_set subset_closure)
        ((((hax_c.pow 2).add (hay_c.pow 2)).integrableOn_compact unitDisk_isCompact_closure).mono_set subset_closure)
        unitDisk_isOpen.measurableSet fun z _ => by linarith [sq_nonneg (greenAx f z)]
    linarith [hpoincare]
  have hA2 : A2 ^ 2 ≤ 4 * A2 * F2 := by
    calc A2 ^ 2 = (-∫ z in unitDisk, greenPsi f z * f z) ^ 2 := by rw [henergy_eq]
      _ ≤ P2 * F2 := hcs
      _ ≤ (4 * A2) * F2 := mul_le_mul_of_nonneg_right hP_le hF_nn
      _ = 4 * A2 * F2 := by ring
  nlinarith

end SingleWellRefute

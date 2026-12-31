import Mathlib
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.DomainAndBessel
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.RadialSolution
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.DiskIBP
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.EulerLagrange
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.EulerLagrangePDE
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.EulerLagrangeStrong
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.AnalyticExt

namespace SingleWellRefute

open Set MeasureTheory Filter Topology Metric
open scoped ContDiff

/-- Helper: exact Fréchet derivative of a Poincaré homotopy line integral on ball 0 r₀. -/
lemma homotopy_hasFDerivAt {r₀ : ℝ} {ωx ωy : ℂ → ℝ}
    (hωx : ContDiffOn ℝ 2 ωx (ball (0 : ℂ) r₀))
    (hωy : ContDiffOn ℝ 2 ωy (ball (0 : ℂ) r₀))
    (hcurl : ∀ w ∈ ball (0 : ℂ) r₀, dx ωy w = dy ωx w)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) r₀) :
    HasFDerivAt (fun w => ∫ t in (0 : ℝ)..1, (w.re * ωx ((t : ℂ) * w) + w.im * ωy ((t : ℂ) * w)))
      (ωx z • Complex.reCLM + ωy z • Complex.imCLM) z := by
  have hz_lt : ‖z‖ < r₀ := by simpa [mem_ball_zero_iff] using hz
  set R := (‖z‖ + r₀) / 2
  have hz_R : ‖z‖ < R := by unfold R; linarith
  have hR_r₀ : R < r₀ := by unfold R; linarith
  set δ := (R - ‖z‖) / 2
  have hδ_pos : 0 < δ := by unfold δ; linarith
  have hcb_sub : closedBall (0 : ℂ) R ⊆ ball (0 : ℂ) r₀ := fun w hw => by
    rw [mem_closedBall_zero_iff] at hw; rw [mem_ball_zero_iff]; linarith
  have hmem_cb : ∀ w ∈ ball z δ, ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * w ∈ closedBall (0 : ℂ) R := by
    intro w hw t ht
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    have hw' : ‖w - z‖ < δ := by simpa [mem_ball, dist_eq_norm] using hw
    have hwn : ‖w‖ ≤ R := by
      calc ‖w‖ = ‖z + (w - z)‖ := by ring_nf
        _ ≤ ‖z‖ + ‖w - z‖ := norm_add_le _ _
        _ ≤ R := by unfold δ at hw'; linarith
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hwn
  have hωx_da : ∀ w ∈ ball (0 : ℂ) r₀, DifferentiableAt ℝ ωx w := fun w hw =>
    (hωx.contDiffAt (isOpen_ball.mem_nhds hw)).differentiableAt (by norm_num)
  have hωy_da : ∀ w ∈ ball (0 : ℂ) r₀, DifferentiableAt ℝ ωy w := fun w hw =>
    (hωy.contDiffAt (isOpen_ball.mem_nhds hw)).differentiableAt (by norm_num)
  have hf_dx_c : ContinuousOn (fderiv ℝ ωx) (ball (0 : ℂ) r₀) :=
    (hωx.fderiv_of_isOpen isOpen_ball (m := 1) (by norm_num)).continuousOn
  have hf_dy_c : ContinuousOn (fderiv ℝ ωy) (ball (0 : ℂ) r₀) :=
    (hωy.fderiv_of_isOpen isOpen_ball (m := 1) (by norm_num)).continuousOn
  have hK : IsCompact (closedBall (0 : ℂ) R) := isCompact_closedBall 0 R
  obtain ⟨Mx0, hMx0⟩ := hK.exists_bound_of_continuousOn (hωx.continuousOn.mono hcb_sub)
  obtain ⟨My0, hMy0⟩ := hK.exists_bound_of_continuousOn (hωy.continuousOn.mono hcb_sub)
  obtain ⟨Mx1, hMx1⟩ := hK.exists_bound_of_continuousOn (hf_dx_c.mono hcb_sub)
  obtain ⟨My1, hMy1⟩ := hK.exists_bound_of_continuousOn (hf_dy_c.mono hcb_sub)
  set B : ℝ := max Mx0 0 + max My0 0 + R * (max Mx1 0 + max My1 0)
  set g : ℂ → ℝ → ℝ := fun w t => w.re * ωx ((t : ℂ) * w) + w.im * ωy ((t : ℂ) * w)
  set g' : ℂ → ℝ → (ℂ →L[ℝ] ℝ) := fun w t =>
    ωx ((t : ℂ) * w) • Complex.reCLM + ωy ((t : ℂ) * w) • Complex.imCLM +
    (w.re * t) • (fderiv ℝ ωx ((t : ℂ) * w)) + (w.im * t) • (fderiv ℝ ωy ((t : ℂ) * w))
  have hg_c : ∀ w ∈ ball z δ, ContinuousOn (g w) (Icc 0 1) := fun w hw => by
    have hp : Continuous (fun t : ℝ => (t : ℂ) * w) := Complex.continuous_ofReal.mul continuous_const
    exact (continuousOn_const.mul (hωx.continuousOn.comp hp.continuousOn fun t ht => hcb_sub (hmem_cb w hw t ht))).add
      (continuousOn_const.mul (hωy.continuousOn.comp hp.continuousOn fun t ht => hcb_sub (hmem_cb w hw t ht)))
  have hg'_c : ContinuousOn (g' z) (Icc 0 1) := by
    have hp : Continuous (fun t : ℝ => (t : ℂ) * z) := Complex.continuous_ofReal.mul continuous_const
    have h0 : z ∈ ball z δ := mem_ball_self hδ_pos
    exact (((hωx.continuousOn.comp hp.continuousOn fun t ht => hcb_sub (hmem_cb z h0 t ht)).smul continuousOn_const).add
      ((hωy.continuousOn.comp hp.continuousOn fun t ht => hcb_sub (hmem_cb z h0 t ht)).smul continuousOn_const)).add
      ((continuousOn_const.mul continuousOn_id).smul (hf_dx_c.comp hp.continuousOn fun t ht => hcb_sub (hmem_cb z h0 t ht))) |>.add
      ((continuousOn_const.mul continuousOn_id).smul (hf_dy_c.comp hp.continuousOn fun t ht => hcb_sub (hmem_cb z h0 t ht)))
  have hfin_u : IsFiniteMeasure (volume.restrict (uIoc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_uIoc]; simp⟩
  have hres := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s := ball z δ) (ball_mem_nhds z hδ_pos) (F := g) (F' := g') (bound := fun _ => B)
    (μ := volume.restrict (uIoc (0 : ℝ) 1))
    (Filter.eventually_of_mem (ball_mem_nhds z hδ_pos) fun w hw => by
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact ((hg_c w hw).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (by
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact ((hg_c z (mem_ball_self hδ_pos)).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
    (by
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact (hg'_c.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    ((ae_restrict_mem measurableSet_uIoc).mono fun t ht w hw => by
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      have hwm := hmem_cb w hw t ⟨ht.1.le, ht.2⟩
      have hre_n : ‖Complex.reCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => by simpa using Complex.abs_re_le_norm v
      have him_n : ‖Complex.imCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => by simpa using Complex.abs_im_le_norm v
      have hw' : ‖w - z‖ < δ := by simpa [mem_ball, dist_eq_norm] using hw
      have hwn : ‖w‖ ≤ R := (by calc ‖w‖ = ‖z + (w - z)‖ := by ring_nf
        _ ≤ ‖z‖ + ‖w - z‖ := norm_add_le _ _
        _ ≤ R := by unfold δ at hw'; linarith)
      have h1 : ‖ωx ((t : ℂ) * w) • Complex.reCLM‖ ≤ max Mx0 0 := by
        rw [norm_smul, Real.norm_eq_abs]
        have hmx : |ωx ((t : ℂ) * w)| ≤ Mx0 := by simpa [Real.norm_eq_abs] using hMx0 _ hwm
        exact (mul_le_of_le_one_right (abs_nonneg _) hre_n).trans (hmx.trans (le_max_left _ _))
      have h2 : ‖ωy ((t : ℂ) * w) • Complex.imCLM‖ ≤ max My0 0 := by
        rw [norm_smul, Real.norm_eq_abs]
        have hmy : |ωy ((t : ℂ) * w)| ≤ My0 := by simpa [Real.norm_eq_abs] using hMy0 _ hwm
        exact (mul_le_of_le_one_right (abs_nonneg _) him_n).trans (hmy.trans (le_max_left _ _))
      have h3 : ‖(w.re * t) • fderiv ℝ ωx ((t : ℂ) * w)‖ ≤ R * max Mx1 0 := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos ht.1]
        have hr : |w.re| * t ≤ R := (mul_le_of_le_one_right (abs_nonneg _) ht.2).trans ((Complex.abs_re_le_norm w).trans hwn)
        exact mul_le_mul hr ((hMx1 _ hwm).trans (le_max_left _ _)) (norm_nonneg _) (by linarith [norm_nonneg z])
      have h4 : ‖(w.im * t) • fderiv ℝ ωy ((t : ℂ) * w)‖ ≤ R * max My1 0 := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos ht.1]
        have hi : |w.im| * t ≤ R := (mul_le_of_le_one_right (abs_nonneg _) ht.2).trans ((Complex.abs_im_le_norm w).trans hwn)
        exact mul_le_mul hi ((hMy1 _ hwm).trans (le_max_left _ _)) (norm_nonneg _) (by linarith [norm_nonneg z])
      have htr : ‖g' w t‖ ≤ max Mx0 0 + max My0 0 + R * (max Mx1 0 + max My1 0) := by
        calc ‖g' w t‖
            ≤ ‖ωx ((t : ℂ) * w) • Complex.reCLM + ωy ((t : ℂ) * w) • Complex.imCLM + (w.re * t) • fderiv ℝ ωx ((t : ℂ) * w)‖ +
                ‖(w.im * t) • fderiv ℝ ωy ((t : ℂ) * w)‖ := norm_add_le _ _
          _ ≤ (‖ωx ((t : ℂ) * w) • Complex.reCLM + ωy ((t : ℂ) * w) • Complex.imCLM‖ +
                ‖(w.re * t) • fderiv ℝ ωx ((t : ℂ) * w)‖) + ‖(w.im * t) • fderiv ℝ ωy ((t : ℂ) * w)‖ := by
                exact add_le_add (norm_add_le _ _) le_rfl
          _ ≤ ((‖ωx ((t : ℂ) * w) • Complex.reCLM‖ + ‖ωy ((t : ℂ) * w) • Complex.imCLM‖) +
                ‖(w.re * t) • fderiv ℝ ωx ((t : ℂ) * w)‖) + ‖(w.im * t) • fderiv ℝ ωy ((t : ℂ) * w)‖ := by
                exact add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
          _ ≤ ((max Mx0 0 + max My0 0) + R * max Mx1 0) + R * max My1 0 := by
                exact add_le_add (add_le_add (add_le_add h1 h2) h3) h4
          _ = max Mx0 0 + max My0 0 + R * (max Mx1 0 + max My1 0) := by ring
      exact htr)
    (integrable_const B)
    ((ae_restrict_mem measurableSet_uIoc).mono fun t ht w hw => by
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      have hpt := hcb_sub (hmem_cb w hw t ⟨ht.1.le, ht.2⟩)
      have hmul : HasFDerivAt (fun v : ℂ => (t : ℂ) * v) (t • ContinuousLinearMap.id ℝ ℂ) w := by
        have hlin : HasFDerivAt (fun v : ℂ => (t : ℂ) * v) ((ContinuousLinearMap.mul ℝ ℂ (t : ℂ))) w :=
          (ContinuousLinearMap.mul ℝ ℂ (t : ℂ)).hasFDerivAt
        exact hlin.congr_fderiv (by ext v; simp [Complex.real_smul])
      have hfx : HasFDerivAt (fun v : ℂ => ωx ((t : ℂ) * v)) (t • fderiv ℝ ωx ((t : ℂ) * w)) w :=
        ((hωx_da _ hpt).hasFDerivAt.comp w hmul).congr_fderiv (by ext v; simp)
      have hfy : HasFDerivAt (fun v : ℂ => ωy ((t : ℂ) * v)) (t • fderiv ℝ ωy ((t : ℂ) * w)) w :=
        ((hωy_da _ hpt).hasFDerivAt.comp w hmul).congr_fderiv (by ext v; simp)
      have h1 := (Complex.reCLM.hasFDerivAt.mul hfx).add (Complex.imCLM.hasFDerivAt.mul hfy)
      exact h1.congr_fderiv (by ext v; unfold g'; simp [Complex.reCLM_apply, Complex.imCLM_apply]; ring))
  have hfn_eq : (fun w => ∫ t in (0 : ℝ)..1, (w.re * ωx ((t : ℂ) * w) + w.im * ωy ((t : ℂ) * w))) =
      fun w => ∫ t in uIoc (0 : ℝ) 1, g w t := by
    funext w; rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [hfn_eq]
  refine hres.congr_fderiv ?_
  ext v
  have hdecomp : v = v.re • (1 : ℂ) + v.im • Complex.I := by apply Complex.ext <;> simp
  have h_apply : (∫ t in uIoc (0 : ℝ) 1, g' z t) v = ∫ t in uIoc (0 : ℝ) 1, (g' z t) v := by
    have hint_g' : Integrable (g' z) (volume.restrict (uIoc (0 : ℝ) 1)) := by
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact (hg'_c.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    exact (ContinuousLinearMap.apply ℝ ℝ v).integral_comp_comm hint_g' |>.symm
  rw [h_apply, show (ωx z • Complex.reCLM + ωy z • Complex.imCLM) v = v.re * ωx z + v.im * ωy z by
    simp [Complex.reCLM_apply, Complex.imCLM_apply]; ring]
  have hftc_x : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => s * ωx ((s : ℂ) * z)) ((g' z t) 1) t := fun t ht => by
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have hw : (t : ℂ) * z ∈ ball (0 : ℂ) r₀ := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg z) ht.2) hz_lt
    have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * z) z t := by
      rw [hasDerivAt_iff_isLittleO_nhds_zero]
      have heq : (fun h : ℝ => ((t + h : ℝ) : ℂ) * z - (t : ℂ) * z - h • z) = fun _ => 0 := by
        funext h; rw [Complex.real_smul]; push_cast; ring
      rw [heq]; exact Asymptotics.isLittleO_zero _ _
    have hcomp := (hωx_da _ hw).hasFDerivAt.comp_hasDerivAt t hlin
    have hdz : (fderiv ℝ ωx ((t : ℂ) * z)) z = z.re * dx ωx ((t : ℂ) * z) + z.im * dy ωx ((t : ℂ) * z) := by
      have hze : z = z.re • (1 : ℂ) + z.im • Complex.I := by apply Complex.ext <;> simp
      calc (fderiv ℝ ωx ((t : ℂ) * z)) z
          = (fderiv ℝ ωx ((t : ℂ) * z)) (z.re • (1 : ℂ) + z.im • Complex.I) := congrArg _ hze
        _ = z.re * dx ωx ((t : ℂ) * z) + z.im * dy ωx ((t : ℂ) * z) := by
            rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← dx_eq_fderiv (hωx_da _ hw), ← dy_eq_fderiv (hωx_da _ hw)]
    refine ((hasDerivAt_id t).mul hcomp).congr_deriv ?_
    unfold g'; simp only [add_apply, smul_apply, smul_eq_mul,
      Complex.reCLM_apply, Complex.imCLM_apply, Complex.one_re, Complex.one_im, mul_one, mul_zero, add_zero, one_mul]
    rw [← dx_eq_fderiv (hωx_da _ hw), ← dx_eq_fderiv (hωy_da _ hw), hcurl _ hw, hdz]
    simp only [Function.comp_apply, id_eq]; ring
  have hftc_y : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => s * ωy ((s : ℂ) * z)) ((g' z t) Complex.I) t := fun t ht => by
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have hw : (t : ℂ) * z ∈ ball (0 : ℂ) r₀ := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg z) ht.2) hz_lt
    have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * z) z t := by
      rw [hasDerivAt_iff_isLittleO_nhds_zero]
      have heq : (fun h : ℝ => ((t + h : ℝ) : ℂ) * z - (t : ℂ) * z - h • z) = fun _ => 0 := by
        funext h; rw [Complex.real_smul]; push_cast; ring
      rw [heq]; exact Asymptotics.isLittleO_zero _ _
    have hcomp := (hωy_da _ hw).hasFDerivAt.comp_hasDerivAt t hlin
    have hdz : (fderiv ℝ ωy ((t : ℂ) * z)) z = z.re * dx ωy ((t : ℂ) * z) + z.im * dy ωy ((t : ℂ) * z) := by
      have hze : z = z.re • (1 : ℂ) + z.im • Complex.I := by apply Complex.ext <;> simp
      calc (fderiv ℝ ωy ((t : ℂ) * z)) z
          = (fderiv ℝ ωy ((t : ℂ) * z)) (z.re • (1 : ℂ) + z.im • Complex.I) := congrArg _ hze
        _ = z.re * dx ωy ((t : ℂ) * z) + z.im * dy ωy ((t : ℂ) * z) := by
            rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← dx_eq_fderiv (hωy_da _ hw), ← dy_eq_fderiv (hωy_da _ hw)]
    refine ((hasDerivAt_id t).mul hcomp).congr_deriv ?_
    unfold g'; simp only [add_apply, smul_apply, smul_eq_mul,
      Complex.reCLM_apply, Complex.imCLM_apply, Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_add, one_mul]
    rw [← dy_eq_fderiv (hωx_da _ hw), ← dy_eq_fderiv (hωy_da _ hw), ← hcurl _ hw, hdz]
    simp only [Function.comp_apply, id_eq]; ring
  have h1c : ContinuousOn (fun t : ℝ => (g' z t) 1) (Icc 0 1) :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).continuous.comp_continuousOn hg'_c
  have hIc : ContinuousOn (fun t : ℝ => (g' z t) Complex.I) (Icc 0 1) :=
    (ContinuousLinearMap.apply ℝ ℝ Complex.I).continuous.comp_continuousOn hg'_c
  have hix : ∫ t in uIoc (0 : ℝ) 1, (g' z t) 1 = ωx z := by
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1), ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hftc_x (h1c.intervalIntegrable_of_Icc (by norm_num))
  have hiy : ∫ t in uIoc (0 : ℝ) 1, (g' z t) Complex.I = ωy z := by
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1), ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hftc_y (hIc.intervalIntegrable_of_Icc (by norm_num))
  have hlin_pt : (fun t : ℝ => (g' z t) v) = fun t => v.re * (g' z t) 1 + v.im * (g' z t) Complex.I := by
    funext t; conv_lhs => rw [hdecomp]
    simp only [map_add, map_smul, smul_eq_mul]
  have hu_sub : uIoc (0 : ℝ) 1 ⊆ Icc 0 1 := by
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]; exact Ioc_subset_Icc_self
  rw [hlin_pt, integral_add
    (((h1c.integrableOn_compact isCompact_Icc).mono_set hu_sub).const_mul v.re)
    (((hIc.integrableOn_compact isCompact_Icc).mono_set hu_sub).const_mul v.im),
    integral_const_mul, integral_const_mul, hix, hiy]

/-- Given a smooth nonvanishing U : ℂ → ℂ on closure unitDisk, there exist r₀ > 1 and a C^2 real
phase χ : ℂ → ℝ on ball 0 r₀ such that U z = ‖U z‖ * exp (i χ z), with exact derivatives
dx χ = Im(dxC U * conj U) / ‖U‖^2 and dy χ = Im(dyC U * conj U) / ‖U‖^2. -/
lemma exists_smooth_phase {U : ℂ → ℂ} (hU : ContDiff ℝ ⊤ U)
    (hne : ∀ z ∈ closure unitDisk, U z ≠ 0) :
    ∃ (r₀ : ℝ) (χ : ℂ → ℝ), 1 < r₀ ∧
      (∀ z ∈ ball (0 : ℂ) r₀, U z ≠ 0) ∧
      ContDiffOn ℝ 2 χ (ball (0 : ℂ) r₀) ∧
      (∀ z ∈ ball (0 : ℂ) r₀,
        dx χ z = (dxC U z * starRingEnd ℂ (U z)).im / ‖U z‖ ^ 2 ∧
        dy χ z = (dyC U z * starRingEnd ℂ (U z)).im / ‖U z‖ ^ 2) ∧
      (∀ z ∈ ball (0 : ℂ) r₀, U z = (‖U z‖ : ℂ) * Complex.exp ((χ z : ℂ) * Complex.I)) := by
  have hopen : IsOpen {z : ℂ | U z ≠ 0} := isOpen_compl_singleton.preimage hU.continuous
  obtain ⟨ε₀, hε₀_pos, hε₀_sub⟩ := unitDisk_isCompact_closure.exists_thickening_subset_open hopen hne
  set r₀ := 1 + ε₀ / 2
  have hr₀_gt1 : 1 < r₀ := by unfold r₀; linarith
  have hne_r₀ : ∀ z ∈ ball (0 : ℂ) r₀, U z ≠ 0 := fun z hz => by
    apply hε₀_sub; rw [Metric.mem_thickening_iff]
    by_cases h1 : ‖z‖ ≤ 1
    · exact ⟨z, by rw [unitDisk_closure, mem_closedBall_zero_iff]; exact h1, by simpa using hε₀_pos⟩
    · push Not at h1
      refine ⟨(1 / ‖z‖ : ℝ) * z, ?_, ?_⟩
      · rw [unitDisk_closure, mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (by positivity : 0 < 1 / ‖z‖), one_div_mul_cancel (by linarith : ‖z‖ ≠ 0)]
      · rw [dist_eq_norm, show z - (1 / ‖z‖ : ℝ) * z = ((1 - 1 / ‖z‖ : ℝ) : ℂ) * z by push_cast; ring,
            norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by
              have : 1 / ‖z‖ < 1 := (div_lt_one (by linarith)).2 h1; linarith)]
        have hz_lt : ‖z‖ < r₀ := by simpa [mem_ball_zero_iff] using hz
        rw [show (1 - 1 / ‖z‖) * ‖z‖ = ‖z‖ - 1 by field_simp [show ‖z‖ ≠ 0 by linarith]]
        unfold r₀ at hz_lt; linarith
  set ωx : ℂ → ℝ := fun w => (dxC U w * starRingEnd ℂ (U w)).im / ‖U w‖ ^ 2
  set ωy : ℂ → ℝ := fun w => (dyC U w * starRingEnd ℂ (U w)).im / ‖U w‖ ^ 2
  have hs_cd : ContDiff ℝ ⊤ (fun w : ℂ => ‖U w‖ ^ 2) := contDiff_top_normSq hU
  have hωx_cd : ContDiffOn ℝ 2 ωx (ball (0 : ℂ) r₀) :=
    (((Complex.imCLM.contDiff.comp ((contDiff_top_dxC hU).mul (Complex.conjCLE.contDiff.comp hU))).contDiffOn).div
      hs_cd.contDiffOn fun w hw => (sq_pos_of_pos (norm_pos_iff.2 (hne_r₀ w hw))).ne').of_le (by simp)
  have hωy_cd : ContDiffOn ℝ 2 ωy (ball (0 : ℂ) r₀) :=
    (((Complex.imCLM.contDiff.comp ((contDiff_top_dyC hU).mul (Complex.conjCLE.contDiff.comp hU))).contDiffOn).div
      hs_cd.contDiffOn fun w hw => (sq_pos_of_pos (norm_pos_iff.2 (hne_r₀ w hw))).ne').of_le (by simp)
  have hcurl : ∀ w ∈ ball (0 : ℂ) r₀, dx ωy w = dy ωx w := fun w hw => by
    have h0 := curl_current_eq_neg_magB (U := (U, fun _ => 0, fun _ => 0))
      ⟨hU, contDiff_const, contDiff_const⟩ (hne_r₀ w hw)
    have hmag0 : magB (U, fun _ => 0, fun _ => 0) w = 0 := by unfold magB dx dy; simp
    have hcx : ∀ v, covX (U, fun _ => 0, fun _ => 0) v = dxC U v := fun v => by unfold covX dxC; simp
    have hcy : ∀ v, covY (U, fun _ => 0, fun _ => 0) v = dyC U v := fun v => by unfold covY dyC; simp
    simp only [hmag0, neg_zero, hcx, hcy] at h0; linarith
  set χ : ℂ → ℝ := fun z =>
    Complex.arg (U 0) + ∫ t in (0 : ℝ)..1, (z.re * ωx ((t : ℂ) * z) + z.im * ωy ((t : ℂ) * z))
  have hχ_fderiv : ∀ z ∈ ball (0 : ℂ) r₀,
      HasFDerivAt χ (ωx z • Complex.reCLM + ωy z • Complex.imCLM) z := fun z hz => by
    have h1 : HasFDerivAt (fun w => Complex.arg (U 0) + ∫ t in (0 : ℝ)..1, (w.re * ωx ((t : ℂ) * w) + w.im * ωy ((t : ℂ) * w)))
        ((0 : ℂ →L[ℝ] ℝ) + (ωx z • Complex.reCLM + ωy z • Complex.imCLM)) z :=
      (hasFDerivAt_const (Complex.arg (U 0)) z).add (homotopy_hasFDerivAt hωx_cd hωy_cd hcurl hz)
    rwa [zero_add] at h1
  have hχ_cd : ContDiffOn ℝ 2 χ (ball (0 : ℂ) r₀) := by
    refine (contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball (n := 1)).2 ⟨?_, by simp, ?_⟩
    · exact fun z hz => (hχ_fderiv z hz).differentiableAt.differentiableWithinAt
    · exact (((hωx_cd.of_le (by norm_num)).smul contDiffOn_const).add
        ((hωy_cd.of_le (by norm_num)).smul contDiffOn_const)).congr
        fun z hz => (hχ_fderiv z hz).fderiv
  refine ⟨r₀, χ, hr₀_gt1, hne_r₀, hχ_cd, fun z hz => ⟨?_, ?_⟩, ?_⟩
  · rw [dx_eq_fderiv (hχ_fderiv z hz).differentiableAt, (hχ_fderiv z hz).fderiv]
    simp [ωx, Complex.reCLM_apply, Complex.imCLM_apply, Complex.mul_im]
  · rw [dy_eq_fderiv (hχ_fderiv z hz).differentiableAt, (hχ_fderiv z hz).fderiv]
    simp [ωy, Complex.reCLM_apply, Complex.imCLM_apply, Complex.mul_im]
  · intro z hz
    set q : ℝ → ℂ := fun t => U ((t : ℂ) * z) * Complex.exp (-(χ ((t : ℂ) * z) : ℂ) * Complex.I) / (‖U ((t : ℂ) * z)‖ : ℂ)
    have hq_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt q 0 t := fun t ht => by
      have hw : (t : ℂ) * z ∈ ball (0 : ℂ) r₀ := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg z) ht.2) (by simpa [mem_ball_zero_iff] using hz)
      have hne_w : U ((t : ℂ) * z) ≠ 0 := hne_r₀ _ hw
      have hn_pos : 0 < ‖U ((t : ℂ) * z)‖ := norm_pos_iff.2 hne_w
      have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * z) z t := by
        rw [hasDerivAt_iff_isLittleO_nhds_zero]
        have heq : (fun h : ℝ => ((t + h : ℝ) : ℂ) * z - (t : ℂ) * z - h • z) = fun _ => 0 := by
          funext h; rw [Complex.real_smul]; push_cast; ring
        rw [heq]; exact Asymptotics.isLittleO_zero _ _
      have hUd : HasDerivAt (fun s : ℝ => U ((s : ℂ) * z)) (z.re • dxC U ((t : ℂ) * z) + z.im • dyC U ((t : ℂ) * z)) t := by
        have h1 := ((hU.differentiable (by simp)).differentiableAt (x := (t : ℂ) * z)).hasFDerivAt.comp_hasDerivAt t hlin
        change HasDerivAt (fun s : ℝ => U ((s : ℂ) * z)) _ t at h1
        refine h1.congr_deriv ?_
        have hze : z = z.re • (1 : ℂ) + z.im • Complex.I := by apply Complex.ext <;> simp
        calc (fderiv ℝ U ((t : ℂ) * z)) z
            = (fderiv ℝ U ((t : ℂ) * z)) (z.re • (1 : ℂ) + z.im • Complex.I) := congrArg _ hze
          _ = z.re • dxC U ((t : ℂ) * z) + z.im • dyC U ((t : ℂ) * z) := by
              rw [map_add, map_smul, map_smul, ← dxC_eq_fderiv ((hU.differentiable (by simp)).differentiableAt),
                  ← dyC_eq_fderiv ((hU.differentiable (by simp)).differentiableAt)]
      have hχd : HasDerivAt (fun s : ℝ => χ ((s : ℂ) * z)) (z.re * ωx ((t : ℂ) * z) + z.im * ωy ((t : ℂ) * z)) t := by
        have h1 := (hχ_fderiv _ hw).comp_hasDerivAt t hlin
        exact h1.congr_deriv (by simp [Complex.reCLM_apply, Complex.imCLM_apply]; ring)
      have hsd : HasDerivAt (fun s : ℝ => ‖U ((s : ℂ) * z)‖)
          ((z.re * (dxC U ((t : ℂ) * z) * starRingEnd ℂ (U ((t : ℂ) * z))).re +
            z.im * (dyC U ((t : ℂ) * z) * starRingEnd ℂ (U ((t : ℂ) * z))).re) / ‖U ((t : ℂ) * z)‖) t := by
        have hsq_d : HasDerivAt (fun s : ℝ => ‖U ((s : ℂ) * z)‖ ^ 2)
            (2 * (z.re * (dxC U ((t : ℂ) * z) * starRingEnd ℂ (U ((t : ℂ) * z))).re +
              z.im * (dyC U ((t : ℂ) * z) * starRingEnd ℂ (U ((t : ℂ) * z))).re)) t := by
          have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hUd
          have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hUd
          change HasDerivAt (fun s : ℝ => (U ((s : ℂ) * z)).re) _ t at hre
          change HasDerivAt (fun s : ℝ => (U ((s : ℂ) * z)).im) _ t at him
          rw [show (fun s : ℝ => ‖U ((s : ℂ) * z)‖ ^ 2) = fun s : ℝ => (U ((s : ℂ) * z)).re ^ 2 + (U ((s : ℂ) * z)).im ^ 2 from
            funext fun s => norm_sq_eq_re_im _]
          exact ((hre.pow 2).add (him.pow 2)).congr_deriv (by simp [Complex.mul_re, Complex.real_smul]; ring)
        have hsqrt_d := hsq_d.sqrt (sq_pos_of_pos hn_pos).ne'
        rw [show (fun s : ℝ => Real.sqrt (‖U ((s : ℂ) * z)‖ ^ 2)) = fun s : ℝ => ‖U ((s : ℂ) * z)‖ from
          funext fun s => Real.sqrt_sq (norm_nonneg _)] at hsqrt_d
        exact hsqrt_d.congr_deriv (by rw [Real.sqrt_sq hn_pos.le]; ring)
      have hexp_d : HasDerivAt (fun s : ℝ => Complex.exp (-(χ ((s : ℂ) * z) : ℂ) * Complex.I))
          (Complex.exp (-(χ ((t : ℂ) * z) : ℂ) * Complex.I) *
            (-((z.re * ωx ((t : ℂ) * z) + z.im * ωy ((t : ℂ) * z) : ℝ) : ℂ) * Complex.I)) t :=
        ((Complex.hasDerivAt_exp _).comp t ((hχd.ofReal_comp.neg).mul_const Complex.I)).congr_deriv
          (by simp only [Pi.neg_apply])
      refine ((hUd.mul hexp_d).div hsd.ofReal_comp (by exact_mod_cast hn_pos.ne')).congr_deriv ?_
      set u := U ((t : ℂ) * z)
      set du := z.re • dxC U ((t : ℂ) * z) + z.im • dyC U ((t : ℂ) * z)
      have hu_sq : u * starRingEnd ℂ u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hω_sum : ((z.re * ωx ((t : ℂ) * z) + z.im * ωy ((t : ℂ) * z) : ℝ) : ℂ) * ((‖u‖ ^ 2 : ℝ) : ℂ) =
          ((z.re * (dxC U ((t : ℂ) * z) * starRingEnd ℂ u).im +
            z.im * (dyC U ((t : ℂ) * z) * starRingEnd ℂ u).im : ℝ) : ℂ) := by
        unfold ωx ωy
        have hns : ‖u‖ ^ 2 ≠ 0 := (sq_pos_of_pos hn_pos).ne'
        exact_mod_cast (by field_simp [hns] : (z.re * ((dxC U ((t : ℂ) * z) * starRingEnd ℂ u).im / ‖u‖ ^ 2) +
            z.im * ((dyC U ((t : ℂ) * z) * starRingEnd ℂ u).im / ‖u‖ ^ 2)) * ‖u‖ ^ 2 =
            z.re * (dxC U ((t : ℂ) * z) * starRingEnd ℂ u).im + z.im * (dyC U ((t : ℂ) * z) * starRingEnd ℂ u).im)
      have hdu_eq : du = (((z.re * (dxC U ((t : ℂ) * z) * starRingEnd ℂ u).re +
             z.im * (dyC U ((t : ℂ) * z) * starRingEnd ℂ u).re) / ‖u‖ ^ 2 : ℝ) : ℂ) * u +
           ((z.re * ωx ((t : ℂ) * z) + z.im * ωy ((t : ℂ) * z) : ℝ) : ℂ) * Complex.I * u := by
        apply mul_right_cancel₀ ((map_ne_zero_iff (starRingEnd ℂ) (starRingEnd ℂ).injective).2 hne_w)
        have hdu_mul : du * starRingEnd ℂ u =
            (((z.re * (dxC U ((t : ℂ) * z) * starRingEnd ℂ u).re +
               z.im * (dyC U ((t : ℂ) * z) * starRingEnd ℂ u).re : ℝ) : ℂ) +
             ((z.re * (dxC U ((t : ℂ) * z) * starRingEnd ℂ u).im +
               z.im * (dyC U ((t : ℂ) * z) * starRingEnd ℂ u).im : ℝ) : ℂ) * Complex.I) := by
          apply Complex.ext <;> simp [du, Complex.real_smul, Complex.mul_re, Complex.mul_im] <;> ring
        rw [hdu_mul, add_mul, mul_assoc, mul_assoc, hu_sq]
        have h1 : (((z.re * (dxC U ((t : ℂ) * z) * starRingEnd ℂ u).re +
             z.im * (dyC U ((t : ℂ) * z) * starRingEnd ℂ u).re) / ‖u‖ ^ 2 : ℝ) : ℂ) * ((‖u‖ ^ 2 : ℝ) : ℂ) =
             ((z.re * (dxC U ((t : ℂ) * z) * starRingEnd ℂ u).re +
               z.im * (dyC U ((t : ℂ) * z) * starRingEnd ℂ u).re : ℝ) : ℂ) := by
          exact_mod_cast div_mul_cancel₀ _ (sq_pos_of_pos hn_pos).ne'
        rw [h1]
        have h2 : ((z.re * ωx ((t : ℂ) * z) + z.im * ωy ((t : ℂ) * z) : ℝ) : ℂ) * Complex.I * ((‖u‖ ^ 2 : ℝ) : ℂ) =
            (((z.re * ωx ((t : ℂ) * z) + z.im * ωy ((t : ℂ) * z) : ℝ) : ℂ) * ((‖u‖ ^ 2 : ℝ) : ℂ)) * Complex.I := by ring
        rw [h2, hω_sum]
      rw [hdu_eq]
      dsimp only [Pi.mul_apply]
      have hne_c : (‖u‖ : ℂ) ≠ 0 := by exact_mod_cast hn_pos.ne'
      push_cast; field_simp [hne_c]; ring
    have hconst_re : (q 1).re = (q 0).re := by
      have hqd_re : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s => (q s).re) 0 t := fun t ht => by
        have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hq_d t ht)
        simpa only [Function.comp_def, Complex.reCLM_apply, map_zero] using h1
      have hm : MonotoneOn (fun t => (q t).re) (Icc 0 1) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
          (fun t ht => (hqd_re t ht).continuousAt.continuousWithinAt)
          (fun t ht => (hqd_re t (interior_subset ht)).differentiableAt.differentiableWithinAt)
          (fun t ht => by rw [(hqd_re t (interior_subset ht)).deriv])
      have ha : AntitoneOn (fun t => (q t).re) (Icc 0 1) :=
        antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
          (fun t ht => (hqd_re t ht).continuousAt.continuousWithinAt)
          (fun t ht => (hqd_re t (interior_subset ht)).differentiableAt.differentiableWithinAt)
          (fun t ht => by rw [(hqd_re t (interior_subset ht)).deriv])
      exact le_antisymm (ha ⟨le_refl _, by norm_num⟩ ⟨by norm_num, le_refl _⟩ (by norm_num))
        (hm ⟨le_refl _, by norm_num⟩ ⟨by norm_num, le_refl _⟩ (by norm_num))
    have hconst_im : (q 1).im = (q 0).im := by
      have hqd_im : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s => (q s).im) 0 t := fun t ht => by
        have h1 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hq_d t ht)
        simpa only [Function.comp_def, Complex.imCLM_apply, map_zero] using h1
      have hm : MonotoneOn (fun t => (q t).im) (Icc 0 1) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
          (fun t ht => (hqd_im t ht).continuousAt.continuousWithinAt)
          (fun t ht => (hqd_im t (interior_subset ht)).differentiableAt.differentiableWithinAt)
          (fun t ht => by rw [(hqd_im t (interior_subset ht)).deriv])
      have ha : AntitoneOn (fun t => (q t).im) (Icc 0 1) :=
        antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
          (fun t ht => (hqd_im t ht).continuousAt.continuousWithinAt)
          (fun t ht => (hqd_im t (interior_subset ht)).differentiableAt.differentiableWithinAt)
          (fun t ht => by rw [(hqd_im t (interior_subset ht)).deriv])
      exact le_antisymm (ha ⟨le_refl _, by norm_num⟩ ⟨by norm_num, le_refl _⟩ (by norm_num))
        (hm ⟨le_refl _, by norm_num⟩ ⟨by norm_num, le_refl _⟩ (by norm_num))
    have hq_10 : q 1 = q 0 := Complex.ext hconst_re hconst_im
    simp only [q, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul] at hq_10
    rw [show χ 0 = Complex.arg (U 0) by unfold χ; simp] at hq_10
    have hq0 : U 0 * Complex.exp (-(Complex.arg (U 0) : ℂ) * Complex.I) / (‖U 0‖ : ℂ) = 1 := by
      have hne0 : (‖U 0‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 (hne_r₀ 0 (mem_ball_self (by linarith)))).ne'
      nth_rw 1 [← Complex.norm_mul_exp_arg_mul_I (U 0)]
      rw [mul_assoc, ← Complex.exp_add, show (Complex.arg (U 0) : ℂ) * Complex.I + -(Complex.arg (U 0) : ℂ) * Complex.I = 0 by ring,
          Complex.exp_zero, mul_one, div_self hne0]
    rw [hq0] at hq_10
    have hne_z : (‖U z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 (hne_r₀ z hz)).ne'
    have h1 := (div_eq_one_iff_eq hne_z).1 hq_10
    calc U z = U z * Complex.exp (-(χ z : ℂ) * Complex.I) * Complex.exp ((χ z : ℂ) * Complex.I) := by
            rw [mul_assoc, ← Complex.exp_add, show -(χ z : ℂ) * Complex.I + (χ z : ℂ) * Complex.I = 0 by ring,
                Complex.exp_zero, mul_one]
      _ = (‖U z‖ : ℂ) * Complex.exp ((χ z : ℂ) * Complex.I) := by rw [h1]

end SingleWellRefute

import Mathlib
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.HomogDefs
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.VortexInsert
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.MP2Sobolev
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.MP2DivCurl
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.MP2Newton

open MeasureTheory Filter Topology

namespace GeoMovingDisc

open GeoFreeBdy GeoFreeBdy.IntReg

/-- Smooth radial cutoff equal to `1` on `closedBall 0 r₁`, `0` outside `ball 0 r₂`, in `[0, 1]`,
    with universal first and second derivative bounds depending only on `r₁, r₂`. -/
noncomputable def radCut (r₁ r₂ : ℝ) (w : ℂ) : ℝ :=
  ramp ((r₂ ^ 2 - ‖w‖ ^ 2) / (r₂ ^ 2 - r₁ ^ 2))

lemma contDiff_radCut (r₁ r₂ : ℝ) : ContDiff ℝ smTop (radCut r₁ r₂) := by
  have heq : radCut r₁ r₂ = fun w => ramp ((r₂ ^ 2 - (w.re ^ 2 + w.im ^ 2)) / (r₂ ^ 2 - r₁ ^ 2)) :=
    funext fun w => by dsimp [radCut]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring_nf
  rw [heq]
  exact contDiff_ramp.comp ((contDiff_const.sub ((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2))).div_const _)

lemma radCut_mem_Icc (r₁ r₂ : ℝ) (w : ℂ) : radCut r₁ r₂ w ∈ Set.Icc (0 : ℝ) 1 :=
  ramp_mem_Icc _

lemma radCut_one_of_le {r₁ r₂ : ℝ} (h1 : 0 ≤ r₁) (h12 : r₁ < r₂) {w : ℂ} (hw : ‖w‖ ≤ r₁) :
    radCut r₁ r₂ w = 1 := by
  have hd : 0 < r₂ ^ 2 - r₁ ^ 2 := by nlinarith only [h1, h12]
  apply ramp_one_of_ge_one; rw [one_le_div hd]
  nlinarith only [hw, norm_nonneg w, h1]

lemma radCut_zero_of_ge {r₁ r₂ : ℝ} (h1 : 0 ≤ r₁) (h12 : r₁ < r₂) {w : ℂ} (hw : r₂ ≤ ‖w‖) :
    radCut r₁ r₂ w = 0 := by
  have hd : 0 < r₂ ^ 2 - r₁ ^ 2 := by nlinarith only [h1, h12]
  apply ramp_zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith only [hw, h1, h12]) hd.le

lemma hasCompactSupport_radCut {r₁ r₂ : ℝ} (h1 : 0 ≤ r₁) (h12 : r₁ < r₂) :
    HasCompactSupport (radCut r₁ r₂) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) r₂) fun w hw => ?_
  by_contra hn
  have hge : r₂ ≤ ‖w‖ := (lt_of_not_ge (by simpa [Metric.mem_closedBall] using hn)).le
  exact hw (radCut_zero_of_ge h1 h12 hge)

lemma tsupport_radCut_subset {r₁ r₂ : ℝ} (h1 : 0 ≤ r₁) (h12 : r₁ < r₂) :
    tsupport (radCut r₁ r₂) ⊆ Metric.closedBall (0 : ℂ) r₂ := by
  refine closure_minimal (fun w hw => ?_) Metric.isClosed_closedBall
  by_contra hn
  exact hw (radCut_zero_of_ge h1 h12 (lt_of_not_ge (by simpa [Metric.mem_closedBall] using hn)).le)

lemma exists_radCut_bounds {r₁ r₂ : ℝ} (h1 : 0 ≤ r₁) (h12 : r₁ < r₂) :
    ∃ M : ℝ, 0 < M ∧ ∀ w : ℂ,
      |dx (radCut r₁ r₂) w| ≤ M ∧ |dy (radCut r₁ r₂) w| ≤ M ∧
      |dx (dx (radCut r₁ r₂)) w| ≤ M ∧ |dx (dy (radCut r₁ r₂)) w| ≤ M ∧
      |dy (dy (radCut r₁ r₂)) w| ≤ M := by
  have hcd := contDiff_radCut r₁ r₂
  have hcs := hasCompactSupport_radCut h1 h12
  obtain ⟨M1, hM1⟩ := (isCompact_closedBall (0 : ℂ) r₂).exists_bound_of_continuousOn (contDiff_dx hcd).continuous.continuousOn
  obtain ⟨M2, hM2⟩ := (isCompact_closedBall (0 : ℂ) r₂).exists_bound_of_continuousOn (contDiff_dy hcd).continuous.continuousOn
  obtain ⟨M3, hM3⟩ := (isCompact_closedBall (0 : ℂ) r₂).exists_bound_of_continuousOn (contDiff_dx (contDiff_dx hcd)).continuous.continuousOn
  obtain ⟨M4, hM4⟩ := (isCompact_closedBall (0 : ℂ) r₂).exists_bound_of_continuousOn (contDiff_dx (contDiff_dy hcd)).continuous.continuousOn
  obtain ⟨M5, hM5⟩ := (isCompact_closedBall (0 : ℂ) r₂).exists_bound_of_continuousOn (contDiff_dy (contDiff_dy hcd)).continuous.continuousOn
  let M := max 1 (max M1 (max M2 (max M3 (max M4 M5))))
  have hout : ∀ {f : ℂ → ℝ}, tsupport f ⊆ Metric.closedBall (0 : ℂ) r₂ → ∀ w, w ∉ Metric.closedBall (0 : ℂ) r₂ → |f w| ≤ M :=
    fun {f} hsub w hw => by
      have : f w = 0 := by by_contra hn; exact hw (hsub (subset_tsupport f hn))
      rw [this, abs_zero]; exact le_trans zero_le_one (le_max_left _ _)
  have hts := tsupport_radCut_subset h1 h12
  refine ⟨M, lt_of_lt_of_le one_pos (le_max_left _ _), fun w => ?_⟩
  by_cases hm : w ∈ Metric.closedBall (0 : ℂ) r₂
  · have hb1 : |dx (radCut r₁ r₂) w| ≤ M1 := by have h := hM1 w hm; rwa [Real.norm_eq_abs] at h
    have hb2 : |dy (radCut r₁ r₂) w| ≤ M2 := by have h := hM2 w hm; rwa [Real.norm_eq_abs] at h
    have hb3 : |dx (dx (radCut r₁ r₂)) w| ≤ M3 := by have h := hM3 w hm; rwa [Real.norm_eq_abs] at h
    have hb4 : |dx (dy (radCut r₁ r₂)) w| ≤ M4 := by have h := hM4 w hm; rwa [Real.norm_eq_abs] at h
    have hb5 : |dy (dy (radCut r₁ r₂)) w| ≤ M5 := by have h := hM5 w hm; rwa [Real.norm_eq_abs] at h
    exact ⟨hb1.trans ((le_max_left _ _).trans (le_max_right _ _)),
      hb2.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
      hb3.trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))),
      hb4.trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))),
      hb5.trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))⟩
  · exact ⟨hout ((tsupport_dx_subset _).trans hts) w hm,
      hout ((tsupport_dy_subset _).trans hts) w hm,
      hout ((tsupport_dx_subset _).trans ((tsupport_dx_subset _).trans hts)) w hm,
      hout ((tsupport_dx_subset _).trans ((tsupport_dy_subset _).trans hts)) w hm,
      hout ((tsupport_dy_subset _).trans ((tsupport_dy_subset _).trans hts)) w hm⟩

/-- Smoothness and differentiation under the parameter integral `w ↦ ∫_{Ioc 0 1} F(w, t) dt`. -/
lemma hasFDerivAt_param_Ioc {F : ℂ × ℝ → ℝ} (hF : ContDiff ℝ smTop F) (w₀ : ℂ) :
    HasFDerivAt (fun w : ℂ => ∫ t in Set.Ioc (0 : ℝ) 1, F (w, t))
      ((∫ t in Set.Ioc (0 : ℝ) 1, dx (fun z => F (z, t)) w₀) • Complex.reCLM +
       (∫ t in Set.Ioc (0 : ℝ) 1, dy (fun z => F (z, t)) w₀) • Complex.imCLM) w₀ := by
  have hK : IsCompact (Metric.closedBall w₀ 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    (isCompact_closedBall w₀ 1).prod isCompact_Icc
  have hFd_c : Continuous (fun p : ℂ × ℝ => fderiv ℝ (fun z => F (z, p.2)) p.1) := by
    have heq : (fun p : ℂ × ℝ => fderiv ℝ (fun z => F (z, p.2)) p.1) =
        fun p => (fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ ℂ ℝ) := funext fun p => by
      have h1 : HasFDerivAt F (fderiv ℝ F p) (p.1, p.2) := (hF.differentiable smTop_ne_zero p).hasFDerivAt
      have h2 : HasFDerivAt (fun x : ℂ => (x, p.2)) (ContinuousLinearMap.inl ℝ ℂ ℝ) p.1 :=
        (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
      exact (h1.comp p.1 h2).fderiv
    rw [heq]
    have hsm : smTop + 1 = smTop := by
      change WithTop.some (⊤ : WithTop ℕ) + 1 = WithTop.some (⊤ : WithTop ℕ); rfl
    exact (ContinuousLinearMap.compL ℝ ℂ (ℂ × ℝ) ℝ).flip (ContinuousLinearMap.inl ℝ ℂ ℝ) |>.continuous.comp
      (hF.fderiv_right (by rw [hsm])).continuous
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hFd_c.continuousOn
  let Mb := max M 0
  have hMb_nn : 0 ≤ Mb := le_max_right _ _
  have hfin : volume (Set.Ioc (0 : ℝ) 1) < ⊤ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
  have hbd_i : IntegrableOn (fun _ : ℝ => Mb) (Set.Ioc (0 : ℝ) 1) volume := integrableOn_const hfin.ne
  have hdx_c : Continuous (fun p : ℂ × ℝ => dx (fun z => F (z, p.2)) p.1) := by
    have heq : (fun p : ℂ × ℝ => dx (fun z => F (z, p.2)) p.1) = fun p => fderiv ℝ (fun z => F (z, p.2)) p.1 1 :=
      funext fun p => dx_eq_fderiv ((hF.comp (contDiff_id.prodMk contDiff_const)).differentiable smTop_ne_zero p.1)
    rw [heq]; exact hFd_c.clm_apply continuous_const
  have hdy_c : Continuous (fun p : ℂ × ℝ => dy (fun z => F (z, p.2)) p.1) := by
    have heq : (fun p : ℂ × ℝ => dy (fun z => F (z, p.2)) p.1) = fun p => fderiv ℝ (fun z => F (z, p.2)) p.1 Complex.I :=
      funext fun p => dy_eq_fderiv ((hF.comp (contDiff_id.prodMk contDiff_const)).differentiable smTop_ne_zero p.1)
    rw [heq]; exact hFd_c.clm_apply continuous_const
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := volume.restrict (Set.Ioc (0 : ℝ) 1))
    (F := fun w t => F (w, t))
    (F' := fun w t => fderiv ℝ (fun z => F (z, t)) w)
    (bound := fun _ => Mb)
    (s := Metric.ball w₀ 1) (Metric.ball_mem_nhds w₀ one_pos)
    (Filter.Eventually.of_forall fun w => (hF.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ((hF.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Set.Ioc_subset_Icc_self)
    ((hFd_c.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht w hw =>
      (hM (w, t) ⟨Metric.ball_subset_closedBall hw, Set.Ioc_subset_Icc_self ht⟩).trans (le_max_left _ _))
    hbd_i
    (Filter.Eventually.of_forall fun t w _ =>
      ((hF.comp (contDiff_id.prodMk contDiff_const)).differentiable smTop_ne_zero w).hasFDerivAt)
  have heq_f' : (∫ t in Set.Ioc (0 : ℝ) 1, fderiv ℝ (fun z => F (z, t)) w₀) =
      (∫ t in Set.Ioc (0 : ℝ) 1, dx (fun z => F (z, t)) w₀) • Complex.reCLM +
      (∫ t in Set.Ioc (0 : ℝ) 1, dy (fun z => F (z, t)) w₀) • Complex.imCLM := by
    have hsp : ∀ t : ℝ, fderiv ℝ (fun z => F (z, t)) w₀ =
        (dx (fun z => F (z, t)) w₀) • Complex.reCLM + (dy (fun z => F (z, t)) w₀) • Complex.imCLM := fun t => by
      ext v
      have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by apply Complex.ext <;> simp
      conv_lhs => rw [hv, map_add, map_smul, map_smul]
      have hdt : DifferentiableAt ℝ (fun z : ℂ => F (z, t)) w₀ :=
        (hF.comp (contDiff_id.prodMk contDiff_const)).differentiable smTop_ne_zero w₀
      rw [← dx_eq_fderiv hdt, ← dy_eq_fderiv hdt]
      simp only [add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]; ring
    simp_rw [hsp]
    have hi1 : IntegrableOn (fun t => dx (fun z => F (z, t)) w₀) (Set.Ioc (0 : ℝ) 1) :=
      (hdx_c.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Set.Ioc_subset_Icc_self
    have hi2 : IntegrableOn (fun t => dy (fun z => F (z, t)) w₀) (Set.Ioc (0 : ℝ) 1) :=
      (hdy_c.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Set.Ioc_subset_Icc_self
    rw [integral_add (hi1.smul_const _) (hi2.smul_const _), integral_smul_const, integral_smul_const]
  rw [heq_f'] at hmain; exact hmain

lemma contDiff_nat_param_Ioc :
    ∀ n : ℕ, ∀ {F : ℂ × ℝ → ℝ}, ContDiff ℝ smTop F →
      ContDiff ℝ n (fun w : ℂ => ∫ t in Set.Ioc (0 : ℝ) 1, F (w, t))
  | 0, F, hF => by
      rw [Nat.cast_zero, contDiff_zero]
      exact continuous_iff_continuousAt.mpr fun w => (hasFDerivAt_param_Ioc hF w).continuousAt
  | n + 1, F, hF => by
      have hfd := hasFDerivAt_param_Ioc hF
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
      refine ⟨fun w => (hfd w).differentiableAt, by simp, ?_⟩
      have hfeq : fderiv ℝ (fun w : ℂ => ∫ t in Set.Ioc (0 : ℝ) 1, F (w, t)) = fun w =>
          (∫ t in Set.Ioc (0 : ℝ) 1, dx (fun z => F (z, t)) w) • Complex.reCLM +
          (∫ t in Set.Ioc (0 : ℝ) 1, dy (fun z => F (z, t)) w) • Complex.imCLM :=
        funext fun w => (hfd w).fderiv
      rw [hfeq]
      have hFx_cd : ContDiff ℝ smTop (fun p : ℂ × ℝ => dx (fun z => F (z, p.2)) p.1) := by
        have heq : (fun p : ℂ × ℝ => dx (fun z => F (z, p.2)) p.1) = fun p => fderiv ℝ F p (1, 0) := funext fun p => by
          have hdp : DifferentiableAt ℝ (fun z : ℂ => F (z, p.2)) p.1 :=
            (hF.comp (contDiff_id.prodMk contDiff_const)).differentiable smTop_ne_zero p.1
          rw [dx_eq_fderiv hdp]
          have h1 : HasFDerivAt F (fderiv ℝ F p) (p.1, p.2) := (hF.differentiable smTop_ne_zero p).hasFDerivAt
          have h2 : HasFDerivAt (fun x : ℂ => (x, p.2)) (ContinuousLinearMap.inl ℝ ℂ ℝ) p.1 :=
            (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
          have hc := (h1.comp p.1 h2).fderiv
          change fderiv ℝ (fun z : ℂ => F (z, p.2)) p.1 = _ at hc
          rw [hc]; simp
        rw [heq]
        have hsm : smTop + 1 = smTop := by
          change WithTop.some (⊤ : WithTop ℕ) + 1 = WithTop.some (⊤ : WithTop ℕ); rfl
        exact (hF.fderiv_right (by rw [hsm])).clm_apply contDiff_const
      have hFy_cd : ContDiff ℝ smTop (fun p : ℂ × ℝ => dy (fun z => F (z, p.2)) p.1) := by
        have heq : (fun p : ℂ × ℝ => dy (fun z => F (z, p.2)) p.1) = fun p => fderiv ℝ F p (Complex.I, 0) := funext fun p => by
          have hdp : DifferentiableAt ℝ (fun z : ℂ => F (z, p.2)) p.1 :=
            (hF.comp (contDiff_id.prodMk contDiff_const)).differentiable smTop_ne_zero p.1
          rw [dy_eq_fderiv hdp]
          have h1 : HasFDerivAt F (fderiv ℝ F p) (p.1, p.2) := (hF.differentiable smTop_ne_zero p).hasFDerivAt
          have h2 : HasFDerivAt (fun x : ℂ => (x, p.2)) (ContinuousLinearMap.inl ℝ ℂ ℝ) p.1 :=
            (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
          have hc := (h1.comp p.1 h2).fderiv
          change fderiv ℝ (fun z : ℂ => F (z, p.2)) p.1 = _ at hc
          rw [hc]; simp
        rw [heq]
        have hsm : smTop + 1 = smTop := by
          change WithTop.some (⊤ : WithTop ℕ) + 1 = WithTop.some (⊤ : WithTop ℕ); rfl
        exact (hF.fderiv_right (by rw [hsm])).clm_apply contDiff_const
      exact ((contDiff_nat_param_Ioc n hFx_cd).smul contDiff_const).add
            ((contDiff_nat_param_Ioc n hFy_cd).smul contDiff_const)

lemma contDiff_smTop_param_Ioc {F : ℂ × ℝ → ℝ} (hF : ContDiff ℝ smTop F) :
    ContDiff ℝ smTop (fun w : ℂ => ∫ t in Set.Ioc (0 : ℝ) 1, F (w, t)) := by
  change ContDiff ℝ (⊤ : ℕ∞) _
  exact contDiff_infty.mpr fun n => contDiff_nat_param_Ioc n hF

private lemma hasDerivAt_scale_x {f : ℂ → ℝ} (hf : ContDiff ℝ smTop f) (w : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f ((t : ℂ) * (w + (s : ℂ)))) (t * dx f ((t : ℂ) * w)) 0 := by
  have heq : (fun s : ℝ => f ((t : ℂ) * (w + (s : ℂ)))) =
      fun s : ℝ => f ((t : ℂ) * w + ((t * s : ℝ) : ℂ)) :=
    funext fun s => by congr 1; push_cast; ring
  rw [heq]
  have h1 : HasDerivAt (fun s : ℝ => f ((t : ℂ) * w + (s : ℂ))) (dx f ((t : ℂ) * w)) 0 :=
    (hasDerivAt_x_comp (hf.differentiable smTop_ne_zero ((t : ℂ) * w))).congr_deriv
      (dx_eq_fderiv (hf.differentiable smTop_ne_zero _)).symm
  have h2 : HasDerivAt (fun s : ℝ => t * s) t 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul t
  have h3 := (by simpa only [mul_zero] using h1 : HasDerivAt (fun s : ℝ => f ((t : ℂ) * w + (s : ℂ))) (dx f ((t : ℂ) * w)) (t * 0)).comp 0 h2
  exact h3.congr_deriv (mul_comm _ _)

private lemma hasDerivAt_scale_y {f : ℂ → ℝ} (hf : ContDiff ℝ smTop f) (w : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f ((t : ℂ) * (w + Complex.I * (s : ℂ)))) (t * dy f ((t : ℂ) * w)) 0 := by
  have heq : (fun s : ℝ => f ((t : ℂ) * (w + Complex.I * (s : ℂ)))) =
      fun s : ℝ => f ((t : ℂ) * w + Complex.I * ((t * s : ℝ) : ℂ)) :=
    funext fun s => by congr 1; push_cast; ring
  rw [heq]
  have h1 : HasDerivAt (fun s : ℝ => f ((t : ℂ) * w + Complex.I * (s : ℂ))) (dy f ((t : ℂ) * w)) 0 :=
    (hasDerivAt_y_comp (hf.differentiable smTop_ne_zero ((t : ℂ) * w))).congr_deriv
      (dy_eq_fderiv (hf.differentiable smTop_ne_zero _)).symm
  have h2 : HasDerivAt (fun s : ℝ => t * s) t 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul t
  have h3 := (by simpa only [mul_zero] using h1 : HasDerivAt (fun s : ℝ => f ((t : ℂ) * w + Complex.I * (s : ℂ))) (dy f ((t : ℂ) * w)) (t * 0)).comp 0 h2
  exact h3.congr_deriv (mul_comm _ _)

/-- Poincaré lemma on `ball 0 R`: any smooth curl-free vector field `(a₁, a₂)` on `ℂ` is
    a gradient `∇ g` on `ball 0 R` for explicit `g(w) = ∫₀¹ (a₁(t w) w.re + a₂(t w) w.im) dt`. -/
lemma poincare_ball {a₁ a₂ : ℂ → ℝ} (h1 : ContDiff ℝ smTop a₁) (h2 : ContDiff ℝ smTop a₂)
    {R : ℝ} (hR : 0 < R)
    (hcurl : ∀ w ∈ Metric.ball (0 : ℂ) R, dx a₂ w = dy a₁ w) :
    ∃ g : ℂ → ℝ, ContDiff ℝ smTop g ∧
      ∀ w ∈ Metric.ball (0 : ℂ) R, dx g w = a₁ w ∧ dy g w = a₂ w := by
  let F : ℂ × ℝ → ℝ := fun p => a₁ ((p.2 : ℂ) * p.1) * p.1.re + a₂ ((p.2 : ℂ) * p.1) * p.1.im
  have hF_cd : ContDiff ℝ smTop F :=
    ((h1.comp ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_fst)).mul (Complex.reCLM.contDiff.comp contDiff_fst)).add
    ((h2.comp ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_fst)).mul (Complex.imCLM.contDiff.comp contDiff_fst))
  let g : ℂ → ℝ := fun w => ∫ t in Set.Ioc (0 : ℝ) 1, F (w, t)
  have hg_cd : ContDiff ℝ smTop g := contDiff_smTop_param_Ioc hF_cd
  have hmem_seg : ∀ w ∈ Metric.ball (0 : ℂ) R, ∀ t ∈ Set.Icc (0 : ℝ) 1, (t : ℂ) * w ∈ Metric.ball (0 : ℂ) R :=
    fun w hw t ht => by
      simp only [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_of_nonneg ht.1] at hw ⊢
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg w) ht.2) hw
  have hd_lin_x : ∀ (t : ℝ) (w : ℂ), HasDerivAt (fun s : ℝ => (t : ℂ) * (w + (s : ℂ))) (t : ℂ) 0 := fun t w => by
    have h1' : HasDerivAt (fun s : ℝ => w + (s : ℂ)) (1 : ℂ) 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add w
    simpa using h1'.const_mul (t : ℂ)
  have hd_lin_y : ∀ (t : ℝ) (w : ℂ), HasDerivAt (fun s : ℝ => (t : ℂ) * (w + Complex.I * (s : ℂ))) ((t : ℂ) * Complex.I) 0 := fun t w => by
    have h1' : HasDerivAt (fun s : ℝ => w + Complex.I * (s : ℂ)) Complex.I 0 := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul Complex.I).const_add w
    simpa using h1'.const_mul (t : ℂ)
  have hd_t : ∀ (f : ℂ → ℝ), ContDiff ℝ smTop f → ∀ (w : ℂ) (t : ℝ),
      HasDerivAt (fun u : ℝ => u * f ((u : ℂ) * w))
        (f ((t : ℂ) * w) + t * (w.re * dx f ((t : ℂ) * w) + w.im * dy f ((t : ℂ) * w))) t := fun f hf w t => by
    have hlin : HasDerivAt (fun u : ℝ => (u : ℂ) * w) w t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const w
    have hcomp := (hf.differentiable smTop_ne_zero ((t : ℂ) * w)).hasFDerivAt.comp_hasDerivAt t hlin
    have hsplit : w = w.re • (1 : ℂ) + w.im • Complex.I := by apply Complex.ext <;> simp
    have hdv : fderiv ℝ f ((t : ℂ) * w) w = w.re * dx f ((t : ℂ) * w) + w.im * dy f ((t : ℂ) * w) := by
      conv_lhs => rw [hsplit, map_add, map_smul, map_smul]
      rw [← dx_eq_fderiv (hf.differentiable smTop_ne_zero _), ← dy_eq_fderiv (hf.differentiable smTop_ne_zero _)]
      simp [smul_eq_mul]
    exact ((hasDerivAt_id t).mul (hcomp.congr_deriv hdv)).congr_deriv (by simp)
  refine ⟨g, hg_cd, fun w hw => ⟨?_, ?_⟩⟩
  · have hfd := hasFDerivAt_param_Ioc hF_cd w
    rw [dx_eq_fderiv hfd.differentiableAt, hfd.fderiv]; simp only [add_apply,
      smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, Complex.one_re,
      Complex.one_im, smul_eq_mul, mul_one, mul_zero, add_zero]
    rw [← intervalIntegral.integral_of_le zero_le_one]
    have heq_d : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        dx (fun z => F (z, t)) w = a₁ ((t : ℂ) * w) + t * (w.re * dx a₁ ((t : ℂ) * w) + w.im * dy a₁ ((t : ℂ) * w)) := fun t ht => by
      have htm : t ∈ Set.Icc (0 : ℝ) 1 := by rwa [Set.uIcc_of_le zero_le_one] at ht
      have h1d : HasDerivAt (fun s : ℝ => a₁ ((t : ℂ) * (w + (s : ℂ)))) (t * dx a₁ ((t : ℂ) * w)) 0 :=
        hasDerivAt_scale_x h1 w t
      have h2d : HasDerivAt (fun s : ℝ => a₂ ((t : ℂ) * (w + (s : ℂ)))) (t * dx a₂ ((t : ℂ) * w)) 0 :=
        hasDerivAt_scale_x h2 w t
      have hre : HasDerivAt (fun s : ℝ => (w + (s : ℂ)).re) 1 0 := by
        have : (fun s : ℝ => (w + (s : ℂ)).re) = fun s => w.re + s := funext fun s => by simp
        rw [this]; simpa using (hasDerivAt_id (0 : ℝ)).const_add w.re
      have him : HasDerivAt (fun s : ℝ => (w + (s : ℂ)).im) 0 0 := by
        have : (fun s : ℝ => (w + (s : ℂ)).im) = fun _ => w.im := funext fun s => by simp
        rw [this]; exact hasDerivAt_const 0 w.im
      have hsum := ((h1d.mul hre).add (h2d.mul him)).deriv
      change dx (fun z => F (z, t)) w = _ at hsum
      rw [hsum]; simp only [Complex.ofReal_zero, add_zero, mul_one, mul_zero]
      rw [hcurl _ (hmem_seg w hw t htm)]; ring
    rw [intervalIntegral.integral_congr heq_d]
    have hc : Continuous (fun t : ℝ => a₁ ((t : ℂ) * w) + t * (w.re * dx a₁ ((t : ℂ) * w) + w.im * dy a₁ ((t : ℂ) * w))) :=
      (h1.continuous.comp (Complex.continuous_ofReal.mul continuous_const)).add
        (continuous_id.mul ((continuous_const.mul ((contDiff_dx h1).continuous.comp (Complex.continuous_ofReal.mul continuous_const))).add
          (continuous_const.mul ((contDiff_dy h1).continuous.comp (Complex.continuous_ofReal.mul continuous_const)))))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd_t a₁ h1 w t) (hc.intervalIntegrable _ _)]
    simp
  · have hfd := hasFDerivAt_param_Ioc hF_cd w
    rw [dy_eq_fderiv hfd.differentiableAt, hfd.fderiv]; simp only [add_apply,
      smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, Complex.I_re,
      Complex.I_im, smul_eq_mul, mul_one, mul_zero, zero_add]
    rw [← intervalIntegral.integral_of_le zero_le_one]
    have heq_d : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        dy (fun z => F (z, t)) w = a₂ ((t : ℂ) * w) + t * (w.re * dx a₂ ((t : ℂ) * w) + w.im * dy a₂ ((t : ℂ) * w)) := fun t ht => by
      have htm : t ∈ Set.Icc (0 : ℝ) 1 := by rwa [Set.uIcc_of_le zero_le_one] at ht
      have h1d : HasDerivAt (fun s : ℝ => a₁ ((t : ℂ) * (w + Complex.I * (s : ℂ)))) (t * dy a₁ ((t : ℂ) * w)) 0 :=
        hasDerivAt_scale_y h1 w t
      have h2d : HasDerivAt (fun s : ℝ => a₂ ((t : ℂ) * (w + Complex.I * (s : ℂ)))) (t * dy a₂ ((t : ℂ) * w)) 0 :=
        hasDerivAt_scale_y h2 w t
      have hre : HasDerivAt (fun s : ℝ => (w + Complex.I * (s : ℂ)).re) 0 0 := by
        have : (fun s : ℝ => (w + Complex.I * (s : ℂ)).re) = fun _ => w.re := funext fun s => by simp
        rw [this]; exact hasDerivAt_const 0 w.re
      have him : HasDerivAt (fun s : ℝ => (w + Complex.I * (s : ℂ)).im) 1 0 := by
        have : (fun s : ℝ => (w + Complex.I * (s : ℂ)).im) = fun s => w.im + s := funext fun s => by simp
        rw [this]; simpa using (hasDerivAt_id (0 : ℝ)).const_add w.im
      have hsum := ((h1d.mul hre).add (h2d.mul him)).deriv
      change dy (fun z => F (z, t)) w = _ at hsum
      rw [hsum]; simp only [Complex.ofReal_zero, mul_zero, add_zero, mul_one, zero_add]
      rw [← hcurl _ (hmem_seg w hw t htm)]; ring
    rw [intervalIntegral.integral_congr heq_d]
    have hc : Continuous (fun t : ℝ => a₂ ((t : ℂ) * w) + t * (w.re * dx a₂ ((t : ℂ) * w) + w.im * dy a₂ ((t : ℂ) * w))) :=
      (h2.continuous.comp (Complex.continuous_ofReal.mul continuous_const)).add
        (continuous_id.mul ((continuous_const.mul ((contDiff_dx h2).continuous.comp (Complex.continuous_ofReal.mul continuous_const))).add
          (continuous_const.mul ((contDiff_dy h2).continuous.comp (Complex.continuous_ofReal.mul continuous_const)))))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd_t a₂ h2 w t) (hc.intervalIntegrable _ _)]
    simp

/-- Key `H²` bound: for `f ∈ C_c^∞(ℂ)`, `∫ (|D² f|²)` equals `∫ (Δ f)²`. -/
lemma int_hess_bound {f : ℂ → ℝ} (hf : ContDiff ℝ smTop f) (hcs : HasCompactSupport f) :
    ∫ w : ℂ, dx (dx f) w ^ 2 ≤ ∫ w : ℂ, (dx (dx f) w + dy (dy f) w) ^ 2 ∧
    ∫ w : ℂ, dx (dy f) w ^ 2 ≤ ∫ w : ℂ, (dx (dx f) w + dy (dy f) w) ^ 2 ∧
    ∫ w : ℂ, dy (dy f) w ^ 2 ≤ ∫ w : ℂ, (dx (dx f) w + dy (dy f) w) ^ 2 := by
  have heq := integral_hess_sq_eq_lap_sq hf hcs
  have hI_xx : Integrable (fun w => dx (dx f) w ^ 2) :=
    ((continuous_pow 2).comp (contDiff_dx (contDiff_dx hf)).continuous).integrable_of_hasCompactSupport
      ((hasCompactSupport_dx (hasCompactSupport_dx hcs)).comp_left (zero_pow (by norm_num)))
  have hI_xy : Integrable (fun w => dx (dy f) w ^ 2) :=
    ((continuous_pow 2).comp (contDiff_dx (contDiff_dy hf)).continuous).integrable_of_hasCompactSupport
      ((hasCompactSupport_dx (hasCompactSupport_dy hcs)).comp_left (zero_pow (by norm_num)))
  have hI_yy : Integrable (fun w => dy (dy f) w ^ 2) :=
    ((continuous_pow 2).comp (contDiff_dy (contDiff_dy hf)).continuous).integrable_of_hasCompactSupport
      ((hasCompactSupport_dy (hasCompactSupport_dy hcs)).comp_left (zero_pow (by norm_num)))
  have hnn_xx : 0 ≤ ∫ w, dx (dx f) w ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hnn_xy : 0 ≤ ∫ w, dx (dy f) w ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hnn_yy : 0 ≤ ∫ w, dy (dy f) w ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hsplit : ∫ w : ℂ, (dx (dx f) w ^ 2 + 2 * dx (dy f) w ^ 2 + dy (dy f) w ^ 2) =
      (∫ w, dx (dx f) w ^ 2) + 2 * (∫ w, dx (dy f) w ^ 2) + ∫ w, dy (dy f) w ^ 2 := by
    have h1 := integral_add (μ := volume) (hI_xx.add (hI_xy.const_mul 2)) hI_yy
    have h2 := integral_add (μ := volume) hI_xx (hI_xy.const_mul 2)
    have h3 := integral_const_mul (μ := volume) (2 : ℝ) (fun w => dx (dy f) w ^ 2)
    dsimp only [Pi.add_apply] at h1; linarith only [h1, h2, h3]
  rw [hsplit] at heq
  exact ⟨by linarith only [heq, hnn_xy, hnn_yy], by linarith only [heq, hnn_xx, hnn_xy, hnn_yy],
    by linarith only [heq, hnn_xx, hnn_xy]⟩

/-- Elementary `L²` pointwise Laplacian identity: `Δ(η f) = η Δf + 2 (η_x f_x + η_y f_y) + f Δη`. -/
lemma lap_mul {η f : ℂ → ℝ} (hη : ContDiff ℝ smTop η) (hf : ContDiff ℝ smTop f) (w : ℂ) :
    dx (dx (fun z => η z * f z)) w + dy (dy (fun z => η z * f z)) w =
      η w * (dx (dx f) w + dy (dy f) w) +
      2 * (dx η w * dx f w + dy η w * dy f w) +
      (dx (dx η) w + dy (dy η) w) * f w := by
  have h1 : dx (fun z => η z * f z) = fun z => dx η z * f z + η z * dx f z :=
    funext fun z => EL.dx_mul hη hf z
  have h2 : dy (fun z => η z * f z) = fun z => dy η z * f z + η z * dy f z :=
    funext fun z => EL.dy_mul hη hf z
  have hdx_a : dx (fun z => dx η z * f z + η z * dx f z) w =
      dx (fun z => dx η z * f z) w + dx (fun z => η z * dx f z) w := by
    have hd1 : DifferentiableAt ℝ (fun z => dx η z * f z) w := ((contDiff_dx hη).mul hf).differentiable smTop_ne_zero w
    have hd2 : DifferentiableAt ℝ (fun z => η z * dx f z) w := (hη.mul (contDiff_dx hf)).differentiable smTop_ne_zero w
    dsimp [dx]
    exact ((hasDerivAt_x_comp hd1).add (hasDerivAt_x_comp hd2)).deriv.trans (by rw [← dx_eq_fderiv hd1, ← dx_eq_fderiv hd2]; rfl)
  have hdy_a : dy (fun z => dy η z * f z + η z * dy f z) w =
      dy (fun z => dy η z * f z) w + dy (fun z => η z * dy f z) w := by
    have hd1 : DifferentiableAt ℝ (fun z => dy η z * f z) w := ((contDiff_dy hη).mul hf).differentiable smTop_ne_zero w
    have hd2 : DifferentiableAt ℝ (fun z => η z * dy f z) w := (hη.mul (contDiff_dy hf)).differentiable smTop_ne_zero w
    dsimp [dy]
    exact ((hasDerivAt_y_comp hd1).add (hasDerivAt_y_comp hd2)).deriv.trans (by rw [← dy_eq_fderiv hd1, ← dy_eq_fderiv hd2]; rfl)
  rw [h1, h2, hdx_a, hdy_a,
      EL.dx_mul (contDiff_dx hη) hf w, EL.dx_mul hη (contDiff_dx hf) w,
      EL.dy_mul (contDiff_dy hη) hf w, EL.dy_mul hη (contDiff_dy hf) w]
  ring

/-- Local `H²` bound from `L²` bounds on `f`, `∇ f`, and `Δ f` on `closedBall 0 r₂`! -/
lemma local_H2_bound {r₁ r₂ : ℝ} (h1 : 0 < r₁) (h12 : r₁ < r₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℂ → ℝ, ContDiff ℝ smTop f →
      (∫ w in Metric.closedBall (0 : ℂ) r₁, (dx (dx f) w ^ 2 + dx (dy f) w ^ 2 + dy (dy f) w ^ 2)) ≤
      C * (∫ w in Metric.closedBall (0 : ℂ) r₂,
        (f w ^ 2 + dx f w ^ 2 + dy f w ^ 2 + (dx (dx f) w + dy (dy f) w) ^ 2)) := by
  obtain ⟨M, hM_pos, hM⟩ := exists_radCut_bounds h1.le h12
  let η : ℂ → ℝ := radCut r₁ r₂
  have hη_cd : ContDiff ℝ smTop η := contDiff_radCut r₁ r₂
  have hη_cs : HasCompactSupport η := hasCompactSupport_radCut h1.le h12
  have hη_ts : tsupport η ⊆ Metric.closedBall (0 : ℂ) r₂ := tsupport_radCut_subset h1.le h12
  refine ⟨48 * max 1 (M ^ 2), by positivity, fun f hf => ?_⟩
  let g : ℂ → ℝ := fun w => η w * f w
  have hg_cd : ContDiff ℝ smTop g := hη_cd.mul hf
  have hg_cs : HasCompactSupport g := hη_cs.mul_right
  obtain ⟨hxx, hxy, hyy⟩ := int_hess_bound hg_cd hg_cs
  have hlap_eq : ∫ w : ℂ, (dx (dx g) w + dy (dy g) w) ^ 2 =
      ∫ w in Metric.closedBall (0 : ℂ) r₂, (dx (dx g) w + dy (dy g) w) ^ 2 := by
    symm; refine setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => ?_
    have hev : g =ᶠ[𝓝 w] 0 := notMem_tsupport_iff_eventuallyEq.mp fun hm => hw (hη_ts (tsupport_mul_sub_left η f hm))
    have hx : dx g =ᶠ[𝓝 w] 0 := (eventually_eventually_nhds.mpr hev).mono fun z hz => dx_zero_of_ev_zero hz
    have hy : dy g =ᶠ[𝓝 w] 0 := (eventually_eventually_nhds.mpr hev).mono fun z hz => dy_zero_of_ev_zero hz
    simp [dx_zero_of_ev_zero hx, dy_zero_of_ev_zero hy]
  have hpt : ∀ w : ℂ, (dx (dx g) w + dy (dy g) w) ^ 2 ≤
      16 * max 1 (M ^ 2) * (f w ^ 2 + dx f w ^ 2 + dy f w ^ 2 + (dx (dx f) w + dy (dy f) w) ^ 2) := fun w => by
    rw [lap_mul hη_cd hf w]
    have hm_η : 0 ≤ η w ∧ η w ≤ 1 := radCut_mem_Icc r₁ r₂ w
    obtain ⟨h1', h2', h3', _, h5'⟩ := hM w
    have hη2 : η w ^ 2 ≤ max 1 (M ^ 2) := (by nlinarith only [hm_η.1, hm_η.2] : η w ^ 2 ≤ 1).trans (le_max_left _ _)
    have hdx2 : dx η w ^ 2 ≤ max 1 (M ^ 2) := (by nlinarith only [h1', abs_le.mp h1'] : dx η w ^ 2 ≤ M ^ 2).trans (le_max_right _ _)
    have hdy2 : dy η w ^ 2 ≤ max 1 (M ^ 2) := (by nlinarith only [h2', abs_le.mp h2'] : dy η w ^ 2 ≤ M ^ 2).trans (le_max_right _ _)
    have hlapη2 : (dx (dx η) w + dy (dy η) w) ^ 2 ≤ 4 * max 1 (M ^ 2) := by
      have hsq : (dx (dx η) w + dy (dy η) w) ^ 2 ≤ 2 * (dx (dx η) w ^ 2 + dy (dy η) w ^ 2) := by
        nlinarith only [sq_nonneg (dx (dx η) w - dy (dy η) w)]
      have ha : dx (dx η) w ^ 2 ≤ M ^ 2 := by nlinarith only [h3', abs_le.mp h3']
      have hb : dy (dy η) w ^ 2 ≤ M ^ 2 := by nlinarith only [h5', abs_le.mp h5']
      nlinarith only [hsq, ha, hb, le_max_right (1 : ℝ) (M ^ 2)]
    have hcs4 : ∀ a b c d : ℝ, (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := fun a b c d => by
      nlinarith only [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
        sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]
    have h0 := hcs4 (η w * (dx (dx f) w + dy (dy f) w)) (2 * dx η w * dx f w) (2 * dy η w * dy f w) ((dx (dx η) w + dy (dy η) w) * f w)
    have hr : η w * (dx (dx f) w + dy (dy f) w) + 2 * (dx η w * dx f w + dy η w * dy f w) + (dx (dx η) w + dy (dy η) w) * f w =
        η w * (dx (dx f) w + dy (dy f) w) + 2 * dx η w * dx f w + 2 * dy η w * dy f w + (dx (dx η) w + dy (dy η) w) * f w := by ring
    rw [hr]
    have h1m : (η w * (dx (dx f) w + dy (dy f) w)) ^ 2 ≤ max 1 (M ^ 2) * (dx (dx f) w + dy (dy f) w) ^ 2 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right hη2 (sq_nonneg _)
    have h2m : (2 * dx η w * dx f w) ^ 2 ≤ 4 * max 1 (M ^ 2) * dx f w ^ 2 := by
      rw [show (2 * dx η w * dx f w) ^ 2 = 4 * dx η w ^ 2 * dx f w ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right (by linarith only [hdx2]) (sq_nonneg _)
    have h3m : (2 * dy η w * dy f w) ^ 2 ≤ 4 * max 1 (M ^ 2) * dy f w ^ 2 := by
      rw [show (2 * dy η w * dy f w) ^ 2 = 4 * dy η w ^ 2 * dy f w ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right (by linarith only [hdy2]) (sq_nonneg _)
    have h4m : ((dx (dx η) w + dy (dy η) w) * f w) ^ 2 ≤ 4 * max 1 (M ^ 2) * f w ^ 2 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right hlapη2 (sq_nonneg _)
    have hmax_p : 0 ≤ max 1 (M ^ 2) := by positivity
    nlinarith only [h0, h1m, h2m, h3m, h4m, hmax_p, sq_nonneg (dx (dx f) w + dy (dy f) w),
      sq_nonneg (dx f w), sq_nonneg (dy f w), sq_nonneg (f w)]
  have hI_g_lap : IntegrableOn (fun w => (dx (dx g) w + dy (dy g) w) ^ 2) (Metric.closedBall (0 : ℂ) r₂) :=
    ((continuous_pow 2).comp ((contDiff_dx (contDiff_dx hg_cd)).continuous.add (contDiff_dy (contDiff_dy hg_cd)).continuous)).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : ℂ) r₂)
  have hI_rhs : IntegrableOn (fun w => f w ^ 2 + dx f w ^ 2 + dy f w ^ 2 + (dx (dx f) w + dy (dy f) w) ^ 2) (Metric.closedBall (0 : ℂ) r₂) :=
    ((((continuous_pow 2).comp hf.continuous).add ((continuous_pow 2).comp (contDiff_dx hf).continuous)).add
      ((continuous_pow 2).comp (contDiff_dy hf).continuous) |>.add
      ((continuous_pow 2).comp ((contDiff_dx (contDiff_dx hf)).continuous.add (contDiff_dy (contDiff_dy hf)).continuous))).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : ℂ) r₂)
  have hlap_bd : ∫ w : ℂ, (dx (dx g) w + dy (dy g) w) ^ 2 ≤
      16 * max 1 (M ^ 2) * ∫ w in Metric.closedBall (0 : ℂ) r₂,
        (f w ^ 2 + dx f w ^ 2 + dy f w ^ 2 + (dx (dx f) w + dy (dy f) w) ^ 2) := by
    rw [hlap_eq, ← integral_const_mul]
    exact setIntegral_mono_on hI_g_lap (hI_rhs.const_mul _) measurableSet_closedBall fun w _ => hpt w
  have heq_on : ∀ w ∈ Metric.ball (0 : ℂ) r₁,
      dx (dx f) w = dx (dx g) w ∧ dx (dy f) w = dx (dy g) w ∧ dy (dy f) w = dy (dy g) w := fun w hw => by
    have hlin_x : ∀ z : ℂ, Tendsto (fun t : ℝ => z + (t : ℂ)) (𝓝 0) (𝓝 z) := fun z => by
      have h : ContinuousAt (fun t : ℝ => z + (t : ℂ)) 0 := (continuous_const.add Complex.continuous_ofReal).continuousAt
      simpa only [Complex.ofReal_zero, add_zero] using h.tendsto
    have hlin_y : ∀ z : ℂ, Tendsto (fun t : ℝ => z + Complex.I * (t : ℂ)) (𝓝 0) (𝓝 z) := fun z => by
      have h : ContinuousAt (fun t : ℝ => z + Complex.I * (t : ℂ)) 0 :=
        (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousAt
      simpa only [Complex.ofReal_zero, mul_zero, add_zero] using h.tendsto
    have hev : f =ᶠ[𝓝 w] g := Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hw) fun z hz => by
      dsimp [g, η]; rw [radCut_one_of_le h1.le h12 (by simpa [Metric.mem_ball] using hz : ‖z‖ < r₁).le, one_mul]
    have hx : dx f =ᶠ[𝓝 w] dx g := (eventually_eventually_nhds.mpr hev).mono fun z hz => by
      dsimp [dx]; exact Filter.EventuallyEq.deriv_eq (Filter.EventuallyEq.comp_tendsto hz (hlin_x z))
    have hy : dy f =ᶠ[𝓝 w] dy g := (eventually_eventually_nhds.mpr hev).mono fun z hz => by
      dsimp [dy]; exact Filter.EventuallyEq.deriv_eq (Filter.EventuallyEq.comp_tendsto hz (hlin_y z))
    have hderiv_eq : ∀ {u v : ℂ → ℝ}, u =ᶠ[𝓝 w] v → dx u w = dx v w ∧ dy u w = dy v w := fun h =>
      ⟨by dsimp [dx]; exact Filter.EventuallyEq.deriv_eq (Filter.EventuallyEq.comp_tendsto h (hlin_x w)),
       by dsimp [dy]; exact Filter.EventuallyEq.deriv_eq (Filter.EventuallyEq.comp_tendsto h (hlin_y w))⟩
    exact ⟨(hderiv_eq hx).1, (hderiv_eq hy).1, (hderiv_eq hy).2⟩
  have hae_ball : (Metric.closedBall (0 : ℂ) r₁ : Set ℂ) =ᵐ[volume] Metric.ball (0 : ℂ) r₁ := by
    rw [ae_eq_set]
    exact ⟨by
      have : Metric.closedBall (0 : ℂ) r₁ \ Metric.ball (0 : ℂ) r₁ = Metric.sphere (0 : ℂ) r₁ := by
        ext w; simp only [Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, Metric.mem_sphere, not_lt]
        exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩
      rw [this]; exact MeasureTheory.Measure.addHaar_sphere volume (0 : ℂ) r₁,
      by rw [Set.sdiff_eq_empty.mpr Metric.ball_subset_closedBall, measure_empty]⟩
  have hsum_le : ∫ w in Metric.closedBall (0 : ℂ) r₁, (dx (dx f) w ^ 2 + dx (dy f) w ^ 2 + dy (dy f) w ^ 2) ≤
      (∫ w, dx (dx g) w ^ 2) + (∫ w, dx (dy g) w ^ 2) + (∫ w, dy (dy g) w ^ 2) := by
    rw [setIntegral_congr_set hae_ball,
        setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun w hw => by
          obtain ⟨a, b, c⟩ := heq_on w hw; rw [a, b, c]]
    have hI1 : Integrable (fun w => dx (dx g) w ^ 2) :=
      ((continuous_pow 2).comp (contDiff_dx (contDiff_dx hg_cd)).continuous).integrable_of_hasCompactSupport
        ((hasCompactSupport_dx (hasCompactSupport_dx hg_cs)).comp_left (zero_pow (by norm_num)))
    have hI2 : Integrable (fun w => dx (dy g) w ^ 2) :=
      ((continuous_pow 2).comp (contDiff_dx (contDiff_dy hg_cd)).continuous).integrable_of_hasCompactSupport
        ((hasCompactSupport_dx (hasCompactSupport_dy hg_cs)).comp_left (zero_pow (by norm_num)))
    have hI3 : Integrable (fun w => dy (dy g) w ^ 2) :=
      ((continuous_pow 2).comp (contDiff_dy (contDiff_dy hg_cd)).continuous).integrable_of_hasCompactSupport
        ((hasCompactSupport_dy (hasCompactSupport_dy hg_cs)).comp_left (zero_pow (by norm_num)))
    have hI12 : Integrable (fun w => dx (dx g) w ^ 2 + dx (dy g) w ^ 2) := hI1.add hI2
    have hI123 : Integrable (fun w => dx (dx g) w ^ 2 + dx (dy g) w ^ 2 + dy (dy g) w ^ 2) := hI12.add hI3
    have hle1 : ∫ w in Metric.ball (0 : ℂ) r₁, (dx (dx g) w ^ 2 + dx (dy g) w ^ 2 + dy (dy g) w ^ 2) ≤
        ∫ w : ℂ, (dx (dx g) w ^ 2 + dx (dy g) w ^ 2 + dy (dy g) w ^ 2) :=
      setIntegral_le_integral hI123 (Filter.Eventually.of_forall fun _ => by positivity)
    have ha2 : ∫ w : ℂ, (dx (dx g) w ^ 2 + dx (dy g) w ^ 2 + dy (dy g) w ^ 2) =
        (∫ w : ℂ, (dx (dx g) w ^ 2 + dx (dy g) w ^ 2)) + ∫ w : ℂ, dy (dy g) w ^ 2 := integral_add hI12 hI3
    have ha1 : ∫ w : ℂ, (dx (dx g) w ^ 2 + dx (dy g) w ^ 2) =
        (∫ w : ℂ, dx (dx g) w ^ 2) + ∫ w : ℂ, dx (dy g) w ^ 2 := integral_add hI1 hI2
    linarith only [hle1, ha1, ha2]
  linarith only [hsum_le, hxx, hxy, hyy, hlap_bd]

/-- Local `H¹` div-curl bound from `L²` bounds on `u, v, curl(u,v), div(u,v)` on `closedBall 0 r₂`! -/
lemma local_divcurl_bound {r₁ r₂ : ℝ} (h1 : 0 < r₁) (h12 : r₁ < r₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ u v : ℂ → ℝ, ContDiff ℝ smTop u → ContDiff ℝ smTop v →
      (∫ w in Metric.closedBall (0 : ℂ) r₁, (dx u w ^ 2 + dy u w ^ 2 + dx v w ^ 2 + dy v w ^ 2)) ≤
      C * (∫ w in Metric.closedBall (0 : ℂ) r₂,
        (u w ^ 2 + v w ^ 2 + (dx v w - dy u w) ^ 2 + (dx u w + dy v w) ^ 2)) := by
  obtain ⟨M, _, hM⟩ := exists_radCut_bounds h1.le h12
  let η : ℂ → ℝ := radCut r₁ r₂
  have hη_cd : ContDiff ℝ smTop η := contDiff_radCut r₁ r₂
  have hη_cs : HasCompactSupport η := hasCompactSupport_radCut h1.le h12
  have hη_ts : tsupport η ⊆ Metric.closedBall (0 : ℂ) r₂ := tsupport_radCut_subset h1.le h12
  refine ⟨8 * max 1 (M ^ 2), by positivity, fun u v hu hv => ?_⟩
  let u' : ℂ → ℝ := fun w => η w * u w
  let v' : ℂ → ℝ := fun w => η w * v w
  have hu' : ContDiff ℝ smTop u' := hη_cd.mul hu
  have hv' : ContDiff ℝ smTop v' := hη_cd.mul hv
  have hsu' : HasCompactSupport u' := hη_cs.mul_right
  have hsv' : HasCompactSupport v' := hη_cs.mul_right
  have hid := integral_grad_sq_eq_curl_sq_add_div_sq hu' hv' hsu' hsv'
  have hsupp_eq : ∫ w : ℂ, ((dx v' w - dy u' w) ^ 2 + (dx u' w + dy v' w) ^ 2) =
      ∫ w in Metric.closedBall (0 : ℂ) r₂, ((dx v' w - dy u' w) ^ 2 + (dx u' w + dy v' w) ^ 2) := by
    symm; refine setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => ?_
    have hevu : u' =ᶠ[𝓝 w] 0 := notMem_tsupport_iff_eventuallyEq.mp fun hm => hw (hη_ts (tsupport_mul_sub_left η u hm))
    have hevv : v' =ᶠ[𝓝 w] 0 := notMem_tsupport_iff_eventuallyEq.mp fun hm => hw (hη_ts (tsupport_mul_sub_left η v hm))
    simp [dx_zero_of_ev_zero hevu, dy_zero_of_ev_zero hevu, dx_zero_of_ev_zero hevv, dy_zero_of_ev_zero hevv]
  have hpt : ∀ w : ℂ, (dx v' w - dy u' w) ^ 2 + (dx u' w + dy v' w) ^ 2 ≤
      8 * max 1 (M ^ 2) * (u w ^ 2 + v w ^ 2 + (dx v w - dy u w) ^ 2 + (dx u w + dy v w) ^ 2) := fun w => by
    have h1' := EL.dx_mul hη_cd hv w; have h2' := EL.dy_mul hη_cd hu w
    have h3' := EL.dx_mul hη_cd hu w; have h4' := EL.dy_mul hη_cd hv w
    have hcurl_w : dx v' w - dy u' w = η w * (dx v w - dy u w) + (dx η w * v w - dy η w * u w) := by
      dsimp [u', v']; linarith only [h1', h2']
    have hdiv_w : dx u' w + dy v' w = η w * (dx u w + dy v w) + (dx η w * u w + dy η w * v w) := by
      dsimp [u', v']; linarith only [h3', h4']
    have hm_η := radCut_mem_Icc r₁ r₂ w
    obtain ⟨hdx_b, hdy_b, _, _, _⟩ := hM w
    have hη2 : η w ^ 2 ≤ max 1 (M ^ 2) := (by nlinarith only [hm_η.1, hm_η.2] : η w ^ 2 ≤ 1).trans (le_max_left _ _)
    have hdx2 : dx η w ^ 2 ≤ max 1 (M ^ 2) := (by nlinarith only [hdx_b, abs_le.mp hdx_b] : dx η w ^ 2 ≤ M ^ 2).trans (le_max_right _ _)
    have hdy2 : dy η w ^ 2 ≤ max 1 (M ^ 2) := (by nlinarith only [hdy_b, abs_le.mp hdy_b] : dy η w ^ 2 ≤ M ^ 2).trans (le_max_right _ _)
    rw [hcurl_w, hdiv_w]
    have ha : (η w * (dx v w - dy u w) + (dx η w * v w - dy η w * u w)) ^ 2 ≤
        2 * (η w ^ 2 * (dx v w - dy u w) ^ 2) + 4 * (dx η w ^ 2 * v w ^ 2 + dy η w ^ 2 * u w ^ 2) := by
      nlinarith only [sq_nonneg (η w * (dx v w - dy u w) - (dx η w * v w - dy η w * u w)),
        sq_nonneg (dx η w * v w + dy η w * u w)]
    have hb : (η w * (dx u w + dy v w) + (dx η w * u w + dy η w * v w)) ^ 2 ≤
        2 * (η w ^ 2 * (dx u w + dy v w) ^ 2) + 4 * (dx η w ^ 2 * u w ^ 2 + dy η w ^ 2 * v w ^ 2) := by
      nlinarith only [sq_nonneg (η w * (dx u w + dy v w) - (dx η w * u w + dy η w * v w)),
        sq_nonneg (dx η w * u w - dy η w * v w)]
    nlinarith only [ha, hb, hη2, hdx2, hdy2, sq_nonneg (u w), sq_nonneg (v w),
      sq_nonneg (dx v w - dy u w), sq_nonneg (dx u w + dy v w), le_max_left (1 : ℝ) (M ^ 2)]
  have hI_l : IntegrableOn (fun w => (dx v' w - dy u' w) ^ 2 + (dx u' w + dy v' w) ^ 2) (Metric.closedBall (0 : ℂ) r₂) :=
    (((continuous_pow 2).comp ((contDiff_dx hv').continuous.sub (contDiff_dy hu').continuous)).add
     ((continuous_pow 2).comp ((contDiff_dx hu').continuous.add (contDiff_dy hv').continuous))).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : ℂ) r₂)
  have hI_r : IntegrableOn (fun w => u w ^ 2 + v w ^ 2 + (dx v w - dy u w) ^ 2 + (dx u w + dy v w) ^ 2) (Metric.closedBall (0 : ℂ) r₂) :=
    ((((continuous_pow 2).comp hu.continuous).add ((continuous_pow 2).comp hv.continuous)).add
     ((continuous_pow 2).comp ((contDiff_dx hv).continuous.sub (contDiff_dy hu).continuous)) |>.add
     ((continuous_pow 2).comp ((contDiff_dx hu).continuous.add (contDiff_dy hv).continuous))).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : ℂ) r₂)
  have hae_ball : (Metric.closedBall (0 : ℂ) r₁ : Set ℂ) =ᵐ[volume] Metric.ball (0 : ℂ) r₁ := by
    rw [ae_eq_set]
    exact ⟨by
      have : Metric.closedBall (0 : ℂ) r₁ \ Metric.ball (0 : ℂ) r₁ = Metric.sphere (0 : ℂ) r₁ := by
        ext w; simp only [Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, Metric.mem_sphere, not_lt]
        exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩
      rw [this]; exact MeasureTheory.Measure.addHaar_sphere volume (0 : ℂ) r₁,
      by rw [Set.sdiff_eq_empty.mpr Metric.ball_subset_closedBall, measure_empty]⟩
  have hsub_le : ∫ w in Metric.closedBall (0 : ℂ) r₁, (dx u w ^ 2 + dy u w ^ 2 + dx v w ^ 2 + dy v w ^ 2) ≤
      ∫ w : ℂ, (dx u' w ^ 2 + dy u' w ^ 2 + dx v' w ^ 2 + dy v' w ^ 2) := by
    have hlin_x : ∀ z : ℂ, Tendsto (fun t : ℝ => z + (t : ℂ)) (𝓝 0) (𝓝 z) := fun z => by
      have h : ContinuousAt (fun t : ℝ => z + (t : ℂ)) 0 := (continuous_const.add Complex.continuous_ofReal).continuousAt
      simpa only [Complex.ofReal_zero, add_zero] using h.tendsto
    have hlin_y : ∀ z : ℂ, Tendsto (fun t : ℝ => z + Complex.I * (t : ℂ)) (𝓝 0) (𝓝 z) := fun z => by
      have h : ContinuousAt (fun t : ℝ => z + Complex.I * (t : ℂ)) 0 :=
        (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousAt
      simpa only [Complex.ofReal_zero, mul_zero, add_zero] using h.tendsto
    rw [setIntegral_congr_set hae_ball, setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun w hw => by
      have hderiv : ∀ {f : ℂ → ℝ}, dx f w = dx (fun z => η z * f z) w ∧ dy f w = dy (fun z => η z * f z) w := fun {f} => by
        have hev : f =ᶠ[𝓝 w] fun z => η z * f z := Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hw) fun z hz => by
          dsimp [η]; rw [radCut_one_of_le h1.le h12 (by simpa [Metric.mem_ball] using hz : ‖z‖ < r₁).le, one_mul]
        exact ⟨by dsimp [dx]; exact Filter.EventuallyEq.deriv_eq (Filter.EventuallyEq.comp_tendsto hev (hlin_x w)),
               by dsimp [dy]; exact Filter.EventuallyEq.deriv_eq (Filter.EventuallyEq.comp_tendsto hev (hlin_y w))⟩
      rw [(hderiv (f := u)).1, (hderiv (f := u)).2, (hderiv (f := v)).1, (hderiv (f := v)).2]]
    have hi : Integrable (fun w => dx u' w ^ 2 + dy u' w ^ 2 + dx v' w ^ 2 + dy v' w ^ 2) :=
      (((((continuous_pow 2).comp (contDiff_dx hu').continuous).add ((continuous_pow 2).comp (contDiff_dy hu').continuous)).add
        ((continuous_pow 2).comp (contDiff_dx hv').continuous)).add ((continuous_pow 2).comp (contDiff_dy hv').continuous)).integrable_of_hasCompactSupport
        ((((hasCompactSupport_dx hsu').comp_left (zero_pow (by norm_num))).add ((hasCompactSupport_dy hsu').comp_left (zero_pow (by norm_num)))).add
         ((hasCompactSupport_dx hsv').comp_left (zero_pow (by norm_num))) |>.add ((hasCompactSupport_dy hsv').comp_left (zero_pow (by norm_num))))
    exact setIntegral_le_integral hi (Filter.Eventually.of_forall fun _ => by positivity)
  calc ∫ w in Metric.closedBall (0 : ℂ) r₁, (dx u w ^ 2 + dy u w ^ 2 + dx v w ^ 2 + dy v w ^ 2)
      ≤ ∫ w in Metric.closedBall (0 : ℂ) r₂, ((dx v' w - dy u' w) ^ 2 + (dx u' w + dy v' w) ^ 2) := by
        rw [← hsupp_eq, ← hid]; exact hsub_le
    _ ≤ ∫ w in Metric.closedBall (0 : ℂ) r₂, 8 * max 1 (M ^ 2) * (u w ^ 2 + v w ^ 2 + (dx v w - dy u w) ^ 2 + (dx u w + dy v w) ^ 2) :=
        setIntegral_mono_on hI_l (hI_r.const_mul _) measurableSet_closedBall fun w _ => hpt w
    _ = 8 * max 1 (M ^ 2) * ∫ w in Metric.closedBall (0 : ℂ) r₂, (u w ^ 2 + v w ^ 2 + (dx v w - dy u w) ^ 2 + (dx u w + dy v w) ^ 2) :=
        integral_const_mul _ _

end GeoMovingDisc

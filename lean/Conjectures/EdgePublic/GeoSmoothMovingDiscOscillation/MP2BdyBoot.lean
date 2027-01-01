import Mathlib
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.Defs
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.VortexInsert
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.MP2Sobolev
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.MP2Neumann

open MeasureTheory Filter Topology

namespace GeoMovingDisc

open GeoFreeBdy

/-- Partial derivatives on `ℝ × ℝ`. -/
noncomputable def pds (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun s => f (s, p.2)) p.1
noncomputable def pdt (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun t => f (p.1, t)) p.2
noncomputable def cpds (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ := deriv (fun s => f (s, p.2)) p.1
noncomputable def cpdt (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ := deriv (fun t => f (p.1, t)) p.2

lemma pds_cd {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ smTop f) : ContDiff ℝ smTop (pds f) := by
  have heq : pds f = fun p => fderiv ℝ f p (1, 0) := funext fun p =>
    ((hf.differentiable smTop_ne_zero p).hasFDerivAt.comp_hasDerivAt p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv
  rw [heq]
  have hsm : smTop + 1 = smTop := by
    change WithTop.some (⊤ : WithTop ℕ) + 1 = WithTop.some (⊤ : WithTop ℕ); rfl
  exact (hf.fderiv_right (by rw [hsm])).clm_apply contDiff_const

lemma pdt_cd {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ smTop f) : ContDiff ℝ smTop (pdt f) := by
  have heq : pdt f = fun p => fderiv ℝ f p (0, 1) := funext fun p =>
    ((hf.differentiable smTop_ne_zero p).hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv
  rw [heq]
  have hsm : smTop + 1 = smTop := by
    change WithTop.some (⊤ : WithTop ℕ) + 1 = WithTop.some (⊤ : WithTop ℕ); rfl
  exact (hf.fderiv_right (by rw [hsm])).clm_apply contDiff_const

lemma cpds_cd {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ smTop f) : ContDiff ℝ smTop (cpds f) := by
  have heq : cpds f = fun p => fderiv ℝ f p (1, 0) := funext fun p =>
    ((hf.differentiable smTop_ne_zero p).hasFDerivAt.comp_hasDerivAt p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv
  rw [heq]
  have hsm : smTop + 1 = smTop := by
    change WithTop.some (⊤ : WithTop ℕ) + 1 = WithTop.some (⊤ : WithTop ℕ); rfl
  exact (hf.fderiv_right (by rw [hsm])).clm_apply contDiff_const

lemma cpdt_cd {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ smTop f) : ContDiff ℝ smTop (cpdt f) := by
  have heq : cpdt f = fun p => fderiv ℝ f p (0, 1) := funext fun p =>
    ((hf.differentiable smTop_ne_zero p).hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv
  rw [heq]
  have hsm : smTop + 1 = smTop := by
    change WithTop.some (⊤ : WithTop ℕ) + 1 = WithTop.some (⊤ : WithTop ℕ); rfl
  exact (hf.fderiv_right (by rw [hsm])).clm_apply contDiff_const

lemma pds_pdt_comm {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ smTop f) (p : ℝ × ℝ) :
    pds (pdt f) p = pdt (pds f) p := by
  have h2 : (2 : WithTop ℕ∞) ≤ smTop := two_le_smTop
  have hsym := (hf.contDiffAt (x := p) |>.of_le h2).isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField])
  have hfd : ContDiff ℝ (1 : ℕ) (fderiv ℝ f) := hf.fderiv_right (le_trans (by norm_cast) h2)
  have h1 : pds (pdt f) p = fderiv ℝ (fderiv ℝ f) p (1, 0) (0, 1) := by
    have heq : pdt f = (⇑(ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))) ∘ fderiv ℝ f) :=
      funext fun q => ((hf.differentiable smTop_ne_zero q).hasFDerivAt.comp_hasDerivAt q.2
        ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))).deriv
    have hhd : HasDerivAt (fun s => pdt f (s, p.2)) (fderiv ℝ (pdt f) p (1, 0)) p.1 := by
      have h := ((pdt_cd hf).differentiable smTop_ne_zero p).hasFDerivAt.comp_hasDerivAt p.1
        ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
      simpa only [Function.comp_def, id_eq] using h
    dsimp only [pds]; rw [hhd.deriv, heq, ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp p
      (hfd.differentiable (by norm_cast) p).hasFDerivAt).fderiv]; rfl
  have h2' : pdt (pds f) p = fderiv ℝ (fderiv ℝ f) p (0, 1) (1, 0) := by
    have heq : pds f = (⇑(ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))) ∘ fderiv ℝ f) :=
      funext fun q => ((hf.differentiable smTop_ne_zero q).hasFDerivAt.comp_hasDerivAt q.1
        ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))).deriv
    have hhd : HasDerivAt (fun t => pds f (p.1, t)) (fderiv ℝ (pds f) p (0, 1)) p.2 := by
      have h := ((pds_cd hf).differentiable smTop_ne_zero p).hasFDerivAt.comp_hasDerivAt p.2
        ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
      simpa only [Function.comp_def, id_eq] using h
    dsimp only [pdt]; rw [hhd.deriv, heq, ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp p
      (hfd.differentiable (by norm_cast) p).hasFDerivAt).fderiv]; rfl
  rw [h1, h2']; exact hsym.eq (1, 0) (0, 1)

private lemma contDiff_deriv_smTop {f : ℝ → ℝ} (hf : ContDiff ℝ smTop f) :
    ContDiff ℝ smTop (deriv f) := by
  have hsm : smTop + 1 = smTop := by
    change WithTop.some (⊤ : WithTop ℕ) + 1 = WithTop.some (⊤ : WithTop ℕ); rfl
  have heq : deriv f = fun x => fderiv ℝ f x 1 := funext fun x =>
    ((hf.differentiable smTop_ne_zero x).hasFDerivAt.hasDerivAt.deriv)
  rw [heq]; exact (hf.fderiv_right (by rw [hsm])).clm_apply contDiff_const

private lemma exists_ramp_deriv2_bound :
    ∃ M₁ M₂ : ℝ, 0 < M₁ ∧ 0 < M₂ ∧ (∀ u, |deriv ramp u| ≤ M₁) ∧ (∀ u, |deriv (deriv ramp) u| ≤ M₂) := by
  obtain ⟨M₁, hM₁, h1⟩ := exists_ramp_deriv_bound
  have h1_cd : ContDiff ℝ smTop (deriv ramp) := contDiff_deriv_smTop contDiff_ramp
  have h2_cd : ContDiff ℝ smTop (deriv (deriv ramp)) := contDiff_deriv_smTop h1_cd
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.exists_bound_of_continuousOn h2_cd.continuous.continuousOn
  refine ⟨M₁, max 1 M₂, hM₁, by positivity, h1, fun u => ?_⟩
  by_cases hu0 : u < 0
  · have h0 : deriv ramp =ᶠ[𝓝 u] fun _ => 0 :=
      Filter.eventually_of_mem (Iio_mem_nhds hu0) fun v hv => by
        have hv0 : ramp =ᶠ[𝓝 v] fun _ => 0 :=
          Filter.eventually_of_mem (Iio_mem_nhds hv) fun x hx => ramp_zero_of_nonpos hx.le
        exact hv0.deriv_eq.trans (deriv_const v 0)
    rw [h0.deriv_eq, deriv_const, abs_zero]; positivity
  · by_cases hu1 : 1 < u
    · have h0 : deriv ramp =ᶠ[𝓝 u] fun _ => 0 :=
        Filter.eventually_of_mem (Ioi_mem_nhds hu1) fun v hv => by
          have hv' : 1 < v := hv
          have hv1 : ramp =ᶠ[𝓝 v] fun _ => 1 :=
            Filter.eventually_of_mem (Ioi_mem_nhds hv') fun x hx => ramp_one_of_ge_one (le_of_lt hx)
          exact hv1.deriv_eq.trans (deriv_const v 1)
      rw [h0.deriv_eq, deriv_const, abs_zero]; positivity
    · have hbd : |deriv (deriv ramp) u| ≤ M₂ := by
        simpa [Real.norm_eq_abs] using hM₂ u ⟨not_lt.mp hu0, not_lt.mp hu1⟩
      exact hbd.trans (le_max_right _ _)

private lemma bdy_dbl_add {a b d : ℝ} {f g : ℝ × ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    ∫ x in a..b, ∫ y in (0 : ℝ)..d, (f (x, y) + g (x, y)) =
      (∫ x in a..b, ∫ y in (0 : ℝ)..d, f (x, y)) + ∫ x in a..b, ∫ y in (0 : ℝ)..d, g (x, y) := by
  have hI : ∀ {h : ℝ × ℝ → ℝ}, Continuous h → IntervalIntegrable (fun x => ∫ y in (0 : ℝ)..d, h (x, y)) volume a b := by
    intro h hh
    have hc : Continuous (fun x => ∫ y in (0 : ℝ)..d, h (x, y)) := by
      rw [continuous_iff_continuousAt]; intro x₀
      obtain ⟨M, hM⟩ := ((isCompact_Icc (a := x₀ - 1) (b := x₀ + 1)).prod (isCompact_uIcc (a := (0 : ℝ)) (b := d))).exists_bound_of_continuousOn hh.continuousOn
      exact intervalIntegral.continuousAt_of_dominated_interval (μ := volume) (bound := fun _ => M)
        (Eventually.of_forall fun x => (hh.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (Filter.eventually_of_mem (Metric.ball_mem_nhds x₀ one_pos) fun x hx =>
          Eventually.of_forall fun y hy => hM (x, y) (by
            have hd' : |x - x₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hx
            exact ⟨⟨by linarith only [(abs_lt.mp hd').1], by linarith only [(abs_lt.mp hd').2]⟩, Set.uIoc_subset_uIcc hy⟩))
        intervalIntegrable_const
        (Eventually.of_forall fun y _ => (hh.comp (continuous_id.prodMk continuous_const)).continuousAt)
    exact hc.intervalIntegrable a b
  have hinner : ∀ x, ∫ y in (0 : ℝ)..d, (f (x, y) + g (x, y)) =
      (∫ y in (0 : ℝ)..d, f (x, y)) + ∫ y in (0 : ℝ)..d, g (x, y) := fun x =>
    intervalIntegral.integral_add (μ := volume)
      ((hf.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 d)
      ((hg.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 d)
  simp_rw [hinner]
  exact intervalIntegral.integral_add (μ := volume) (hI hf) (hI hg)

private lemma bdy_dbl_mono {a b d : ℝ} (hab : a ≤ b) (hd : 0 ≤ d) {f g : ℝ × ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hle : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc (0 : ℝ) d, f (x, y) ≤ g (x, y)) :
    ∫ x in a..b, ∫ y in (0 : ℝ)..d, f (x, y) ≤ ∫ x in a..b, ∫ y in (0 : ℝ)..d, g (x, y) := by
  have hI : ∀ {h : ℝ × ℝ → ℝ}, Continuous h →
      IntervalIntegrable (fun x => ∫ y in (0 : ℝ)..d, h (x, y)) volume a b := by
    intro h hh
    have hc : Continuous (fun x => ∫ y in (0 : ℝ)..d, h (x, y)) := by
      rw [continuous_iff_continuousAt]; intro x₀
      obtain ⟨M, hM⟩ := ((isCompact_Icc (a := x₀ - 1) (b := x₀ + 1)).prod (isCompact_Icc (a := (0 : ℝ)) (b := d))).exists_bound_of_continuousOn hh.continuousOn
      exact intervalIntegral.continuousAt_of_dominated_interval (μ := volume) (bound := fun _ => M)
        (Eventually.of_forall fun x => (hh.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (Filter.eventually_of_mem (Metric.ball_mem_nhds x₀ one_pos) fun x hx =>
          Eventually.of_forall fun y hy => hM (x, y) (by
            have hd' : |x - x₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hx
            rw [Set.uIoc_of_le hd] at hy
            exact ⟨⟨by linarith only [(abs_lt.mp hd').1], by linarith only [(abs_lt.mp hd').2]⟩, Set.Ioc_subset_Icc_self hy⟩))
        intervalIntegrable_const
        (Eventually.of_forall fun y _ => (hh.comp (continuous_id.prodMk continuous_const)).continuousAt)
    exact hc.intervalIntegrable a b
  exact intervalIntegral.integral_mono_on (μ := volume) hab (hI hf) (hI hg) fun x hx =>
    intervalIntegral.integral_mono_on (μ := volume) hd
      ((hf.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 d)
      ((hg.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 d)
      fun y hy => hle x hx y hy

private lemma bdy_dbl_cmul {a b d c : ℝ} {f : ℝ × ℝ → ℝ} :
    ∫ x in a..b, ∫ y in (0 : ℝ)..d, c * f (x, y) = c * ∫ x in a..b, ∫ y in (0 : ℝ)..d, f (x, y) := by
  simp_rw [intervalIntegral.integral_const_mul (μ := volume)]

private lemma hpt_bd_aux {a b d : ℝ} (hab : a ≤ b) (hd : 0 ≤ d)
    {γ wxx wyy : ℝ × ℝ → ℝ} (hγc : Continuous γ) (hxx_c : Continuous wxx) (hyy_c : Continuous wyy)
    (hγ : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc (0 : ℝ) d, |1 - γ (x, y) ^ 2| ≤ 1 / 4) :
    ∫ x in a..b, ∫ y in (0 : ℝ)..d, (wxx (x, y) + wyy (x, y)) ^ 2 ≤
      2 * (∫ x in a..b, ∫ y in (0 : ℝ)..d, (γ (x, y) ^ 2 * wxx (x, y) + wyy (x, y)) ^ 2) +
      (1 / 8) * (∫ x in a..b, ∫ y in (0 : ℝ)..d, wxx (x, y) ^ 2) := by
  let F_lhs : ℝ × ℝ → ℝ := fun p => (wxx p + wyy p) ^ 2
  let F_r1 : ℝ × ℝ → ℝ := fun p => 2 * (γ p ^ 2 * wxx p + wyy p) ^ 2
  let F_r2 : ℝ × ℝ → ℝ := fun p => (1 / 8) * wxx p ^ 2
  have hFl_c : Continuous F_lhs := (hxx_c.add hyy_c).pow 2
  have hFr1_c : Continuous F_r1 := (((hγc.pow 2).mul hxx_c).add hyy_c).pow 2 |>.const_mul 2
  have hFr2_c : Continuous F_r2 := (hxx_c.pow 2).const_mul (1 / 8)
  have h1 : 2 * (∫ x in a..b, ∫ y in (0 : ℝ)..d, (γ (x, y) ^ 2 * wxx (x, y) + wyy (x, y)) ^ 2) =
      ∫ x in a..b, ∫ y in (0 : ℝ)..d, F_r1 (x, y) :=
    (bdy_dbl_cmul (a := a) (b := b) (d := d) (c := 2) (f := fun p => (γ p ^ 2 * wxx p + wyy p) ^ 2)).symm
  have h2 : (1 / 8) * (∫ x in a..b, ∫ y in (0 : ℝ)..d, wxx (x, y) ^ 2) =
      ∫ x in a..b, ∫ y in (0 : ℝ)..d, F_r2 (x, y) :=
    (bdy_dbl_cmul (a := a) (b := b) (d := d) (c := 1 / 8) (f := fun p => wxx p ^ 2)).symm
  have hadd := bdy_dbl_add (a := a) (b := b) (d := d) (f := F_r1) (g := F_r2) hFr1_c hFr2_c
  have hmono : ∫ x in a..b, ∫ y in (0 : ℝ)..d, F_lhs (x, y) ≤
      ∫ x in a..b, ∫ y in (0 : ℝ)..d, (F_r1 (x, y) + F_r2 (x, y)) :=
    bdy_dbl_mono hab hd (f := F_lhs) (g := fun p => F_r1 p + F_r2 p) hFl_c (hFr1_c.add hFr2_c) fun x hx y hy => by
      dsimp only [F_lhs, F_r1, F_r2]
      have ha1 : (1 - γ (x, y) ^ 2) ^ 2 ≤ 1 / 16 := by
        rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) (hγ x hx y hy) 2).trans_eq (by norm_num)
      have ha2 : ((1 - γ (x, y) ^ 2) * wxx (x, y)) ^ 2 ≤ (1 / 16) * wxx (x, y) ^ 2 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right ha1 (sq_nonneg _)
      nlinarith only [ha2, sq_nonneg ((γ (x, y) ^ 2 * wxx (x, y) + wyy (x, y)) - (1 - γ (x, y) ^ 2) * wxx (x, y))]
  calc ∫ x in a..b, ∫ y in (0 : ℝ)..d, (wxx (x, y) + wyy (x, y)) ^ 2
      = ∫ x in a..b, ∫ y in (0 : ℝ)..d, F_lhs (x, y) := rfl
    _ ≤ ∫ x in a..b, ∫ y in (0 : ℝ)..d, (F_r1 (x, y) + F_r2 (x, y)) := hmono
    _ = (∫ x in a..b, ∫ y in (0 : ℝ)..d, F_r1 (x, y)) + ∫ x in a..b, ∫ y in (0 : ℝ)..d, F_r2 (x, y) := hadd
    _ = 2 * (∫ x in a..b, ∫ y in (0 : ℝ)..d, (γ (x, y) ^ 2 * wxx (x, y) + wyy (x, y)) ^ 2) +
        (1 / 8) * (∫ x in a..b, ∫ y in (0 : ℝ)..d, wxx (x, y) ^ 2) := by rw [← h1, ← h2]

private lemma hsplit_aux {a b d : ℝ} {wxx wyy wxy : ℝ × ℝ → ℝ}
    (hxx_c : Continuous wxx) (hyy_c : Continuous wyy) (hxy_c : Continuous wxy)
    (hibp : ∫ x in a..b, ∫ y in (0 : ℝ)..d, wxx (x, y) * wyy (x, y) =
      ∫ x in a..b, ∫ y in (0 : ℝ)..d, wxy (x, y) ^ 2) :
    ∫ x in a..b, ∫ y in (0 : ℝ)..d, (wxx (x, y) ^ 2 + 2 * wxy (x, y) ^ 2 + wyy (x, y) ^ 2) =
      ∫ x in a..b, ∫ y in (0 : ℝ)..d, (wxx (x, y) + wyy (x, y)) ^ 2 := by
  have hl : ∫ x in a..b, ∫ y in (0 : ℝ)..d, (wxx (x, y) ^ 2 + 2 * wxy (x, y) ^ 2 + wyy (x, y) ^ 2) =
      (∫ x in a..b, ∫ y in (0 : ℝ)..d, wxx (x, y) ^ 2) +
      2 * (∫ x in a..b, ∫ y in (0 : ℝ)..d, wxy (x, y) ^ 2) +
      (∫ x in a..b, ∫ y in (0 : ℝ)..d, wyy (x, y) ^ 2) := by
    rw [bdy_dbl_add (f := fun p => wxx p ^ 2 + 2 * wxy p ^ 2) (g := fun p => wyy p ^ 2)
          ((hxx_c.pow 2).add ((hxy_c.pow 2).const_mul 2)) (hyy_c.pow 2),
        bdy_dbl_add (f := fun p => wxx p ^ 2) (g := fun p => 2 * wxy p ^ 2)
          (hxx_c.pow 2) ((hxy_c.pow 2).const_mul 2),
        bdy_dbl_cmul (f := fun p => wxy p ^ 2)]
  have hr : ∫ x in a..b, ∫ y in (0 : ℝ)..d, (wxx (x, y) + wyy (x, y)) ^ 2 =
      (∫ x in a..b, ∫ y in (0 : ℝ)..d, wxx (x, y) ^ 2) +
      2 * (∫ x in a..b, ∫ y in (0 : ℝ)..d, wxx (x, y) * wyy (x, y)) +
      (∫ x in a..b, ∫ y in (0 : ℝ)..d, wyy (x, y) ^ 2) := by
    have hexp : ∀ x y, (wxx (x, y) + wyy (x, y)) ^ 2 = (wxx (x, y) ^ 2 + 2 * (wxx (x, y) * wyy (x, y))) + wyy (x, y) ^ 2 :=
      fun _ _ => by ring
    simp_rw [hexp]
    rw [bdy_dbl_add (f := fun p => wxx p ^ 2 + 2 * (wxx p * wyy p)) (g := fun p => wyy p ^ 2)
          ((hxx_c.pow 2).add ((hxx_c.mul hyy_c).const_mul 2)) (hyy_c.pow 2),
        bdy_dbl_add (f := fun p => wxx p ^ 2) (g := fun p => 2 * (wxx p * wyy p))
          (hxx_c.pow 2) ((hxx_c.mul hyy_c).const_mul 2),
        bdy_dbl_cmul (f := fun p => wxx p * wyy p)]
  rw [hl, hr, hibp]

/-- Perturbed Neumann `H²` estimate on `[a, b] × [0, d]`:
    if `|1 - γ²| ≤ 1/4` and `w = 0` on `x ∈ {a, b}, y = d`, `∂_y w(x, 0) = 0`, then
    `∫∫ (w_xx² + 2 w_xy² + w_yy²) ≤ 4 ∫∫ (γ² w_xx + w_yy)²`. -/
lemma rect_neumann_h2 {a b d : ℝ} (hab : a ≤ b) (hd : 0 ≤ d)
    {γ w : ℝ × ℝ → ℝ} (hγc : Continuous γ) (hγ : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc (0 : ℝ) d, |1 - γ (x, y) ^ 2| ≤ 1 / 4)
    (hw : ContDiff ℝ smTop w)
    (hbx_a : ∀ y ∈ Set.Icc (0 : ℝ) d, w (a, y) = 0)
    (hbx_b : ∀ y ∈ Set.Icc (0 : ℝ) d, w (b, y) = 0)
    (hby_d : ∀ x ∈ Set.Icc a b, w (x, d) = 0)
    (hneu : ∀ x ∈ Set.Icc a b, pdt w (x, 0) = 0) :
    ∫ x in a..b, ∫ y in (0 : ℝ)..d, (pds (pds w) (x, y) ^ 2 + 2 * pdt (pds w) (x, y) ^ 2 + pdt (pdt w) (x, y) ^ 2) ≤
    4 * ∫ x in a..b, ∫ y in (0 : ℝ)..d, (γ (x, y) ^ 2 * pds (pds w) (x, y) + pdt (pdt w) (x, y)) ^ 2 := by
  let wxx := pds (pds w); let wyy := pdt (pdt w); let wxy := pdt (pds w)
  have hxx_c : Continuous wxx := (pds_cd (pds_cd hw)).continuous
  have hyy_c : Continuous wyy := (pdt_cd (pdt_cd hw)).continuous
  have hxy_c : Continuous wxy := (pdt_cd (pds_cd hw)).continuous
  have hibp : ∫ x in a..b, ∫ y in (0 : ℝ)..d, wxx (x, y) * wyy (x, y) =
      ∫ x in a..b, ∫ y in (0 : ℝ)..d, wxy (x, y) ^ 2 := by
    have h := rect_neumann_ibp_mixed hab hd (hw.of_le (WithTop.coe_le_coe.mpr (le_top : (3 : ℕ∞) ≤ ⊤))) hbx_a hbx_b hby_d hneu
    exact h
  have hsum_eq := hsplit_aux hxx_c hyy_c hxy_c hibp
  have hpt_bd := hpt_bd_aux hab hd hγc hxx_c hyy_c hγ
  have hxx_le : ∫ x in a..b, ∫ y in (0 : ℝ)..d, wxx (x, y) ^ 2 ≤
      ∫ x in a..b, ∫ y in (0 : ℝ)..d, (wxx (x, y) ^ 2 + 2 * wxy (x, y) ^ 2 + wyy (x, y) ^ 2) :=
    bdy_dbl_mono hab hd (f := fun p => wxx p ^ 2)
      (g := fun p => wxx p ^ 2 + 2 * wxy p ^ 2 + wyy p ^ 2)
      (hxx_c.pow 2) (((hxx_c.pow 2).add ((hxy_c.pow 2).const_mul 2)).add (hyy_c.pow 2))
      fun x _ y _ => by linarith only [sq_nonneg (wxy (x, y)), sq_nonneg (wyy (x, y))]
  set I_tot : ℝ := ∫ x in a..b, ∫ y in (0 : ℝ)..d, (wxx (x, y) ^ 2 + 2 * wxy (x, y) ^ 2 + wyy (x, y) ^ 2)
  set I_sum : ℝ := ∫ x in a..b, ∫ y in (0 : ℝ)..d, (wxx (x, y) + wyy (x, y)) ^ 2
  set I_rhs : ℝ := ∫ x in a..b, ∫ y in (0 : ℝ)..d, (γ (x, y) ^ 2 * wxx (x, y) + wyy (x, y)) ^ 2
  set I_xx : ℝ := ∫ x in a..b, ∫ y in (0 : ℝ)..d, wxx (x, y) ^ 2
  have h1 : I_tot = I_sum := hsum_eq
  have h2 : I_sum ≤ 2 * I_rhs + (1 / 8) * I_xx := hpt_bd
  have h3 : I_xx ≤ I_tot := hxx_le
  have h4 : 0 ≤ I_tot := intervalIntegral.integral_nonneg hab fun x _ => intervalIntegral.integral_nonneg hd fun y _ => by positivity
  change I_tot ≤ 4 * I_rhs
  linarith only [h1, h2, h3, h4]

/-- Smooth rectangle cutoff `χ = 1` on `[-r₁, r₁] × [0, d₁]`, vanishing on `x = ±r₂, y = d₂`,
    with `∂_y χ(x, 0) = 0` and uniform `C²` bounds. -/
lemma exists_neumann_rect_cutoff {r₁ r₂ d₁ d₂ : ℝ}
    (_hr₁ : 0 < r₁) (hr : r₁ < r₂) (hd₁ : 0 < d₁) (hd : d₁ < d₂) :
    ∃ (χ : ℝ × ℝ → ℝ) (M : ℝ), ContDiff ℝ smTop χ ∧ 0 < M ∧
      (∀ p, 0 ≤ χ p ∧ χ p ≤ 1) ∧
      (∀ x ∈ Set.Icc (-r₁) r₁, ∀ y ∈ Set.Icc (0 : ℝ) d₁, χ (x, y) = 1) ∧
      (∀ y ∈ Set.Icc (0 : ℝ) d₂, χ (-r₂, y) = 0 ∧ χ (r₂, y) = 0) ∧
      (∀ x ∈ Set.Icc (-r₂) r₂, χ (x, d₂) = 0) ∧
      (∀ x ∈ Set.Icc (-r₂) r₂, pdt χ (x, 0) = 0) ∧
      (∀ p, |pds χ p| ≤ M ∧ |pdt χ p| ≤ M ∧ |pds (pds χ) p| ≤ M ∧ |pdt (pdt χ) p| ≤ M) := by
  let δr := r₂ - r₁; let δd := d₂ - d₁
  have hδr : 0 < δr := sub_pos.mpr hr
  have hδd : 0 < δd := sub_pos.mpr hd
  let χ₁ : ℝ → ℝ := fun x => ramp ((x + r₂) / δr) * ramp ((r₂ - x) / δr)
  let χ₂ : ℝ → ℝ := fun y => ramp ((d₂ - y) / δd)
  let χ : ℝ × ℝ → ℝ := fun p => χ₁ p.1 * χ₂ p.2
  have hχ₁_cd : ContDiff ℝ smTop χ₁ :=
    (contDiff_ramp.comp ((contDiff_id.add contDiff_const).div_const _)).mul
    (contDiff_ramp.comp ((contDiff_const.sub contDiff_id).div_const _))
  have hχ₂_cd : ContDiff ℝ smTop χ₂ :=
    contDiff_ramp.comp ((contDiff_const.sub contDiff_id).div_const _)
  have hχ_cd : ContDiff ℝ smTop χ := (hχ₁_cd.comp contDiff_fst).mul (hχ₂_cd.comp contDiff_snd)
  have hχ_range : ∀ p, 0 ≤ χ p ∧ χ p ≤ 1 := fun p => by
    have h1 := ramp_mem_Icc ((p.1 + r₂) / δr); have h2 := ramp_mem_Icc ((r₂ - p.1) / δr)
    have h3 := ramp_mem_Icc ((d₂ - p.2) / δd)
    exact ⟨mul_nonneg (mul_nonneg h1.1 h2.1) h3.1,
      (mul_le_of_le_one_left h3.1 ((mul_le_of_le_one_left h2.1 h1.2).trans h2.2)).trans h3.2⟩
  have hχ_one : ∀ x ∈ Set.Icc (-r₁) r₁, ∀ y ∈ Set.Icc (0 : ℝ) d₁, χ (x, y) = 1 := fun x hx y hy => by
    have h1 : ramp ((x + r₂) / δr) = 1 := ramp_one_of_ge_one ((one_le_div hδr).mpr (by dsimp [δr]; linarith only [hx.1]))
    have h2 : ramp ((r₂ - x) / δr) = 1 := ramp_one_of_ge_one ((one_le_div hδr).mpr (by dsimp [δr]; linarith only [hx.2]))
    have h3 : ramp ((d₂ - y) / δd) = 1 := ramp_one_of_ge_one ((one_le_div hδd).mpr (by dsimp [δd]; linarith only [hy.2]))
    simp [χ, χ₁, χ₂, h1, h2, h3]
  have hχ_lr : ∀ y ∈ Set.Icc (0 : ℝ) d₂, χ (-r₂, y) = 0 ∧ χ (r₂, y) = 0 := fun y _ => by
    constructor
    · simp [χ, χ₁, ramp_zero_of_nonpos le_rfl]
    · simp [χ, χ₁, ramp_zero_of_nonpos le_rfl]
  have hχ_top : ∀ x ∈ Set.Icc (-r₂) r₂, χ (x, d₂) = 0 := fun x _ => by
    simp [χ, χ₂, ramp_zero_of_nonpos le_rfl]
  have hχ_neu : ∀ x ∈ Set.Icc (-r₂) r₂, pdt χ (x, 0) = 0 := fun x _ => by
    have hev : (fun y : ℝ => χ (x, y)) =ᶠ[𝓝 0] fun _ => χ₁ x :=
      Filter.eventually_of_mem (Iio_mem_nhds hd₁) fun y hy => by
        have hy' : y < d₁ := hy
        have h3 : ramp ((d₂ - y) / δd) = 1 := ramp_one_of_ge_one ((one_le_div hδd).mpr (by dsimp [δd]; linarith only [hy']))
        simp [χ, χ₂, h3]
    dsimp [pdt]; rw [hev.deriv_eq, deriv_const]
  obtain ⟨M₁, M₂, hM₁, hM₂, h1, h2⟩ := exists_ramp_deriv2_bound
  have hrm_d : ContDiff ℝ smTop (deriv ramp) := contDiff_deriv_smTop contDiff_ramp
  have hχ₁_d : ∀ x, |deriv χ₁ x| ≤ 2 * M₁ / δr ∧ |deriv (deriv χ₁) x| ≤ (2 * M₂ + 2 * M₁ ^ 2) / δr ^ 2 := fun x => by
    let f : ℝ → ℝ := fun t => ramp ((t + r₂) / δr)
    let g : ℝ → ℝ := fun t => ramp ((r₂ - t) / δr)
    have hf1 : ∀ t, HasDerivAt f (deriv ramp ((t + r₂) / δr) / δr) t := fun t =>
      ((contDiff_ramp.differentiable smTop_ne_zero _).hasDerivAt.comp t
        (((hasDerivAt_id t).add_const r₂).div_const δr)).congr_deriv (by simp only [id_eq]; ring)
    have hg1 : ∀ t, HasDerivAt g (-(deriv ramp ((r₂ - t) / δr) / δr)) t := fun t =>
      ((contDiff_ramp.differentiable smTop_ne_zero _).hasDerivAt.comp t
        (((hasDerivAt_const t r₂).sub (hasDerivAt_id t)).div_const δr)).congr_deriv (by simp only [id_eq, Pi.sub_apply]; ring)
    have hd1 : ∀ t, deriv χ₁ t = deriv ramp ((t + r₂) / δr) / δr * g t - f t * (deriv ramp ((r₂ - t) / δr) / δr) := fun t => by
      have := ((hf1 t).mul (hg1 t)).deriv; change deriv χ₁ t = _ at this; rw [this]; ring
    have hfd2 : HasDerivAt (fun t => deriv ramp ((t + r₂) / δr) / δr) (deriv (deriv ramp) ((x + r₂) / δr) / δr ^ 2) x :=
      (((hrm_d.differentiable smTop_ne_zero _).hasDerivAt.comp x
        (((hasDerivAt_id x).add_const r₂).div_const δr)).div_const δr).congr_deriv (by simp only [id_eq]; ring)
    have hgd2 : HasDerivAt (fun t => deriv ramp ((r₂ - t) / δr) / δr) (-(deriv (deriv ramp) ((r₂ - x) / δr) / δr ^ 2)) x :=
      (((hrm_d.differentiable smTop_ne_zero _).hasDerivAt.comp x
        (((hasDerivAt_const x r₂).sub (hasDerivAt_id x)).div_const δr)).div_const δr).congr_deriv (by simp only [id_eq, Pi.sub_apply]; ring)
    have hd2 : deriv (deriv χ₁) x =
        deriv (deriv ramp) ((x + r₂) / δr) / δr ^ 2 * g x -
        2 * (deriv ramp ((x + r₂) / δr) / δr) * (deriv ramp ((r₂ - x) / δr) / δr) +
        f x * (deriv (deriv ramp) ((r₂ - x) / δr) / δr ^ 2) := by
      rw [show deriv χ₁ = _ from funext hd1]
      exact ((hfd2.mul (hg1 x)).sub ((hf1 x).mul hgd2)).deriv.trans (by ring)
    have hfm := ramp_mem_Icc ((x + r₂) / δr); have hgm := ramp_mem_Icc ((r₂ - x) / δr)
    have hfa : |f x| ≤ 1 := by dsimp [f]; rw [abs_of_nonneg hfm.1]; exact hfm.2
    have hga : |g x| ≤ 1 := by dsimp [g]; rw [abs_of_nonneg hgm.1]; exact hgm.2
    constructor
    · rw [hd1 x]
      calc _ ≤ |deriv ramp ((x + r₂) / δr) / δr * g x| + |f x * (deriv ramp ((r₂ - x) / δr) / δr)| := abs_sub _ _
        _ = |deriv ramp ((x + r₂) / δr)| / δr * |g x| + |f x| * (|deriv ramp ((r₂ - x) / δr)| / δr) := by
            simp only [abs_mul, abs_div, abs_of_pos hδr]
        _ ≤ M₁ / δr * 1 + 1 * (M₁ / δr) := by
            gcongr; exact h1 _; exact h1 _
        _ = 2 * M₁ / δr := by ring
    · rw [hd2]
      calc _ ≤ |deriv (deriv ramp) ((x + r₂) / δr) / δr ^ 2 * g x| +
               |2 * (deriv ramp ((x + r₂) / δr) / δr) * (deriv ramp ((r₂ - x) / δr) / δr)| +
               |f x * (deriv (deriv ramp) ((r₂ - x) / δr) / δr ^ 2)| :=
            (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
        _ = |deriv (deriv ramp) ((x + r₂) / δr)| / δr ^ 2 * |g x| +
            2 * (|deriv ramp ((x + r₂) / δr)| / δr) * (|deriv ramp ((r₂ - x) / δr)| / δr) +
            |f x| * (|deriv (deriv ramp) ((r₂ - x) / δr)| / δr ^ 2) := by
            simp only [abs_mul, abs_div, abs_of_pos hδr, abs_of_pos (sq_pos_of_pos hδr), show |(2 : ℝ)| = 2 by norm_num]
        _ ≤ M₂ / δr ^ 2 * 1 + 2 * (M₁ / δr) * (M₁ / δr) + 1 * (M₂ / δr ^ 2) := by
            gcongr; exact h2 _; exact h1 _; exact h1 _; exact h2 _
        _ = (2 * M₂ + 2 * M₁ ^ 2) / δr ^ 2 := by ring
  have hχ₂_d : ∀ y, |deriv χ₂ y| ≤ M₁ / δd ∧ |deriv (deriv χ₂) y| ≤ M₂ / δd ^ 2 := fun y => by
    have hd1 : ∀ t, deriv χ₂ t = -(deriv ramp ((d₂ - t) / δd) / δd) := fun t =>
      (((contDiff_ramp.differentiable smTop_ne_zero _).hasDerivAt.comp t
        (((hasDerivAt_const t d₂).sub (hasDerivAt_id t)).div_const δd)).congr_deriv (by simp only [id_eq, Pi.sub_apply]; ring)).deriv
    have hd2 : deriv (deriv χ₂) y = deriv (deriv ramp) ((d₂ - y) / δd) / δd ^ 2 := by
      rw [show deriv χ₂ = _ from funext hd1]
      exact ((((hrm_d.differentiable smTop_ne_zero _).hasDerivAt.comp y
        (((hasDerivAt_const y d₂).sub (hasDerivAt_id y)).div_const δd)).div_const δd).neg.congr_deriv (by simp only [id_eq, Pi.sub_apply]; ring)).deriv
    constructor
    · rw [hd1 y, abs_neg, abs_div, abs_of_pos hδd]; exact div_le_div_of_nonneg_right (h1 _) hδd.le
    · rw [hd2, abs_div, abs_of_pos (sq_pos_of_pos hδd)]; exact div_le_div_of_nonneg_right (h2 _) (sq_nonneg _)
  let M := max (max (2 * M₁ / δr) (M₁ / δd)) (max ((2 * M₂ + 2 * M₁ ^ 2) / δr ^ 2) (M₂ / δd ^ 2))
  refine ⟨χ, M, hχ_cd, by positivity, hχ_range, hχ_one, hχ_lr, hχ_top, hχ_neu, fun p => ?_⟩
  have h1m : |χ₁ p.1| ≤ 1 := by
    have ha := ramp_mem_Icc ((p.1 + r₂) / δr); have hb := ramp_mem_Icc ((r₂ - p.1) / δr)
    rw [abs_of_nonneg (mul_nonneg ha.1 hb.1)]; exact (mul_le_of_le_one_left hb.1 ha.2).trans hb.2
  have h2m : |χ₂ p.2| ≤ 1 := by
    have hc := ramp_mem_Icc ((d₂ - p.2) / δd)
    rw [abs_of_nonneg hc.1]; exact hc.2
  have hpds_eq : pds χ p = deriv χ₁ p.1 * χ₂ p.2 := by
    dsimp [pds, χ]; exact deriv_mul_const ((hχ₁_cd.differentiable smTop_ne_zero p.1)) _
  have hpdt_eq : pdt χ p = χ₁ p.1 * deriv χ₂ p.2 := by
    dsimp [pdt, χ]; exact deriv_const_mul _ ((hχ₂_cd.differentiable smTop_ne_zero p.2))
  have hpds2_eq : pds (pds χ) p = deriv (deriv χ₁) p.1 * χ₂ p.2 := by
    have hfun : (fun s => pds χ (s, p.2)) = fun s => deriv χ₁ s * χ₂ p.2 := funext fun s => by
      dsimp [pds, χ]; exact deriv_mul_const ((hχ₁_cd.differentiable smTop_ne_zero s)) _
    change deriv (fun s => pds χ (s, p.2)) p.1 = _
    rw [hfun]
    exact deriv_mul_const ((contDiff_deriv_smTop hχ₁_cd).differentiable smTop_ne_zero p.1) _
  have hpdt2_eq : pdt (pdt χ) p = χ₁ p.1 * deriv (deriv χ₂) p.2 := by
    have hfun : (fun t => pdt χ (p.1, t)) = fun t => χ₁ p.1 * deriv χ₂ t := funext fun t => by
      dsimp [pdt, χ]; exact deriv_const_mul _ ((hχ₂_cd.differentiable smTop_ne_zero t))
    change deriv (fun t => pdt χ (p.1, t)) p.2 = _
    rw [hfun]
    exact deriv_const_mul _ ((contDiff_deriv_smTop hχ₂_cd).differentiable smTop_ne_zero p.2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hpds_eq, abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) h2m).trans ((hχ₁_d p.1).1.trans ((le_max_left _ _).trans (le_max_left _ _)))
  · rw [hpdt_eq, abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) h1m).trans ((hχ₂_d p.2).1.trans ((le_max_right _ _).trans (le_max_left _ _)))
  · rw [hpds2_eq, abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) h2m).trans ((hχ₁_d p.1).2.trans ((le_max_left _ _).trans (le_max_right _ _)))
  · rw [hpdt2_eq, abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) h1m).trans ((hχ₂_d p.2).2.trans ((le_max_right _ _).trans (le_max_right _ _)))

end GeoMovingDisc

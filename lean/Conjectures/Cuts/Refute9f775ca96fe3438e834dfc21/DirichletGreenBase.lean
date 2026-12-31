import Mathlib
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.DomainAndBessel
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.DiskIBP
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.DirichletGreen

namespace SingleWellRefute

open Set MeasureTheory Filter Topology Metric
open scoped ContDiff

/-- Quintic Hermite cutoff on ℝ: 1 for t ≤ 1, 0 for t ≥ 4, C^2 on all of ℝ. -/
noncomputable def quinticCut (t : ℝ) : ℝ :=
  if t ≤ 1 then 1
  else if 4 ≤ t then 0
  else
    let u := (t - 1) / 3
    1 - 10 * u ^ 3 + 15 * u ^ 4 - 6 * u ^ 5

noncomputable def quinticCut1 (t : ℝ) : ℝ :=
  if t ≤ 1 then 0
  else if 4 ≤ t then 0
  else
    let u := (t - 1) / 3
    (-10) * u ^ 2 * (1 - u) ^ 2

noncomputable def quinticCut2 (t : ℝ) : ℝ :=
  if t ≤ 1 then 0
  else if 4 ≤ t then 0
  else
    let u := (t - 1) / 3
    (-20 / 3 : ℝ) * u * (1 - u) * (1 - 2 * u)

lemma quinticCut_eq_one {t : ℝ} (ht : t ≤ 1) : quinticCut t = 1 := by
  unfold quinticCut; exact ite_eq_left ht

lemma quinticCut_eq_zero {t : ℝ} (ht : 4 ≤ t) : quinticCut t = 0 := by
  unfold quinticCut; rw [ite_eq_right (by linarith), ite_eq_left ht]

private lemma hasDerivAt_piecewise {f f' : ℝ → ℝ} {p : ℝ → ℝ} {p' : ℝ → ℝ} {a b c : ℝ}
    (h1 : ∀ t ≤ a, f t = c) (h2 : ∀ t, b ≤ t → f t = 0)
    (h3 : ∀ t, a < t → t < b → f t = p t)
    (hf'1 : ∀ t ≤ a, f' t = 0) (hf'2 : ∀ t, b ≤ t → f' t = 0)
    (hf'3 : ∀ t, a < t → t < b → f' t = p' t)
    (hp : ∀ t, HasDerivAt p (p' t) t)
    (ha_val : p a = c) (hb_val : p b = 0) (ha_d : p' a = 0) (hb_d : p' b = 0)
    (hab : a < b) (_hp_c : Continuous p') (t : ℝ) :
    HasDerivAt f (f' t) t := by
  by_cases hlt1 : t < a
  · rw [hf'1 t hlt1.le]
    exact (hasDerivAt_const t c).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hlt1) fun s hs => h1 s (le_of_lt hs))
  by_cases hgt2 : b < t
  · rw [hf'2 t hgt2.le]
    exact (hasDerivAt_const t 0).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hgt2) fun s hs => h2 s (le_of_lt hs))
  by_cases hmid : a < t ∧ t < b
  · rw [hf'3 t hmid.1 hmid.2]
    exact (hp t).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioo_mem_nhds hmid.1 hmid.2) fun s hs => h3 s hs.1 hs.2)
  have hedge : t = a ∨ t = b := by
    by_cases h : t = a
    · exact Or.inl h
    · by_contra hb; push Not at hb
      exact hmid ⟨lt_of_le_of_ne (not_lt.1 hlt1) (Ne.symm h), lt_of_le_of_ne (not_lt.1 hgt2) hb.2⟩
  rcases hedge with rfl | rfl
  · rw [hf'1 t (le_refl t)]
    refine hasDerivAt_iff_tendsto_slope.2 ?_
    have hbd : ∀ᶠ s in 𝓝[≠] t, |slope f t s| ≤ |slope p t s| := by
      have hmem : Iio b ∈ 𝓝[≠] t := nhdsWithin_le_nhds (Iio_mem_nhds hab)
      filter_upwards [hmem] with s hs
      unfold slope; simp only [vsub_eq_sub, smul_eq_mul, abs_mul, abs_inv]
      by_cases hsa : s ≤ t
      · rw [h1 s hsa, h1 t (le_refl t), sub_self, abs_zero, mul_zero]; positivity
      · push Not at hsa
        rw [h3 s hsa hs, h1 t (le_refl t), ha_val]
    refine squeeze_zero_norm' hbd ?_
    have := hasDerivAt_iff_tendsto_slope.1 (hp t)
    rw [ha_d] at this; exact this.norm.trans (by simp)
  · rw [hf'2 t (le_refl t)]
    refine hasDerivAt_iff_tendsto_slope.2 ?_
    have hbd : ∀ᶠ s in 𝓝[≠] t, |slope f t s| ≤ |slope p t s| := by
      have hmem : Ioi a ∈ 𝓝[≠] t := nhdsWithin_le_nhds (Ioi_mem_nhds hab)
      filter_upwards [hmem] with s hs
      unfold slope; simp only [vsub_eq_sub, smul_eq_mul, abs_mul, abs_inv]
      by_cases hsb : t ≤ s
      · rw [h2 s hsb, h2 t (le_refl t), sub_self, abs_zero, mul_zero]; positivity
      · push Not at hsb
        rw [h3 s hs hsb, h2 t (le_refl t), hb_val]
    refine squeeze_zero_norm' hbd ?_
    have := hasDerivAt_iff_tendsto_slope.1 (hp t)
    rw [hb_d] at this; exact this.norm.trans (by simp)

lemma quinticCut1_hasDerivAt (t : ℝ) : HasDerivAt quinticCut1 (quinticCut2 t) t := by
  let p : ℝ → ℝ := fun s => -10 * ((s - 1) / 3) ^ 2 * (1 - (s - 1) / 3) ^ 2
  let p' : ℝ → ℝ := fun s => (-20 / 3 : ℝ) * ((s - 1) / 3) * (1 - (s - 1) / 3) * (1 - 2 * ((s - 1) / 3))
  refine hasDerivAt_piecewise (a := 1) (b := 4) (c := 0) (p := p) (p' := p')
    (fun s hs => by unfold quinticCut1; exact ite_eq_left hs)
    (fun s hs => by unfold quinticCut1; rw [ite_eq_right (by linarith), ite_eq_left hs])
    (fun s h1 h2 => by unfold quinticCut1; rw [ite_eq_right (by linarith), ite_eq_right (by linarith)])
    (fun s hs => by unfold quinticCut2; exact ite_eq_left hs)
    (fun s hs => by unfold quinticCut2; rw [ite_eq_right (by linarith), ite_eq_left hs])
    (fun s h1 h2 => by unfold quinticCut2; rw [ite_eq_right (by linarith), ite_eq_right (by linarith)])
    (fun s => ?_) (by simp [p]) (by norm_num [p]) (by simp [p']) (by norm_num [p']) (by norm_num)
    (by dsimp only [p']; fun_prop) t
  have hu : HasDerivAt (fun x : ℝ => (x - 1) / 3) (1 / 3 : ℝ) s :=
    (((hasDerivAt_id s).sub_const 1).div_const 3).congr_deriv (by ring)
  have h1 := ((hu.pow 2).const_mul (-10 : ℝ)).mul (((hasDerivAt_const s 1).sub hu).pow 2)
  refine h1.congr_deriv ?_
  simp only [Pi.pow_apply, Pi.sub_apply, p']; ring

lemma quinticCut_hasDerivAt (t : ℝ) : HasDerivAt quinticCut (quinticCut1 t) t := by
  let p : ℝ → ℝ := fun s => 1 - 10 * ((s - 1) / 3) ^ 3 + 15 * ((s - 1) / 3) ^ 4 - 6 * ((s - 1) / 3) ^ 5
  let p' : ℝ → ℝ := fun s => -10 * ((s - 1) / 3) ^ 2 * (1 - (s - 1) / 3) ^ 2
  refine hasDerivAt_piecewise (a := 1) (b := 4) (c := 1) (p := p) (p' := p')
    (fun s hs => by unfold quinticCut; exact ite_eq_left hs)
    (fun s hs => by unfold quinticCut; rw [ite_eq_right (by linarith), ite_eq_left hs])
    (fun s h1 h2 => by unfold quinticCut; rw [ite_eq_right (by linarith), ite_eq_right (by linarith)])
    (fun s hs => by unfold quinticCut1; exact ite_eq_left hs)
    (fun s hs => by unfold quinticCut1; rw [ite_eq_right (by linarith), ite_eq_left hs])
    (fun s h1 h2 => by unfold quinticCut1; rw [ite_eq_right (by linarith), ite_eq_right (by linarith)])
    (fun s => ?_) (by simp [p]) (by norm_num [p]) (by simp [p']) (by norm_num [p']) (by norm_num)
    (by dsimp only [p']; fun_prop) t
  have hu : HasDerivAt (fun x : ℝ => (x - 1) / 3) (1 / 3 : ℝ) s :=
    (((hasDerivAt_id s).sub_const 1).div_const 3).congr_deriv (by ring)
  have h1 := (((hasDerivAt_const s 1).sub ((hu.pow 3).const_mul 10)).add ((hu.pow 4).const_mul 15)).sub
    ((hu.pow 5).const_mul 6)
  exact h1.congr_deriv (by dsimp only [p']; ring)

lemma quinticCut2_continuous : Continuous quinticCut2 := by
  unfold quinticCut2
  refine Continuous.if_le continuous_const ?_ continuous_id continuous_const (fun t ht => by
    subst ht; norm_num)
  exact Continuous.if_le continuous_const (by fun_prop) continuous_const continuous_id (fun t ht => by
    subst ht; norm_num)

lemma quinticCut_contDiff : ContDiff ℝ 2 quinticCut := by
  have hc1 : ContDiff ℝ 1 quinticCut1 := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t => (quinticCut1_hasDerivAt t).differentiableAt, ?_⟩
    rw [show deriv quinticCut1 = quinticCut2 from funext fun t => (quinticCut1_hasDerivAt t).deriv]
    exact quinticCut2_continuous
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun t => (quinticCut_hasDerivAt t).differentiableAt, by simp, ?_⟩
  rw [show deriv quinticCut = quinticCut1 from funext fun t => (quinticCut_hasDerivAt t).deriv]
  exact hc1

/-- Smooth C^2 radial bump η z₀ r: equals 1 on ball z₀ r, 0 outside ball z₀ (2 * r). -/
noncomputable def bumpC2 (z₀ : ℂ) (r : ℝ) (z : ℂ) : ℝ :=
  quinticCut (‖z - z₀‖ ^ 2 / r ^ 2)

lemma bumpC2_contDiff (z₀ : ℂ) (r : ℝ) : ContDiff ℝ 2 (bumpC2 z₀ r) := by
  unfold bumpC2
  have hsq : ContDiff ℝ 2 (fun z : ℂ => ((z.re - z₀.re) ^ 2 + (z.im - z₀.im) ^ 2) / r ^ 2) :=
    (((Complex.reCLM.contDiff.sub contDiff_const).pow 2).add
      ((Complex.imCLM.contDiff.sub contDiff_const).pow 2)).div_const _
  rw [show (fun z : ℂ => quinticCut (‖z - z₀‖ ^ 2 / r ^ 2)) =
    fun z => quinticCut (((z.re - z₀.re) ^ 2 + (z.im - z₀.im) ^ 2) / r ^ 2) from
    funext fun z => by rw [norm_sq_eq_re_im]; simp]
  exact quinticCut_contDiff.comp hsq

lemma bumpC2_eq_one {z₀ z : ℂ} {r : ℝ} (hr : 0 < r) (hz : ‖z - z₀‖ ≤ r) :
    bumpC2 z₀ r z = 1 :=
  quinticCut_eq_one ((div_le_one (sq_pos_of_pos hr)).2 (pow_le_pow_left₀ (norm_nonneg _) hz 2))

lemma bumpC2_eq_zero {z₀ z : ℂ} {r : ℝ} (hr : 0 < r) (hz : 2 * r ≤ ‖z - z₀‖) :
    bumpC2 z₀ r z = 0 :=
  quinticCut_eq_zero ((le_div_iff₀ (sq_pos_of_pos hr)).2 (by nlinarith [norm_nonneg (z - z₀)]))

/-- Partial derivatives of a C^1 function are continuous and commute if C^2 (Schwarz). -/
lemma contDiff_dx {f : ℂ → ℝ} {n : ℕ} (hf : ContDiff ℝ (n + 1 : ℕ) f) :
    ContDiff ℝ (n : ℕ) (dx f) := by
  have heq : dx f = fun z => (fderiv ℝ f z) 1 :=
    funext fun z => dx_eq_fderiv ((hf.differentiable (by norm_cast)).differentiableAt)
  rw [heq]
  exact (hf.fderiv_right (m := n) (by norm_cast)).clm_apply contDiff_const

lemma contDiff_dy {f : ℂ → ℝ} {n : ℕ} (hf : ContDiff ℝ (n + 1 : ℕ) f) :
    ContDiff ℝ (n : ℕ) (dy f) := by
  have heq : dy f = fun z => (fderiv ℝ f z) Complex.I :=
    funext fun z => dy_eq_fderiv ((hf.differentiable (by norm_cast)).differentiableAt)
  rw [heq]
  exact (hf.fderiv_right (m := n) (by norm_cast)).clm_apply contDiff_const

lemma dx_dy_comm_c2 {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (z : ℂ) :
    dx (dy f) z = dy (dx f) z := by
  have hsym := (hf.contDiffAt (x := z)).isSymmSndFDerivAt (by simp)
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) |>.differentiableAt
  have heq_y : dy f = fun w => (fderiv ℝ f w) Complex.I :=
    funext fun w => dy_eq_fderiv ((hf.differentiable (by norm_num)).differentiableAt)
  have heq_x : dx f = fun w => (fderiv ℝ f w) 1 :=
    funext fun w => dx_eq_fderiv ((hf.differentiable (by norm_num)).differentiableAt)
  have h1 : dx (dy f) z = fderiv ℝ (fderiv ℝ f) z 1 Complex.I := by
    rw [heq_y, dx_eq_fderiv (hdf.clm_apply (differentiableAt_const _))]
    have := (ContinuousLinearMap.apply ℝ ℝ Complex.I).hasFDerivAt.comp z hdf.hasFDerivAt
    change fderiv ℝ (⇑(ContinuousLinearMap.apply ℝ ℝ Complex.I) ∘ fderiv ℝ f) z 1 = _
    rw [this.fderiv]; rfl
  have h2 : dy (dx f) z = fderiv ℝ (fderiv ℝ f) z Complex.I 1 := by
    rw [heq_x, dy_eq_fderiv (hdf.clm_apply (differentiableAt_const _))]
    have := (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).hasFDerivAt.comp z hdf.hasFDerivAt
    change fderiv ℝ (⇑(ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)) ∘ fderiv ℝ f) z Complex.I = _
    rw [this.fderiv]; rfl
  rw [h1, h2]; exact hsym.eq 1 Complex.I

/-- Regularized log kernel φ_ε(u) = (1/2) * log (‖u‖^2 + ε^2) for ε > 0. -/
noncomputable def logReg (ε : ℝ) (u : ℂ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (‖u‖ ^ 2 + ε ^ 2)

lemma logReg_contDiff {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ 2 (logReg ε) := by
  unfold logReg
  have hsq : ContDiff ℝ 2 (fun u : ℂ => u.re ^ 2 + u.im ^ 2 + ε ^ 2) :=
    ((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)).add contDiff_const
  rw [show (fun u : ℂ => (1 / 2 : ℝ) * Real.log (‖u‖ ^ 2 + ε ^ 2)) =
    fun u => (1 / 2 : ℝ) * Real.log (u.re ^ 2 + u.im ^ 2 + ε ^ 2) from
    funext fun u => by rw [norm_sq_eq_re_im]]
  exact contDiff_const.mul (hsq.log fun u => by positivity)

lemma logReg_dx {ε : ℝ} (hε : 0 < ε) (u : ℂ) :
    dx (logReg ε) u = u.re / (‖u‖ ^ 2 + ε ^ 2) := by
  unfold logReg
  have h1 : HasDerivAt (fun t : ℝ => ‖u + (t : ℂ)‖ ^ 2 + ε ^ 2) (2 * u.re) 0 := by
    rw [show (fun t : ℝ => ‖u + (t : ℂ)‖ ^ 2 + ε ^ 2) = fun t => (u.re + t) ^ 2 + (u.im ^ 2 + ε ^ 2) from
      funext fun t => by rw [norm_sq_eq_re_im]; simp; ring]
    exact ((((hasDerivAt_id (0 : ℝ)).const_add u.re).pow 2).add_const _).congr_deriv (by simp only [id_eq]; ring)
  have hp : 0 < ‖u‖ ^ 2 + ε ^ 2 := by positivity
  have h2 := (h1.log (by simpa using hp.ne')).const_mul (1 / 2 : ℝ)
  exact (h2.congr_deriv (by simp; ring)).deriv

lemma logReg_dy {ε : ℝ} (hε : 0 < ε) (u : ℂ) :
    dy (logReg ε) u = u.im / (‖u‖ ^ 2 + ε ^ 2) := by
  unfold logReg
  have h1 : HasDerivAt (fun t : ℝ => ‖u + Complex.I * (t : ℂ)‖ ^ 2 + ε ^ 2) (2 * u.im) 0 := by
    rw [show (fun t : ℝ => ‖u + Complex.I * (t : ℂ)‖ ^ 2 + ε ^ 2) = fun t => u.re ^ 2 + ((u.im + t) ^ 2 + ε ^ 2) from
      funext fun t => by rw [norm_sq_eq_re_im]; simp; ring]
    exact (((((hasDerivAt_id (0 : ℝ)).const_add u.im).pow 2).add_const _).const_add _).congr_deriv (by simp only [id_eq]; ring)
  have hp : 0 < ‖u‖ ^ 2 + ε ^ 2 := by positivity
  have h2 := (h1.log (by simpa using hp.ne')).const_mul (1 / 2 : ℝ)
  exact (h2.congr_deriv (by simp; ring)).deriv

lemma logReg_laplacian {ε : ℝ} (hε : 0 < ε) (u : ℂ) :
    dx (dx (logReg ε)) u + dy (dy (logReg ε)) u = 2 * ε ^ 2 / (‖u‖ ^ 2 + ε ^ 2) ^ 2 := by
  have hp : 0 < ‖u‖ ^ 2 + ε ^ 2 := by positivity
  have hdxx : dx (dx (logReg ε)) u = (‖u‖ ^ 2 + ε ^ 2 - 2 * u.re ^ 2) / (‖u‖ ^ 2 + ε ^ 2) ^ 2 := by
    rw [show dx (logReg ε) = fun v => v.re / (‖v‖ ^ 2 + ε ^ 2) from funext (logReg_dx hε)]
    unfold dx
    have hnum : HasDerivAt (fun t : ℝ => (u + (t : ℂ)).re) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add u.re
    have hden : HasDerivAt (fun t : ℝ => ‖u + (t : ℂ)‖ ^ 2 + ε ^ 2) (2 * u.re) 0 := by
      rw [show (fun t : ℝ => ‖u + (t : ℂ)‖ ^ 2 + ε ^ 2) = fun t => (u.re + t) ^ 2 + (u.im ^ 2 + ε ^ 2) from
        funext fun t => by rw [norm_sq_eq_re_im]; simp; ring]
      exact ((((hasDerivAt_id (0 : ℝ)).const_add u.re).pow 2).add_const _).congr_deriv (by simp only [id_eq]; ring)
    exact ((hnum.div hden (by simpa using hp.ne')).congr_deriv (by simp; ring)).deriv
  have hdyy : dy (dy (logReg ε)) u = (‖u‖ ^ 2 + ε ^ 2 - 2 * u.im ^ 2) / (‖u‖ ^ 2 + ε ^ 2) ^ 2 := by
    rw [show dy (logReg ε) = fun v => v.im / (‖v‖ ^ 2 + ε ^ 2) from funext (logReg_dy hε)]
    unfold dy
    have hnum : HasDerivAt (fun t : ℝ => (u + Complex.I * (t : ℂ)).im) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add u.im
    have hden : HasDerivAt (fun t : ℝ => ‖u + Complex.I * (t : ℂ)‖ ^ 2 + ε ^ 2) (2 * u.im) 0 := by
      rw [show (fun t : ℝ => ‖u + Complex.I * (t : ℂ)‖ ^ 2 + ε ^ 2) = fun t => u.re ^ 2 + ((u.im + t) ^ 2 + ε ^ 2) from
        funext fun t => by rw [norm_sq_eq_re_im]; simp; ring]
      exact (((((hasDerivAt_id (0 : ℝ)).const_add u.im).pow 2).add_const _).const_add _).congr_deriv (by simp only [id_eq]; ring)
    exact ((hnum.div hden (by simpa using hp.ne')).congr_deriv (by simp; ring)).deriv
  rw [hdxx, hdyy, norm_sq_eq_re_im]; ring

private lemma poisson_ker_integral {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∫ u in ball (0 : ℂ) R, (2 * ε ^ 2 / (‖u‖ ^ 2 + ε ^ 2) ^ 2) =
      2 * Real.pi * (1 - ε ^ 2 / (R ^ 2 + ε ^ 2)) := by
  have hm : AEStronglyMeasurable (fun u : ℂ => 2 * ε ^ 2 / (‖u‖ ^ 2 + ε ^ 2) ^ 2) (volume.restrict (ball 0 R)) :=
    (continuous_const.div ((continuous_norm.pow 2).add continuous_const |>.pow 2) fun u =>
      (pow_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε)) 2).ne').aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun u => by positivity) hm]
  have hrad := lintegral_ball_radial 0 hR.le (g := fun r => ENNReal.ofReal (2 * ε ^ 2 / (r ^ 2 + ε ^ 2) ^ 2))
    (ENNReal.measurable_ofReal.comp (measurable_const.div (((measurable_id.pow_const 2).add measurable_const).pow_const 2)))
  simp_rw [sub_zero] at hrad
  rw [show (∫⁻ u in ball (0 : ℂ) R, ENNReal.ofReal (2 * ε ^ 2 / (‖u‖ ^ 2 + ε ^ 2) ^ 2)) =
    ENNReal.ofReal (2 * Real.pi) * ∫⁻ r in Ioo (0 : ℝ) R, ENNReal.ofReal (r * (2 * ε ^ 2 / (r ^ 2 + ε ^ 2) ^ 2)) from by
      rw [hrad]; congr 1; exact setLIntegral_congr_fun measurableSet_Ioo fun r hr =>
        (ENNReal.ofReal_mul hr.1.le).symm]
  have hcont : ContinuousOn (fun r : ℝ => r * (2 * ε ^ 2 / (r ^ 2 + ε ^ 2) ^ 2)) (Icc 0 R) :=
    (continuous_id.mul (continuous_const.div (((continuous_pow 2).add continuous_const).pow 2) fun r =>
      (pow_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε)) 2).ne')).continuousOn
  have hint : IntegrableOn (fun r : ℝ => r * (2 * ε ^ 2 / (r ^ 2 + ε ^ 2) ^ 2)) (Ioo 0 R) volume :=
    (hcont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint
        (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr => by have := hr.1; positivity),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le]
  have hhd : ∀ r ∈ uIcc 0 R, HasDerivAt (fun t : ℝ => -(ε ^ 2 / (t ^ 2 + ε ^ 2)))
      (r * (2 * ε ^ 2 / (r ^ 2 + ε ^ 2) ^ 2)) r := fun r _ => by
    have hden : HasDerivAt (fun t : ℝ => t ^ 2 + ε ^ 2) (2 * r) r :=
      ((hasDerivAt_pow 2 r).add_const _).congr_deriv (by ring)
    exact ((hasDerivAt_const r (ε ^ 2)).div hden (by positivity)).neg.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hhd (hcont.intervalIntegrable_of_Icc hR.le)]
  rw [← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal (by
    have h0 : -(ε ^ 2 / (R ^ 2 + ε ^ 2)) - -(ε ^ 2 / (0 ^ 2 + ε ^ 2)) = 1 - ε ^ 2 / (R ^ 2 + ε ^ 2) := by
      rw [zero_pow (by norm_num), zero_add, div_self (sq_pos_of_pos hε).ne']; ring
    rw [h0]
    have : ε ^ 2 / (R ^ 2 + ε ^ 2) ≤ 1 := (div_le_one (by positivity)).2 (by nlinarith)
    nlinarith [Real.pi_pos])]
  field_simp [hε.ne']; ring

/-- Helper: bound on the difference integral in tendsto_poisson_ball. -/
private lemma poisson_ball_main_bd {q : ℂ → ℝ} {R ρ ρ0 M η ε C1 : ℝ}
    (hR : 0 < R) (hρ_pos : 0 < ρ) (hρ_le_R : ρ ≤ R) (hρ0_le : ρ ≤ ρ0)
    (hM0 : 0 ≤ M) (hη : 0 < η) (hε0 : 0 < ε) (hC1 : 0 < C1)
    (hq_c : ContinuousOn q (closedBall 0 R))
    (hM : ∀ x ∈ closedBall 0 R, ‖q x‖ ≤ M)
    (hρ : ∀ ⦃x : ℂ⦄, dist x 0 < ρ0 → dist (q x) (q 0) < η / 2)
    (hC1_eq : C1 = 1 + 4 * (M + 1) * (volume.real (ball (0 : ℂ) R) + 1))
    (hε_ρ : ε ^ 2 ≤ ρ ^ 4 * (η / (4 * C1))) :
    |(1 / (2 * Real.pi)) * ∫ u in ball (0 : ℂ) R, (2 * ε ^ 2 / (‖u‖ ^ 2 + ε ^ 2) ^ 2) * (q u - q 0)| ≤ 3 * η / 4 := by
  set Kε : ℂ → ℝ := fun u => 2 * ε ^ 2 / (‖u‖ ^ 2 + ε ^ 2) ^ 2
  have hKpos : ∀ u : ℂ, 0 < Kε u := fun u =>
    div_pos (by positivity) (pow_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε0)) 2)
  have hKε_c : Continuous Kε :=
    continuous_const.div (((continuous_norm.pow 2).add continuous_const).pow 2) fun u =>
      (pow_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε0)) 2).ne'
  have hi_K : IntegrableOn Kε (ball (0 : ℂ) R) volume :=
    (hKε_c.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
  have hi_abs_R : IntegrableOn (fun u => Kε u * |q u - q 0|) (ball (0 : ℂ) R) volume :=
    ((hKε_c.continuousOn.mul (hq_c.sub continuousOn_const).abs).integrableOn_compact
      (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
  rw [abs_mul, abs_of_pos (by positivity)]
  have hsplit : ∫ u in ball (0 : ℂ) R, Kε u * |q u - q 0| =
      (∫ u in ball (0 : ℂ) ρ, Kε u * |q u - q 0|) +
      (∫ u in ball (0 : ℂ) R \ ball (0 : ℂ) ρ, Kε u * |q u - q 0|) := by
    have hdisj : Disjoint (ball (0 : ℂ) ρ) (ball (0 : ℂ) R \ ball (0 : ℂ) ρ) :=
      disjoint_iff_inter_eq_empty.2 (by ext u; simp)
    have hu : ball (0 : ℂ) ρ ∪ (ball (0 : ℂ) R \ ball (0 : ℂ) ρ) = ball (0 : ℂ) R :=
      union_sdiff_cancel (ball_subset_ball hρ_le_R)
    rw [← setIntegral_union hdisj (measurableSet_ball.diff measurableSet_ball)
      (hi_abs_R.mono_set (ball_subset_ball hρ_le_R)) (hi_abs_R.mono_set sdiff_subset), hu]
  have hpart1 : (1 / (2 * Real.pi)) * ∫ u in ball (0 : ℂ) ρ, Kε u * |q u - q 0| ≤ η / 2 := by
    have h1 := setIntegral_mono_on (hi_abs_R.mono_set (ball_subset_ball hρ_le_R))
      ((hi_K.mono_set (ball_subset_ball hρ_le_R)).const_mul (η / 2))
      measurableSet_ball fun u hu => by
        have hu' : ‖u‖ < ρ := by simpa [mem_ball_zero_iff] using hu
        have hd : dist u 0 < ρ0 := by rw [dist_zero_right]; exact lt_of_lt_of_le hu' hρ0_le
        have hq := (hρ hd).le; rw [Real.dist_eq] at hq
        exact mul_le_mul_of_nonneg_left hq (hKpos u).le |> fun h => by linarith
    have h2 : ∫ u in ball (0 : ℂ) ρ, Kε u ≤ ∫ u in ball (0 : ℂ) R, Kε u :=
      setIntegral_mono_set hi_K (Eventually.of_forall fun u => (hKpos u).le)
        (Eventually.of_forall fun _ h => ball_subset_ball hρ_le_R h)
    have h3 : ∫ u in ball (0 : ℂ) R, Kε u ≤ 2 * Real.pi := by
      rw [poisson_ker_integral hR hε0]
      have : 0 ≤ ε ^ 2 / (R ^ 2 + ε ^ 2) := by positivity
      nlinarith [Real.pi_pos]
    rw [integral_const_mul] at h1
    calc (1 / (2 * Real.pi)) * ∫ u in ball (0 : ℂ) ρ, Kε u * |q u - q 0|
        ≤ (1 / (2 * Real.pi)) * (η / 2 * ∫ u in ball (0 : ℂ) ρ, Kε u) := by gcongr
      _ ≤ (1 / (2 * Real.pi)) * (η / 2 * (2 * Real.pi)) := by gcongr; linarith
      _ = η / 2 := by field_simp [Real.pi_ne_zero]
  have hpart2 : (1 / (2 * Real.pi)) * ∫ u in ball (0 : ℂ) R \ ball (0 : ℂ) ρ, Kε u * |q u - q 0| ≤ η / 4 := by
    have hfinR : IsFiniteMeasure (volume.restrict (ball (0 : ℂ) R \ ball (0 : ℂ) ρ)) :=
      ⟨by rw [Measure.restrict_apply_univ]
          exact lt_of_le_of_lt (measure_mono (sdiff_subset.trans ball_subset_closedBall)) (isCompact_closedBall 0 R).measure_lt_top⟩
    have h1 := setIntegral_mono_on (hi_abs_R.mono_set sdiff_subset)
      (integrable_const ((2 * ε ^ 2 / ρ ^ 4) * (2 * (M + 1))))
      (measurableSet_ball.diff measurableSet_ball) fun u hu => by
        have hge : ρ ≤ ‖u‖ := by
          have := hu.2; rwa [mem_ball_zero_iff, not_lt] at this
        have hku : Kε u ≤ 2 * ε ^ 2 / ρ ^ 4 := by
          unfold Kε; refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
          have : ρ ^ 2 ≤ ‖u‖ ^ 2 + ε ^ 2 := by nlinarith [norm_nonneg u, sq_nonneg ε]
          nlinarith
        have hqu : |q u - q 0| ≤ 2 * (M + 1) := by
          have h1' : |q u| ≤ M := by simpa [Real.norm_eq_abs] using hM u (ball_subset_closedBall hu.1)
          have h2' : |q 0| ≤ M := by simpa [Real.norm_eq_abs] using hM 0 (mem_closedBall_self hR.le)
          linarith [abs_sub (q u) (q 0)]
        exact mul_le_mul hku hqu (abs_nonneg _) (by positivity)
    rw [setIntegral_const, smul_eq_mul, mul_comm] at h1
    have hvr : volume.real (ball (0 : ℂ) R \ ball (0 : ℂ) ρ) ≤ volume.real (ball (0 : ℂ) R) :=
      measureReal_mono sdiff_subset (lt_of_le_of_lt (measure_mono ball_subset_closedBall) (isCompact_closedBall 0 R).measure_lt_top).ne
    have hpi_ge : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    calc (1 / (2 * Real.pi)) * ∫ u in ball (0 : ℂ) R \ ball (0 : ℂ) ρ, Kε u * |q u - q 0|
        ≤ 1 * ((2 * ε ^ 2 / ρ ^ 4) * (2 * (M + 1)) * volume.real (ball (0 : ℂ) R \ ball (0 : ℂ) ρ)) := by
            refine mul_le_mul (by rw [div_le_one (by positivity)]; exact hpi_ge) h1
              (setIntegral_nonneg (measurableSet_ball.diff measurableSet_ball) fun u _ => by positivity) (by norm_num)
      _ = (ε ^ 2 / ρ ^ 4) * (4 * (M + 1)) * volume.real (ball (0 : ℂ) R \ ball (0 : ℂ) ρ) := by ring
      _ ≤ (ε ^ 2 / ρ ^ 4) * (4 * (M + 1)) * (volume.real (ball (0 : ℂ) R) + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (ε ^ 2 / ρ ^ 4) * (4 * (M + 1) * (volume.real (ball (0 : ℂ) R) + 1)) := by ring
      _ ≤ (ε ^ 2 / ρ ^ 4) * C1 := by
            rw [hC1_eq]; refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ ((ρ ^ 4 * (η / (4 * C1))) / ρ ^ 4) * C1 := by gcongr
      _ = η / 4 := by field_simp [hρ_pos.ne', hC1.ne']
  have habs : |∫ u in ball (0 : ℂ) R, Kε u * (q u - q 0)| ≤ ∫ u in ball (0 : ℂ) R, Kε u * |q u - q 0| := by
    have h := norm_integral_le_integral_norm (fun u : ℂ => Kε u * (q u - q 0)) (μ := volume.restrict (ball 0 R))
    simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (hKpos _)] at h
    exact h
  have hmul := mul_le_mul_of_nonneg_left habs (show (0 : ℝ) ≤ 1 / (2 * Real.pi) by positivity)
  rw [hsplit, mul_add] at hmul; linarith

/-- Approximate identity: (1/(2π)) ∫_{ball 0 R} (2 ε^2 / (‖u‖^2 + ε^2)^2) * q u du → q 0 as ε → 0+. -/
lemma tendsto_poisson_ball {q : ℂ → ℝ} {R : ℝ} (hR : 0 < R) (hq_c : ContinuousOn q (closedBall 0 R)) :
    Tendsto (fun ε : ℝ => (1 / (2 * Real.pi)) * ∫ u in ball (0 : ℂ) R,
        (2 * ε ^ 2 / (‖u‖ ^ 2 + ε ^ 2) ^ 2) * q u) (𝓝[>] 0) (𝓝 (q 0)) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hq_c
  have hM0 : 0 ≤ M := le_trans (norm_nonneg (q 0)) (hM 0 (mem_closedBall_self hR.le))
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  have hq0_ca : ContinuousAt q 0 := hq_c.continuousAt (closedBall_mem_nhds 0 hR)
  obtain ⟨ρ0, hρ0, hρ⟩ := Metric.continuousAt_iff.1 hq0_ca (η / 2) (by positivity)
  set ρ := min ρ0 R
  have hρ_pos : 0 < ρ := by positivity
  have hρ_le_R : ρ ≤ R := min_le_right _ _
  set C1 := 1 + 4 * (M + 1) * (volume.real (ball (0 : ℂ) R) + 1)
  have hC1 : 0 < C1 := by positivity
  refine ⟨min (ρ / 2) (min (ρ ^ 2 * Real.sqrt (η / (4 * C1))) (R * Real.sqrt (η / (8 * (M + 1))))), by positivity, fun ε hε_pos hε_lt => ?_⟩
  have hε0 : 0 < ε := hε_pos
  rw [Real.dist_eq, sub_zero, abs_of_pos hε0] at hε_lt
  have hε_ρ : ε ^ 2 ≤ ρ ^ 4 * (η / (4 * C1)) := by
    have h1 : ε < ρ ^ 2 * Real.sqrt (η / (4 * C1)) :=
      lt_of_lt_of_le hε_lt ((min_le_right _ _).trans (min_le_left _ _))
    have := pow_le_pow_left₀ hε0.le h1.le 2
    rw [mul_pow, Real.sq_sqrt (by positivity), show (ρ ^ 2) ^ 2 = ρ ^ 4 by ring] at this; exact this
  have hε_R : ε ^ 2 ≤ R ^ 2 * (η / (8 * (M + 1))) := by
    have h1 : ε < R * Real.sqrt (η / (8 * (M + 1))) :=
      lt_of_lt_of_le hε_lt ((min_le_right _ _).trans (min_le_right _ _))
    have := pow_le_pow_left₀ hε0.le h1.le 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at this; exact this
  set Kε : ℂ → ℝ := fun u => 2 * ε ^ 2 / (‖u‖ ^ 2 + ε ^ 2) ^ 2
  have hKε_c : Continuous Kε :=
    continuous_const.div (((continuous_norm.pow 2).add continuous_const).pow 2) fun u =>
      (pow_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε0)) 2).ne'
  have hi_Kq : IntegrableOn (fun u => Kε u * q u) (ball (0 : ℂ) R) volume :=
    ((hKε_c.continuousOn.mul hq_c).integrableOn_compact (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
  have hi_K : IntegrableOn Kε (ball (0 : ℂ) R) volume :=
    (hKε_c.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
  have hrew : (1 / (2 * Real.pi)) * (∫ u in ball (0 : ℂ) R, Kε u * q u) - q 0 =
      (1 / (2 * Real.pi)) * (∫ u in ball (0 : ℂ) R, Kε u * (q u - q 0)) -
      (ε ^ 2 / (R ^ 2 + ε ^ 2)) * q 0 := by
    have h1 : ∫ u in ball (0 : ℂ) R, Kε u * (q u - q 0) =
        (∫ u in ball (0 : ℂ) R, Kε u * q u) - q 0 * ∫ u in ball (0 : ℂ) R, Kε u := by
      have : (fun u => Kε u * (q u - q 0)) = fun u => Kε u * q u - q 0 * Kε u := funext fun u => by ring
      rw [this, integral_sub hi_Kq (hi_K.const_mul (q 0)), integral_const_mul]
    rw [h1, poisson_ker_integral hR hε0]; field_simp [Real.pi_ne_zero]; ring
  rw [Real.dist_eq]
  change |(1 / (2 * Real.pi)) * (∫ u in ball (0 : ℂ) R, Kε u * q u) - q 0| < η
  rw [hrew]
  have htail_bd : |(ε ^ 2 / (R ^ 2 + ε ^ 2)) * q 0| ≤ η / 8 := by
    rw [abs_mul, abs_of_pos (div_pos (sq_pos_of_pos hε0) (add_pos (sq_pos_of_pos hR) (sq_pos_of_pos hε0)))]
    have hq0_le : |q 0| ≤ M + 1 := by
      have : |q 0| ≤ M := by simpa [Real.norm_eq_abs] using hM 0 (mem_closedBall_self hR.le)
      linarith
    have hfrac : ε ^ 2 / (R ^ 2 + ε ^ 2) ≤ ε ^ 2 / R ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg ε) (sq_pos_of_pos hR) (by linarith [sq_nonneg ε])
    calc ε ^ 2 / (R ^ 2 + ε ^ 2) * |q 0|
        ≤ ε ^ 2 / R ^ 2 * (M + 1) := mul_le_mul hfrac hq0_le (abs_nonneg _) (by positivity)
      _ ≤ (R ^ 2 * (η / (8 * (M + 1)))) / R ^ 2 * (M + 1) :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hε_R (sq_nonneg R)) (by linarith)
      _ = η / 8 := by field_simp [hR.ne', show M + 1 ≠ 0 by linarith]
  have hmain_bd := poisson_ball_main_bd hR hρ_pos hρ_le_R (min_le_left _ _) hM0 hη hε0 hC1 hq_c hM hρ rfl hε_ρ
  calc |((1 / (2 * Real.pi)) * ∫ u in ball (0 : ℂ) R, Kε u * (q u - q 0)) - (ε ^ 2 / (R ^ 2 + ε ^ 2)) * q 0|
      ≤ |(1 / (2 * Real.pi)) * ∫ u in ball (0 : ℂ) R, Kε u * (q u - q 0)| +
        |(ε ^ 2 / (R ^ 2 + ε ^ 2)) * q 0| := abs_sub _ _
    _ ≤ 3 * η / 4 + η / 8 := add_le_add hmain_bd htail_bd
    _ < η := by linarith

/-- Pointwise Laplacian of the log kernel vanishes away from the pole: Δ_z log ‖z - w‖ = 0. -/
lemma log_norm_laplacian_eq_zero {z w : ℂ} (hzw : z ≠ w) :
    dx (dx (fun ζ => Real.log ‖ζ - w‖)) z + dy (dy (fun ζ => Real.log ‖ζ - w‖)) z = 0 := by
  have hd_pos : 0 < ‖z - w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hzw))
  have hdx_ev : (dx (fun ζ => Real.log ‖ζ - w‖)) =ᶠ[𝓝 z] fun ζ => (ζ - w).re / ‖ζ - w‖ ^ 2 := by
    filter_upwards [isOpen_ne.mem_nhds hzw] with ζ hζ
    have hp : 0 < ‖ζ - w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hζ))
    have h1 : HasDerivAt (fun t : ℝ => ‖ζ + (t : ℂ) - w‖ ^ 2) (2 * (ζ - w).re) 0 := by
      rw [show (fun t : ℝ => ‖ζ + (t : ℂ) - w‖ ^ 2) = fun t => ((ζ - w).re + t) ^ 2 + (ζ - w).im ^ 2 from
        funext fun t => by rw [norm_sq_eq_re_im]; simp; ring]
      exact ((((hasDerivAt_id (0 : ℝ)).const_add (ζ - w).re).pow 2).add_const _).congr_deriv (by simp only [id_eq]; ring)
    have heq : (fun t : ℝ => Real.log ‖ζ + (t : ℂ) - w‖) = fun t : ℝ => (1 / 2 : ℝ) * Real.log (‖ζ + (t : ℂ) - w‖ ^ 2) :=
      funext fun t => by rw [Real.log_pow]; ring
    unfold dx; rw [heq]; exact ((h1.log (by simpa using hp.ne')).const_mul (1 / 2 : ℝ) |>.congr_deriv (by simp; ring)).deriv
  have hdy_ev : (dy (fun ζ => Real.log ‖ζ - w‖)) =ᶠ[𝓝 z] fun ζ => (ζ - w).im / ‖ζ - w‖ ^ 2 := by
    filter_upwards [isOpen_ne.mem_nhds hzw] with ζ hζ
    have hp : 0 < ‖ζ - w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hζ))
    have h1 : HasDerivAt (fun t : ℝ => ‖ζ + Complex.I * (t : ℂ) - w‖ ^ 2) (2 * (ζ - w).im) 0 := by
      rw [show (fun t : ℝ => ‖ζ + Complex.I * (t : ℂ) - w‖ ^ 2) = fun t => (ζ - w).re ^ 2 + ((ζ - w).im + t) ^ 2 from
        funext fun t => by rw [norm_sq_eq_re_im]; simp; ring]
      exact ((((hasDerivAt_id (0 : ℝ)).const_add (ζ - w).im).pow 2).const_add _).congr_deriv (by simp only [id_eq]; ring)
    have heq : (fun t : ℝ => Real.log ‖ζ + Complex.I * (t : ℂ) - w‖) = fun t : ℝ => (1 / 2 : ℝ) * Real.log (‖ζ + Complex.I * (t : ℂ) - w‖ ^ 2) :=
      funext fun t => by rw [Real.log_pow]; ring
    unfold dy; rw [heq]; exact ((h1.log (by simpa using hp.ne')).const_mul (1 / 2 : ℝ) |>.congr_deriv (by simp; ring)).deriv
  have hdxx : dx (dx (fun ζ => Real.log ‖ζ - w‖)) z = (‖z - w‖ ^ 2 - 2 * (z - w).re ^ 2) / ‖z - w‖ ^ 4 := by
    have ht : Tendsto (fun t : ℝ => z + (t : ℂ)) (𝓝 0) (𝓝 z) := by
      simpa using (Complex.continuous_ofReal.continuousAt.tendsto (x := (0 : ℝ))).const_add z
    have hev_t : (fun t : ℝ => dx (fun ζ => Real.log ‖ζ - w‖) (z + (t : ℂ))) =ᶠ[𝓝 (0 : ℝ)]
        fun t : ℝ => (z + (t : ℂ) - w).re / ‖z + (t : ℂ) - w‖ ^ 2 :=
      Filter.Tendsto.eventually ht hdx_ev
    change deriv (fun t : ℝ => dx (fun ζ => Real.log ‖ζ - w‖) (z + (t : ℂ))) 0 = _
    rw [hev_t.deriv_eq]
    have hnum : HasDerivAt (fun t : ℝ => (z + (t : ℂ) - w).re) 1 0 := by
      rw [show (fun t : ℝ => (z + (t : ℂ) - w).re) = fun t => (z.re - w.re) + t from
        funext fun t => by simp; ring]
      exact (hasDerivAt_id (0 : ℝ)).const_add (z.re - w.re)
    have hden : HasDerivAt (fun t : ℝ => ‖z + (t : ℂ) - w‖ ^ 2) (2 * (z - w).re) 0 := by
      rw [show (fun t : ℝ => ‖z + (t : ℂ) - w‖ ^ 2) = fun t => ((z - w).re + t) ^ 2 + (z - w).im ^ 2 from
        funext fun t => by rw [norm_sq_eq_re_im]; simp; ring]
      exact ((((hasDerivAt_id (0 : ℝ)).const_add (z - w).re).pow 2).add_const _).congr_deriv (by simp only [id_eq]; ring)
    exact ((hnum.div hden (by simpa using hd_pos.ne')).congr_deriv (by simp; ring)).deriv
  have hdyy : dy (dy (fun ζ => Real.log ‖ζ - w‖)) z = (‖z - w‖ ^ 2 - 2 * (z - w).im ^ 2) / ‖z - w‖ ^ 4 := by
    have ht : Tendsto (fun t : ℝ => z + Complex.I * (t : ℂ)) (𝓝 0) (𝓝 z) := by
      simpa using ((Complex.continuous_ofReal.continuousAt.tendsto (x := (0 : ℝ))).const_mul Complex.I).const_add z
    have hev_t : (fun t : ℝ => dy (fun ζ => Real.log ‖ζ - w‖) (z + Complex.I * (t : ℂ))) =ᶠ[𝓝 (0 : ℝ)]
        fun t : ℝ => (z + Complex.I * (t : ℂ) - w).im / ‖z + Complex.I * (t : ℂ) - w‖ ^ 2 :=
      Filter.Tendsto.eventually ht hdy_ev
    change deriv (fun t : ℝ => dy (fun ζ => Real.log ‖ζ - w‖) (z + Complex.I * (t : ℂ))) 0 = _
    rw [hev_t.deriv_eq]
    have hnum : HasDerivAt (fun t : ℝ => (z + Complex.I * (t : ℂ) - w).im) 1 0 := by
      rw [show (fun t : ℝ => (z + Complex.I * (t : ℂ) - w).im) = fun t => (z.im - w.im) + t from
        funext fun t => by simp; ring]
      exact (hasDerivAt_id (0 : ℝ)).const_add (z.im - w.im)
    have hden : HasDerivAt (fun t : ℝ => ‖z + Complex.I * (t : ℂ) - w‖ ^ 2) (2 * (z - w).im) 0 := by
      rw [show (fun t : ℝ => ‖z + Complex.I * (t : ℂ) - w‖ ^ 2) = fun t => (z - w).re ^ 2 + ((z - w).im + t) ^ 2 from
        funext fun t => by rw [norm_sq_eq_re_im]; simp; ring]
      exact ((((hasDerivAt_id (0 : ℝ)).const_add (z - w).im).pow 2).const_add _).congr_deriv (by simp only [id_eq]; ring)
    exact ((hnum.div hden (by simpa using hd_pos.ne')).congr_deriv (by simp; ring)).deriv
  rw [hdxx, hdyy, norm_sq_eq_re_im]; ring

/-- Pointwise Laplacian of the reflected log kernel vanishes away from the pole: Δ_z log ‖1 - conj w * z‖ = 0. -/
lemma log_mobius_laplacian_eq_zero {z w : ℂ} (hm : 1 - starRingEnd ℂ w * z ≠ 0) :
    dx (dx (fun ζ => Real.log ‖1 - starRingEnd ℂ w * ζ‖)) z +
    dy (dy (fun ζ => Real.log ‖1 - starRingEnd ℂ w * ζ‖)) z = 0 := by
  by_cases hw0 : w = 0
  · subst hw0; simp [dx, dy]
  have hcw : starRingEnd ℂ w ≠ 0 := (map_ne_zero_iff (starRingEnd ℂ) (starRingEnd ℂ).injective).2 hw0
  set w' : ℂ := 1 / starRingEnd ℂ w
  have hzw' : z ≠ w' := fun h => hm (by rw [h]; unfold w'; field_simp [hcw]; ring)
  have hev_fn : ∀ ζ : ℂ, ζ ≠ w' →
      Real.log ‖1 - starRingEnd ℂ w * ζ‖ = Real.log ‖w‖ + Real.log ‖ζ - w'‖ := fun ζ hζ => by
    have hfac : 1 - starRingEnd ℂ w * ζ = (-starRingEnd ℂ w) * (ζ - w') := by
      unfold w'; field_simp [hcw]; ring
    rw [hfac, norm_mul, norm_neg, Complex.norm_conj]
    exact Real.log_mul (norm_pos_iff.2 hw0).ne' (norm_pos_iff.2 (sub_ne_zero.2 hζ)).ne'
  have hdx_ev : dx (fun ζ => Real.log ‖1 - starRingEnd ℂ w * ζ‖) =ᶠ[𝓝 z] dx (fun ζ => Real.log ‖ζ - w'‖) := by
    filter_upwards [isOpen_ne.mem_nhds hzw'] with ζ hζ
    have htx : Tendsto (fun t : ℝ => ζ + (t : ℂ)) (𝓝 0) (𝓝 ζ) := by
      simpa using (Complex.continuous_ofReal.continuousAt.tendsto (x := (0 : ℝ))).const_add ζ
    have hev_t : (fun t : ℝ => Real.log ‖1 - starRingEnd ℂ w * (ζ + (t : ℂ))‖) =ᶠ[𝓝 (0 : ℝ)]
        fun t : ℝ => Real.log ‖w‖ + Real.log ‖ζ + (t : ℂ) - w'‖ :=
      (Filter.Tendsto.eventually htx (isOpen_ne.mem_nhds hζ)).mono fun t ht => hev_fn _ ht
    unfold dx; rw [hev_t.deriv_eq, deriv_const_add]
  have hdy_ev : dy (fun ζ => Real.log ‖1 - starRingEnd ℂ w * ζ‖) =ᶠ[𝓝 z] dy (fun ζ => Real.log ‖ζ - w'‖) := by
    filter_upwards [isOpen_ne.mem_nhds hzw'] with ζ hζ
    have hty : Tendsto (fun t : ℝ => ζ + Complex.I * (t : ℂ)) (𝓝 0) (𝓝 ζ) := by
      simpa using ((Complex.continuous_ofReal.continuousAt.tendsto (x := (0 : ℝ))).const_mul Complex.I).const_add ζ
    have hev_t : (fun t : ℝ => Real.log ‖1 - starRingEnd ℂ w * (ζ + Complex.I * (t : ℂ))‖) =ᶠ[𝓝 (0 : ℝ)]
        fun t : ℝ => Real.log ‖w‖ + Real.log ‖ζ + Complex.I * (t : ℂ) - w'‖ :=
      (Filter.Tendsto.eventually hty (isOpen_ne.mem_nhds hζ)).mono fun t ht => hev_fn _ ht
    unfold dy; rw [hev_t.deriv_eq, deriv_const_add]
  have htx : Tendsto (fun t : ℝ => z + (t : ℂ)) (𝓝 0) (𝓝 z) := by
    simpa using (Complex.continuous_ofReal.continuousAt.tendsto (x := (0 : ℝ))).const_add z
  have hty : Tendsto (fun t : ℝ => z + Complex.I * (t : ℂ)) (𝓝 0) (𝓝 z) := by
    simpa using ((Complex.continuous_ofReal.continuousAt.tendsto (x := (0 : ℝ))).const_mul Complex.I).const_add z
  have hdxx : dx (dx (fun ζ => Real.log ‖1 - starRingEnd ℂ w * ζ‖)) z = dx (dx (fun ζ => Real.log ‖ζ - w'‖)) z := by
    have hev_t : (fun t : ℝ => dx (fun ζ => Real.log ‖1 - starRingEnd ℂ w * ζ‖) (z + (t : ℂ))) =ᶠ[𝓝 (0 : ℝ)]
        fun t : ℝ => dx (fun ζ => Real.log ‖ζ - w'‖) (z + (t : ℂ)) :=
      Filter.Tendsto.eventually htx hdx_ev
    unfold dx; exact hev_t.deriv_eq
  have hdyy : dy (dy (fun ζ => Real.log ‖1 - starRingEnd ℂ w * ζ‖)) z = dy (dy (fun ζ => Real.log ‖ζ - w'‖)) z := by
    have hev_t : (fun t : ℝ => dy (fun ζ => Real.log ‖1 - starRingEnd ℂ w * ζ‖) (z + Complex.I * (t : ℂ))) =ᶠ[𝓝 (0 : ℝ)]
        fun t : ℝ => dy (fun ζ => Real.log ‖ζ - w'‖) (z + Complex.I * (t : ℂ)) :=
      Filter.Tendsto.eventually hty hdy_ev
    unfold dy; exact hev_t.deriv_eq
  rw [hdxx, hdyy]; exact log_norm_laplacian_eq_zero hzw'

private lemma newtonian_log_int {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun u : ℂ => Real.log ‖u‖) (ball (0 : ℂ) (2 * R)) volume := by
  have hfin : IsFiniteMeasure (volume.restrict (ball (0 : ℂ) (2 * R))) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact lt_of_le_of_lt (measure_mono ball_subset_closedBall) (isCompact_closedBall 0 (2 * R)).measure_lt_top⟩
  have hdom : IntegrableOn (fun u : ℂ => Real.log (max 1 (2 * R)) + 2 * ‖u - 0‖⁻¹) (ball (0 : ℂ) (2 * R)) volume :=
    (integrable_const _).add ((integral_inv_norm_ball 0 (by positivity : 0 ≤ 2 * R)).1.const_mul 2)
  refine hdom.mono' (Real.measurable_log.comp measurable_norm).aestronglyMeasurable ?_
  have hne : ∀ᵐ u ∂(volume.restrict (ball (0 : ℂ) (2 * R))), u ≠ 0 := by
    refine ae_restrict_of_ae ?_; rw [ae_iff]; simp [measure_singleton]
  filter_upwards [ae_restrict_mem measurableSet_ball, hne] with u hu hne'
  have hup : 0 < ‖u‖ := norm_pos_iff.2 hne'
  have hlt : ‖u‖ < 2 * R := by simpa [mem_ball_zero_iff] using hu
  rw [Real.norm_eq_abs, sub_zero]
  by_cases h1 : ‖u‖ ≤ 1
  · linarith [abs_log_le_two_inv hup h1, Real.log_nonneg (le_max_left (1 : ℝ) (2 * R))]
  · push Not at h1; rw [abs_of_nonneg (Real.log_nonneg h1.le)]
    linarith [Real.log_le_log hup (hlt.le.trans (le_max_right 1 (2 * R))), inv_nonneg.2 hup.le]

private lemma newtonian_diff_conv {R Mq Mq1 : ℝ} (hR : 0 < R) {q : ℂ → ℝ}
    (hq : ContDiff ℝ 1 q) (_hMq0 : 0 ≤ Mq) (_hMq10 : 0 ≤ Mq1)
    (hMq : ∀ z : ℂ, |q z| ≤ Mq) (hMq1 : ∀ z : ℂ, ‖fderiv ℝ q z‖ ≤ Mq1) (z : ℂ) :
    HasFDerivAt (fun ζ => ∫ u in ball (0 : ℂ) (2 * R), Real.log ‖u‖ * q (ζ - u))
      (∫ u in ball (0 : ℂ) (2 * R), Real.log ‖u‖ • fderiv ℝ q (z - u)) z := by
  have hlog_int := newtonian_log_int hR
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ) univ_mem
    (F := fun ζ u => Real.log ‖u‖ * q (ζ - u))
    (F' := fun ζ u => Real.log ‖u‖ • fderiv ℝ q (ζ - u))
    (bound := fun u => |Real.log ‖u‖| * Mq1) ?_ ?_ ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun ζ =>
      hlog_int.aestronglyMeasurable.mul (hq.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · refine (hlog_int.norm.mul_const Mq).mono'
      (hlog_int.aestronglyMeasurable.mul (hq.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall fun u => by rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hMq _) (abs_nonneg _))
  · exact hlog_int.aestronglyMeasurable.smul
      ((hq.continuous_fderiv (by norm_num)).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · exact Eventually.of_forall fun u ζ _ => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hMq1 _) (abs_nonneg _)
  · exact hlog_int.norm.mul_const Mq1
  · exact Eventually.of_forall fun u ζ _ => by
      have hsub : HasFDerivAt (fun ξ : ℂ => ξ - u) (ContinuousLinearMap.id ℝ ℂ) ζ :=
        (hasFDerivAt_id ζ).sub_const u
      have hcomp := (((hq.differentiable (by norm_num)).differentiableAt (x := ζ - u)).hasFDerivAt.comp ζ hsub)
      exact (hcomp.const_mul (Real.log ‖u‖)).congr_fderiv (by ext v; simp [smul_eq_mul])

private lemma newtonian_dx_conv {R Mq Mq1 : ℝ} (hR : 0 < R) {q : ℂ → ℝ}
    (hq : ContDiff ℝ 1 q) (hMq0 : 0 ≤ Mq) (hMq10 : 0 ≤ Mq1)
    (hMq : ∀ z : ℂ, |q z| ≤ Mq) (hMq1 : ∀ z : ℂ, ‖fderiv ℝ q z‖ ≤ Mq1) (z : ℂ) :
    dx (fun ζ => (1 / (2 * Real.pi)) * ∫ u in ball (0 : ℂ) (2 * R), Real.log ‖u‖ * q (ζ - u)) z =
      (1 / (2 * Real.pi)) * ∫ u in ball (0 : ℂ) (2 * R), Real.log ‖u‖ * dx q (z - u) := by
  have hlog_int := newtonian_log_int hR
  have hfd := (newtonian_diff_conv hR hq hMq0 hMq10 hMq hMq1 z).const_mul (1 / (2 * Real.pi))
  rw [dx_eq_fderiv hfd.differentiableAt, hfd.fderiv]
  simp only [smul_apply, smul_eq_mul]
  congr 1
  have hiF' : IntegrableOn (fun u : ℂ => Real.log ‖u‖ • fderiv ℝ q (z - u)) (ball (0 : ℂ) (2 * R)) volume :=
    (hlog_int.norm.mul_const Mq1).mono'
      (hlog_int.aestronglyMeasurable.smul ((hq.continuous_fderiv (by norm_num)).comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall fun u => by rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hMq1 _) (abs_nonneg _))
  rw [ContinuousLinearMap.integral_apply hiF' 1]
  congr 1; funext u; simp only [smul_apply, smul_eq_mul]
  rw [← dx_eq_fderiv ((hq.differentiable (by norm_num)).differentiableAt)]

private lemma newtonian_dy_conv {R Mq Mq1 : ℝ} (hR : 0 < R) {q : ℂ → ℝ}
    (hq : ContDiff ℝ 1 q) (hMq0 : 0 ≤ Mq) (hMq10 : 0 ≤ Mq1)
    (hMq : ∀ z : ℂ, |q z| ≤ Mq) (hMq1 : ∀ z : ℂ, ‖fderiv ℝ q z‖ ≤ Mq1) (z : ℂ) :
    dy (fun ζ => (1 / (2 * Real.pi)) * ∫ u in ball (0 : ℂ) (2 * R), Real.log ‖u‖ * q (ζ - u)) z =
      (1 / (2 * Real.pi)) * ∫ u in ball (0 : ℂ) (2 * R), Real.log ‖u‖ * dy q (z - u) := by
  have hlog_int := newtonian_log_int hR
  have hfd := (newtonian_diff_conv hR hq hMq0 hMq10 hMq hMq1 z).const_mul (1 / (2 * Real.pi))
  rw [dy_eq_fderiv hfd.differentiableAt, hfd.fderiv]
  simp only [smul_apply, smul_eq_mul]
  congr 1
  have hiF' : IntegrableOn (fun u : ℂ => Real.log ‖u‖ • fderiv ℝ q (z - u)) (ball (0 : ℂ) (2 * R)) volume :=
    (hlog_int.norm.mul_const Mq1).mono'
      (hlog_int.aestronglyMeasurable.smul ((hq.continuous_fderiv (by norm_num)).comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall fun u => by rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hMq1 _) (abs_nonneg _))
  rw [ContinuousLinearMap.integral_apply hiF' Complex.I]
  congr 1; funext u; simp only [smul_apply, smul_eq_mul]
  rw [← dy_eq_fderiv ((hq.differentiable (by norm_num)).differentiableAt)]

private lemma tendsto_logReg_ball {R Mq : ℝ} (hR : 0 < R) {q : ℂ → ℝ}
    (hqc : Continuous q) (_hMq0 : 0 ≤ Mq) (hMq : ∀ z : ℂ, |q z| ≤ Mq) :
    Tendsto (fun ε : ℝ => ∫ u in ball (0 : ℂ) (2 * R), logReg ε u * q u) (𝓝[>] 0)
      (𝓝 (∫ u in ball (0 : ℂ) (2 * R), Real.log ‖u‖ * q u)) := by
  have hfin : IsFiniteMeasure (volume.restrict (ball (0 : ℂ) (2 * R))) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact lt_of_le_of_lt (measure_mono ball_subset_closedBall) (isCompact_closedBall 0 (2 * R)).measure_lt_top⟩
  refine tendsto_integral_filter_of_dominated_convergence (fun u => (Real.log (max 1 ((2 * R) ^ 2 + 1)) + 2 * ‖u - 0‖⁻¹) * Mq) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact ((logReg_contDiff hε).continuous.mul hqc).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
    have hne : ∀ᵐ u ∂(volume.restrict (ball (0 : ℂ) (2 * R))), u ≠ 0 := by
      refine ae_restrict_of_ae ?_; rw [ae_iff]; simp [measure_singleton]
    filter_upwards [ae_restrict_mem measurableSet_ball, hne] with u hu hne'
    have hup : 0 < ‖u‖ := norm_pos_iff.2 hne'
    have hlt : ‖u‖ < 2 * R := by simpa [mem_ball_zero_iff] using hu
    rw [Real.norm_eq_abs, abs_mul, sub_zero]
    refine mul_le_mul ?_ (hMq u) (abs_nonneg _)
      (add_nonneg (Real.log_nonneg (le_max_left 1 _)) (by positivity))
    unfold logReg
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hlow : ‖u‖ ^ 2 ≤ ‖u‖ ^ 2 + ε ^ 2 := by linarith [sq_nonneg ε]
    have hhi : ‖u‖ ^ 2 + ε ^ 2 ≤ (2 * R) ^ 2 + 1 := by nlinarith [hε.1, hε.2]
    by_cases h1 : ‖u‖ ^ 2 + ε ^ 2 ≤ 1
    · have hab : |Real.log (‖u‖ ^ 2 + ε ^ 2)| ≤ |Real.log (‖u‖ ^ 2)| := by
        rw [abs_of_nonpos (Real.log_nonpos (add_nonneg (sq_nonneg _) (sq_nonneg _)) h1),
            abs_of_nonpos (Real.log_nonpos (sq_nonneg _) (hlow.trans h1))]
        linarith [Real.log_le_log (sq_pos_of_pos hup) hlow]
      rw [Real.log_pow] at hab; push_cast at hab
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hab
      have := abs_log_le_two_inv hup (by nlinarith)
      linarith [Real.log_nonneg (le_max_left (1 : ℝ) ((2 * R) ^ 2 + 1))]
    · push Not at h1
      rw [abs_of_nonneg (Real.log_nonneg h1.le)]
      have := Real.log_le_log (by linarith) (hhi.trans (le_max_right 1 ((2 * R) ^ 2 + 1)))
      linarith [Real.log_nonneg (le_max_left (1 : ℝ) ((2 * R) ^ 2 + 1)), inv_nonneg.2 hup.le]
  · exact ((integrable_const _).add ((integral_inv_norm_ball 0 (by positivity : 0 ≤ 2 * R)).1.const_mul 2)).mul_const Mq
  · have hne : ∀ᵐ u ∂(volume.restrict (ball (0 : ℂ) (2 * R))), u ≠ 0 := by
      refine ae_restrict_of_ae ?_; rw [ae_iff]; simp [measure_singleton]
    filter_upwards [hne] with u hne'
    have hup : 0 < ‖u‖ := norm_pos_iff.2 hne'
    have ht : Tendsto (fun ε : ℝ => logReg ε u * q u) (𝓝 0) (𝓝 (logReg 0 u * q u)) := by
      have hc : ContinuousAt (fun ε : ℝ => logReg ε u) 0 := by
        unfold logReg
        exact continuousAt_const.mul ((continuousAt_const.add (continuousAt_id.pow 2)).log
          (add_pos_of_pos_of_nonneg (sq_pos_of_pos hup) (sq_nonneg _)).ne')
      exact (hc.mul continuousAt_const).tendsto
    have h0 : logReg 0 u = Real.log ‖u‖ := by unfold logReg; simp [Real.log_pow]
    rw [h0] at ht; exact ht.mono_left nhdsWithin_le_nhds

private lemma newtonian_dx_bs_eq {g : ℂ → ℝ} {R M0 M1 : ℝ} (hR : 0 < R) (hg : ContDiff ℝ 2 g)
    (hg_zero : ∀ z : ℂ, R ≤ ‖z‖ → g z = 0)
    (hM0_all : ∀ z : ℂ, |g z| ≤ M0) (_hM0 : 0 ≤ M0)
    (hdx_g_bd : ∀ z : ℂ, |dx g z| ≤ M1) (hM1 : 0 ≤ M1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) :
    ∫ u in ball (0 : ℂ) (2 * R), Real.log ‖u‖ * dx g (z - u) =
      ∫ u in ball (0 : ℂ) (2 * R), (u.re / ‖u‖ ^ 2) * g (z - u) := by
  have hdx_g_cd : ContDiff ℝ 1 (dx g) := contDiff_dx (n := 1) hg
  have hbdry : ∀ u : ℂ, ‖u‖ = 2 * R → g (z - u) = 0 := fun u hu => by
    have hzR : ‖z‖ < R := by simpa [mem_ball_zero_iff] using hz
    exact hg_zero (z - u) (by have := norm_sub_norm_le u z; rw [norm_sub_rev] at this; linarith)
  have hibp_ε : ∀ ε : ℝ, 0 < ε →
      ∫ u in ball (0 : ℂ) (2 * R), logReg ε u * dx g (z - u) =
        ∫ u in ball (0 : ℂ) (2 * R), (u.re / (‖u‖ ^ 2 + ε ^ 2)) * g (z - u) := fun ε hε => by
    have hG : ContDiff ℝ 1 (fun u : ℂ => g (z - u)) := (hg.of_le (by norm_num)).comp (contDiff_const.sub contDiff_id)
    have hdxG : ∀ u : ℂ, dx (fun v => g (z - v)) u = -dx g (z - u) := fun u => by
      unfold dx
      have hlin : HasDerivAt (fun t : ℝ => z - (u + (t : ℂ))) (-1 : ℂ) 0 := by
        rw [hasDerivAt_iff_isLittleO_nhds_zero]
        have : (fun s : ℝ => (z - (u + ((0 + s : ℝ) : ℂ))) - (z - (u + ((0 : ℝ) : ℂ))) - s • (-1 : ℂ)) = fun _ => 0 := by
          funext s; rw [Complex.real_smul]; push_cast; ring
        rw [this]; exact Asymptotics.isLittleO_zero _ _
      have hg' := (hg.differentiable (by norm_num)).differentiableAt (x := z - u)
      have h0 : z - (u + ((0 : ℝ) : ℂ)) = z - u := by rw [Complex.ofReal_zero, add_zero]
      have hf0 : HasFDerivAt g (fderiv ℝ g (z - u)) (z - (u + ((0 : ℝ) : ℂ))) := by rw [h0]; exact hg'.hasFDerivAt
      exact (hf0.comp_hasDerivAt 0 hlin).deriv.trans (by rw [map_neg, ← dx_eq_fderiv hg']; rfl)
    have h := ibp_dx_ball (by positivity : 0 < 2 * R) ((logReg_contDiff hε).of_le (by norm_num)) hG
    have hzr : ∀ θ : ℝ, logReg ε (((2 * R : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        g (z - ((2 * R : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Real.cos θ = 0 := fun θ => by
      have hn : ‖((2 * R : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = 2 * R := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [hbdry _ hn, mul_zero, zero_mul]
    simp_rw [hzr, intervalIntegral.integral_zero, mul_zero, hdxG, logReg_dx hε] at h
    have hi1 : IntegrableOn (fun u => logReg ε u * dx g (z - u)) (ball (0 : ℂ) (2 * R)) volume :=
      ((((logReg_contDiff hε).continuous.mul (hdx_g_cd.continuous.comp (continuous_const.sub continuous_id))).continuousOn).integrableOn_compact
        (isCompact_closedBall 0 (2 * R))).mono_set ball_subset_closedBall
    have hi2 : IntegrableOn (fun u => u.re / (‖u‖ ^ 2 + ε ^ 2) * g (z - u)) (ball (0 : ℂ) (2 * R)) volume :=
      ((((Complex.continuous_re.div ((continuous_norm.pow 2).add continuous_const) fun u =>
        (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε)).ne').mul
        (hg.continuous.comp (continuous_const.sub continuous_id))).continuousOn).integrableOn_compact
        (isCompact_closedBall 0 (2 * R))).mono_set ball_subset_closedBall
    have hsub : ∫ u in ball (0 : ℂ) (2 * R), (logReg ε u * -dx g (z - u) + u.re / (‖u‖ ^ 2 + ε ^ 2) * g (z - u)) =
        (∫ u in ball (0 : ℂ) (2 * R), u.re / (‖u‖ ^ 2 + ε ^ 2) * g (z - u)) -
        (∫ u in ball (0 : ℂ) (2 * R), logReg ε u * dx g (z - u)) := by
      rw [show (fun u => logReg ε u * -dx g (z - u) + u.re / (‖u‖ ^ 2 + ε ^ 2) * g (z - u)) =
        fun u => u.re / (‖u‖ ^ 2 + ε ^ 2) * g (z - u) - logReg ε u * dx g (z - u) from funext fun u => by ring,
        MeasureTheory.integral_sub (f := fun u => u.re / (‖u‖ ^ 2 + ε ^ 2) * g (z - u))
          (g := fun u => logReg ε u * dx g (z - u)) hi2 hi1]
    linarith
  have hL := tendsto_logReg_ball hR (q := fun u => dx g (z - u)) (hdx_g_cd.continuous.comp (continuous_const.sub continuous_id))
    hM1 (fun u => hdx_g_bd (z - u))
  have hR_lim : Tendsto (fun ε : ℝ => ∫ u in ball (0 : ℂ) (2 * R), (u.re / (‖u‖ ^ 2 + ε ^ 2)) * g (z - u))
      (𝓝[>] 0) (𝓝 (∫ u in ball (0 : ℂ) (2 * R), (u.re / ‖u‖ ^ 2) * g (z - u))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u => ‖u - 0‖⁻¹ * M0) ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact ((Complex.continuous_re.div ((continuous_norm.pow 2).add continuous_const) fun u =>
        (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε)).ne').mul
        (hg.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hne : ∀ᵐ u ∂(volume.restrict (ball (0 : ℂ) (2 * R))), u ≠ 0 := by
        refine ae_restrict_of_ae ?_; rw [ae_iff]; simp [measure_singleton]
      filter_upwards [hne] with u hne'
      have hup : 0 < ‖u‖ := norm_pos_iff.2 hne'
      rw [Real.norm_eq_abs, abs_mul, sub_zero]
      refine mul_le_mul ?_ (hM0_all _) (abs_nonneg _) (by positivity)
      rw [abs_div, abs_of_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε))]
      calc |u.re| / (‖u‖ ^ 2 + ε ^ 2) ≤ ‖u‖ / ‖u‖ ^ 2 :=
              div_le_div₀ (norm_nonneg u) (Complex.abs_re_le_norm u) (sq_pos_of_pos hup) (by linarith [sq_nonneg ε])
        _ = ‖u‖⁻¹ := by field_simp [hup.ne']
    · exact (integral_inv_norm_ball 0 (by positivity : 0 ≤ 2 * R)).1.mul_const M0
    · have hne : ∀ᵐ u ∂(volume.restrict (ball (0 : ℂ) (2 * R))), u ≠ 0 := by
        refine ae_restrict_of_ae ?_; rw [ae_iff]; simp [measure_singleton]
      filter_upwards [hne] with u hne'
      have hup : 0 < ‖u‖ := norm_pos_iff.2 hne'
      have hc : ContinuousAt (fun ε : ℝ => (u.re / (‖u‖ ^ 2 + ε ^ 2)) * g (z - u)) 0 :=
        (continuousAt_const.div (continuousAt_const.add (continuousAt_id.pow 2))
          (add_pos_of_pos_of_nonneg (sq_pos_of_pos hup) (sq_nonneg _)).ne').mul continuousAt_const
      exact (by simpa using hc.tendsto : Tendsto _ (𝓝 (0 : ℝ)) _).mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique (hL.congr' (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact hibp_ε ε hε)) hR_lim

private lemma newtonian_dy_bs_eq {g : ℂ → ℝ} {R M0 M1 : ℝ} (hR : 0 < R) (hg : ContDiff ℝ 2 g)
    (hg_zero : ∀ z : ℂ, R ≤ ‖z‖ → g z = 0)
    (hM0_all : ∀ z : ℂ, |g z| ≤ M0) (_hM0 : 0 ≤ M0)
    (hdy_g_bd : ∀ z : ℂ, |dy g z| ≤ M1) (hM1 : 0 ≤ M1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) :
    ∫ u in ball (0 : ℂ) (2 * R), Real.log ‖u‖ * dy g (z - u) =
      ∫ u in ball (0 : ℂ) (2 * R), (u.im / ‖u‖ ^ 2) * g (z - u) := by
  have hdy_g_cd : ContDiff ℝ 1 (dy g) := contDiff_dy (n := 1) hg
  have hbdry : ∀ u : ℂ, ‖u‖ = 2 * R → g (z - u) = 0 := fun u hu => by
    have hzR : ‖z‖ < R := by simpa [mem_ball_zero_iff] using hz
    exact hg_zero (z - u) (by have := norm_sub_norm_le u z; rw [norm_sub_rev] at this; linarith)
  have hibp_ε : ∀ ε : ℝ, 0 < ε →
      ∫ u in ball (0 : ℂ) (2 * R), logReg ε u * dy g (z - u) =
        ∫ u in ball (0 : ℂ) (2 * R), (u.im / (‖u‖ ^ 2 + ε ^ 2)) * g (z - u) := fun ε hε => by
    have hG : ContDiff ℝ 1 (fun u : ℂ => g (z - u)) := (hg.of_le (by norm_num)).comp (contDiff_const.sub contDiff_id)
    have hdyG : ∀ u : ℂ, dy (fun v => g (z - v)) u = -dy g (z - u) := fun u => by
      unfold dy
      have hlin : HasDerivAt (fun t : ℝ => z - (u + Complex.I * (t : ℂ))) (-Complex.I) 0 := by
        rw [hasDerivAt_iff_isLittleO_nhds_zero]
        have : (fun s : ℝ => (z - (u + Complex.I * ((0 + s : ℝ) : ℂ))) - (z - (u + Complex.I * ((0 : ℝ) : ℂ))) - s • (-Complex.I)) = fun _ => 0 := by
          funext s; rw [Complex.real_smul]; push_cast; ring
        rw [this]; exact Asymptotics.isLittleO_zero _ _
      have hg' := (hg.differentiable (by norm_num)).differentiableAt (x := z - u)
      have h0 : z - (u + Complex.I * ((0 : ℝ) : ℂ)) = z - u := by rw [Complex.ofReal_zero, mul_zero, add_zero]
      have hf0 : HasFDerivAt g (fderiv ℝ g (z - u)) (z - (u + Complex.I * ((0 : ℝ) : ℂ))) := by rw [h0]; exact hg'.hasFDerivAt
      exact (hf0.comp_hasDerivAt 0 hlin).deriv.trans (by rw [map_neg, ← dy_eq_fderiv hg']; rfl)
    have h := ibp_dy_ball (by positivity : 0 < 2 * R) ((logReg_contDiff hε).of_le (by norm_num)) hG
    have hzr : ∀ θ : ℝ, logReg ε (((2 * R : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        g (z - ((2 * R : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Real.sin θ = 0 := fun θ => by
      have hn : ‖((2 * R : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = 2 * R := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [hbdry _ hn, mul_zero, zero_mul]
    simp_rw [hzr, intervalIntegral.integral_zero, mul_zero, hdyG, logReg_dy hε] at h
    have hi1 : IntegrableOn (fun u => logReg ε u * dy g (z - u)) (ball (0 : ℂ) (2 * R)) volume :=
      ((((logReg_contDiff hε).continuous.mul (hdy_g_cd.continuous.comp (continuous_const.sub continuous_id))).continuousOn).integrableOn_compact
        (isCompact_closedBall 0 (2 * R))).mono_set ball_subset_closedBall
    have hi2 : IntegrableOn (fun u => u.im / (‖u‖ ^ 2 + ε ^ 2) * g (z - u)) (ball (0 : ℂ) (2 * R)) volume :=
      ((((Complex.continuous_im.div ((continuous_norm.pow 2).add continuous_const) fun u =>
        (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε)).ne').mul
        (hg.continuous.comp (continuous_const.sub continuous_id))).continuousOn).integrableOn_compact
        (isCompact_closedBall 0 (2 * R))).mono_set ball_subset_closedBall
    have hsub : ∫ u in ball (0 : ℂ) (2 * R), (logReg ε u * -dy g (z - u) + u.im / (‖u‖ ^ 2 + ε ^ 2) * g (z - u)) =
        (∫ u in ball (0 : ℂ) (2 * R), u.im / (‖u‖ ^ 2 + ε ^ 2) * g (z - u)) -
        (∫ u in ball (0 : ℂ) (2 * R), logReg ε u * dy g (z - u)) := by
      rw [show (fun u => logReg ε u * -dy g (z - u) + u.im / (‖u‖ ^ 2 + ε ^ 2) * g (z - u)) =
        fun u => u.im / (‖u‖ ^ 2 + ε ^ 2) * g (z - u) - logReg ε u * dy g (z - u) from funext fun u => by ring,
        MeasureTheory.integral_sub (f := fun u => u.im / (‖u‖ ^ 2 + ε ^ 2) * g (z - u))
          (g := fun u => logReg ε u * dy g (z - u)) hi2 hi1]
    linarith
  have hL := tendsto_logReg_ball hR (q := fun u => dy g (z - u)) (hdy_g_cd.continuous.comp (continuous_const.sub continuous_id))
    hM1 (fun u => hdy_g_bd (z - u))
  have hR_lim : Tendsto (fun ε : ℝ => ∫ u in ball (0 : ℂ) (2 * R), (u.im / (‖u‖ ^ 2 + ε ^ 2)) * g (z - u))
      (𝓝[>] 0) (𝓝 (∫ u in ball (0 : ℂ) (2 * R), (u.im / ‖u‖ ^ 2) * g (z - u))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u => ‖u - 0‖⁻¹ * M0) ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact ((Complex.continuous_im.div ((continuous_norm.pow 2).add continuous_const) fun u =>
        (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε)).ne').mul
        (hg.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hne : ∀ᵐ u ∂(volume.restrict (ball (0 : ℂ) (2 * R))), u ≠ 0 := by
        refine ae_restrict_of_ae ?_; rw [ae_iff]; simp [measure_singleton]
      filter_upwards [hne] with u hne'
      have hup : 0 < ‖u‖ := norm_pos_iff.2 hne'
      rw [Real.norm_eq_abs, abs_mul, sub_zero]
      refine mul_le_mul ?_ (hM0_all _) (abs_nonneg _) (by positivity)
      rw [abs_div, abs_of_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε))]
      calc |u.im| / (‖u‖ ^ 2 + ε ^ 2) ≤ ‖u‖ / ‖u‖ ^ 2 :=
              div_le_div₀ (norm_nonneg u) (Complex.abs_im_le_norm u) (sq_pos_of_pos hup) (by linarith [sq_nonneg ε])
        _ = ‖u‖⁻¹ := by field_simp [hup.ne']
    · exact (integral_inv_norm_ball 0 (by positivity : 0 ≤ 2 * R)).1.mul_const M0
    · have hne : ∀ᵐ u ∂(volume.restrict (ball (0 : ℂ) (2 * R))), u ≠ 0 := by
        refine ae_restrict_of_ae ?_; rw [ae_iff]; simp [measure_singleton]
      filter_upwards [hne] with u hne'
      have hup : 0 < ‖u‖ := norm_pos_iff.2 hne'
      have hc : ContinuousAt (fun ε : ℝ => (u.im / (‖u‖ ^ 2 + ε ^ 2)) * g (z - u)) 0 :=
        (continuousAt_const.div (continuousAt_const.add (continuousAt_id.pow 2))
          (add_pos_of_pos_of_nonneg (sq_pos_of_pos hup) (sq_nonneg _)).ne').mul continuousAt_const
      exact (by simpa using hc.tendsto : Tendsto _ (𝓝 (0 : ℝ)) _).mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique (hL.congr' (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact hibp_ε ε hε)) hR_lim

private lemma dx_sub_eq {z : ℂ} {q : ℂ → ℝ} (hq : ContDiff ℝ 1 q) (u : ℂ) :
    dx (fun v => q (z - v)) u = -dx q (z - u) := by
  unfold dx
  have hlin : HasDerivAt (fun t : ℝ => z - (u + (t : ℂ))) (-1 : ℂ) 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have : (fun s : ℝ => (z - (u + ((0 + s : ℝ) : ℂ))) - (z - (u + ((0 : ℝ) : ℂ))) - s • (-1 : ℂ)) = fun _ => 0 := by
      funext s; rw [Complex.real_smul]; push_cast; ring
    rw [this]; exact Asymptotics.isLittleO_zero _ _
  have hq' := (hq.differentiable (by norm_num)).differentiableAt (x := z - u)
  have h0 : z - (u + ((0 : ℝ) : ℂ)) = z - u := by rw [Complex.ofReal_zero, add_zero]
  have hf0 : HasFDerivAt q (fderiv ℝ q (z - u)) (z - (u + ((0 : ℝ) : ℂ))) := by rw [h0]; exact hq'.hasFDerivAt
  exact (hf0.comp_hasDerivAt 0 hlin).deriv.trans (by rw [map_neg, ← dx_eq_fderiv hq']; rfl)

private lemma dy_sub_eq {z : ℂ} {q : ℂ → ℝ} (hq : ContDiff ℝ 1 q) (u : ℂ) :
    dy (fun v => q (z - v)) u = -dy q (z - u) := by
  unfold dy
  have hlin : HasDerivAt (fun t : ℝ => z - (u + Complex.I * (t : ℂ))) (-Complex.I) 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have : (fun s : ℝ => (z - (u + Complex.I * ((0 + s : ℝ) : ℂ))) - (z - (u + Complex.I * ((0 : ℝ) : ℂ))) - s • (-Complex.I)) = fun _ => 0 := by
      funext s; rw [Complex.real_smul]; push_cast; ring
    rw [this]; exact Asymptotics.isLittleO_zero _ _
  have hq' := (hq.differentiable (by norm_num)).differentiableAt (x := z - u)
  have h0 : z - (u + Complex.I * ((0 : ℝ) : ℂ)) = z - u := by rw [Complex.ofReal_zero, mul_zero, add_zero]
  have hf0 : HasFDerivAt q (fderiv ℝ q (z - u)) (z - (u + Complex.I * ((0 : ℝ) : ℂ))) := by rw [h0]; exact hq'.hasFDerivAt
  exact (hf0.comp_hasDerivAt 0 hlin).deriv.trans (by rw [map_neg, ← dy_eq_fderiv hq']; rfl)

private lemma newtonian_lap_ibp_x {g : ℂ → ℝ} {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (hg : ContDiff ℝ 2 g) {z : ℂ}
    (hbdry_g : ∀ u : ℂ, ‖u‖ = 2 * R → g (z - u) = 0)
    (hbdry_dx : ∀ u : ℂ, ‖u‖ = 2 * R → dx g (z - u) = 0) :
    ∫ u in ball (0 : ℂ) (2 * R), logReg ε u * dx (dx g) (z - u) =
      ∫ u in ball (0 : ℂ) (2 * R), dx (dx (logReg ε)) u * g (z - u) := by
  have hdx_g_cd : ContDiff ℝ 1 (dx g) := contDiff_dx (n := 1) hg
  have hdxx_c : Continuous (dx (dx g)) := (contDiff_dx (n := 0) hdx_g_cd).continuous
  have hφ2 := logReg_contDiff hε
  have hG : ContDiff ℝ 2 (fun u : ℂ => g (z - u)) := hg.comp ((contDiff_const (c := z)).sub contDiff_id)
  have hnorm_2R : ∀ θ : ℝ, ‖((2 * R : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = 2 * R := fun θ => by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h1 := ibp_dx_ball (by positivity : 0 < 2 * R) (hφ2.of_le (by norm_num)) (hdx_g_cd.comp ((contDiff_const (c := z)).sub contDiff_id))
  have h2 := ibp_dx_ball (by positivity : 0 < 2 * R) (contDiff_dx (n := 1) hφ2) (hG.of_le (by norm_num))
  dsimp only [Function.comp_def, id_eq] at h1 h2
  simp_rw [show ∀ θ : ℝ, logReg ε (((2 * R : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
      dx g (z - ((2 * R : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Real.cos θ = 0 from
        fun θ => by rw [hbdry_dx _ (hnorm_2R θ), mul_zero, zero_mul],
    intervalIntegral.integral_zero, mul_zero, dx_sub_eq hdx_g_cd] at h1
  simp_rw [show ∀ θ : ℝ, dx (logReg ε) (((2 * R : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
      g (z - ((2 * R : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Real.cos θ = 0 from
        fun θ => by rw [hbdry_g _ (hnorm_2R θ), mul_zero, zero_mul],
    intervalIntegral.integral_zero, mul_zero, dx_sub_eq (hg.of_le (by norm_num))] at h2
  have hint_a : IntegrableOn (fun u => logReg ε u * dx (dx g) (z - u)) (ball (0 : ℂ) (2 * R)) volume :=
    ((hφ2.continuous.mul (hdxx_c.comp (continuous_const.sub continuous_id))).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 (2 * R))).mono_set ball_subset_closedBall
  have hint_b : IntegrableOn (fun u => dx (logReg ε) u * dx g (z - u)) (ball (0 : ℂ) (2 * R)) volume :=
    (((contDiff_dx (n := 1) hφ2).continuous.mul (hdx_g_cd.continuous.comp (continuous_const.sub continuous_id))).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 (2 * R))).mono_set ball_subset_closedBall
  have hint_c : IntegrableOn (fun u => dx (dx (logReg ε)) u * g (z - u)) (ball (0 : ℂ) (2 * R)) volume :=
    (((contDiff_dx (n := 0) (contDiff_dx (n := 1) hφ2)).continuous.mul (hg.continuous.comp (continuous_const.sub continuous_id))).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 (2 * R))).mono_set ball_subset_closedBall
  rw [show (fun u => logReg ε u * -dx (dx g) (z - u) + dx (logReg ε) u * dx g (z - u)) =
      fun u => dx (logReg ε) u * dx g (z - u) - logReg ε u * dx (dx g) (z - u) from funext fun u => by ring,
      MeasureTheory.integral_sub (f := fun u => dx (logReg ε) u * dx g (z - u))
        (g := fun u => logReg ε u * dx (dx g) (z - u)) hint_b hint_a] at h1
  rw [show (fun u => dx (logReg ε) u * -dx g (z - u) + dx (dx (logReg ε)) u * g (z - u)) =
      fun u => dx (dx (logReg ε)) u * g (z - u) - dx (logReg ε) u * dx g (z - u) from funext fun u => by ring,
      MeasureTheory.integral_sub (f := fun u => dx (dx (logReg ε)) u * g (z - u))
        (g := fun u => dx (logReg ε) u * dx g (z - u)) hint_c hint_b] at h2
  linarith

private lemma newtonian_lap_ibp_y {g : ℂ → ℝ} {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (hg : ContDiff ℝ 2 g) {z : ℂ}
    (hbdry_g : ∀ u : ℂ, ‖u‖ = 2 * R → g (z - u) = 0)
    (hbdry_dy : ∀ u : ℂ, ‖u‖ = 2 * R → dy g (z - u) = 0) :
    ∫ u in ball (0 : ℂ) (2 * R), logReg ε u * dy (dy g) (z - u) =
      ∫ u in ball (0 : ℂ) (2 * R), dy (dy (logReg ε)) u * g (z - u) := by
  have hdy_g_cd : ContDiff ℝ 1 (dy g) := contDiff_dy (n := 1) hg
  have hdyy_c : Continuous (dy (dy g)) := (contDiff_dy (n := 0) hdy_g_cd).continuous
  have hφ2 := logReg_contDiff hε
  have hG : ContDiff ℝ 2 (fun u : ℂ => g (z - u)) := hg.comp ((contDiff_const (c := z)).sub contDiff_id)
  have hnorm_2R : ∀ θ : ℝ, ‖((2 * R : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = 2 * R := fun θ => by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h1 := ibp_dy_ball (by positivity : 0 < 2 * R) (hφ2.of_le (by norm_num)) (hdy_g_cd.comp ((contDiff_const (c := z)).sub contDiff_id))
  have h2 := ibp_dy_ball (by positivity : 0 < 2 * R) (contDiff_dy (n := 1) hφ2) (hG.of_le (by norm_num))
  dsimp only [Function.comp_def, id_eq] at h1 h2
  simp_rw [show ∀ θ : ℝ, logReg ε (((2 * R : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
      dy g (z - ((2 * R : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Real.sin θ = 0 from
        fun θ => by rw [hbdry_dy _ (hnorm_2R θ), mul_zero, zero_mul],
    intervalIntegral.integral_zero, mul_zero, dy_sub_eq hdy_g_cd] at h1
  simp_rw [show ∀ θ : ℝ, dy (logReg ε) (((2 * R : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
      g (z - ((2 * R : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Real.sin θ = 0 from
        fun θ => by rw [hbdry_g _ (hnorm_2R θ), mul_zero, zero_mul],
    intervalIntegral.integral_zero, mul_zero, dy_sub_eq (hg.of_le (by norm_num))] at h2
  have hint_a : IntegrableOn (fun u => logReg ε u * dy (dy g) (z - u)) (ball (0 : ℂ) (2 * R)) volume :=
    ((hφ2.continuous.mul (hdyy_c.comp (continuous_const.sub continuous_id))).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 (2 * R))).mono_set ball_subset_closedBall
  have hint_b : IntegrableOn (fun u => dy (logReg ε) u * dy g (z - u)) (ball (0 : ℂ) (2 * R)) volume :=
    (((contDiff_dy (n := 1) hφ2).continuous.mul (hdy_g_cd.continuous.comp (continuous_const.sub continuous_id))).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 (2 * R))).mono_set ball_subset_closedBall
  have hint_c : IntegrableOn (fun u => dy (dy (logReg ε)) u * g (z - u)) (ball (0 : ℂ) (2 * R)) volume :=
    (((contDiff_dy (n := 0) (contDiff_dy (n := 1) hφ2)).continuous.mul (hg.continuous.comp (continuous_const.sub continuous_id))).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 (2 * R))).mono_set ball_subset_closedBall
  rw [show (fun u => logReg ε u * -dy (dy g) (z - u) + dy (logReg ε) u * dy g (z - u)) =
      fun u => dy (logReg ε) u * dy g (z - u) - logReg ε u * dy (dy g) (z - u) from funext fun u => by ring,
      MeasureTheory.integral_sub (f := fun u => dy (logReg ε) u * dy g (z - u))
        (g := fun u => logReg ε u * dy (dy g) (z - u)) hint_b hint_a] at h1
  rw [show (fun u => dy (logReg ε) u * -dy g (z - u) + dy (dy (logReg ε)) u * g (z - u)) =
      fun u => dy (dy (logReg ε)) u * g (z - u) - dy (logReg ε) u * dy g (z - u) from funext fun u => by ring,
      MeasureTheory.integral_sub (f := fun u => dy (dy (logReg ε)) u * g (z - u))
        (g := fun u => dy (logReg ε) u * dy g (z - u)) hint_c hint_b] at h2
  linarith

private lemma newtonian_lap_ibp_eq {g : ℂ → ℝ} {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (hg : ContDiff ℝ 2 g) (hg_zero : ∀ z : ℂ, R ≤ ‖z‖ → g z = 0)
    (hdg_zero : ∀ z : ℂ, R < ‖z‖ → fderiv ℝ g z = 0)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) :
    ∫ u in ball (0 : ℂ) (2 * R), logReg ε u * (dx (dx g) (z - u) + dy (dy g) (z - u)) =
      ∫ u in ball (0 : ℂ) (2 * R), (2 * ε ^ 2 / (‖u‖ ^ 2 + ε ^ 2) ^ 2) * g (z - u) := by
  have hdxx_c : Continuous (dx (dx g)) := (contDiff_dx (n := 0) (contDiff_dx (n := 1) hg)).continuous
  have hdyy_c : Continuous (dy (dy g)) := (contDiff_dy (n := 0) (contDiff_dy (n := 1) hg)).continuous
  have hbdry_g : ∀ u : ℂ, ‖u‖ = 2 * R → g (z - u) = 0 := fun u hu => by
    have hzR : ‖z‖ < R := by simpa [mem_ball_zero_iff] using hz
    exact hg_zero (z - u) (by have := norm_sub_norm_le u z; rw [norm_sub_rev] at this; linarith)
  have hbdry_dx : ∀ u : ℂ, ‖u‖ = 2 * R → dx g (z - u) = 0 := fun u hu => by
    have hzR : ‖z‖ < R := by simpa [mem_ball_zero_iff] using hz
    have hgt : R < ‖z - u‖ := by have := norm_sub_norm_le u z; rw [norm_sub_rev] at this; linarith
    rw [dx_eq_fderiv ((hg.differentiable (by norm_num)).differentiableAt), hdg_zero _ hgt]; simp
  have hbdry_dy : ∀ u : ℂ, ‖u‖ = 2 * R → dy g (z - u) = 0 := fun u hu => by
    have hzR : ‖z‖ < R := by simpa [mem_ball_zero_iff] using hz
    have hgt : R < ‖z - u‖ := by have := norm_sub_norm_le u z; rw [norm_sub_rev] at this; linarith
    rw [dy_eq_fderiv ((hg.differentiable (by norm_num)).differentiableAt), hdg_zero _ hgt]; simp
  have hφ2 := logReg_contDiff hε
  have hia : IntegrableOn (fun u => logReg ε u * dx (dx g) (z - u)) (ball (0 : ℂ) (2 * R)) volume :=
    ((hφ2.continuous.mul (hdxx_c.comp (continuous_const.sub continuous_id))).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 (2 * R))).mono_set ball_subset_closedBall
  have hib : IntegrableOn (fun u => logReg ε u * dy (dy g) (z - u)) (ball (0 : ℂ) (2 * R)) volume :=
    ((hφ2.continuous.mul (hdyy_c.comp (continuous_const.sub continuous_id))).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 (2 * R))).mono_set ball_subset_closedBall
  have hic : IntegrableOn (fun u => dx (dx (logReg ε)) u * g (z - u)) (ball (0 : ℂ) (2 * R)) volume :=
    (((contDiff_dx (n := 0) (contDiff_dx (n := 1) hφ2)).continuous.mul (hg.continuous.comp (continuous_const.sub continuous_id))).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 (2 * R))).mono_set ball_subset_closedBall
  have hid : IntegrableOn (fun u => dy (dy (logReg ε)) u * g (z - u)) (ball (0 : ℂ) (2 * R)) volume :=
    (((contDiff_dy (n := 0) (contDiff_dy (n := 1) hφ2)).continuous.mul (hg.continuous.comp (continuous_const.sub continuous_id))).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 (2 * R))).mono_set ball_subset_closedBall
  rw [show (fun u => logReg ε u * (dx (dx g) (z - u) + dy (dy g) (z - u))) =
      fun u => logReg ε u * dx (dx g) (z - u) + logReg ε u * dy (dy g) (z - u) from funext fun u => by ring,
      integral_add hia hib,
      newtonian_lap_ibp_x hR hε hg hbdry_g hbdry_dx,
      newtonian_lap_ibp_y hR hε hg hbdry_g hbdry_dy,
      ← integral_add hic hid]
  congr 1; funext u; rw [← add_mul, logReg_laplacian hε u]

/-- Compactly-supported Newtonian potential: dx/dy differentiation under integral sign,
    matching the Biot-Savart kernel and solving Δ N = g! -/
lemma newtonian_ball_c2_and_pde {g : ℂ → ℝ} {R : ℝ} (hR : 0 < R) (hg : ContDiff ℝ 2 g)
    (hsupp : ∀ z : ℂ, R ≤ ‖z‖ → g z = 0) :
    let N : ℂ → ℝ := fun z => (1 / (2 * Real.pi)) * ∫ u in ball (0 : ℂ) (2 * R), Real.log ‖u‖ * g (z - u)
    ContDiffOn ℝ 2 N (ball (0 : ℂ) R) ∧
    (∀ z ∈ ball (0 : ℂ) R, dx N z = (1 / (2 * Real.pi)) * ∫ u in ball (0 : ℂ) (2 * R), (u.re / ‖u‖ ^ 2) * g (z - u)) ∧
    (∀ z ∈ ball (0 : ℂ) R, dy N z = (1 / (2 * Real.pi)) * ∫ u in ball (0 : ℂ) (2 * R), (u.im / ‖u‖ ^ 2) * g (z - u)) ∧
    (∀ z ∈ ball (0 : ℂ) R, dx (dx N) z + dy (dy N) z = g z) := by
  intro N
  have hlog_int := newtonian_log_int hR
  have hg_zero : ∀ z : ℂ, R ≤ ‖z‖ → g z = 0 := hsupp
  have hdg_zero : ∀ z : ℂ, R < ‖z‖ → fderiv ℝ g z = 0 := fun z hz => by
    have hev : g =ᶠ[𝓝 z] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hz) fun w hw => hg_zero w hw.le
    rw [hev.fderiv_eq]; simp
  have hddg_zero : ∀ z : ℂ, R < ‖z‖ → fderiv ℝ (fderiv ℝ g) z = 0 := fun z hz => by
    have hev : fderiv ℝ g =ᶠ[𝓝 z] fun _ => 0 :=
      Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hz) fun w hw => hdg_zero w hw
    rw [hev.fderiv_eq]; simp
  obtain ⟨M0, hM0⟩ := (isCompact_closedBall (0 : ℂ) (R + 1)).exists_bound_of_continuousOn hg.continuous.continuousOn
  obtain ⟨M1, hM1⟩ := (isCompact_closedBall (0 : ℂ) (R + 1)).exists_bound_of_continuousOn
    (hg.continuous_fderiv (by norm_num)).continuousOn
  obtain ⟨M2, hM2⟩ := (isCompact_closedBall (0 : ℂ) (R + 1)).exists_bound_of_continuousOn
    ((hg.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)).continuousOn
  have hM0_all : ∀ z : ℂ, |g z| ≤ max 0 M0 := fun z => by
    by_cases h : ‖z‖ ≤ R + 1
    · have h1 : |g z| ≤ M0 := by simpa [Real.norm_eq_abs] using hM0 z (by simpa [mem_closedBall_zero_iff] using h)
      exact h1.trans (le_max_right _ _)
    · rw [hg_zero z (by linarith), abs_zero]; exact le_max_left _ _
  have hM1_all : ∀ z : ℂ, ‖fderiv ℝ g z‖ ≤ max 0 M1 := fun z => by
    by_cases h : ‖z‖ ≤ R + 1
    · exact (hM1 z (by simpa [mem_closedBall_zero_iff] using h)).trans (le_max_right _ _)
    · rw [hdg_zero z (by linarith), norm_zero]; exact le_max_left _ _
  have hM2_all : ∀ z : ℂ, ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ max 0 M2 := fun z => by
    by_cases h : ‖z‖ ≤ R + 1
    · exact (hM2 z (by simpa [mem_closedBall_zero_iff] using h)).trans (le_max_right _ _)
    · rw [hddg_zero z (by linarith), norm_zero (E := ℂ →L[ℝ] ℂ →L[ℝ] ℝ)]; exact le_max_left 0 M2
  have hdx_g_cd : ContDiff ℝ 1 (dx g) := contDiff_dx (n := 1) hg
  have hdy_g_cd : ContDiff ℝ 1 (dy g) := contDiff_dy (n := 1) hg
  have hdx_g_bd : ∀ z : ℂ, |dx g z| ≤ max 0 M1 := fun z => by
    rw [dx_eq_fderiv ((hg.differentiable (by norm_num)).differentiableAt)]
    exact ((fderiv ℝ g z).le_opNorm 1).trans (by simpa using hM1_all z)
  have hdy_g_bd : ∀ z : ℂ, |dy g z| ≤ max 0 M1 := fun z => by
    rw [dy_eq_fderiv ((hg.differentiable (by norm_num)).differentiableAt)]
    exact ((fderiv ℝ g z).le_opNorm Complex.I).trans (by simpa using hM1_all z)
  have hfderiv_dx_bd : ∀ z : ℂ, ‖fderiv ℝ (dx g) z‖ ≤ max 0 M2 := fun z => by
    have hdf : DifferentiableAt ℝ (fderiv ℝ g) z :=
      (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) |>.differentiableAt
    have heq : dx g = fun w => (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)) (fderiv ℝ g w) :=
      funext fun w => dx_eq_fderiv ((hg.differentiable (by norm_num)).differentiableAt)
    rw [heq]
    change ‖fderiv ℝ (⇑(ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)) ∘ fderiv ℝ g) z‖ ≤ max 0 M2
    rw [((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).hasFDerivAt.comp z hdf.hasFDerivAt).fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have hap : ‖ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun L => by simpa using L.le_opNorm 1
    calc ‖ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)‖ * ‖fderiv ℝ (fderiv ℝ g) z‖
        ≤ 1 * max 0 M2 := mul_le_mul hap (hM2_all z) (norm_nonneg (fderiv ℝ (fderiv ℝ g) z)) (by norm_num)
      _ = max 0 M2 := one_mul _
  have hfderiv_dy_bd : ∀ z : ℂ, ‖fderiv ℝ (dy g) z‖ ≤ max 0 M2 := fun z => by
    have hdf : DifferentiableAt ℝ (fderiv ℝ g) z :=
      (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) |>.differentiableAt
    have heq : dy g = fun w => (ContinuousLinearMap.apply ℝ ℝ Complex.I) (fderiv ℝ g w) :=
      funext fun w => dy_eq_fderiv ((hg.differentiable (by norm_num)).differentiableAt)
    rw [heq]
    change ‖fderiv ℝ (⇑(ContinuousLinearMap.apply ℝ ℝ Complex.I) ∘ fderiv ℝ g) z‖ ≤ max 0 M2
    rw [((ContinuousLinearMap.apply ℝ ℝ Complex.I).hasFDerivAt.comp z hdf.hasFDerivAt).fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have hap : ‖ContinuousLinearMap.apply ℝ ℝ Complex.I‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun L => by simpa using L.le_opNorm Complex.I
    calc ‖ContinuousLinearMap.apply ℝ ℝ Complex.I‖ * ‖fderiv ℝ (fderiv ℝ g) z‖
        ≤ 1 * max 0 M2 := mul_le_mul hap (hM2_all z) (norm_nonneg (fderiv ℝ (fderiv ℝ g) z)) (by norm_num)
      _ = max 0 M2 := one_mul _
  have hdxN : ∀ z : ℂ, dx N z = (1 / (2 * Real.pi)) * ∫ u in ball (0 : ℂ) (2 * R), Real.log ‖u‖ * dx g (z - u) :=
    newtonian_dx_conv hR (hg.of_le (by norm_num)) (le_max_left _ _) (le_max_left _ _) hM0_all hM1_all
  have hdyN : ∀ z : ℂ, dy N z = (1 / (2 * Real.pi)) * ∫ u in ball (0 : ℂ) (2 * R), Real.log ‖u‖ * dy g (z - u) :=
    newtonian_dy_conv hR (hg.of_le (by norm_num)) (le_max_left _ _) (le_max_left _ _) hM0_all hM1_all
  have hN_c2 : ContDiff ℝ 2 N := by
    have hfd_N_eq : fderiv ℝ N = fun z => (1 / (2 * Real.pi)) • ∫ u in ball (0 : ℂ) (2 * R), Real.log ‖u‖ • fderiv ℝ g (z - u) :=
      funext fun z => ((newtonian_diff_conv hR (hg.of_le (by norm_num)) (le_max_left _ _) (le_max_left _ _) hM0_all hM1_all z).const_mul (1 / (2 * Real.pi))).fderiv
    have hfd_N_c1 : ContDiff ℝ 1 (fderiv ℝ N) := by
      rw [hfd_N_eq]
      set L : ℂ → (ℂ →L[ℝ] ℝ) := fun z => ∫ u in ball (0 : ℂ) (2 * R), Real.log ‖u‖ • fderiv ℝ g (z - u)
      have hfd_L : ∀ z : ℂ, HasFDerivAt L (∫ u in ball (0 : ℂ) (2 * R), Real.log ‖u‖ • fderiv ℝ (fderiv ℝ g) (z - u)) z := fun z => by
        refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ) univ_mem
          (F := fun ζ u => Real.log ‖u‖ • fderiv ℝ g (ζ - u))
          (F' := fun ζ u => Real.log ‖u‖ • fderiv ℝ (fderiv ℝ g) (ζ - u))
          (bound := fun u => |Real.log ‖u‖| * max 0 M2) ?_ ?_ ?_ ?_ ?_ ?_
        · exact Eventually.of_forall fun ζ =>
            hlog_int.aestronglyMeasurable.smul ((hg.continuous_fderiv (by norm_num)).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
        · exact (hlog_int.norm.mul_const (max 0 M1)).mono'
            (hlog_int.aestronglyMeasurable.smul ((hg.continuous_fderiv (by norm_num)).comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
            (Eventually.of_forall fun u => by rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hM1_all _) (abs_nonneg _))
        · exact hlog_int.aestronglyMeasurable.smul
            (((hg.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
        · exact Eventually.of_forall fun u ζ _ => by
            rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hM2_all _) (abs_nonneg _)
        · exact hlog_int.norm.mul_const (max 0 M2)
        · exact Eventually.of_forall fun u ζ _ => by
            have hsub : HasFDerivAt (fun ξ : ℂ => ξ - u) (ContinuousLinearMap.id ℝ ℂ) ζ := (hasFDerivAt_id ζ).sub_const u
            have hdg := ((hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) |>.differentiableAt (x := ζ - u)).hasFDerivAt.comp ζ hsub
            exact (hdg.const_smul (Real.log ‖u‖)).congr_fderiv (by ext v w; simp)
      have hL_c1 : ContDiff ℝ 1 L := by
        rw [contDiff_one_iff_fderiv]
        refine ⟨fun z => (hfd_L z).differentiableAt, ?_⟩
        rw [show fderiv ℝ L = fun z => ∫ u in ball (0 : ℂ) (2 * R), Real.log ‖u‖ • fderiv ℝ (fderiv ℝ g) (z - u) from
          funext fun z => (hfd_L z).fderiv]
        exact continuous_of_dominated
          (fun z => hlog_int.aestronglyMeasurable.smul
            (((hg.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)).comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
          (fun z => Eventually.of_forall fun u => by rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hM2_all _) (abs_nonneg _))
          (hlog_int.norm.mul_const (max 0 M2))
          (Eventually.of_forall fun u => Continuous.smul (f := fun _ : ℂ => Real.log ‖u‖)
            (g := fun x : ℂ => fderiv ℝ (fderiv ℝ g) (x - u))
            continuous_const
            (((hg.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)).comp (continuous_id.sub continuous_const)))
      exact (contDiff_const (c := (1 / (2 * Real.pi) : ℝ))).smul hL_c1
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num, contDiff_succ_iff_fderiv]
    exact ⟨fun z => ((newtonian_diff_conv hR (hg.of_le (by norm_num)) (le_max_left _ _) (le_max_left _ _) hM0_all hM1_all z).const_mul (1 / (2 * Real.pi))).differentiableAt,
      by simp, hfd_N_c1⟩
  refine ⟨hN_c2.contDiffOn,
    fun z hz => by rw [hdxN z, newtonian_dx_bs_eq hR hg hg_zero hM0_all (le_max_left _ _) hdx_g_bd (le_max_left _ _) hz],
    fun z hz => by rw [hdyN z, newtonian_dy_bs_eq hR hg hg_zero hM0_all (le_max_left _ _) hdy_g_bd (le_max_left _ _) hz],
    fun z hz => ?_⟩
  have hdxx : dx (dx N) z = (1 / (2 * Real.pi)) * ∫ u in ball (0 : ℂ) (2 * R), Real.log ‖u‖ * dx (dx g) (z - u) := by
    rw [show dx N = fun ζ => (1 / (2 * Real.pi)) * ∫ u in ball (0 : ℂ) (2 * R), Real.log ‖u‖ * dx g (ζ - u) from funext hdxN]
    exact newtonian_dx_conv hR hdx_g_cd (le_max_left _ _) (le_max_left _ _) hdx_g_bd hfderiv_dx_bd z
  have hdyy : dy (dy N) z = (1 / (2 * Real.pi)) * ∫ u in ball (0 : ℂ) (2 * R), Real.log ‖u‖ * dy (dy g) (z - u) := by
    rw [show dy N = fun ζ => (1 / (2 * Real.pi)) * ∫ u in ball (0 : ℂ) (2 * R), Real.log ‖u‖ * dy g (ζ - u) from funext hdyN]
    exact newtonian_dy_conv hR hdy_g_cd (le_max_left _ _) (le_max_left _ _) hdy_g_bd hfderiv_dy_bd z
  have hdxx_c : Continuous (dx (dx g)) := (contDiff_dx (n := 0) hdx_g_cd).continuous
  have hdyy_c : Continuous (dy (dy g)) := (contDiff_dy (n := 0) hdy_g_cd).continuous
  have hdxx_bd : ∀ w : ℂ, |dx (dx g) w| ≤ max 0 M2 := fun w => by
    rw [dx_eq_fderiv ((hdx_g_cd.differentiable (by norm_num)).differentiableAt)]
    exact ((fderiv ℝ (dx g) w).le_opNorm 1).trans (by simpa using hfderiv_dx_bd w)
  have hdyy_bd : ∀ w : ℂ, |dy (dy g) w| ≤ max 0 M2 := fun w => by
    rw [dy_eq_fderiv ((hdy_g_cd.differentiable (by norm_num)).differentiableAt)]
    exact ((fderiv ℝ (dy g) w).le_opNorm Complex.I).trans (by simpa using hfderiv_dy_bd w)
  have hL := (tendsto_logReg_ball hR (q := fun u => dx (dx g) (z - u) + dy (dy g) (z - u))
    ((hdxx_c.add hdyy_c).comp (continuous_const.sub continuous_id))
    (by positivity : 0 ≤ max 0 M2 + max 0 M2)
    (fun u => (abs_add_le _ _).trans (add_le_add (hdxx_bd _) (hdyy_bd _)))).const_mul (1 / (2 * Real.pi))
  have hP := tendsto_poisson_ball (q := fun u => g (z - u)) (by positivity : 0 < 2 * R)
    (hg.continuous.comp (continuous_const.sub continuous_id)).continuousOn
  have hP' : Tendsto (fun ε : ℝ => (1 / (2 * Real.pi)) * ∫ u in ball (0 : ℂ) (2 * R),
      logReg ε u * (dx (dx g) (z - u) + dy (dy g) (z - u))) (𝓝[>] 0) (𝓝 (g z)) := by
    rw [show g (z - 0) = g z by simp] at hP
    exact hP.congr' (by filter_upwards [self_mem_nhdsWithin] with ε hε; rw [newtonian_lap_ibp_eq hR hε hg hg_zero hdg_zero hz])
  have heq_lim := tendsto_nhds_unique hL hP'
  have hadd : ∫ u in ball (0 : ℂ) (2 * R), Real.log ‖u‖ * (dx (dx g) (z - u) + dy (dy g) (z - u)) =
      (∫ u in ball (0 : ℂ) (2 * R), Real.log ‖u‖ * dx (dx g) (z - u)) +
      (∫ u in ball (0 : ℂ) (2 * R), Real.log ‖u‖ * dy (dy g) (z - u)) := by
    have hi1 : IntegrableOn (fun u => Real.log ‖u‖ * dx (dx g) (z - u)) (ball (0 : ℂ) (2 * R)) volume :=
      (hlog_int.norm.mul_const (max 0 M2)).mono'
        (hlog_int.aestronglyMeasurable.mul (hdxx_c.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
        (Eventually.of_forall fun u => by rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hdxx_bd _) (abs_nonneg _))
    have hi2 : IntegrableOn (fun u => Real.log ‖u‖ * dy (dy g) (z - u)) (ball (0 : ℂ) (2 * R)) volume :=
      (hlog_int.norm.mul_const (max 0 M2)).mono'
        (hlog_int.aestronglyMeasurable.mul (hdyy_c.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
        (Eventually.of_forall fun u => by rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hdyy_bd _) (abs_nonneg _))
    rw [show (fun u => Real.log ‖u‖ * (dx (dx g) (z - u) + dy (dy g) (z - u))) =
        fun u => Real.log ‖u‖ * dx (dx g) (z - u) + Real.log ‖u‖ * dy (dy g) (z - u) from funext fun u => by ring,
        integral_add hi1 hi2]
  rw [hdxx, hdyy, ← mul_add, ← hadd, heq_lim]


end SingleWellRefute

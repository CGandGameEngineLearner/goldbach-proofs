import Conjectures.EdgePublic.GeoSmoothTypeOneRadialAttainment.RadialRelaxed

/-!
  1D relaxed radial variational problem (V01/paper.md section JT2, part 2):
  Given the clamped minimizer `(v, u)` from `exists_relaxed_minimizer`:
  - Euler-Lagrange (JT3): `M' = f P`, `y' = -q P + r f z`, `y ≤ r P`, `y = r P` on `{v > 0}`.
  - `y ≥ 0` on `[r₀, r₁]`, hence `y = r P` a.e. everywhere.
  - Integral Gronwall & backwards Gronwall (JT4): `y > 0` on `(r₀, r₁)`.
  - Conclusion (`exists_genuine_radial_le_relaxed`): for any `0 < ell < 1`, `n > 0`,
    `0 < r₀ < r₁`, and any admissible relaxed pair `(v', u')`, there exist `C^1` functions
    `f, a : ℝ → ℝ` on `[r₀, r₁]` with `f r₀ = 0, f r₁ = 1, a r₀ = 0, a r₁ = n`,
    `0 ≤ f ≤ 1`, `0 ≤ a ≤ n`, `f' ≥ 0`, and genuine radial energy `≤ relEnergy ell n r₀ r₁ v' u'`.
-/

noncomputable section
namespace GeoSmoothTypeOne

open MeasureTheory Set Filter Topology Real
open scoped BigOperators Classical ENNReal

/-! ### Integral Gronwall inequalities (forward and backward) -/

private lemma el_aesm_max0 {μ : Measure ℝ} {f : ℝ → ℝ} (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun r => max 0 (f r)) μ :=
  (continuous_const.max continuous_id).comp_aestronglyMeasurable hf

private lemma el_aesm_div_id {μ : Measure ℝ} {f : ℝ → ℝ} (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun r => f r / r) μ :=
  (hf.mul measurable_id.inv.aestronglyMeasurable).congr
    (Eventually.of_forall fun _r => (div_eq_mul_inv _ _).symm)

private lemma el_aesm_wPot {r₀ r₁ : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc r₀ r₁)) :
    AEStronglyMeasurable (fun r => wPot (f r)) (volume.restrict (Ioc r₀ r₁)) := by
  have hc : ContinuousOn (fun _r => wPot (f _r)) (Icc r₀ r₁) := by
    unfold wPot; exact (continuousOn_const.sub (hf.pow 2)).div_const 2
  exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc

private lemma el_wPot_bd {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    0 ≤ wPot x ∧ wPot x ≤ 1 / 2 ∧ wPot x ^ 2 ≤ 1 := by
  unfold wPot
  have hx0 : 0 ≤ 1 - x ^ 2 := by nlinarith
  have hx1 : 1 - x ^ 2 ≤ 1 := by nlinarith
  exact ⟨by linarith, by linarith, by nlinarith⟩

private lemma el_memLp_div_id {r₀ r₁ : ℝ} (hr₀ : 0 < r₀) {u : ℝ → ℝ}
    (hu : MemLp u 2 (volume.restrict (Ioc r₀ r₁))) :
    MemLp (fun r => u r / r) 2 (volume.restrict (Ioc r₀ r₁)) :=
  (hu.norm.const_mul r₀⁻¹).mono' (el_aesm_div_id hu.aestronglyMeasurable)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (lt_trans hr₀ hr.1), Real.norm_eq_abs, inv_mul_eq_div]
        exact div_le_div_of_nonneg_left (abs_nonneg _) hr₀ hr.1.le)

private lemma el_relDens_int {ell r₀ r₁ : ℝ} (hell : 0 < ell) (hell1 : ell < 1) (hr₀ : 0 < r₀)
    {v u f q : ℝ → ℝ}
    (hv : MemLp v 2 (volume.restrict (Ioc r₀ r₁)))
    (hu : MemLp u 2 (volume.restrict (Ioc r₀ r₁)))
    (hfc : ContinuousOn f (Icc r₀ r₁)) (hqc : ContinuousOn q (Icc r₀ r₁))
    (hfb : ∀ r ∈ Icc r₀ r₁, 0 ≤ f r ∧ f r ≤ 1)
    (hqb : ∃ Cq : ℝ, 0 ≤ Cq ∧ ∀ r ∈ Icc r₀ r₁, |q r| ≤ Cq) :
    Integrable (fun r => r * ((max 0 (v r - q r * f r / r)) ^ 2 +
      (u r / r - wPot (f r)) ^ 2 - (1 - ell) * wPot (f r) ^ 2)) (volume.restrict (Ioc r₀ r₁)) := by
  let μI : Measure ℝ := volume.restrict (Ioc r₀ r₁)
  have : IsFiniteMeasure μI := ⟨by simp [μI, Real.volume_Ioc]⟩
  obtain ⟨Cq, hCq, hqb'⟩ := hqb
  have hP_lp : MemLp (fun r => max 0 (v r - q r * f r / r)) 2 μI := by
    have hqfm : AEStronglyMeasurable (fun r => q r * f r) μI :=
      ((hqc.mono Ioc_subset_Icc_self).mul (hfc.mono Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioc
    refine (hv.norm.add (memLp_const (Cq / r₀))).mono'
      (el_aesm_max0 (hv.aestronglyMeasurable.sub (el_aesm_div_id hqfm))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hrp : 0 < r := lt_trans hr₀ hr.1
    have hfr := hfb r (Ioc_subset_Icc_self hr); have hqr := hqb' r (Ioc_subset_Icc_self hr)
    rw [Real.norm_of_nonneg (le_max_left _ _)]
    dsimp only [Pi.add_apply]
    refine max_le (by positivity) ?_
    have hqd : -(q r * f r / r) ≤ Cq / r₀ := by
      have h1 : |q r * f r / r| ≤ Cq / r₀ := by
        rw [abs_div, abs_mul, abs_of_pos hrp, abs_of_nonneg hfr.1]
        exact (div_le_div_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) hfr.2 |>.trans hqr) hrp.le).trans
          (div_le_div_of_nonneg_left hCq hr₀ hr.1.le)
      linarith [(abs_le.mp h1).1]
    rw [Real.norm_eq_abs]; linarith [le_abs_self (v r)]
  have hM_lp : MemLp (fun r => u r / r - wPot (f r)) 2 μI :=
    (el_memLp_div_id hr₀ hu).sub ((memLp_const (1 : ℝ)).mono' (el_aesm_wPot hfc)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
          have hw := el_wPot_bd (hfb r (Ioc_subset_Icc_self hr)).1 (hfb r (Ioc_subset_Icc_self hr)).2
          rw [Real.norm_of_nonneg hw.1]; linarith [hw.2.1]))
  have hw_i : Integrable (fun r => r * wPot (f r) ^ 2) μI :=
    (continuousOn_id.mul (((continuousOn_const.sub (hfc.pow 2)).div_const 2).pow 2)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hPM_i : Integrable (fun r => r * ((max 0 (v r - q r * f r / r)) ^ 2 + (u r / r - wPot (f r)) ^ 2)) μI :=
    ((hP_lp.integrable_sq.add hM_lp.integrable_sq).const_mul r₁).mono'
      (continuous_id.aestronglyMeasurable.mul ((hP_lp.aestronglyMeasurable.pow 2).add (hM_lp.aestronglyMeasurable.pow 2)))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
          have hrp : 0 < r := lt_trans hr₀ hr.1
          rw [Real.norm_of_nonneg (mul_nonneg hrp.le (add_nonneg (sq_nonneg _) (sq_nonneg _)))]
          exact mul_le_mul_of_nonneg_right hr.2 (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  exact (hPM_i.sub (hw_i.const_mul (1 - ell))).congr
    (Eventually.of_forall fun r => by dsimp only [Pi.sub_apply]; ring)

lemma gronwall_zero_of_le_integral {t₀ t₁ K : ℝ} (h01 : t₀ ≤ t₁) (hK : 0 ≤ K)
    {φ : ℝ → ℝ} (hcont : ContinuousOn φ (Icc t₀ t₁)) (hnn : ∀ r ∈ Icc t₀ t₁, 0 ≤ φ r)
    (hle : ∀ r ∈ Icc t₀ t₁, φ r ≤ K * ∫ s in t₀..r, φ s) :
    ∀ r ∈ Icc t₀ t₁, φ r = 0 := by
  let Φ : ℝ → ℝ := fun r => ∫ s in t₀..r, φ s
  let Ψ : ℝ → ℝ := fun r => Real.exp (-K * r) * Φ r
  have hΨ_cont : ContinuousOn Ψ (Icc t₀ t₁) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (intervalIntegral.continuousOn_primitive_interval (hcont.integrableOn_Icc.mono_set (by rw [uIcc_of_le h01]))
        |>.mono (by rw [uIcc_of_le h01]))
  have hΨ_d : ∀ r ∈ Ioo t₀ t₁, HasDerivAt Ψ (Real.exp (-K * r) * (φ r - K * Φ r)) r := by
    intro r hr
    have hΦ_at : HasDerivAt Φ (φ r) r :=
      intervalIntegral.integral_hasDerivAt_right
        ((hcont.mono (Icc_subset_Icc_right hr.2.le)).intervalIntegrable_of_Icc hr.1.le)
        ⟨Icc t₀ t₁, Icc_mem_nhds hr.1 hr.2, hcont.aestronglyMeasurable measurableSet_Icc⟩
        (hcont.continuousAt (Icc_mem_nhds hr.1 hr.2))
    have he : HasDerivAt (fun s => Real.exp (-K * s)) (-K * Real.exp (-K * r)) r := by
      simpa [mul_comm] using (((hasDerivAt_id r).const_mul (-K)).exp)
    exact (he.mul hΦ_at).congr_deriv (by ring)
  have hΨ_anti : AntitoneOn Ψ (Icc t₀ t₁) :=
    antitoneOn_of_deriv_nonpos (convex_Icc t₀ t₁) hΨ_cont
      (fun r hr => (hΨ_d r (by rwa [interior_Icc] at hr)).differentiableAt.differentiableWithinAt)
      (fun r hr => by
        have hr' : r ∈ Ioo t₀ t₁ := by rwa [interior_Icc] at hr
        rw [(hΨ_d r hr').deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hle r (Ioo_subset_Icc_self hr'))))
  intro r hr
  have h1 : Ψ r ≤ Ψ t₀ := hΨ_anti ⟨le_rfl, h01⟩ hr hr.1
  have h0 : Ψ t₀ = 0 := by simp [Ψ, Φ]
  rw [h0] at h1
  have hΦ0 : Φ r ≤ 0 := nonpos_of_mul_nonpos_right h1 (Real.exp_pos _)
  exact le_antisymm ((hle r hr).trans (mul_nonpos_of_nonneg_of_nonpos hK hΦ0)) (hnn r hr)

lemma gronwall_zero_of_le_integral_back {t₀ t₁ K : ℝ} (h01 : t₀ ≤ t₁) (hK : 0 ≤ K)
    {φ : ℝ → ℝ} (hcont : ContinuousOn φ (Icc t₀ t₁)) (hnn : ∀ r ∈ Icc t₀ t₁, 0 ≤ φ r)
    (hle : ∀ r ∈ Icc t₀ t₁, φ r ≤ K * ∫ s in r..t₁, φ s) :
    ∀ r ∈ Icc t₀ t₁, φ r = 0 := by
  let ψ : ℝ → ℝ := fun u => φ (t₀ + t₁ - u)
  have hψ_cont : ContinuousOn ψ (Icc t₀ t₁) :=
    hcont.comp (continuousOn_const.sub continuousOn_id) fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hψ_nn : ∀ u ∈ Icc t₀ t₁, 0 ≤ ψ u := fun u hu => hnn _ ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hψ_le : ∀ u ∈ Icc t₀ t₁, ψ u ≤ K * ∫ s in t₀..u, ψ s := by
    intro u hu
    have hch : (∫ s in t₀..u, ψ s) = ∫ s in (t₀ + t₁ - u)..t₁, φ s := by
      have := intervalIntegral.integral_comp_sub_left φ (t₀ + t₁) (a := t₀) (b := u)
      simp [ψ, show t₀ + t₁ - t₀ = t₁ by ring]
    rw [hch]; exact hle _ ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have h0 := gronwall_zero_of_le_integral h01 hK hψ_cont hψ_nn hψ_le
  intro r hr
  have := h0 (t₀ + t₁ - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩
  simpa [ψ, show t₀ + t₁ - (t₀ + t₁ - r) = r by ring] using this

/-! ### Derivative of `t ↦ (max 0 (a + t * b))^2` -/

private lemma hasDerivAt_max_zero_sq (x : ℝ) :
    HasDerivAt (fun t : ℝ => (max 0 t) ^ 2) (2 * max 0 x) x := by
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · rw [max_eq_left hlt.le, mul_zero]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      (by filter_upwards [gt_mem_nhds hlt] with t ht; rw [max_eq_left ht.le, zero_pow (by decide)])
  · rw [max_self, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.mpr fun c hc => ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with h hh
    have habs : |h| < c := by simpa [Real.dist_eq] using hh
    simp only [zero_add, max_self, zero_pow (by decide : 2 ≠ 0), sub_zero, smul_zero, Real.norm_eq_abs]
    by_cases h0 : 0 ≤ h
    · rw [max_eq_right h0, abs_of_nonneg (sq_nonneg h)]
      rw [abs_of_nonneg h0] at habs ⊢; nlinarith
    · rw [max_eq_left (le_of_not_ge h0), zero_pow (by decide : 2 ≠ 0), abs_zero]; positivity
  · rw [max_eq_right hgt.le]
    exact ((hasDerivAt_pow 2 x).congr_deriv (by ring)).congr_of_eventuallyEq
      (by filter_upwards [lt_mem_nhds hgt] with t ht; rw [max_eq_right ht.le])

private lemma max_zero_sq_diff_bound (a b t : ℝ) (ht : |t| ≤ 1) :
    |(max 0 (a + t * b)) ^ 2 - (max 0 a) ^ 2| ≤ 2 * (|a| + |b|) * |b| * |t| := by
  have h1 : ∀ u v : ℝ, |(max 0 u) ^ 2 - (max 0 v) ^ 2| ≤ (|u| + |v|) * |u - v| := by
    intro u v
    have hlip : |max 0 u - max 0 v| ≤ |u - v| := by
      have h1 : max 0 u ≤ max 0 v + |u - v| := max_le (by linarith [le_max_left (0 : ℝ) v, abs_nonneg (u - v)])
        (by linarith [le_max_right (0 : ℝ) v, le_abs_self (u - v)])
      have h2 : max 0 v ≤ max 0 u + |u - v| := max_le (by linarith [le_max_left (0 : ℝ) u, abs_nonneg (u - v)])
        (by linarith [le_max_right (0 : ℝ) u, neg_le_abs (u - v)])
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hm1 : 0 ≤ max 0 u ∧ max 0 u ≤ |u| := ⟨le_max_left _ _, max_le (abs_nonneg _) (le_abs_self _)⟩
    have hm2 : 0 ≤ max 0 v ∧ max 0 v ≤ |v| := ⟨le_max_left _ _, max_le (abs_nonneg _) (le_abs_self _)⟩
    rw [show (max 0 u) ^ 2 - (max 0 v) ^ 2 = (max 0 u + max 0 v) * (max 0 u - max 0 v) by ring,
      abs_mul, abs_of_nonneg (by linarith)]
    exact mul_le_mul (by linarith) hlip (abs_nonneg _) (by positivity)
  have h := h1 (a + t * b) a
  have h2 : |a + t * b| + |a| ≤ 2 * (|a| + |b|) := by
    have := abs_add_le a (t * b)
    rw [abs_mul] at this
    nlinarith [abs_nonneg b]
  have h3 : |(a + t * b) - a| = |b| * |t| := by
    rw [add_sub_cancel_left, abs_mul, mul_comm]
  rw [h3] at h
  exact h.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right h2 (mul_nonneg (abs_nonneg b) (abs_nonneg t)))

private lemma hasDerivAt_max_zero_sq_aff (a b : ℝ) :
    HasDerivAt (fun t : ℝ => (max 0 (a + t * b)) ^ 2) (2 * max 0 a * b) 0 := by
  have hi : HasDerivAt (fun t : ℝ => a + t * b) b 0 :=
    (((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a).congr_deriv (one_mul b)
  rcases lt_trichotomy a 0 with hlt | rfl | hgt
  · rw [max_eq_left hlt.le, mul_zero, zero_mul]
    exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (by filter_upwards [hi.continuousAt.eventually (gt_mem_nhds (show a + 0 * b < 0 by simpa using hlt))] with t ht
          rw [max_eq_left ht.le, zero_pow (by decide)])
  · rw [max_self, mul_zero, zero_mul, hasDerivAt_iff_tendsto_slope_zero]
    have hbd : ∀ t : ℝ, ‖t⁻¹ • ((max 0 (0 + (0 + t) * b)) ^ 2 - (max 0 (0 + 0 * b)) ^ 2)‖ ≤ b ^ 2 * |t| := fun t => by
      simp only [zero_add, zero_mul, max_self, zero_pow (by decide : 2 ≠ 0), sub_zero, smul_eq_mul,
        Real.norm_eq_abs, abs_mul, abs_inv]
      have hm : (max 0 (t * b)) ^ 2 ≤ (t * b) ^ 2 := by
        by_cases h : 0 ≤ t * b
        · rw [max_eq_right h]
        · rw [max_eq_left (le_of_not_ge h), zero_pow (by decide)]; exact sq_nonneg _
      rw [abs_of_nonneg (sq_nonneg (max 0 (t * b)))]
      by_cases ht : t = 0
      · subst ht; simp
      · calc |t|⁻¹ * (max 0 (t * b)) ^ 2 ≤ |t|⁻¹ * (t * b) ^ 2 := mul_le_mul_of_nonneg_left hm (by positivity)
          _ = |t|⁻¹ * (|t| ^ 2 * b ^ 2) := by rw [mul_pow, sq_abs]
          _ = b ^ 2 * |t| := by field_simp [abs_ne_zero.mpr ht]
    refine squeeze_zero_norm hbd ?_
    have h0 : Tendsto (fun t : ℝ => b ^ 2 * |t|) (nhds (0 : ℝ)) (nhds (b ^ 2 * |0|)) :=
      (continuous_const.mul continuous_abs).continuousAt
    rw [abs_zero, mul_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  · rw [max_eq_right hgt.le]
    have hsq : HasDerivAt (fun t : ℝ => (a + t * b) ^ 2) (2 * a * b) 0 :=
      (hi.mul hi).congr_deriv (by ring) |>.congr_of_eventuallyEq
        (Eventually.of_forall fun t => by simp [Pi.mul_apply, sq])
    exact hsq.congr_of_eventuallyEq
      (by filter_upwards [hi.continuousAt.eventually (lt_mem_nhds (show 0 < a + 0 * b by simpa using hgt))] with t ht
          rw [max_eq_right ht.le])

private lemma el_v_pointwise_bd {r₁ r c A b B M ur fr ηr t Bη : ℝ}
    (hr : 0 < r) (hr1 : r ≤ r₁) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (htp : 0 < t) (ht1 : t ≤ 1) (hBη : 0 ≤ Bη)
    (hb : |b| ≤ B) (hη : |ηr| ≤ Bη)
    (hfr0 : 0 ≤ fr) (hfr1 : fr ≤ 1)
    (hft0 : 0 ≤ fr + t * ηr) (hft1 : fr + t * ηr ≤ 1)
    (hM_eq : M = ur / r - wPot fr) :
    ‖t⁻¹ * (r * ((max 0 (A + t * b)) ^ 2 - (max 0 A) ^ 2) +
      r * ((ur / r - wPot (fr + t * ηr)) ^ 2 - M ^ 2) -
      c * r * (wPot (fr + t * ηr) ^ 2 - wPot fr ^ 2))‖ ≤
    2 * r₁ * (|A| + B) * B + 4 * r₁ * (|M| + 1) * Bη + 4 * r₁ * Bη := by
  have hr1_nn : 0 ≤ r₁ := hr.le.trans hr1
  have hB_nn : 0 ≤ B := (abs_nonneg b).trans hb
  have hd1 := max_zero_sq_diff_bound A b t (by rw [abs_of_pos htp]; exact ht1)
  rw [abs_of_pos htp] at hd1
  have hw_diff : |wPot (fr + t * ηr) - wPot fr| ≤ 2 * Bη * t := by
    unfold wPot
    rw [show (1 - (fr + t * ηr) ^ 2) / 2 - (1 - fr ^ 2) / 2 = -(fr + t * ηr / 2) * (t * ηr) by ring,
      abs_mul, abs_mul, abs_neg, abs_of_pos htp]
    have hmid : |fr + t * ηr / 2| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc |fr + t * ηr / 2| * (t * |ηr|)
        ≤ 1 * (t * Bη) := mul_le_mul hmid (mul_le_mul_of_nonneg_left hη htp.le) (by positivity) zero_le_one
      _ ≤ 2 * Bη * t := by linarith [mul_nonneg hBη htp.le]
  have hw1 := el_wPot_bd hft0 hft1
  have hw2 := el_wPot_bd hfr0 hfr1
  have h3 : |wPot (fr + t * ηr) - wPot fr| ≤ 1 := abs_le.mpr ⟨by linarith [hw1.1, hw2.2.1], by linarith [hw1.2.1, hw2.1]⟩
  have hd2 : |(ur / r - wPot (fr + t * ηr)) ^ 2 - M ^ 2| ≤ 4 * (|M| + 1) * Bη * t := by
    rw [show (ur / r - wPot (fr + t * ηr)) ^ 2 - M ^ 2 =
      ((ur / r - wPot (fr + t * ηr)) + M) * (wPot fr - wPot (fr + t * ηr)) by rw [hM_eq]; ring,
      abs_mul, abs_sub_comm (wPot fr)]
    have hsum_bd : |(ur / r - wPot (fr + t * ηr)) + M| ≤ 2 * (|M| + 1) := by
      have heq_m : ur / r - wPot (fr + t * ηr) = M - (wPot (fr + t * ηr) - wPot fr) := by rw [hM_eq]; ring
      rw [heq_m]
      linarith [abs_add_le (M - (wPot (fr + t * ηr) - wPot fr)) M, abs_sub M (wPot (fr + t * ηr) - wPot fr)]
    exact (mul_le_mul hsum_bd hw_diff (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hd3 : |wPot (fr + t * ηr) ^ 2 - wPot fr ^ 2| ≤ 4 * Bη * t := by
    rw [show wPot (fr + t * ηr) ^ 2 - wPot fr ^ 2 = (wPot (fr + t * ηr) + wPot fr) * (wPot (fr + t * ηr) - wPot fr) by ring,
      abs_mul]
    have hsw : |wPot (fr + t * ηr) + wPot fr| ≤ 2 := by
      rw [abs_of_nonneg (by linarith [hw1.1, hw2.1])]; linarith [hw1.2.1, hw2.2.1]
    exact (mul_le_mul hsw hw_diff (abs_nonneg _) (by positivity)).trans_eq (by ring)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr htp)]
  have htri := abs_sub (r * ((max 0 (A + t * b)) ^ 2 - (max 0 A) ^ 2) +
    r * ((ur / r - wPot (fr + t * ηr)) ^ 2 - M ^ 2))
    (c * r * (wPot (fr + t * ηr) ^ 2 - wPot fr ^ 2))
  have htri2 := abs_add_le (r * ((max 0 (A + t * b)) ^ 2 - (max 0 A) ^ 2))
    (r * ((ur / r - wPot (fr + t * ηr)) ^ 2 - M ^ 2))
  rw [abs_mul, abs_mul, abs_of_pos hr] at htri2
  rw [abs_mul, abs_of_pos (mul_pos hc0 hr)] at htri
  have h1_le : r * (2 * (|A| + |b|) * |b| * t) ≤ 2 * r₁ * (|A| + B) * B * t := by
    calc r * (2 * (|A| + |b|) * |b| * t)
        ≤ r₁ * (2 * (|A| + B) * B * t) := by
          gcongr
      _ = 2 * r₁ * (|A| + B) * B * t := by ring
  have h2_le : r * (4 * (|M| + 1) * Bη * t) ≤ 4 * r₁ * (|M| + 1) * Bη * t :=
    (mul_le_mul_of_nonneg_right hr1 (by positivity)).trans_eq (by ring)
  have h3_le : c * r * (4 * Bη * t) ≤ 4 * r₁ * Bη * t :=
    (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left hr.le hc1).trans hr1) (by positivity)).trans_eq (by ring)
  have htot : |(r * ((max 0 (A + t * b)) ^ 2 - (max 0 A) ^ 2) +
      r * ((ur / r - wPot (fr + t * ηr)) ^ 2 - M ^ 2)) -
      c * r * (wPot (fr + t * ηr) ^ 2 - wPot fr ^ 2)| ≤
      (2 * r₁ * (|A| + B) * B + 4 * r₁ * (|M| + 1) * Bη + 4 * r₁ * Bη) * t := by
    linarith [htri, htri2, h1_le, h2_le, h3_le,
      mul_le_mul_of_nonneg_left hd1 hr.le,
      mul_le_mul_of_nonneg_left hd2 hr.le,
      mul_le_mul_of_nonneg_left hd3 (mul_pos hc0 hr).le]
  calc t⁻¹ * _ ≤ t⁻¹ * ((2 * r₁ * (|A| + B) * B + 4 * r₁ * (|M| + 1) * Bη + 4 * r₁ * Bη) * t) :=
        mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr htp.le)
    _ = _ := by field_simp [htp.ne']

/-! ### Main theorem of JT2: every relaxed profile dominates a `C^1` genuine radial profile -/

lemma exists_relaxed_EL_multipliers {ell n r₀ r₁ : ℝ}
    (hell : 0 < ell) (hell1 : ell < 1) (hn : 0 < n) (hr₀ : 0 < r₀) (h01 : r₀ < r₁)
    (v' u' : ℝ → ℝ)
    (hv' : MemLp v' 2 (volume.restrict (Ioc r₀ r₁)))
    (hu' : MemLp u' 2 (volume.restrict (Ioc r₀ r₁)))
    (hv0' : ∀ᵐ r ∂(volume.restrict (Ioc r₀ r₁)), 0 ≤ v' r)
    (hf1' : prim r₀ v' r₁ = 1) (ha1' : prim r₀ u' r₁ = n) :
    ∃ (v u Mc y : ℝ → ℝ),
      let f := prim r₀ v
      let a := prim r₀ u
      let q := fun r => n - a r
      let P := fun r => max 0 (v r - q r * f r / r)
      let M := fun r => u r / r - wPot (f r)
      let z := fun r => Mc r + (1 - ell) * wPot (f r)
      let g := fun r => -q r * P r + r * f r * z r
      MemLp v 2 (volume.restrict (Ioc r₀ r₁)) ∧
      MemLp u 2 (volume.restrict (Ioc r₀ r₁)) ∧
      (∀ᵐ r ∂(volume.restrict (Ioc r₀ r₁)), 0 ≤ v r) ∧
      prim r₀ v r₁ = 1 ∧ prim r₀ u r₁ = n ∧
      (∀ r ∈ Icc r₀ r₁, 0 ≤ f r ∧ f r ≤ 1) ∧
      (∀ r ∈ Icc r₀ r₁, 0 ≤ a r ∧ a r ≤ n) ∧
      relEnergy ell n r₀ r₁ v u ≤ relEnergy ell n r₀ r₁ v' u' ∧
      IntegrableOn (fun r => f r * P r) (Ioc r₀ r₁) ∧
      IntegrableOn g (Ioc r₀ r₁) ∧
      ContinuousOn Mc (Icc r₀ r₁) ∧
      (∀ r ∈ Icc r₀ r₁, Mc r = Mc r₀ + prim r₀ (fun s => f s * P s) r) ∧
      (M =ᵐ[volume.restrict (Ioc r₀ r₁)] Mc) ∧
      ContinuousOn y (Icc r₀ r₁) ∧
      (∀ r ∈ Icc r₀ r₁, y r = y r₀ + prim r₀ g r) ∧
      (∀ᵐ r ∂(volume.restrict (Ioc r₀ r₁)), y r ≤ r * P r) ∧
      (∀ᵐ r ∂(volume.restrict (Ioc r₀ r₁)), 0 < v r → y r = r * P r) := by
  let μI : Measure ℝ := volume.restrict (Ioc r₀ r₁)
  have : IsFiniteMeasure μI :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  obtain ⟨v, u, hv, hu, hv0, hf1, ha1, hf_bd, ha_bd, hmin⟩ :=
    exists_relaxed_minimizer hell hn hr₀ h01
  have hv1 := integrableOn_Ioc_of_memLp_two hv
  have hu1 := integrableOn_Ioc_of_memLp_two hu
  let f : ℝ → ℝ := prim r₀ v
  let a : ℝ → ℝ := prim r₀ u
  let q : ℝ → ℝ := fun r => n - a r
  let P : ℝ → ℝ := fun r => max 0 (v r - q r * f r / r)
  let M : ℝ → ℝ := fun r => u r / r - wPot (f r)
  let c : ℝ := 1 - ell
  have hc_pos : 0 < c := sub_pos.mpr hell1
  have hfc : ContinuousOn f (Icc r₀ r₁) := prim_continuousOn h01.le hv1
  have hac : ContinuousOn a (Icc r₀ r₁) := prim_continuousOn h01.le hu1
  have hqc : ContinuousOn q (Icc r₀ r₁) := continuousOn_const.sub hac
  have hq_bd : ∀ r ∈ Icc r₀ r₁, 0 ≤ q r ∧ q r ≤ n := fun r hr =>
    ⟨by linarith [(ha_bd r hr).2], by linarith [(ha_bd r hr).1]⟩
  have hP_lp : MemLp P 2 μI := by
    have hm : AEStronglyMeasurable P μI :=
      el_aesm_max0 (hv.aestronglyMeasurable.sub
        (el_aesm_div_id (((hqc.mono Ioc_subset_Icc_self).mul (hfc.mono Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioc)))
    refine (hv.norm.add (memLp_const (n / r₀))).mono' hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hrp : 0 < r := lt_trans hr₀ hr.1
    have hfr := hf_bd r (Ioc_subset_Icc_self hr); have hqr := hq_bd r (Ioc_subset_Icc_self hr)
    rw [Real.norm_of_nonneg (le_max_left _ _)]; dsimp only [Pi.add_apply]
    refine max_le (add_nonneg (norm_nonneg _) (div_nonneg hn.le hr₀.le)) ?_
    rw [Real.norm_eq_abs]
    have hqnn : 0 ≤ q r * f r / r := div_nonneg (mul_nonneg hqr.1 hfr.1) hrp.le
    linarith [le_abs_self (v r), div_nonneg hn.le hr₀.le]
  have hM_lp : MemLp M 2 μI := by
    have h1 := el_memLp_div_id hr₀ hu
    have h2 : MemLp (fun r => wPot (f r)) 2 μI := (memLp_const (1 : ℝ)).mono' (el_aesm_wPot hfc)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
          have hw := el_wPot_bd (hf_bd r (Ioc_subset_Icc_self hr)).1 (hf_bd r (Ioc_subset_Icc_self hr)).2
          rw [Real.norm_of_nonneg hw.1]; linarith [hw.2.1])
    exact h1.sub h2
  -- Helper: `relEnergy` alt form
  have hE_alt : ∀ (w : ℝ → ℝ) (hw : MemLp w 2 μI) (z : ℝ → ℝ) (hz : MemLp z 2 μI),
      prim r₀ w r₁ = 1 → prim r₀ z r₁ = n →
      relEnergy ell n r₀ r₁ w z = n + ∫ r, r * ((max 0 (w r - (n - prim r₀ z r) * prim r₀ w r / r)) ^ 2 +
        (z r / r - wPot (prim r₀ w r)) ^ 2 - c * wPot (prim r₀ w r) ^ 2) ∂μI := by
    intro w hw z hz hfw hzw
    rw [ibp_rel_eq hr₀ h01 hw hz hfw hzw, intervalIntegral.integral_of_le h01.le]
  -- STEP 1: Euler-Lagrange for `a`: `M = M₀ + prim r₀ (f * P)` a.e.!
  have hfP_int : IntegrableOn (fun r => f r * P r) (Ioc r₀ r₁) :=
    (integrableOn_Ioc_of_memLp_two hP_lp).norm.mono'
      (((hfc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).mul hP_lp.aestronglyMeasurable)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
          have hfr := hf_bd r (Ioc_subset_Icc_self hr)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hfr.1, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (abs_nonneg _) hfr.2)
  have hfP_lp : MemLp (fun r => f r * P r) 2 μI := hP_lp.norm.mono'
    (((hfc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).mul hP_lp.aestronglyMeasurable)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        have hfr := hf_bd r (Ioc_subset_Icc_self hr)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hfr.1, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (abs_nonneg _) hfr.2)
  have hEL_a : ∀ (ψ : ℝ → ℝ), MemLp ψ 2 μI → prim r₀ ψ r₁ = 0 →
      (∫ r, (f r * P r * prim r₀ ψ r + M r * ψ r) ∂μI) = 0 := by
    intro ψ hψ hψ0
    have hψ1 := integrableOn_Ioc_of_memLp_two hψ
    let φ : ℝ → ℝ := prim r₀ ψ
    have hφc : ContinuousOn φ (Icc r₀ r₁) := prim_continuousOn h01.le hψ1
    obtain ⟨Bφ, hBφ⟩ := isCompact_Icc.exists_bound_of_continuousOn hφc
    have hdiff_ge0 : ∀ t : ℝ, 0 ≤ relEnergy ell n r₀ r₁ v (fun r => u r + t * ψ r) - relEnergy ell n r₀ r₁ v u := by
      intro t
      have hm := hmin v (fun r => u r + t * ψ r) hv (hu.add (hψ.const_mul t)) hv0 hf1 (by
        unfold prim; rw [intervalIntegral.integral_add ((intervalIntegrable_iff_integrableOn_Ioc_of_le h01.le).mpr hu1)
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le h01.le).mpr (hψ1.const_mul t)),
          intervalIntegral.integral_const_mul]; change prim r₀ u r₁ + t * prim r₀ ψ r₁ = n; rw [ha1, hψ0]; ring)
      linarith
    have hderiv_0 : HasDerivAt (fun t : ℝ => relEnergy ell n r₀ r₁ v (fun r => u r + t * ψ r))
        (2 * ∫ r, (f r * P r * φ r + M r * ψ r) ∂μI) 0 := by
      have heq_fn : ∀ t : ℝ, relEnergy ell n r₀ r₁ v (fun r => u r + t * ψ r) - relEnergy ell n r₀ r₁ v u =
          ∫ r, (r * ((max 0 (v r - q r * f r / r + t * (φ r * f r / r))) ^ 2 - (P r) ^ 2) +
            (2 * t * M r * ψ r + t ^ 2 * ψ r ^ 2 / r)) ∂μI := by
        intro t
        have hprim_t : ∀ r ∈ Icc r₀ r₁, prim r₀ (fun s => u s + t * ψ s) r = a r + t * φ r := fun r hr => by
          unfold prim; rw [intervalIntegral.integral_add
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1).mpr (hu1.mono_set (Ioc_subset_Ioc_right hr.2)))
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1).mpr ((hψ1.mono_set (Ioc_subset_Ioc_right hr.2)).const_mul t)),
            intervalIntegral.integral_const_mul]; rfl
        rw [hE_alt v hv (fun r => u r + t * ψ r) (hu.add (hψ.const_mul t)) hf1 (by rw [hprim_t r₁ ⟨h01.le, le_rfl⟩]; dsimp [a, φ]; rw [ha1, hψ0]; ring),
          hE_alt v hv u hu hf1 ha1, add_sub_add_left_eq_sub]
        have hi_t : Integrable (fun r => r * ((max 0 (v r - (n - prim r₀ (fun s => u s + t * ψ s) r) * f r / r)) ^ 2 +
            ((u r + t * ψ r) / r - wPot (f r)) ^ 2 - c * wPot (f r) ^ 2)) μI := by
          have hqt_c : ContinuousOn (fun r => n - prim r₀ (fun s => u s + t * ψ s) r) (Icc r₀ r₁) :=
            continuousOn_const.sub (prim_continuousOn h01.le (integrableOn_Ioc_of_memLp_two (hu.add (hψ.const_mul t))))
          obtain ⟨Bqt, hBqt⟩ := isCompact_Icc.exists_bound_of_continuousOn hqt_c
          exact el_relDens_int hell hell1 hr₀ hv (hu.add (hψ.const_mul t)) hfc hqt_c hf_bd
            ⟨max Bqt 0, le_max_right _ _, fun r hr =>
              le_trans (by simpa [Real.norm_eq_abs] using hBqt r hr) (le_max_left _ _)⟩
        have hi_0 : Integrable (fun r => r * (P r ^ 2 + M r ^ 2 - c * wPot (f r) ^ 2)) μI :=
          el_relDens_int hell hell1 hr₀ hv hu hfc hqc hf_bd
            ⟨n, hn.le, fun r hr => by rw [abs_of_nonneg (hq_bd r hr).1]; exact (hq_bd r hr).2⟩
        rw [← integral_sub hi_t hi_0]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        have hrp : r ≠ 0 := (lt_trans hr₀ hr.1).ne'
        rw [hprim_t r (Ioc_subset_Icc_self hr)]
        have he1 : v r - (n - (a r + t * φ r)) * f r / r = v r - q r * f r / r + t * (φ r * f r / r) := by
          dsimp [q]; field_simp [hrp]; ring
        have he2 : r * (((u r + t * ψ r) / r - wPot (f r)) ^ 2 - (u r / r - wPot (f r)) ^ 2) =
            2 * t * M r * ψ r + t ^ 2 * ψ r ^ 2 / r := by dsimp [M]; field_simp [hrp]; ring
        rw [he1]; linarith
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have hdom : Integrable (fun r => 2 * r₁ * (|v r - q r * f r / r| + max Bφ 0 / r₀) * (max Bφ 0 / r₀) +
          2 * |M r| * |ψ r| + ψ r ^ 2 / r₀) μI := by
        have hA : MemLp (fun r => v r - q r * f r / r) 2 μI := hv.sub ((memLp_const (n / r₀)).mono'
          (el_aesm_div_id (((hqc.mono Ioc_subset_Icc_self).mul (hfc.mono Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioc))
          (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
              have hfr := hf_bd r (Ioc_subset_Icc_self hr); have hqr := hq_bd r (Ioc_subset_Icc_self hr)
              rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg hqr.1 hfr.1) (lt_trans hr₀ hr.1).le)]
              have hmul1 : q r * f r ≤ n := by nlinarith [hqr.1, hqr.2, hfr.1, hfr.2]
              exact div_le_div₀ hn.le hmul1 hr₀ hr.1.le))
        have h1d : Integrable (fun r => 2 * r₁ * (|v r - q r * f r / r| + max Bφ 0 / r₀) * (max Bφ 0 / r₀)) μI :=
          (((integrableOn_Ioc_of_memLp_two hA).norm.add
            (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) (C := max Bφ 0 / r₀))).const_mul (2 * r₁) |>.mul_const (max Bφ 0 / r₀)).congr
            (Eventually.of_forall fun r => by dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs])
        have h2d : Integrable (fun r => 2 * |M r| * |ψ r|) μI :=
          ((hM_lp.norm.integrable_mul hψ.norm).const_mul 2).congr
            (Eventually.of_forall fun r => by dsimp only [Pi.mul_apply]; rw [Real.norm_eq_abs, Real.norm_eq_abs]; ring)
        exact (h1d.add h2d).add (hψ.integrable_sq.div_const r₀)
      have hlim := tendsto_integral_filter_of_dominated_convergence
        (bound := fun r => 2 * r₁ * (|v r - q r * f r / r| + max Bφ 0 / r₀) * (max Bφ 0 / r₀) +
          2 * |M r| * |ψ r| + ψ r ^ 2 / r₀)
        (l := nhdsWithin (0 : ℝ) {0}ᶜ)
        (F := fun t r => t⁻¹ * (r * ((max 0 (v r - q r * f r / r + t * (φ r * f r / r))) ^ 2 - (P r) ^ 2) +
          (2 * t * M r * ψ r + t ^ 2 * ψ r ^ 2 / r)))
        (f := fun r => 2 * (f r * P r * φ r + M r * ψ r))
        (by
          refine Eventually.of_forall fun t => ?_
          have hfm : AEStronglyMeasurable f μI := (hfc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
          have hqm : AEStronglyMeasurable q μI := (hqc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
          have hφm : AEStronglyMeasurable φ μI := (hφc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
          have h1m := el_aesm_max0 ((hv.aestronglyMeasurable.sub (el_aesm_div_id (hqm.mul hfm))).add
            ((aestronglyMeasurable_const (b := t)).mul (el_aesm_div_id (hφm.mul hfm))))
          have h2m := ((aestronglyMeasurable_const (b := 2 * t)).mul hM_lp.aestronglyMeasurable).mul hψ.aestronglyMeasurable
          have h3m := el_aesm_div_id ((aestronglyMeasurable_const (b := t ^ 2)).mul (hψ.aestronglyMeasurable.pow 2))
          exact (aestronglyMeasurable_const (b := t⁻¹)).mul
            ((continuous_id.aestronglyMeasurable.mul ((h1m.pow 2).sub (hP_lp.aestronglyMeasurable.pow 2))).add (h2m.add h3m)))
        (by
          filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) one_pos), self_mem_nhdsWithin] with t ht ht0
          have ht1 : |t| ≤ 1 := le_of_lt (by simpa [Real.dist_eq] using ht)
          have htn : t ≠ 0 := ht0
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
          have hrp : 0 < r := lt_trans hr₀ hr.1
          have hfr := hf_bd r (Ioc_subset_Icc_self hr)
          have hφr : |φ r| ≤ max Bφ 0 := by have := (hBφ r (Ioc_subset_Icc_self hr)).trans (le_max_left Bφ 0); rwa [Real.norm_eq_abs] at this
          have hbr : |φ r * f r / r| ≤ max Bφ 0 / r₀ := by
            rw [abs_div, abs_mul, abs_of_pos hrp, abs_of_nonneg hfr.1]
            exact (div_le_div_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) hfr.2) hrp.le).trans
              ((div_le_div_of_nonneg_right hφr hrp.le).trans
                (div_le_div_of_nonneg_left (le_max_right Bφ 0) hr₀ hr.1.le))
          have hd1 := max_zero_sq_diff_bound (v r - q r * f r / r) (φ r * f r / r) t ht1
          rw [Real.norm_eq_abs, abs_mul, abs_inv]
          have htri : |r * ((max 0 (v r - q r * f r / r + t * (φ r * f r / r))) ^ 2 - (P r) ^ 2) +
              (2 * t * M r * ψ r + t ^ 2 * ψ r ^ 2 / r)| ≤
              r * |(max 0 (v r - q r * f r / r + t * (φ r * f r / r))) ^ 2 - (P r) ^ 2| +
              2 * |t| * |M r| * |ψ r| + |t| ^ 2 * ψ r ^ 2 / r := by
            have hta := abs_add_le (r * ((max 0 (v r - q r * f r / r + t * (φ r * f r / r))) ^ 2 - (P r) ^ 2))
              (2 * t * M r * ψ r + t ^ 2 * ψ r ^ 2 / r)
            have htb := abs_add_le (2 * t * M r * ψ r) (t ^ 2 * ψ r ^ 2 / r)
            rw [abs_mul, abs_of_pos hrp] at hta
            have htc : |2 * t * M r * ψ r| = 2 * |t| * |M r| * |ψ r| := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos]
            have htd : |t ^ 2 * ψ r ^ 2 / r| = |t| ^ 2 * ψ r ^ 2 / r := by
              rw [abs_div, abs_of_pos hrp, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _), sq_abs]
            linarith
          have ht_pos : 0 < |t| := abs_pos.mpr htn
          have hmul := mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr ht_pos.le)
          have hbd1 : r * (2 * (|v r - q r * f r / r| + |φ r * f r / r|) * |φ r * f r / r|) ≤
              2 * r₁ * (|v r - q r * f r / r| + max Bφ 0 / r₀) * (max Bφ 0 / r₀) := by
            have hs1 : |v r - q r * f r / r| + |φ r * f r / r| ≤ |v r - q r * f r / r| + max Bφ 0 / r₀ := by linarith
            have hr1_nn : 0 ≤ r₁ := by linarith [hr₀, hr.1, hr.2]
            calc r * (2 * (|v r - q r * f r / r| + |φ r * f r / r|) * |φ r * f r / r|)
                ≤ r₁ * (2 * (|v r - q r * f r / r| + max Bφ 0 / r₀) * (max Bφ 0 / r₀)) :=
                  mul_le_mul hr.2
                    (by rw [mul_assoc, mul_assoc]
                        exact mul_le_mul_of_nonneg_left (mul_le_mul hs1 hbr (abs_nonneg _) (by positivity)) two_pos.le)
                    (by positivity) hr1_nn
              _ = _ := by ring
          have hbd2 : |t| * ψ r ^ 2 / r ≤ ψ r ^ 2 / r₀ :=
            (div_le_div_of_nonneg_right (mul_le_of_le_one_left (sq_nonneg _) ht1) hrp.le).trans
              (div_le_div_of_nonneg_left (sq_nonneg _) hr₀ hr.1.le)
          have hsimp : |t|⁻¹ * (r * (2 * (|v r - q r * f r / r| + |φ r * f r / r|) * |φ r * f r / r| * |t|) +
              2 * |t| * |M r| * |ψ r| + |t| ^ 2 * ψ r ^ 2 / r) =
              r * (2 * (|v r - q r * f r / r| + |φ r * f r / r|) * |φ r * f r / r|) +
              2 * |M r| * |ψ r| + |t| * ψ r ^ 2 / r := by field_simp [ht_pos.ne']
          have hle_t := mul_le_mul_of_nonneg_left
            (show r * |(max 0 (v r - q r * f r / r + t * (φ r * f r / r))) ^ 2 - (P r) ^ 2| +
              2 * |t| * |M r| * |ψ r| + |t| ^ 2 * ψ r ^ 2 / r ≤
              r * (2 * (|v r - q r * f r / r| + |φ r * f r / r|) * |φ r * f r / r| * |t|) +
              2 * |t| * |M r| * |ψ r| + |t| ^ 2 * ψ r ^ 2 / r by nlinarith [hd1]) (inv_nonneg.mpr ht_pos.le)
          exact (hmul.trans hle_t).trans (by rw [hsimp]; linarith))
        hdom
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
            have hrp : r ≠ 0 := (lt_trans hr₀ hr.1).ne'
            have h1 : HasDerivAt (fun t : ℝ => (max 0 (v r - q r * f r / r + t * (φ r * f r / r))) ^ 2)
                (2 * P r * (φ r * f r / r)) 0 := hasDerivAt_max_zero_sq_aff _ _
            have h2 : HasDerivAt (fun t : ℝ => 2 * t * M r * ψ r + t ^ 2 * ψ r ^ 2 / r) (2 * M r * ψ r) 0 := by
              have ha := (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (M r)).mul_const (ψ r)
              have hb := (((hasDerivAt_pow 2 (0 : ℝ)).mul_const (ψ r ^ 2)).div_const r)
              exact (ha.add hb).congr_deriv (by ring)
            have htot : HasDerivAt (fun t : ℝ => r * ((max 0 (v r - q r * f r / r + t * (φ r * f r / r))) ^ 2 - P r ^ 2) +
                (2 * t * M r * ψ r + t ^ 2 * ψ r ^ 2 / r)) (2 * (f r * P r * φ r + M r * ψ r)) 0 :=
              (((h1.sub_const (P r ^ 2)).const_mul r).add h2).congr_deriv (by field_simp [hrp])
            have hsl := hasDerivAt_iff_tendsto_slope_zero.mp htot
            exact hsl.congr fun t => by simp [P, smul_eq_mul])
      rw [integral_const_mul] at hlim
      refine hlim.congr fun t => ?_
      simp only [zero_add, zero_mul, add_zero, smul_eq_mul]
      rw [heq_fn t, ← integral_const_mul]
    have hpos_d : 0 ≤ 2 * ∫ r, (f r * P r * φ r + M r * ψ r) ∂μI :=
      ge_of_tendsto (hasDerivAt_iff_tendsto_slope_zero.mp hderiv_0 |>.mono_left (nhdsWithin_mono 0 fun x (hx : x ∈ Ioi 0) => ne_of_gt hx))
        (by filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
            simp only [zero_add, zero_mul, add_zero, smul_eq_mul]
            rw [← div_eq_inv_mul]
            exact div_nonneg (hdiff_ge0 t) ht.le)
    have hneg_d : 2 * ∫ r, (f r * P r * φ r + M r * ψ r) ∂μI ≤ 0 :=
      le_of_tendsto (hasDerivAt_iff_tendsto_slope_zero.mp hderiv_0 |>.mono_left (nhdsWithin_mono 0 fun x (hx : x ∈ Iio 0) => ne_of_lt hx))
        (by filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
            simp only [zero_add, zero_mul, add_zero, smul_eq_mul]
            rw [← div_eq_inv_mul]
            exact div_nonpos_of_nonneg_of_nonpos (hdiff_ge0 t) ht.le)
    linarith
  -- Deduce `M = M₀ + prim r₀ (f * P)` a.e. by testing `ψ = (M - prim (f * P)) - mean`!
  let M0p : ℝ → ℝ := prim r₀ (fun r => f r * P r)
  have hM0c : ContinuousOn M0p (Icc r₀ r₁) := prim_continuousOn h01.le hfP_int
  have hM0_lp : MemLp M0p 2 μI := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hM0c
    exact (memLp_const (max B 0)).mono' ((hM0c.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
          exact (hB r (Ioc_subset_Icc_self hr)).trans (le_max_left _ _))
  let Mc_const : ℝ := (r₁ - r₀)⁻¹ * ∫ r, (M r - M0p r) ∂μI
  let Mc : ℝ → ℝ := fun r => Mc_const + M0p r
  have hMc_cont : ContinuousOn Mc (Icc r₀ r₁) := continuousOn_const.add hM0c
  have hM_eq_Mc : M =ᵐ[μI] Mc := by
    let ψ : ℝ → ℝ := fun r => M r - Mc r
    have hψ_lp : MemLp ψ 2 μI := hM_lp.sub ((memLp_const Mc_const).add hM0_lp)
    have hψ0 : prim r₀ ψ r₁ = 0 := by
      unfold prim; rw [intervalIntegral.integral_of_le h01.le]
      change ∫ r, (M r - (Mc_const + M0p r)) ∂μI = 0
      have hi_m : Integrable (fun r => M r - M0p r) μI := integrableOn_Ioc_of_memLp_two (hM_lp.sub hM0_lp)
      have hi_c : Integrable (fun _ : ℝ => Mc_const) μI := integrable_const Mc_const
      rw [show (fun r => M r - (Mc_const + M0p r)) = fun r => (M r - M0p r) - Mc_const from funext fun _ => by ring,
        integral_sub hi_m hi_c, integral_const, smul_eq_mul, Measure.real_def, Measure.restrict_apply_univ,
        Real.volume_Ioc, ENNReal.toReal_ofReal (sub_pos.mpr h01).le]
      dsimp [Mc_const]; field_simp [(sub_pos.mpr h01).ne']; ring
    have hel := hEL_a ψ hψ_lp hψ0
    have hibp := ibp_prim_eq h01.le hfP_int (integrableOn_Ioc_of_memLp_two hψ_lp)
    rw [hψ0, mul_zero] at hibp
    have hφ_lp : MemLp (prim r₀ ψ) 2 μI := by
      have hφc := prim_continuousOn h01.le (integrableOn_Ioc_of_memLp_two hψ_lp)
      obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hφc
      exact (memLp_const (max B 0)).mono' ((hφc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
            exact (hB r (Ioc_subset_Icc_self hr)).trans (le_max_left _ _))
    have hi_hel1 : Integrable (fun r => f r * P r * prim r₀ ψ r) μI := hfP_lp.integrable_mul hφ_lp
    have hi_hel2 : Integrable (fun r => M r * ψ r) μI := hM_lp.integrable_mul hψ_lp
    rw [integral_add hi_hel1 hi_hel2] at hel
    have hm1 : (∫ r, f r * P r * prim r₀ ψ r ∂μI) = ∫ r in r₀..r₁, f r * P r * prim r₀ ψ r :=
      (intervalIntegral.integral_of_le h01.le).symm
    have hm0 : (∫ r, M0p r * ψ r ∂μI) = ∫ r in r₀..r₁, prim r₀ (fun r => f r * P r) r * ψ r :=
      (intervalIntegral.integral_of_le h01.le).symm
    have hsq0 : ∫ r, ψ r ^ 2 ∂μI = 0 := by
      have hi_m0ψ : Integrable (fun r => M0p r * ψ r) μI := hM0_lp.integrable_mul hψ_lp
      have hi_cψ : Integrable (fun r => Mc_const * ψ r) μI := (integrableOn_Ioc_of_memLp_two hψ_lp).const_mul Mc_const
      have hi_diffψ : Integrable (fun r => (M r - M0p r) * ψ r) μI := (hM_lp.sub hM0_lp).integrable_mul hψ_lp
      have heq : (∫ r, ψ r ^ 2 ∂μI) = (∫ r, (M r - M0p r) * ψ r ∂μI) - Mc_const * (∫ r, ψ r ∂μI) := by
        rw [← integral_const_mul, ← integral_sub (f := fun r => (M r - M0p r) * ψ r) (g := fun r => Mc_const * ψ r) hi_diffψ hi_cψ]
        exact integral_congr_ae (Eventually.of_forall fun r => by dsimp [ψ, Mc]; ring)
      have hψ_i0 : ∫ r, ψ r ∂μI = 0 := by rwa [prim, intervalIntegral.integral_of_le h01.le] at hψ0
      have hsub_i : ∫ r, (M r - M0p r) * ψ r ∂μI = (∫ r, M r * ψ r ∂μI) - ∫ r, M0p r * ψ r ∂μI := by
        rw [← integral_sub (f := fun r => M r * ψ r) (g := fun r => M0p r * ψ r) hi_hel2 hi_m0ψ]
        exact integral_congr_ae (Eventually.of_forall fun r => by ring)
      rw [heq, hψ_i0, mul_zero, sub_zero, hsub_i, hm0]; rw [hm1] at hel; linarith
    have hae := (integral_eq_zero_iff_of_nonneg (fun r => sq_nonneg (ψ r)) hψ_lp.integrable_sq).mp hsq0
    filter_upwards [hae] with r hr; exact sub_eq_zero.mp (sq_eq_zero_iff.mp hr)
  -- STEP 2: Euler-Lagrange for `v`: `y ≤ r * P` a.e. and `v > 0 → y = r * P` a.e.!
  let z : ℝ → ℝ := fun r => Mc r + c * wPot (f r)
  have hzc : ContinuousOn z (Icc r₀ r₁) :=
    hMc_cont.add (continuousOn_const.mul ((continuousOn_const.sub (hfc.pow 2)).div_const 2))
  let g : ℝ → ℝ := fun r => -q r * P r + r * f r * z r
  have hg_lp : MemLp g 2 μI := by
    obtain ⟨Bz, hBz⟩ := isCompact_Icc.exists_bound_of_continuousOn hzc
    have h1 : MemLp (fun r => -q r * P r) 2 μI := (hP_lp.norm.const_mul n).mono'
      (((hqc.mono Ioc_subset_Icc_self).neg.aestronglyMeasurable measurableSet_Ioc).mul hP_lp.aestronglyMeasurable)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
          have hqr := hq_bd r (Ioc_subset_Icc_self hr)
          rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hqr.1, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right hqr.2 (abs_nonneg _))
    have h2 : MemLp (fun r => r * f r * z r) 2 μI := (memLp_const (r₁ * max Bz 0)).mono'
      ((continuous_id.aestronglyMeasurable.mul ((hfc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)).mul
        ((hzc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
          have hfr := hf_bd r (Ioc_subset_Icc_self hr)
          have hzr : |z r| ≤ max Bz 0 := by
            have := (hBz r (Ioc_subset_Icc_self hr)).trans (le_max_left Bz 0)
            rwa [Real.norm_eq_abs] at this
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (lt_trans hr₀ hr.1), abs_of_nonneg hfr.1]
          exact mul_le_mul (mul_le_of_le_one_right (lt_trans hr₀ hr.1).le hfr.2 |>.trans hr.2) hzr (abs_nonneg _) (by linarith))
    exact h1.add h2
  have hg1 := integrableOn_Ioc_of_memLp_two hg_lp
  let y₀ : ℝ → ℝ := prim r₀ g
  have hy₀c : ContinuousOn y₀ (Icc r₀ r₁) := prim_continuousOn h01.le hg1
  have hy₀_lp : MemLp y₀ 2 μI := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hy₀c
    exact (memLp_const (max B 0)).mono' ((hy₀c.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
          exact (hB r (Ioc_subset_Icc_self hr)).trans (le_max_left _ _))
  have hrP_lp : MemLp (fun r => r * P r) 2 μI := (hP_lp.norm.const_mul r₁).mono'
    (continuous_id.aestronglyMeasurable.mul hP_lp.aestronglyMeasurable)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (lt_trans hr₀ hr.1), Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right hr.2 (abs_nonneg _))
  have hEL_v : ∀ (h : ℝ → ℝ), MemLp h 2 μI → (∀ᵐ r ∂μI, 0 ≤ h r) → prim r₀ h r₁ = 1 →
      0 ≤ ∫ r, (r * P r - y₀ r) * (h r - v r) ∂μI := by
    intro h hh hh0 hh1
    let ψ : ℝ → ℝ := fun r => h r - v r
    have hψ_lp : MemLp ψ 2 μI := hh.sub hv
    have hψ1 := integrableOn_Ioc_of_memLp_two hψ_lp
    let η : ℝ → ℝ := prim r₀ ψ
    have hηc : ContinuousOn η (Icc r₀ r₁) := prim_continuousOn h01.le hψ1
    obtain ⟨Bη, hBη⟩ := isCompact_Icc.exists_bound_of_continuousOn hηc
    have hψ0 : prim r₀ ψ r₁ = 0 := by
      unfold prim; rw [intervalIntegral.integral_sub
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le h01.le).mpr (integrableOn_Ioc_of_memLp_two hh))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le h01.le).mpr hv1)]
      change prim r₀ h r₁ - prim r₀ v r₁ = 0; rw [hh1, hf1, sub_self]
    have hge0 : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ (relEnergy ell n r₀ r₁ (fun r => v r + t * ψ r) u - relEnergy ell n r₀ r₁ v u) / t := by
      intro t ht
      have hvt_nn : ∀ᵐ r ∂μI, 0 ≤ v r + t * ψ r := by
        filter_upwards [hv0, hh0] with r hvr hhr; dsimp [ψ]; nlinarith [ht.1, ht.2]
      have hvt_1 : prim r₀ (fun r => v r + t * ψ r) r₁ = 1 := by
        unfold prim; rw [intervalIntegral.integral_add
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le h01.le).mpr hv1)
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le h01.le).mpr (hψ1.const_mul t)),
          intervalIntegral.integral_const_mul]
        change prim r₀ v r₁ + t * prim r₀ ψ r₁ = 1; rw [hf1, hψ0]; ring
      exact div_nonneg (sub_nonneg.mpr (hmin _ u (hv.add (hψ_lp.const_mul t)) hu hvt_nn hvt_1 ha1)) ht.1.le
    -- Limit as `t ↓ 0` equals `2 ∫ (r P ψ + g η) = 2 ∫ (r P - y₀) ψ`!
    have hlim : Tendsto (fun t : ℝ => (relEnergy ell n r₀ r₁ (fun r => v r + t * ψ r) u - relEnergy ell n r₀ r₁ v u) / t)
        (nhdsWithin 0 (Ioi 0)) (nhds (2 * ∫ r, (r * P r * ψ r + g r * η r) ∂μI)) := by
      have heq_t : ∀ t : ℝ, t ∈ Ioo (0 : ℝ) 1 →
          (relEnergy ell n r₀ r₁ (fun r => v r + t * ψ r) u - relEnergy ell n r₀ r₁ v u) / t =
          ∫ r, t⁻¹ * (r * ((max 0 (v r - q r * f r / r + t * (ψ r - q r * η r / r))) ^ 2 - P r ^ 2) +
            r * ((u r / r - wPot (f r + t * η r)) ^ 2 - M r ^ 2) -
            c * r * (wPot (f r + t * η r) ^ 2 - wPot (f r) ^ 2)) ∂μI := by
        intro t ht
        have hprim_t : ∀ r ∈ Icc r₀ r₁, prim r₀ (fun s => v s + t * ψ s) r = f r + t * η r := fun r hr => by
          unfold prim; rw [intervalIntegral.integral_add
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1).mpr (hv1.mono_set (Ioc_subset_Ioc_right hr.2)))
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1).mpr ((hψ1.mono_set (Ioc_subset_Ioc_right hr.2)).const_mul t)),
            intervalIntegral.integral_const_mul]; rfl
        have hft_bd : ∀ r ∈ Icc r₀ r₁, 0 ≤ f r + t * η r ∧ f r + t * η r ≤ 1 := fun r hr => by
          have := hf_bd r hr
          have hh_bd : 0 ≤ prim r₀ h r ∧ prim r₀ h r ≤ 1 := by
            have hh1' := integrableOn_Ioc_of_memLp_two hh
            have h1 : 0 ≤ prim r₀ h r := by
              unfold prim; rw [intervalIntegral.integral_of_le hr.1]
              exact integral_nonneg_of_ae (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hr.2) hh0)
            have h2 : 0 ≤ ∫ s in r..r₁, h s := by
              rw [intervalIntegral.integral_of_le hr.2]
              exact integral_nonneg_of_ae (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_left hr.1) hh0)
            have hs : prim r₀ h r + ∫ s in r..r₁, h s = 1 := by
              unfold prim; rw [intervalIntegral.integral_add_adjacent_intervals
                ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1).mpr (hh1'.mono_set (Ioc_subset_Ioc_right hr.2)))
                ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.2).mpr (hh1'.mono_set (Ioc_subset_Ioc_left hr.1)))]
              exact hh1
            exact ⟨h1, by linarith⟩
          have hη_eq : η r = prim r₀ h r - f r := by
            dsimp [η, ψ, f]; unfold prim
            rw [intervalIntegral.integral_sub
              ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1).mpr ((integrableOn_Ioc_of_memLp_two hh).mono_set (Ioc_subset_Ioc_right hr.2)))
              ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1).mpr (hv1.mono_set (Ioc_subset_Ioc_right hr.2)))]
          rw [hη_eq]; exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
        rw [hE_alt (fun r => v r + t * ψ r) (hv.add (hψ_lp.const_mul t)) u hu
            (by rw [hprim_t r₁ ⟨h01.le, le_rfl⟩]; dsimp only [f, η]; rw [hf1, hψ0]; ring) ha1,
          hE_alt v hv u hu hf1 ha1, add_sub_add_left_eq_sub]
        have hi_t : Integrable (fun r => r * ((max 0 (v r + t * ψ r - q r * prim r₀ (fun s => v s + t * ψ s) r / r)) ^ 2 +
            (u r / r - wPot (prim r₀ (fun s => v s + t * ψ s) r)) ^ 2 - c * wPot (prim r₀ (fun s => v s + t * ψ s) r) ^ 2)) μI := by
          have hft_c := prim_continuousOn h01.le (integrableOn_Ioc_of_memLp_two (hv.add (hψ_lp.const_mul t)))
          exact el_relDens_int hell hell1 hr₀ (hv.add (hψ_lp.const_mul t)) hu hft_c hqc
            (fun r hr => by rw [hprim_t r hr]; exact hft_bd r hr)
            ⟨n, hn.le, fun r hr => by rw [abs_of_nonneg (hq_bd r hr).1]; exact (hq_bd r hr).2⟩
        have hi_0 : Integrable (fun r => r * (P r ^ 2 + M r ^ 2 - c * wPot (f r) ^ 2)) μI :=
          el_relDens_int hell hell1 hr₀ hv hu hfc hqc hf_bd
            ⟨n, hn.le, fun r hr => by rw [abs_of_nonneg (hq_bd r hr).1]; exact (hq_bd r hr).2⟩
        rw [div_eq_inv_mul, ← integral_sub hi_t hi_0, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        rw [hprim_t r (Ioc_subset_Icc_self hr)]
        have he1 : v r + t * ψ r - q r * (f r + t * η r) / r = v r - q r * f r / r + t * (ψ r - q r * η r / r) := by ring
        rw [he1]; congr 1; dsimp [P, M, q]; ring
      let B_fn : ℝ → ℝ := fun r => |ψ r| + n * max Bη 0 / r₀
      have hB_lp : MemLp B_fn 2 μI := hψ_lp.norm.add (memLp_const _)
      let A_fn : ℝ → ℝ := fun r => v r - q r * f r / r
      have hA_lp : MemLp A_fn 2 μI := hv.sub ((memLp_const (n / r₀)).mono'
        (el_aesm_div_id (((hqc.mono Ioc_subset_Icc_self).mul (hfc.mono Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioc))
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
            have hfr := hf_bd r (Ioc_subset_Icc_self hr); have hqr := hq_bd r (Ioc_subset_Icc_self hr)
            rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg hqr.1 hfr.1) (lt_trans hr₀ hr.1).le)]
            exact div_le_div₀ hn.le ((mul_le_mul hqr.2 hfr.2 hfr.1 hn.le).trans_eq (mul_one n)) hr₀ hr.1.le))
      have hdom : Integrable (fun r => 2 * r₁ * (|A_fn r| + B_fn r) * B_fn r +
          4 * r₁ * (|M r| + 1) * max Bη 0 + 4 * r₁ * max Bη 0) μI := by
        have hd1 : Integrable (fun r => 2 * r₁ * (|A_fn r| + B_fn r) * B_fn r) μI :=
          (((hA_lp.norm.add hB_lp).integrable_mul hB_lp).const_mul (2 * r₁)).congr
            (Eventually.of_forall fun r => by dsimp only [Pi.add_apply, Pi.mul_apply]; rw [Real.norm_eq_abs]; ring)
        have hd2 : Integrable (fun r => 4 * r₁ * (|M r| + 1) * max Bη 0) μI :=
          (((integrableOn_Ioc_of_memLp_two hM_lp).norm.add (integrable_const (1 : ℝ))).const_mul (4 * r₁ * max Bη 0)).congr
            (Eventually.of_forall fun r => by dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs]; ring)
        have hd3 : Integrable (fun _ : ℝ => 4 * r₁ * max Bη 0) μI := integrable_const _
        exact (hd1.add hd2).add hd3
      have htend := tendsto_integral_filter_of_dominated_convergence _ (l := nhdsWithin (0 : ℝ) (Ioi 0))
        (F := fun t r => t⁻¹ * (r * ((max 0 (v r - q r * f r / r + t * (ψ r - q r * η r / r))) ^ 2 - P r ^ 2) +
          r * ((u r / r - wPot (f r + t * η r)) ^ 2 - M r ^ 2) -
          c * r * (wPot (f r + t * η r) ^ 2 - wPot (f r) ^ 2)))
        (f := fun r => 2 * (r * P r * ψ r + g r * η r))
        (by refine Eventually.of_forall fun t => ?_
            have hfm : AEStronglyMeasurable f μI := (hfc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
            have hqm : AEStronglyMeasurable q μI := (hqc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
            have hηm : AEStronglyMeasurable η μI := (hηc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
            have hw_tm : AEStronglyMeasurable (fun r => wPot (f r + t * η r)) μI := el_aesm_wPot (hfc.add (continuousOn_const.mul hηc))
            have h1m : AEStronglyMeasurable (fun r => max 0 (v r - q r * f r / r + t * (ψ r - q r * η r / r))) μI :=
              el_aesm_max0 ((hv.aestronglyMeasurable.sub (el_aesm_div_id (hqm.mul hfm))).add
                ((aestronglyMeasurable_const (b := t)).mul (hψ_lp.aestronglyMeasurable.sub (el_aesm_div_id (hqm.mul hηm)))))
            have h2m : AEStronglyMeasurable (fun r => u r / r - wPot (f r + t * η r)) μI :=
              (el_aesm_div_id hu.aestronglyMeasurable).sub hw_tm
            have hwf_m : AEStronglyMeasurable (fun r => wPot (f r)) μI := el_aesm_wPot hfc
            have hterm1 : AEStronglyMeasurable (fun r => r * (max 0 (v r - q r * f r / r + t * (ψ r - q r * η r / r)) ^ 2 - P r ^ 2)) μI :=
              continuous_id.aestronglyMeasurable.mul ((h1m.pow 2).sub (hP_lp.aestronglyMeasurable.pow 2))
            have hterm2 : AEStronglyMeasurable (fun r => r * ((u r / r - wPot (f r + t * η r)) ^ 2 - M r ^ 2)) μI :=
              continuous_id.aestronglyMeasurable.mul ((h2m.pow 2).sub (hM_lp.aestronglyMeasurable.pow 2))
            have hterm3 : AEStronglyMeasurable (fun r => c * r * (wPot (f r + t * η r) ^ 2 - wPot (f r) ^ 2)) μI :=
              ((aestronglyMeasurable_const (b := c)).mul continuous_id.aestronglyMeasurable).mul ((hw_tm.pow 2).sub (hwf_m.pow 2))
            exact (aestronglyMeasurable_const (b := t⁻¹)).mul ((hterm1.add hterm2).sub hterm3))
        (by
          filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) one_pos), self_mem_nhdsWithin] with t ht (htp : 0 < t)
          have hta : |t| < 1 := by simpa [Real.dist_eq] using ht
          have ht1 : t ≤ 1 := by linarith [le_abs_self t]
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
          have hrp : 0 < r := lt_trans hr₀ hr.1
          have hfr := hf_bd r (Ioc_subset_Icc_self hr); have hqr := hq_bd r (Ioc_subset_Icc_self hr)
          have hηr : |η r| ≤ max Bη 0 := by
            have := (hBη r (Ioc_subset_Icc_self hr)).trans (le_max_left Bη 0)
            rwa [Real.norm_eq_abs] at this
          have hbr : |ψ r - q r * η r / r| ≤ B_fn r := by
            dsimp [B_fn]; have := abs_sub (ψ r) (q r * η r / r)
            rw [abs_div, abs_mul, abs_of_pos hrp, abs_of_nonneg hqr.1] at this
            have hd : q r * |η r| / r ≤ n * max Bη 0 / r₀ :=
              (div_le_div_of_nonneg_right (mul_le_mul hqr.2 hηr (abs_nonneg _) hn.le) hrp.le).trans
                (div_le_div_of_nonneg_left (by positivity) hr₀ hr.1.le)
            linarith
          have hft_mem : 0 ≤ f r + t * η r ∧ f r + t * η r ≤ 1 := by
            have hh1' := integrableOn_Ioc_of_memLp_two hh
            have hp1 : 0 ≤ prim r₀ h r := by
              unfold prim; rw [intervalIntegral.integral_of_le hr.1.le]
              exact integral_nonneg_of_ae (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hr.2) hh0)
            have hp2 : prim r₀ h r ≤ 1 := by
              have h2' : 0 ≤ ∫ s in r..r₁, h s := by
                rw [intervalIntegral.integral_of_le hr.2]
                exact integral_nonneg_of_ae (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_left hr.1.le) hh0)
              have hs : prim r₀ h r + ∫ s in r..r₁, h s = 1 := by
                unfold prim; rw [intervalIntegral.integral_add_adjacent_intervals
                  ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1.le).mpr (hh1'.mono_set (Ioc_subset_Ioc_right hr.2)))
                  ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.2).mpr (hh1'.mono_set (Ioc_subset_Ioc_left hr.1.le)))]
                exact hh1
              linarith
            have hη_eq : η r = prim r₀ h r - f r := by
              dsimp [η, ψ, f]; unfold prim
              rw [intervalIntegral.integral_sub
                ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1.le).mpr (hh1'.mono_set (Ioc_subset_Ioc_right hr.2)))
                ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1.le).mpr (hv1.mono_set (Ioc_subset_Ioc_right hr.2)))]
            rw [hη_eq]; exact ⟨by nlinarith only [htp, ht1, hfr.1, hp1], by nlinarith only [htp, ht1, hfr.2, hp2]⟩
          exact el_v_pointwise_bd hrp hr.2 hc_pos (by dsimp [c]; linarith only [hell])
            htp ht1 (le_max_right Bη 0) hbr hηr hfr.1 hfr.2 hft_mem.1 hft_mem.2 rfl)
        hdom
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc, hM_eq_Mc] with r hr hMr
            have hrp : r ≠ 0 := (lt_trans hr₀ hr.1).ne'
            have h1 : HasDerivAt (fun t : ℝ => (max 0 (v r - q r * f r / r + t * (ψ r - q r * η r / r))) ^ 2)
                (2 * P r * (ψ r - q r * η r / r)) 0 := hasDerivAt_max_zero_sq_aff _ _
            have hw_d : HasDerivAt (fun t : ℝ => wPot (f r + t * η r)) (-f r * η r) 0 := by
              have hl : HasDerivAt (fun t : ℝ => f r + t * η r) (η r) 0 := by
                simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (η r)).const_add (f r)
              have hsq := (hl.mul hl).congr_deriv (show η r * (f r + 0 * η r) + (f r + 0 * η r) * η r = 2 * f r * η r by ring)
              have hsq' : HasDerivAt (fun t : ℝ => (f r + t * η r) ^ 2) (2 * f r * η r) 0 :=
                hsq.congr_of_eventuallyEq (Eventually.of_forall fun t => by simp [Pi.mul_apply, sq])
              exact ((hsq'.const_sub 1).div_const 2).congr_deriv (by ring)
            have h2 : HasDerivAt (fun t : ℝ => (u r / r - wPot (f r + t * η r)) ^ 2) (2 * M r * (f r * η r)) 0 := by
              have hi := hw_d.const_sub (u r / r)
              have hsq := (hi.mul hi).congr_deriv (show -(-f r * η r) * (u r / r - wPot (f r + 0 * η r)) +
                (u r / r - wPot (f r + 0 * η r)) * -(-f r * η r) = 2 * M r * (f r * η r) by simp [M]; ring)
              exact hsq.congr_of_eventuallyEq (Eventually.of_forall fun t => by simp [Pi.mul_apply, sq])
            have h3 : HasDerivAt (fun t : ℝ => wPot (f r + t * η r) ^ 2) (-2 * wPot (f r) * f r * η r) 0 := by
              have hsq := (hw_d.mul hw_d).congr_deriv (show -f r * η r * wPot (f r + 0 * η r) +
                wPot (f r + 0 * η r) * (-f r * η r) = -2 * wPot (f r) * f r * η r by simp; ring)
              exact hsq.congr_of_eventuallyEq (Eventually.of_forall fun t => by simp [Pi.mul_apply, sq])
            have htot : HasDerivAt
                (((fun y => r * max 0 (v r - q r * f r / r + y * (ψ r - q r * η r / r)) ^ 2) +
                  fun y => r * (u r / r - wPot (f r + y * η r)) ^ 2) -
                  fun y => c * r * wPot (f r + y * η r) ^ 2)
                (2 * (r * P r * ψ r + g r * η r)) 0 :=
              (((h1.const_mul r).add (h2.const_mul r)).sub (h3.const_mul (c * r))).congr_deriv
                (by dsimp [g, z]; rw [← hMr]; field_simp [hrp]; ring)
            have hsl := (hasDerivAt_iff_tendsto_slope_zero.mp htot).mono_left (nhdsWithin_mono 0 fun x (hx : x ∈ Ioi 0) => ne_of_gt hx)
            refine hsl.congr fun t => ?_
            simp only [zero_add, zero_mul, add_zero, smul_eq_mul, P, M, Pi.add_apply, Pi.sub_apply]; ring)
      rw [integral_const_mul] at htend
      refine htend.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) one_pos), self_mem_nhdsWithin] with t ht (htp : 0 < t)
      have hta : |t| < 1 := by simpa [Real.dist_eq] using ht
      have ht1 : t < 1 := by linarith [le_abs_self t]
      exact (heq_t t ⟨htp, ht1⟩).symm
    have hge : 0 ≤ 2 * ∫ r, (r * P r * ψ r + g r * η r) ∂μI :=
      ge_of_tendsto hlim (by
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) one_pos), self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht htp
        change 0 < t at htp
        have hta : |t| < 1 := by simpa [Real.dist_eq] using ht
        exact hge0 t ⟨htp, by linarith [le_abs_self t]⟩)
    have hibp : (∫ r in r₀..r₁, g r * η r) + (∫ r in r₀..r₁, y₀ r * ψ r) = 0 := by
      have htmp := ibp_prim_eq (g := g) (h := ψ) h01.le hg1 hψ1
      change (∫ r in r₀..r₁, g r * η r) + (∫ r in r₀..r₁, y₀ r * ψ r) = prim r₀ g r₁ * prim r₀ ψ r₁ at htmp
      rw [hψ0, mul_zero] at htmp; exact htmp
    have hη_lp : MemLp η 2 μI := by
      obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hηc
      exact (memLp_const (max B 0)).mono' ((hηc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
            exact (hB r (Ioc_subset_Icc_self hr)).trans (le_max_left _ _))
    have hi_rPψ : Integrable (fun r => r * P r * ψ r) μI := hrP_lp.integrable_mul hψ_lp
    have hi_gη : Integrable (fun r => g r * η r) μI := hg_lp.integrable_mul hη_lp
    rw [integral_add hi_rPψ hi_gη] at hge
    have heq_s : (∫ r, (r * P r - y₀ r) * ψ r ∂μI) = (∫ r, r * P r * ψ r ∂μI) - ∫ r, y₀ r * ψ r ∂μI := by
      rw [← integral_sub (f := fun r => r * P r * ψ r) (g := fun r => y₀ r * ψ r) hi_rPψ (hy₀_lp.integrable_mul hψ_lp)]
      exact integral_congr_ae (Eventually.of_forall fun r => by ring)
    have hi1 : (∫ r, g r * η r ∂μI) = ∫ r in r₀..r₁, g r * prim r₀ ψ r := (intervalIntegral.integral_of_le h01.le).symm
    have hi2 : (∫ r, y₀ r * ψ r ∂μI) = ∫ r in r₀..r₁, prim r₀ g r * ψ r := (intervalIntegral.integral_of_le h01.le).symm
    dsimp [ψ] at heq_s hi2 ⊢; linarith
  -- Shift `y₀` by `C₀ := ∫ (r P - y₀) * v` to get `y = y₀ + C₀` with `y ≤ r P` a.e. and `v > 0 → y = r P` a.e.!
  let C₀ : ℝ := ∫ r, (r * P r - y₀ r) * v r ∂μI
  let y : ℝ → ℝ := fun r => y₀ r + C₀
  have hyc : ContinuousOn y (Icc r₀ r₁) := hy₀c.add continuousOn_const
  have hy_le_rP : ∀ᵐ r ∂μI, y r ≤ r * P r := by
    obtain ⟨pR, hpR_meas, hpR_ae⟩ := (hrP_lp.sub (hy₀_lp.add (memLp_const C₀))).aestronglyMeasurable
    let E : Set ℝ := Ioc r₀ r₁ ∩ {r | pR r < 0}
    have hE_meas : MeasurableSet E := measurableSet_Ioc.inter (hpR_meas.measurable measurableSet_Iio)
    by_contra hnot
    have hpos : 0 < μI E := by
      by_contra h0; push Not at h0
      have hE0 : μI E = 0 := le_antisymm h0 bot_le
      apply hnot
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hpR_ae,
        ae_iff.mpr (by rw [show {r | ¬r ∉ E} = E by ext; simp]; exact hE0)] with r hr hp he
      by_contra hlt; push Not at hlt
      exact he ⟨hr, by change pR r < 0; dsimp only [Pi.sub_apply, Pi.add_apply] at hp; rw [← hp]; linarith⟩
    have hfin : μI E < ⊤ := (measure_mono (subset_univ E)).trans_lt (by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
    let m : ℝ := (μI E).toReal
    have hm_pos : 0 < m := ENNReal.toReal_pos hpos.ne' hfin.ne
    let hE : ℝ → ℝ := E.indicator fun _ => m⁻¹
    have hh_lp : MemLp hE 2 μI := (memLp_const m⁻¹).indicator hE_meas.nullMeasurableSet
    have hh_nn : ∀ᵐ r ∂μI, 0 ≤ hE r := Eventually.of_forall fun r => by dsimp [hE, Set.indicator]; split_ifs <;> positivity
    have hh_1 : prim r₀ hE r₁ = 1 := by
      unfold prim; rw [intervalIntegral.integral_of_le h01.le]
      change ∫ r, E.indicator (fun _ => m⁻¹) r ∂μI = 1
      rw [integral_indicator hE_meas, setIntegral_const, smul_eq_mul, Measure.real_def]
      exact mul_inv_cancel₀ hm_pos.ne'
    have htest := hEL_v hE hh_lp hh_nn hh_1
    have hsh : ∫ r, (r * P r - y₀ r) * (hE r - v r) ∂μI = ∫ r, (r * P r - y r) * hE r ∂μI := by
      have hi_h : Integrable (fun r => (r * P r - y₀ r) * hE r) μI := (hrP_lp.sub hy₀_lp).integrable_mul hh_lp
      have hi_v : Integrable (fun r => (r * P r - y₀ r) * v r) μI := (hrP_lp.sub hy₀_lp).integrable_mul hv
      have hsub_1 : ∫ r, (r * P r - y₀ r) * (hE r - v r) ∂μI = (∫ r, (r * P r - y₀ r) * hE r ∂μI) - C₀ := by
        rw [show (fun r => (r * P r - y₀ r) * (hE r - v r)) = fun r => (r * P r - y₀ r) * hE r - (r * P r - y₀ r) * v r from funext fun _ => by ring,
          integral_sub (f := fun r => (r * P r - y₀ r) * hE r) (g := fun r => (r * P r - y₀ r) * v r) hi_h hi_v]
      have hsub_2 : ∫ r, (r * P r - y r) * hE r ∂μI = (∫ r, (r * P r - y₀ r) * hE r ∂μI) - C₀ := by
        have hch : ∫ r, C₀ * hE r ∂μI = C₀ := by
          rw [integral_const_mul]; change C₀ * ∫ r, hE r ∂μI = C₀
          rw [show ∫ r, hE r ∂μI = prim r₀ hE r₁ by unfold prim; rw [intervalIntegral.integral_of_le h01.le], hh_1, mul_one]
        rw [show (fun r => (r * P r - y r) * hE r) = fun r => (r * P r - y₀ r) * hE r - C₀ * hE r from funext fun _ => by dsimp [y]; ring,
          integral_sub (f := fun r => (r * P r - y₀ r) * hE r) (g := fun r => C₀ * hE r) hi_h ((integrableOn_Ioc_of_memLp_two hh_lp).const_mul C₀), hch]
      linarith
    rw [hsh] at htest
    have hneg : ∫ r, (r * P r - y r) * hE r ∂μI < 0 := by
      have heq : (∫ r, (r * P r - y r) * hE r ∂μI) = m⁻¹ * ∫ r in E, pR r ∂μI := by
        rw [← integral_const_mul, ← integral_indicator hE_meas]
        refine integral_congr_ae ?_
        filter_upwards [hpR_ae] with r hp
        dsimp only [Pi.sub_apply, Pi.add_apply] at hp
        by_cases h : r ∈ E
        · rw [Set.indicator_of_mem h, show hE r = m⁻¹ from Set.indicator_of_mem h _,
            show r * P r - y r = pR r from by dsimp only [y]; linarith only [hp]]; ring
        · rw [Set.indicator_of_notMem h, show hE r = 0 from Set.indicator_of_notMem h _, mul_zero]
      rw [heq]; refine mul_neg_of_pos_of_neg (inv_pos.mpr hm_pos) ?_
      have hiE : IntegrableOn (-pR) E μI :=
        (((integrableOn_Ioc_of_memLp_two (hrP_lp.sub (hy₀_lp.add (memLp_const C₀)))).congr hpR_ae).neg).mono_measure Measure.restrict_le_self
      have hpos_neg : 0 < ∫ r in E, -pR r ∂μI :=
        (setIntegral_pos_iff_support_of_nonneg_ae
          (by filter_upwards [ae_restrict_mem hE_meas] with r hr; exact neg_nonneg.mpr (le_of_lt hr.2)) hiE).mpr
          (by rw [show Function.support (-pR) ∩ E = E by
                ext r; simp only [mem_inter_iff, Function.mem_support, Pi.neg_apply, neg_ne_zero, and_iff_right_iff_imp]
                intro hr; exact ne_of_lt hr.2]; exact hpos)
      rw [integral_neg] at hpos_neg; linarith only [hpos_neg]
    linarith
  have hv_eq_rP : ∀ᵐ r ∂μI, 0 < v r → y r = r * P r := by
    have hzero : ∫ r, (r * P r - y r) * v r ∂μI = 0 := by
      have hi1 : Integrable (fun r => (r * P r - y₀ r) * v r) μI := (hrP_lp.sub hy₀_lp).integrable_mul hv
      have hi2 : Integrable (fun r => C₀ * v r) μI := hv1.const_mul C₀
      rw [show (fun r => (r * P r - y r) * v r) = fun r => (r * P r - y₀ r) * v r - C₀ * v r from funext fun _ => by dsimp [y]; ring,
        integral_sub (f := fun r => (r * P r - y₀ r) * v r) (g := fun r => C₀ * v r) hi1 hi2, integral_const_mul,
        show ∫ r, v r ∂μI = prim r₀ v r₁ by unfold prim; rw [intervalIntegral.integral_of_le h01.le], hf1, mul_one]
      exact sub_self C₀
    have hae := (integral_eq_zero_iff_of_nonneg_ae
      (by filter_upwards [hy_le_rP, hv0] with r h1 h2; exact mul_nonneg (sub_nonneg.mpr h1) h2)
      ((hrP_lp.sub (hy₀_lp.add (memLp_const C₀))).integrable_mul hv)).mp hzero
    filter_upwards [hae] with r hr hvr
    dsimp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply] at hr
    rcases mul_eq_zero.mp hr with h1 | h2
    · dsimp only [y]; linarith
    · linarith
  refine ⟨v, u, Mc, y, hv, hu, hv0, hf1, ha1, hf_bd, ha_bd,
    hmin v' u' hv' hu' hv0' hf1' ha1', hfP_int, hg1, hMc_cont, ?_, hM_eq_Mc, hyc, ?_, hy_le_rP, hv_eq_rP⟩
  · intro r _; change Mc_const + M0p r = Mc_const + M0p r₀ + M0p r
    rw [show M0p r₀ = 0 from intervalIntegral.integral_same, add_zero]
  · intro r _; change y₀ r + C₀ = y₀ r₀ + C₀ + y₀ r
    rw [show y₀ r₀ = 0 from intervalIntegral.integral_same, zero_add, add_comm]

end GeoSmoothTypeOne

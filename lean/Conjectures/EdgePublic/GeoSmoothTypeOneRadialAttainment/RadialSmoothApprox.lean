import Conjectures.EdgePublic.GeoSmoothTypeOneRadialAttainment.RadialSmooth

/-!
  Completion of JT3 smooth radial approximation:
  - `volume_norm_eq_one_radFieldOf`: `{z | ‖(radFieldOf k (gConv ε q) (gConv ε p)).1 z‖ = 1}` has
    zero 2D Lebesgue measure (via 1D entire extension of `gConv`).
  - `abs_degreeDensity_le_of_ne_one`: `|degreeDensity U z| ≤ dens 1 U z / Real.pi` whenever `‖U.1 z‖ ≠ 1`.
  - `radFieldOf_integrable_and_deg`: uniform `C * r / (1 + r^2)^2` domination, integrability of
    `dens ell U_ε` and `degreeDensity U_ε`, and `deg U_ε = k`.
  - `radInf_le_of_C1_radial`: given `C^1` `(f, a)` on `[r₀, r₁]`,
    `radInf ell (k : ℤ) ≤ Real.pi * (radEnergy ell (k : ℝ) r₀ r₁ vc uc + ell * r₀ ^ 2 / 8)`.
-/

noncomputable section
namespace GeoSmoothTypeOne

open MeasureTheory Set Filter Topology Real Complex
open scoped BigOperators Classical ENNReal

/-! ### 1. Truncation contraction and `degreeDensity` domination off `{‖U.1 z‖ = 1}` -/

lemma abs_degreeDensity_le_of_ne_one {U : Field} (hok : ok U) {z : ℂ} (hne : ‖U.1 z‖ ≠ 1) :
    |degreeDensity U z| ≤ dens 1 U z / Real.pi := by
  have htr_norm_le : ‖trunc U z‖ ≤ 1 := by
    unfold trunc; split_ifs with h
    · exact h
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self (by linarith [norm_nonneg (U.1 z)])]
  have hdir_le : ∀ (d : ℂ) (a_d : ℝ),
      ‖deriv (fun t : ℝ => trunc U (z + d * (t : ℂ))) 0 - Complex.I * (a_d : ℂ) * trunc U z‖ ≤
      ‖deriv (fun t : ℝ => U.1 (z + d * (t : ℂ))) 0 - Complex.I * (a_d : ℂ) * U.1 z‖ := by
    intro d a_d
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hev : (fun t : ℝ => trunc U (z + d * (t : ℂ))) =ᶠ[nhds 0] fun t => U.1 (z + d * (t : ℂ)) := by
        have hc : Continuous (fun t : ℝ => ‖U.1 (z + d * (t : ℂ))‖) :=
          continuous_norm.comp (hok.1.continuous.comp (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)))
        filter_upwards [(isOpen_Iio.preimage hc).mem_nhds (by simpa using hlt)] with t ht
        unfold trunc; exact ite_eq_left (le_of_lt ht)
      rw [hev.deriv_eq]; unfold trunc; rw [ite_eq_left hlt.le]
    · have hpos : 0 < ‖U.1 z‖ := by linarith
      have hc : Continuous (fun t : ℝ => ‖U.1 (z + d * (t : ℂ))‖) :=
        continuous_norm.comp (hok.1.continuous.comp (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)))
      have hev : (fun t : ℝ => trunc U (z + d * (t : ℂ))) =ᶠ[nhds 0]
          fun t => U.1 (z + d * (t : ℂ)) / (‖U.1 (z + d * (t : ℂ))‖ : ℂ) := by
        filter_upwards [(isOpen_Ioi.preimage hc).mem_nhds (by simpa using hgt)] with t ht
        unfold trunc; exact ite_eq_right (not_le_of_gt ht)
      rw [hev.deriv_eq]
      have hU_t : HasDerivAt (fun t : ℝ => U.1 (z + d * (t : ℂ)))
          (deriv (fun t : ℝ => U.1 (z + d * (t : ℂ))) 0) 0 := by
        rw [deriv_line_eq_fderiv (hok.1.differentiable (by simp)) z d]
        exact hasDerivAt_line (hok.1.differentiable (by simp)) z d
      have hnm_t : HasDerivAt (fun t : ℝ => ‖U.1 (z + d * (t : ℂ))‖)
          ((starRingEnd ℂ (U.1 z) * deriv (fun t : ℝ => U.1 (z + d * (t : ℂ))) 0).re / ‖U.1 z‖) 0 := by
        have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hU_t
        have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hU_t
        have hns : HasDerivAt (fun t : ℝ => (U.1 (z + d * (t : ℂ))).re ^ 2 + (U.1 (z + d * (t : ℂ))).im ^ 2)
            (2 * (starRingEnd ℂ (U.1 z) * deriv (fun t : ℝ => U.1 (z + d * (t : ℂ))) 0).re) 0 := by
          refine (((hasDerivAt_pow 2 _).comp 0 hre).add ((hasDerivAt_pow 2 _).comp 0 him)).congr_deriv ?_
          simp only [Function.comp_apply, Complex.ofReal_zero, mul_zero, add_zero, Complex.reCLM_apply, Complex.imCLM_apply,
            Complex.mul_re, Complex.conj_re, Complex.conj_im, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
        have heq_n : (fun t : ℝ => ‖U.1 (z + d * (t : ℂ))‖) =
            fun t : ℝ => Real.sqrt ((U.1 (z + d * (t : ℂ))).re ^ 2 + (U.1 (z + d * (t : ℂ))).im ^ 2) :=
          funext fun t => by rw [sq, sq, ← Complex.normSq_apply, ← Complex.sq_norm, Real.sqrt_sq (norm_nonneg _)]
        have hns_pos : (U.1 (z + d * ((0 : ℝ) : ℂ))).re ^ 2 + (U.1 (z + d * ((0 : ℝ) : ℂ))).im ^ 2 ≠ 0 := by
          simp only [Complex.ofReal_zero, mul_zero, add_zero]; rw [sq, sq, ← Complex.normSq_apply, ← Complex.sq_norm]; positivity
        rw [heq_n]
        refine (hns.sqrt hns_pos).congr_deriv ?_
        have hsq_eq : Real.sqrt ((U.1 (z + d * ((0 : ℝ) : ℂ))).re ^ 2 + (U.1 (z + d * ((0 : ℝ) : ℂ))).im ^ 2) = ‖U.1 z‖ := by
          simp only [Complex.ofReal_zero, mul_zero, add_zero]; rw [sq, sq, ← Complex.normSq_apply, ← Complex.sq_norm, Real.sqrt_sq (norm_nonneg _)]
        rw [hsq_eq]; field_simp [hpos.ne']
      have hd_div : HasDerivAt (fun t : ℝ => U.1 (z + d * (t : ℂ)) / (‖U.1 (z + d * (t : ℂ))‖ : ℂ))
          ((deriv (fun t : ℝ => U.1 (z + d * (t : ℂ))) 0 * (‖U.1 (z + d * ((0 : ℝ) : ℂ))‖ : ℂ) -
            U.1 (z + d * ((0 : ℝ) : ℂ)) * (((starRingEnd ℂ (U.1 z) * deriv (fun t : ℝ => U.1 (z + d * (t : ℂ))) 0).re / ‖U.1 z‖ : ℝ) : ℂ)) /
            (‖U.1 (z + d * ((0 : ℝ) : ℂ))‖ : ℂ) ^ 2) 0 :=
        hU_t.div hnm_t.ofReal_comp (by simpa using Complex.ofReal_ne_zero.mpr hpos.ne')
      rw [hd_div.deriv]; unfold trunc; rw [ite_eq_right (not_le_of_gt hgt)]
      set u : ℂ := U.1 z
      set du : ℂ := deriv (fun t : ℝ => U.1 (z + d * (t : ℂ))) 0
      set w : ℂ := du - Complex.I * (a_d : ℂ) * u
      set r : ℝ := ‖u‖
      have hre_eq : (starRingEnd ℂ u * w).re = (starRingEnd ℂ u * du).re := by
        dsimp only [w]; rw [mul_sub, Complex.sub_re]
        have hiz : (starRingEnd ℂ u * (Complex.I * (a_d : ℂ) * u)).re = 0 := by
          rw [show starRingEnd ℂ u * (Complex.I * (a_d : ℂ) * u) =
            Complex.I * (a_d : ℂ) * ((‖u‖ ^ 2 : ℝ) : ℂ) by
              have hc : starRingEnd ℂ u * u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
                rw [mul_comm, Complex.mul_conj']; push_cast; rfl
              rw [show starRingEnd ℂ u * (Complex.I * (a_d : ℂ) * u) =
                Complex.I * (a_d : ℂ) * (starRingEnd ℂ u * u) by ring, hc]]
          simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
            Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero]
        linarith
      have hproj_eq : (du * (r : ℂ) - u * (((starRingEnd ℂ u * du).re / r : ℝ) : ℂ)) / (r : ℂ) ^ 2 -
          Complex.I * (a_d : ℂ) * (u / (r : ℂ)) =
          (w - (((starRingEnd ℂ u * w).re / r ^ 2 : ℝ) : ℂ) * u) / (r : ℂ) := by
        have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
        rw [hre_eq]; dsimp only [w]; push_cast; field_simp [hr0]; ring
      simp only [Complex.ofReal_zero, mul_zero, add_zero]
      rw [hproj_eq, norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le]
      have hpyth : ‖w - (((starRingEnd ℂ u * w).re / r ^ 2 : ℝ) : ℂ) * u‖ ^ 2 ≤ ‖w‖ ^ 2 := by
        set α : ℝ := (starRingEnd ℂ u * w).re / r ^ 2
        have hsq : ‖w - (α : ℂ) * u‖ ^ 2 = ‖w‖ ^ 2 - 2 * α * (starRingEnd ℂ u * w).re + α ^ 2 * r ^ 2 := by
          have hr2 : r ^ 2 = u.re ^ 2 + u.im ^ 2 := by dsimp [r]; rw [Complex.sq_norm, Complex.normSq_apply]; ring
          simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
            Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
            Complex.ofReal_re, Complex.ofReal_im]
          rw [hr2]; ring
        rw [hsq]; have : 2 * α * (starRingEnd ℂ u * w).re - α ^ 2 * r ^ 2 = α ^ 2 * r ^ 2 := by
          dsimp [α]; field_simp [hpos.ne']; ring
        nlinarith [sq_nonneg (α * r)]
      have hnorm_le : ‖w - (((starRingEnd ℂ u * w).re / r ^ 2 : ℝ) : ℂ) * u‖ ≤ ‖w‖ :=
        le_of_sq_le_sq hpyth (norm_nonneg w)
      exact (div_le_self (norm_nonneg _) hgt.le).trans' (div_le_div_of_nonneg_right hnorm_le hpos.le)
  have hdx : ‖dxT U z‖ ≤ ‖covX U z‖ := by
    have := hdir_le 1 (U.2.1 z); unfold dxT covX; simpa using this
  have hdy : ‖dyT U z‖ ≤ ‖covY U z‖ := by
    have := hdir_le Complex.I (U.2.2 z); unfold dyT covY; simpa using this
  have hterm1 : |magB U z * (1 - ‖trunc U z‖ ^ 2)| ≤ magB U z ^ 2 + (1 - ‖U.1 z‖ ^ 2) ^ 2 / 4 := by
    have hb_le : 0 ≤ 1 - ‖trunc U z‖ ^ 2 ∧ 1 - ‖trunc U z‖ ^ 2 ≤ max 0 (1 - ‖U.1 z‖ ^ 2) := by
      unfold trunc; split_ifs with h
      · exact ⟨by nlinarith [norm_nonneg (U.1 z)], le_max_right _ _⟩
      · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self (by linarith [norm_nonneg (U.1 z)])]; norm_num
    have hb_sq : (1 - ‖trunc U z‖ ^ 2) ^ 2 ≤ (1 - ‖U.1 z‖ ^ 2) ^ 2 := by
      have h1 : (1 - ‖trunc U z‖ ^ 2) ^ 2 ≤ (max 0 (1 - ‖U.1 z‖ ^ 2)) ^ 2 := by nlinarith
      have h2 : (max 0 (1 - ‖U.1 z‖ ^ 2)) ^ 2 ≤ (1 - ‖U.1 z‖ ^ 2) ^ 2 := by
        by_cases h0 : 0 ≤ 1 - ‖U.1 z‖ ^ 2
        · rw [max_eq_right h0]
        · rw [max_eq_left (le_of_not_ge h0), zero_pow (by decide)]; exact sq_nonneg _
      exact h1.trans h2
    rw [abs_mul, abs_of_nonneg hb_le.1]
    nlinarith [sq_nonneg (|magB U z| - (1 - ‖trunc U z‖ ^ 2) / 2), sq_abs (magB U z)]
  have hterm2 : |2 * (starRingEnd ℂ (dxT U z) * dyT U z).im| ≤ ‖covX U z‖ ^ 2 + ‖covY U z‖ ^ 2 := by
    rw [abs_mul, abs_of_pos two_pos]
    have h1 : |(starRingEnd ℂ (dxT U z) * dyT U z).im| ≤ ‖dxT U z‖ * ‖dyT U z‖ :=
      (Complex.abs_im_le_norm _).trans (by rw [norm_mul, Complex.norm_conj])
    have h2 : 2 * (‖dxT U z‖ * ‖dyT U z‖) ≤ ‖dxT U z‖ ^ 2 + ‖dyT U z‖ ^ 2 := by
      nlinarith [sq_nonneg (‖dxT U z‖ - ‖dyT U z‖)]
    nlinarith [hdx, hdy, norm_nonneg (dxT U z), norm_nonneg (dyT U z)]
  unfold degreeDensity dens
  rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  have htri := abs_add_le (magB U z * (1 - ‖trunc U z‖ ^ 2)) (2 * (starRingEnd ℂ (dxT U z) * dyT U z).im)
  have : |magB U z * (1 - ‖trunc U z‖ ^ 2) + 2 * (starRingEnd ℂ (dxT U z) * dyT U z).im| ≤
      ‖covX U z‖ ^ 2 + ‖covY U z‖ ^ 2 + magB U z ^ 2 + 1 * (1 - ‖U.1 z‖ ^ 2) ^ 2 / 4 := by linarith
  calc _ ≤ (‖covX U z‖ ^ 2 + ‖covY U z‖ ^ 2 + magB U z ^ 2 + 1 * (1 - ‖U.1 z‖ ^ 2) ^ 2 / 4) / (2 * Real.pi) := by gcongr
    _ = ((‖covX U z‖ ^ 2 + ‖covY U z‖ ^ 2 + magB U z ^ 2 + 1 * (1 - ‖U.1 z‖ ^ 2) ^ 2 / 4) / 2) / Real.pi := by ring

/-! ### 2. Measure zero of `{z | ‖(radFieldOf k (gConv ε q) p).1 z‖ = 1}` -/

private lemma gConvC_differentiable {q : ℝ → ℝ} (hq_cont : Continuous q) {M ε : ℝ}
    (hM : 0 ≤ M) (hε : 0 < ε) (_hsupp : ∀ t : ℝ, M < |t| → q t = 0) :
    Differentiable ℂ (fun ζ : ℂ =>
      ((Real.sqrt (Real.pi * ε))⁻¹ : ℂ) *
        ∫ t in Icc (-M) M, (q t : ℂ) * Complex.exp (-((ζ - (t : ℂ)) ^ 2) / (ε : ℂ))) := by
  intro ζ₀
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn hq_cont.continuousOn
  set B0 : ℝ := max B 0
  set R0 : ℝ := ‖ζ₀‖ + 1 + M
  set Bd : ℝ := B0 * (2 * R0 / ε) * Real.exp (R0 ^ 2 / ε)
  let F : ℂ → ℝ → ℂ := fun ζ t => (q t : ℂ) * Complex.exp (-((ζ - (t : ℂ)) ^ 2) / (ε : ℂ))
  let F' : ℂ → ℝ → ℂ := fun ζ t =>
    (q t : ℂ) * (-2 * (ζ - (t : ℂ)) / (ε : ℂ)) * Complex.exp (-((ζ - (t : ℂ)) ^ 2) / (ε : ℂ))
  have hF_cont : ∀ ζ : ℂ, Continuous (F ζ) := fun ζ =>
    (Complex.continuous_ofReal.comp hq_cont).mul
      (Complex.continuous_exp.comp ((((continuous_const.sub Complex.continuous_ofReal).pow 2).neg).div_const _))
  have hF'_cont : Continuous (F' ζ₀) :=
    ((Complex.continuous_ofReal.comp hq_cont).mul
      ((continuous_const.mul (continuous_const.sub Complex.continuous_ofReal)).div_const _)).mul
      (Complex.continuous_exp.comp ((((continuous_const.sub Complex.continuous_ofReal).pow 2).neg).div_const _))
  have hbd_fn : ∀ᵐ t ∂(volume.restrict (Icc (-M) M)), ∀ ζ ∈ Metric.ball ζ₀ 1, ‖F' ζ t‖ ≤ Bd :=
    ae_restrict_of_forall_mem measurableSet_Icc fun t ht ζ hζ => by
      have hζ0 : ‖ζ - ζ₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hζ
      have ht' : ‖(t : ℂ)‖ ≤ M := by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.mpr ht
      have hzt : ‖ζ - (t : ℂ)‖ ≤ R0 := by
        calc ‖ζ - (t : ℂ)‖ = ‖(ζ - ζ₀) + ζ₀ - (t : ℂ)‖ := by ring_nf
          _ ≤ ‖(ζ - ζ₀) + ζ₀‖ + ‖(t : ℂ)‖ := norm_sub_le _ _
          _ ≤ ‖ζ - ζ₀‖ + ‖ζ₀‖ + ‖(t : ℂ)‖ := by linarith [norm_add_le (ζ - ζ₀) ζ₀]
          _ ≤ R0 := by linarith
      have hqt : |q t| ≤ B0 := by have := (hB t ht).trans (le_max_left B 0); rwa [Real.norm_eq_abs] at this
      have hexp : ‖Complex.exp (-((ζ - (t : ℂ)) ^ 2) / (ε : ℂ))‖ ≤ Real.exp (R0 ^ 2 / ε) := by
        rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
        have h1 : (-((ζ - (t : ℂ)) ^ 2) / (ε : ℂ)).re ≤ ‖-((ζ - (t : ℂ)) ^ 2) / (ε : ℂ)‖ := Complex.re_le_norm _
        have h2 : ‖-((ζ - (t : ℂ)) ^ 2) / (ε : ℂ)‖ = ‖ζ - (t : ℂ)‖ ^ 2 / ε := by
          rw [norm_div, norm_neg, norm_pow, Complex.norm_real, Real.norm_of_nonneg hε.le]
        exact h1.trans (h2.le.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hzt 2) hε.le))
      have hnorm : ‖F' ζ t‖ = |q t| * (2 * ‖ζ - (t : ℂ)‖ / ε) * ‖Complex.exp (-((ζ - (t : ℂ)) ^ 2) / (ε : ℂ))‖ := by
        dsimp only [F']
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_div, norm_mul,
          show ‖(-2 : ℂ)‖ = 2 by norm_num, Complex.norm_real, Real.norm_of_nonneg hε.le]
      rw [hnorm]
      have hmid : 2 * ‖ζ - (t : ℂ)‖ / ε ≤ 2 * R0 / ε :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hzt two_pos.le) hε.le
      exact mul_le_mul (mul_le_mul hqt hmid (by positivity) (by positivity)) hexp (norm_nonneg _) (by positivity)
  have hhd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (μ := volume.restrict (Icc (-M) M))
    (x₀ := ζ₀) (s := Metric.ball ζ₀ 1) (Metric.ball_mem_nhds ζ₀ one_pos)
    (bound := fun _ => Bd)
    (Eventually.of_forall fun ζ => (hF_cont ζ).aestronglyMeasurable)
    ((hF_cont ζ₀).continuousOn.integrableOn_Icc)
    (hF'_cont.aestronglyMeasurable)
    hbd_fn
    (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
    (ae_restrict_of_forall_mem measurableSet_Icc fun t _ ζ _ => by
      have h1 : HasDerivAt (fun w : ℂ => -((w - (t : ℂ)) ^ 2) / (ε : ℂ)) (-2 * (ζ - (t : ℂ)) / (ε : ℂ)) ζ := by
        simpa [pow_one] using (((hasDerivAt_id ζ).sub_const (t : ℂ)).pow 2).neg.div_const (ε : ℂ)
      exact (h1.cexp.const_mul (q t : ℂ)).congr_deriv (by dsimp [F']; ring))
  exact (hhd.2.const_mul _).differentiableAt

lemma volume_norm_eq_one_radFieldOf {k : ℕ} (hk : 0 < k) {q p : ℝ → ℝ}
    (hq_cont : Continuous q) {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε)
    (hsupp : ∀ t : ℝ, M < |t| → q t = 0) :
    volume {z : ℂ | ‖(radFieldOf k (gConv ε q) p).1 z‖ = 1} = 0 := by
  let gc : ℂ → ℂ := fun ζ => ((Real.sqrt (Real.pi * ε))⁻¹ : ℂ) *
    ∫ t in Icc (-M) M, (q t : ℂ) * Complex.exp (-((ζ - (t : ℂ)) ^ 2) / (ε : ℂ))
  have hgc_real : ∀ s : ℝ, gc (s : ℂ) = (gConv ε q s : ℂ) := fun s => by
    have heq : (∫ t : ℝ, q t * Real.exp (-(s - t) ^ 2 / ε)) =
        ∫ t in Icc (-M) M, q t * Real.exp (-(s - t) ^ 2 / ε) := by
      symm; rw [← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      by_cases ht : t ∈ Icc (-M) M
      · simp [Set.indicator, ht]
      · simp [Set.indicator, ht]
        exact hsupp t (by rw [lt_abs]; by_contra h; push Not at h; exact ht ⟨by linarith, by linarith⟩)
    dsimp only [gc]; unfold gConv; rw [heq, Complex.ofReal_mul, Complex.ofReal_inv]
    congr 1
    rw [show (∫ t in Icc (-M) M, (q t : ℂ) * Complex.exp (-(((s : ℂ) - (t : ℂ)) ^ 2) / (ε : ℂ))) =
        ∫ t in Icc (-M) M, ((q t * Real.exp (-(s - t) ^ 2 / ε) : ℝ) : ℂ) from
      setIntegral_congr_fun measurableSet_Icc fun t _ => by
        rw [Complex.ofReal_mul, Complex.ofReal_exp]; congr 2; push_cast; ring]
    exact integral_ofReal
  let H : ℂ → ℂ := fun ζ => ζ ^ k * (1 + gc ζ) ^ 2 - (1 + ζ) ^ k
  have hH_diff : Differentiable ℂ H :=
    ((differentiable_id.pow k).mul ((differentiable_const 1 |>.add (gConvC_differentiable hq_cont hM hε hsupp)).pow 2)).sub
      ((differentiable_const 1 |>.add differentiable_id).pow k)
  have hH_an : AnalyticOnNhd ℂ H univ := hH_diff.differentiableOn.analyticOnNhd isOpen_univ
  have hH0 : H 0 ≠ 0 := by
    dsimp only [H]; rw [zero_pow hk.ne', zero_mul, add_zero, one_pow, zero_sub]; norm_num
  have hcnt : {s : ℝ | H (s : ℂ) = 0}.Countable := by
    obtain ⟨B, hB_cnt, _, hB_basis⟩ := TopologicalSpace.exists_countable_basis ℂ
    have hZ_cnt : {ζ : ℂ | H ζ = 0}.Countable := by
      have hpick : ∀ ζ ∈ {ζ : ℂ | H ζ = 0}, ∃ b ∈ B, ζ ∈ b ∧ ∀ w ∈ b, H w = 0 → w = ζ := by
        intro ζ hζ
        have hfreq_not : ¬∃ᶠ w in nhdsWithin ζ {ζ}ᶜ, H w = 0 := by
          intro hfreq
          exact hH0 ((hH_an.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (mem_univ ζ) hfreq) (mem_univ 0))
        rw [Filter.not_frequently, eventually_nhdsWithin_iff] at hfreq_not
        obtain ⟨U, hU_sub, hU_open, hζU⟩ := mem_nhds_iff.mp hfreq_not
        obtain ⟨b, hbB, hζb, hbU⟩ := hB_basis.isOpen_iff.mp hU_open ζ hζU
        exact ⟨b, hbB, hζb, fun w hwb hw0 => by by_contra hne; exact hU_sub (hbU hwb) hne hw0⟩
      let S : Set (Set ℂ) := {b ∈ B | ∃ ζ, H ζ = 0 ∧ ζ ∈ b ∧ ∀ w ∈ b, H w = 0 → w = ζ}
      have hS_cnt : S.Countable := hB_cnt.mono fun _ h => h.1
      have hcov : {ζ : ℂ | H ζ = 0} ⊆ ⋃ b ∈ S, {w ∈ b | H w = 0} := fun ζ hζ => by
        obtain ⟨b, hbB, hζb, huniq⟩ := hpick ζ hζ
        exact mem_biUnion ⟨hbB, ζ, hζ, hζb, huniq⟩ ⟨hζb, hζ⟩
      refine (hS_cnt.biUnion fun b hb => ?_).mono hcov
      obtain ⟨_, ζ, hζ, hζb, huniq⟩ := hb
      exact (Set.countable_singleton ζ).mono fun w ⟨hwb, hw0⟩ => huniq w hwb hw0
    exact hZ_cnt.preimage Complex.ofReal_injective
  have hsub : {z : ℂ | ‖(radFieldOf k (gConv ε q) p).1 z‖ = 1} ⊆
      ⋃ s ∈ {s : ℝ | H (s : ℂ) = 0}, {z : ℂ | ‖z‖ ^ 2 = s} := by
    intro z hz
    simp only [mem_ofPred_eq] at hz
    refine mem_biUnion ?_ rfl
    change H ((‖z‖ ^ 2 : ℝ) : ℂ) = 0
    have hsq : ‖(radFieldOf k (gConv ε q) p).1 z‖ ^ 2 = 1 := by rw [hz, one_pow]
    dsimp only [radFieldOf] at hsq
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow,
      show ((1 + ‖z‖ ^ 2) ^ (-(k : ℝ) / 2)) ^ 2 = (1 + ‖z‖ ^ 2) ^ (-(k : ℝ)) by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring,
      Real.rpow_neg (by positivity), Real.rpow_natCast, show (‖z‖ ^ k) ^ 2 = (‖z‖ ^ 2) ^ k by ring] at hsq
    have hpos_den : (1 + ‖z‖ ^ 2) ^ k ≠ 0 := by positivity
    have hreal : (‖z‖ ^ 2) ^ k * (1 + gConv ε q (‖z‖ ^ 2)) ^ 2 - (1 + ‖z‖ ^ 2) ^ k = 0 := by
      have : (‖z‖ ^ 2) ^ k * ((1 + ‖z‖ ^ 2) ^ k)⁻¹ * (1 + gConv ε q (‖z‖ ^ 2)) ^ 2 = 1 := by linarith
      field_simp [hpos_den] at this; linarith
    dsimp only [H]; rw [hgc_real]; exact_mod_cast hreal
  have hcircle0 : ∀ s : ℝ, volume {z : ℂ | ‖z‖ ^ 2 = s} = 0 := fun s => by
    by_cases hs : 0 ≤ s
    · have heq : {z : ℂ | ‖z‖ ^ 2 = s} = Metric.sphere (0 : ℂ) (Real.sqrt s) := by
        ext z; simp only [mem_ofPred_eq, Metric.mem_sphere, dist_zero_right]
        exact ⟨fun h => by rw [← h, Real.sqrt_sq (norm_nonneg z)], fun h => by rw [h, Real.sq_sqrt hs]⟩
      rw [heq]
      exact MeasureTheory.Measure.addHaar_sphere volume (0 : ℂ) (Real.sqrt s)
    · have heq : {z : ℂ | ‖z‖ ^ 2 = s} = ∅ := by
        ext z; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; linarith [sq_nonneg ‖z‖]
      rw [heq, measure_empty]
  exact measure_mono_null hsub (measure_biUnion_null_iff hcnt |>.mpr fun s _ => hcircle0 s)

/-! ### 3. Integrability and degree `k` of `radFieldOf k (gConv ε q) (gConv ε p)` -/

private lemma integrableOn_r_div_one_add_sq_sq' {C : ℝ} (hC : 0 ≤ C) :
    IntegrableOn (fun r : ℝ => r * (C / (1 + r ^ 2) ^ 2)) (Ioi 0) := by
  have hd : ∀ r : ℝ, HasDerivAt (fun t : ℝ => -(C / 2) * (1 + t ^ 2)⁻¹)
      (r * (C / (1 + r ^ 2) ^ 2)) r := fun r => by
    have h1 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * r) r := by
      simpa [pow_one] using (hasDerivAt_pow 2 r).const_add 1
    exact ((h1.inv (by positivity)).const_mul (-(C / 2))).congr_deriv
      (by field_simp [show (1 + r ^ 2 : ℝ) ≠ 0 by positivity])
  have ht : Tendsto (fun t : ℝ => -(C / 2) * (1 + t ^ 2)⁻¹) atTop (nhds 0) := by
    have hinv : Tendsto (fun t : ℝ => (1 + t ^ 2)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
    simpa using (tendsto_const_nhds (x := -(C / 2))).mul hinv
  have hcont : Continuous (fun t : ℝ => -(C / 2) * (1 + t ^ 2)⁻¹) :=
    continuous_const.mul ((continuous_const.add (continuous_id.pow 2)).inv₀ fun t => show 1 + t ^ 2 ≠ 0 by linarith [sq_nonneg t])
  exact integrableOn_Ioi_deriv_of_nonneg hcont.continuousWithinAt
    (fun r _ => hd r) (fun r hr => by change 0 < r at hr; positivity) ht

private lemma exp_neg_sq_le_inv_sq {u : ℝ} (_hu : 0 ≤ u) :
    Real.exp (-u ^ 2 / 2) ≤ 2 / (1 + u ^ 2) := by
  rw [show -u ^ 2 / 2 = -(u ^ 2 / 2) by ring, Real.exp_neg, inv_eq_one_div,
    div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  have := Real.add_one_le_exp (u ^ 2 / 2)
  linarith

private lemma exp_neg_sq_le_inv_pow4 {u : ℝ} :
    Real.exp (-u ^ 2 / 2) ≤ 8 / (1 + u ^ 2) ^ 2 := by
  rw [show -u ^ 2 / 2 = -(u ^ 2 / 2) by ring, Real.exp_neg, inv_eq_one_div,
    div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ u ^ 2 / 2 by positivity) 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial_succ,
    Nat.factorial_zero, pow_zero, pow_one, Nat.cast_one, Nat.cast_mul, div_one, zero_add] at hsum
  norm_num at hsum; nlinarith [sq_nonneg u]

private lemma one_sub_pow_le_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (k : ℕ) :
    1 - (1 - x) ^ k ≤ (k : ℝ) * x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have hpow : (1 - x) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    nlinarith

/-- Uniform radial energy density bound on `Ioi 0` for `U = radFieldOf k (gConv ε q) (gConv ε p)`
    with `q, p` continuous, bounded by `B`, `L`-Lipschitz, and supported in `[-M, M]`,
    uniformly over `ε ∈ (0, 1]`. -/
private lemma hasDerivAt_comp_sq {g : ℝ → ℝ} {r : ℝ} (hg : DifferentiableAt ℝ g (r ^ 2)) :
    HasDerivAt (fun t : ℝ => g (t ^ 2)) (deriv g (r ^ 2) * (2 * r)) r :=
  hg.hasDerivAt.comp r (by simpa [pow_one] using hasDerivAt_pow 2 r)

lemma radFieldOf_dens_uniform_bound {ell : ℝ} (hell : 0 < ell) {k : ℕ} (hk : 0 < k)
    {q p : ℝ → ℝ} (hq_c : Continuous q) (hp_c : Continuous p)
    {M B L : ℝ} (hM : 1 ≤ M) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hq_supp : ∀ t : ℝ, M < |t| → q t = 0) (hp_supp : ∀ t : ℝ, M < |t| → p t = 0)
    (hq_bd : ∀ t : ℝ, |q t| ≤ B) (hp_bd : ∀ t : ℝ, |p t| ≤ B)
    (hq_lip : ∀ x y : ℝ, |q x - q y| ≤ L * |x - y|)
    (hp_lip : ∀ x y : ℝ, |p x - p y| ≤ L * |x - y|) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ r : ℝ, 0 < r →
      let Q := gConv ε q
      let P := gConv ε p
      let f : ℝ → ℝ := fun t => t ^ k * (1 + t ^ 2) ^ (-(k : ℝ) / 2) * (1 + Q (t ^ 2))
      let a : ℝ → ℝ := fun t => t ^ 2 * ((k : ℝ) + P (t ^ 2)) / (1 + t ^ 2)
      |radDens ell (k : ℝ) r (f r) (deriv f r) (a r) (deriv a r)| ≤ C * (r / (1 + r ^ 2) ^ 2) := by
  have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  -- Uniform global bounds `|Q s| ≤ B`, `|P s| ≤ B`, `|Q' s| ≤ L`, `|P' s| ≤ L`
  have hQ_glob : ∀ {ε : ℝ}, 0 < ε → ∀ s : ℝ, |gConv ε q s| ≤ B := fun {ε} hε s => by
    rw [gConv_shift s]
    have hg : Integrable (fun u : ℝ => Real.exp (-u ^ 2 / ε)) := by
      rw [show (fun u : ℝ => Real.exp (-u ^ 2 / ε)) = fun u => Real.exp (-(1 / ε) * u ^ 2) from funext fun _ => by congr 1; ring]
      exact integrable_exp_neg_mul_sq (by positivity)
    have hi : Integrable (fun u : ℝ => q (s - u) * Real.exp (-u ^ 2 / ε)) :=
      (hg.const_mul B).mono' ((hq_c.comp (continuous_const.sub continuous_id)).mul (by fun_prop)).aestronglyMeasurable
        (Eventually.of_forall fun u => by rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]; exact mul_le_mul_of_nonneg_right (hq_bd _) (Real.exp_pos _).le)
    rw [abs_mul, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hε)))]
    have h1 := (norm_integral_le_integral_norm _).trans (integral_mono hi.norm (hg.const_mul B) fun u => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]; exact mul_le_mul_of_nonneg_right (hq_bd _) (Real.exp_pos _).le)
    rw [Real.norm_eq_abs, integral_const_mul] at h1
    calc (Real.sqrt (Real.pi * ε))⁻¹ * |∫ u, _| ≤ (Real.sqrt (Real.pi * ε))⁻¹ * (B * ∫ u, Real.exp (-u ^ 2 / ε)) := by gcongr
      _ = B * ((Real.sqrt (Real.pi * ε))⁻¹ * ∫ u, Real.exp (-u ^ 2 / ε)) := by ring
      _ = B := by rw [gConv_gauss_int hε, mul_one]
  have hP_glob : ∀ {ε : ℝ}, 0 < ε → ∀ s : ℝ, |gConv ε p s| ≤ B := fun {ε} hε s => by
    rw [gConv_shift s]
    have hg : Integrable (fun u : ℝ => Real.exp (-u ^ 2 / ε)) := by
      rw [show (fun u : ℝ => Real.exp (-u ^ 2 / ε)) = fun u => Real.exp (-(1 / ε) * u ^ 2) from funext fun _ => by congr 1; ring]
      exact integrable_exp_neg_mul_sq (by positivity)
    have hi : Integrable (fun u : ℝ => p (s - u) * Real.exp (-u ^ 2 / ε)) :=
      (hg.const_mul B).mono' ((hp_c.comp (continuous_const.sub continuous_id)).mul (by fun_prop)).aestronglyMeasurable
        (Eventually.of_forall fun u => by rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]; exact mul_le_mul_of_nonneg_right (hp_bd _) (Real.exp_pos _).le)
    rw [abs_mul, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hε)))]
    have h1 := (norm_integral_le_integral_norm _).trans (integral_mono hi.norm (hg.const_mul B) fun u => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]; exact mul_le_mul_of_nonneg_right (hp_bd _) (Real.exp_pos _).le)
    rw [Real.norm_eq_abs, integral_const_mul] at h1
    calc (Real.sqrt (Real.pi * ε))⁻¹ * |∫ u, _| ≤ (Real.sqrt (Real.pi * ε))⁻¹ * (B * ∫ u, Real.exp (-u ^ 2 / ε)) := by gcongr
      _ = B * ((Real.sqrt (Real.pi * ε))⁻¹ * ∫ u, Real.exp (-u ^ 2 / ε)) := by ring
      _ = B := by rw [gConv_gauss_int hε, mul_one]
  -- Pointwise bounds on `f, f', (k-a)f/r, a'/r, wPot f` in terms of `1 / (1 + r^2)`:
  let R₀ : ℝ := Real.sqrt (2 * M + 2)
  have hR₀_ge1 : 1 ≤ R₀ := by rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]; exact Real.sqrt_le_sqrt (by linarith)
  -- Compact region `r ≤ R₀` constant
  let K_loc : ℝ := 4 * ((k : ℝ) + B + L + 1) ^ 2 * R₀ ^ 2
  let C_loc : ℝ := (4 * K_loc ^ 2 + ell * K_loc ^ 2) * (1 + R₀ ^ 2) ^ 2
  -- Tail region `r ≥ R₀` (`s = r^2 ≥ 2M + 2`, so `s - M ≥ (1 + s) / 2 ≥ 1`)
  let A_t : ℝ := 256 * M * B
  let K_tail : ℝ := ((k : ℝ) + A_t + 1) ^ 2 + 16384 * M * B + 2 * (k : ℝ)
  let C_tail : ℝ := (3 + ell) * K_tail ^ 2
  refine ⟨max C_loc C_tail, by positivity, ?_⟩
  intro ε hε0 hε1 r hr Q P f a
  have hQ_cd : ContDiff ℝ ⊤ Q := gConv_contDiff_top hq_c (by linarith) hε0 hq_supp
  have hP_cd : ContDiff ℝ ⊤ P := gConv_contDiff_top hp_c (by linarith) hε0 hp_supp
  -- Exact derivatives of `f` and `a`
  set s : ℝ := r ^ 2
  set fs : ℝ := r ^ k * (1 + s) ^ (-(k : ℝ) / 2)
  have hfs_nn : 0 ≤ fs := by positivity
  have hfs_sq : fs ^ 2 = (s / (1 + s)) ^ k := by
    dsimp only [fs, s]
    rw [mul_pow, show ((1 + r ^ 2) ^ (-(k : ℝ) / 2)) ^ 2 = (1 + r ^ 2) ^ (-(k : ℝ)) by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring,
      Real.rpow_neg (by positivity), Real.rpow_natCast, div_pow, show (r ^ k) ^ 2 = (r ^ 2) ^ k by ring,
      div_eq_mul_inv]
  have hfs_le1 : fs ≤ 1 := by
    have hsq : fs ^ 2 ≤ 1 := by rw [hfs_sq]; exact pow_le_one₀ (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity))
    nlinarith
  have hfs_le_r : fs ≤ r := by
    have h1 : fs = (r / Real.sqrt (1 + s)) ^ k := by
      dsimp only [fs, s]
      rw [div_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast ((1 + r ^ 2) ^ _) k,
        ← Real.rpow_mul (by positivity), show (1 / 2 : ℝ) * (k : ℝ) = (k : ℝ) / 2 by ring,
        show -(k : ℝ) / 2 = -((k : ℝ) / 2) by ring, Real.rpow_neg (by positivity), ← div_eq_mul_inv]
    rw [h1]
    have hbase_le1 : r / Real.sqrt (1 + s) ≤ 1 :=
      div_le_one_of_le₀ (Real.le_sqrt_of_sq_le (by dsimp [s]; linarith)) (by positivity)
    have hpow_le : (r / Real.sqrt (1 + s)) ^ k ≤ r / Real.sqrt (1 + s) := by
      conv_rhs => rw [← pow_one (r / Real.sqrt (1 + s))]
      exact pow_le_pow_of_le_one (by positivity) hbase_le1 hk
    have hdiv_le : r / Real.sqrt (1 + s) ≤ r := div_le_self hr.le (Real.one_le_sqrt.mpr (by dsimp [s]; linarith [sq_nonneg r]))
    exact hpow_le.trans hdiv_le
  have hfs_deriv : HasDerivAt (fun t : ℝ => t ^ k * (1 + t ^ 2) ^ (-(k : ℝ) / 2))
      ((k : ℝ) * r ^ (k - 1) * (1 + s) ^ (-(k : ℝ) / 2 - 1)) r := by
    have h1 : HasDerivAt (fun t : ℝ => t ^ k) ((k : ℝ) * r ^ (k - 1)) r := by simpa using hasDerivAt_pow k r
    have h2 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * r) r := by simpa [pow_one] using (hasDerivAt_pow 2 r).const_add 1
    have h3 : HasDerivAt (fun t : ℝ => (1 + t ^ 2) ^ (-(k : ℝ) / 2))
        ((-(k : ℝ) / 2) * (1 + s) ^ (-(k : ℝ) / 2 - 1) * (2 * r)) r :=
      (h2.rpow_const (Or.inl (by positivity : (1 + r ^ 2 : ℝ) ≠ 0))).congr_deriv (by dsimp [s]; ring)
    refine (h1.mul h3).congr_deriv ?_
    have hrk : r ^ k = r ^ (k - 1) * r := by rw [← pow_succ, Nat.sub_add_cancel hk]
    have hpw : (1 + s) ^ (-(k : ℝ) / 2) = (1 + s) ^ (-(k : ℝ) / 2 - 1) * (1 + s) := by
      rw [← Real.rpow_add_one (by positivity : (1 + s : ℝ) ≠ 0)]; congr 1; ring
    dsimp only [s] at hpw ⊢; rw [hrk, hpw]; ring
  have hdf_eq : deriv f r = (k : ℝ) * r ^ (k - 1) * (1 + s) ^ (-(k : ℝ) / 2 - 1) * (1 + Q s) +
      2 * r * fs * deriv Q s := by
    have hQ_d : HasDerivAt (fun t : ℝ => 1 + Q (t ^ 2)) (deriv Q s * (2 * r)) r :=
      (hasDerivAt_comp_sq (hQ_cd.differentiable (by simp) (r ^ 2))).const_add 1
    have hmul : HasDerivAt f (((k : ℝ) * r ^ (k - 1) * (1 + s) ^ (-(k : ℝ) / 2 - 1)) * (1 + Q s) +
        fs * (deriv Q s * (2 * r))) r := hfs_deriv.mul hQ_d
    rw [hmul.deriv]; ring
  have hda_eq : deriv a r / r = 2 * ((k : ℝ) + P s) / (1 + s) ^ 2 + 2 * s * deriv P s / (1 + s) := by
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * r) r := by simpa [pow_one] using hasDerivAt_pow 2 r
    have hP_d : HasDerivAt (fun t : ℝ => (k : ℝ) + P (t ^ 2)) (deriv P s * (2 * r)) r :=
      (hasDerivAt_comp_sq (hP_cd.differentiable (by simp) (r ^ 2))).const_add (k : ℝ)
    have hnum := hsq.mul hP_d
    have hden := hsq.const_add 1
    have hd : HasDerivAt a
        (((2 * r * ((k : ℝ) + P s) + r ^ 2 * (deriv P s * (2 * r))) * (1 + r ^ 2) -
          r ^ 2 * ((k : ℝ) + P s) * (2 * r)) / (1 + r ^ 2) ^ 2) r :=
      hnum.div hden (by positivity : (1 + r ^ 2 : ℝ) ≠ 0)
    rw [hd.deriv]; dsimp only [s]; field_simp [hr.ne', show (1 + r ^ 2 : ℝ) ≠ 0 by positivity]; ring
  have hka_eq : ((k : ℝ) - a r) * f r / r = ((k : ℝ) - s * P s) * (f r / r) / (1 + s) := by
    dsimp only [a, s]; field_simp [hr.ne', show (1 + r ^ 2 : ℝ) ≠ 0 by positivity]; ring
  have hfs_div_r_le : fs / r ≤ (1 + s) ^ (-(1 : ℝ) / 2) := by
    have h1 : fs / r = r ^ (k - 1) * (1 + s) ^ (-(k : ℝ) / 2) := by
      dsimp only [fs, s]; have hrk : r ^ k = r ^ (k - 1) * r := by rw [← pow_succ, Nat.sub_add_cancel hk]
      rw [hrk]; field_simp [hr.ne']
    rw [h1]
    have h2 : r ^ (k - 1) ≤ (1 + s) ^ (((k - 1 : ℕ) : ℝ) / 2) := by
      have hsq : r ≤ (1 + s) ^ ((1 : ℝ) / 2) := by rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le (by dsimp [s]; linarith)
      calc r ^ (k - 1) ≤ ((1 + s) ^ ((1 : ℝ) / 2)) ^ (k - 1) := pow_le_pow_left₀ hr.le hsq _
        _ = (1 + s) ^ (((k - 1 : ℕ) : ℝ) / 2) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; ring
    calc r ^ (k - 1) * (1 + s) ^ (-(k : ℝ) / 2)
        ≤ (1 + s) ^ (((k - 1 : ℕ) : ℝ) / 2) * (1 + s) ^ (-(k : ℝ) / 2) := by gcongr
      _ = (1 + s) ^ (-(1 : ℝ) / 2) := by rw [← Real.rpow_add (by positivity)]; congr 1; rw [Nat.cast_sub hk]; push_cast; ring
  have hfs_d_le : (k : ℝ) * r ^ (k - 1) * (1 + s) ^ (-(k : ℝ) / 2 - 1) ≤ (k : ℝ) / (1 + s) := by
    have h1 : r ^ (k - 1) * (1 + s) ^ (-(k : ℝ) / 2 - 1) = (fs / r) / (1 + s) := by
      dsimp only [fs, s]; have hrk : r ^ k = r ^ (k - 1) * r := by rw [← pow_succ, Nat.sub_add_cancel hk]
      rw [show -(k : ℝ) / 2 - 1 = -(k : ℝ) / 2 + (-1) by ring, Real.rpow_add (by positivity), Real.rpow_neg_one, hrk]
      field_simp [hr.ne', show (1 + r ^ 2 : ℝ) ≠ 0 by positivity]
    rw [mul_assoc, h1]
    have h2 : (fs / r) / (1 + s) ≤ 1 / (1 + s) := by
      gcongr; exact (div_le_one hr).mpr hfs_le_r
    calc (k : ℝ) * ((fs / r) / (1 + s)) ≤ (k : ℝ) * (1 / (1 + s)) := by gcongr
      _ = _ := mul_one_div _ _
  have hQ_s := hQ_glob hε0 s
  have hP_s := hP_glob hε0 s
  have hQd_s := gConv_lip_bound hq_c hε0 hL hq_supp hq_lip s
  have hPd_s := gConv_lip_bound hp_c hε0 hL hp_supp hp_lip s
  have hrad_rw : radDens ell (k : ℝ) r (f r) (deriv f r) (a r) (deriv a r) =
      r * (deriv f r ^ 2 + ((k : ℝ) - a r) ^ 2 * f r ^ 2 / r ^ 2 + (deriv a r / r) ^ 2 + ell * wPot (f r) ^ 2) := by
    rw [radDens_eq ell (k : ℝ) r (f r) (deriv f r) (a r) (deriv a r) hr.ne']; field_simp [hr.ne']
  rw [hrad_rw, abs_of_nonneg (by positivity)]
  by_cases hrl : r ≤ R₀
  · -- Local region `r ≤ R₀`: bound all 4 terms by `((k + B + L + 1)^2)`!
    have h1 : |deriv f r| ≤ (k : ℝ) * (1 + B) + 2 * R₀ * L := by
      rw [hdf_eq]; refine (abs_add_le _ _).trans ?_
      have ht1 : |(k : ℝ) * r ^ (k - 1) * (1 + s) ^ (-(k : ℝ) / 2 - 1) * (1 + Q s)| ≤ (k : ℝ) * (1 + B) := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        have ha : (k : ℝ) * r ^ (k - 1) * (1 + s) ^ (-(k : ℝ) / 2 - 1) ≤ (k : ℝ) :=
          hfs_d_le.trans (div_le_self (by positivity) (by dsimp [s]; linarith [sq_nonneg r]))
        have hb : |1 + Q s| ≤ 1 + B := by have := abs_add_le (1 : ℝ) (Q s); rw [abs_one] at this; linarith only [this, hQ_s]
        exact mul_le_mul ha hb (abs_nonneg _) (by positivity)
      have ht2 : |2 * r * fs * deriv Q s| ≤ 2 * R₀ * L := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        have h2rfs : 2 * r * fs ≤ 2 * R₀ := by
          calc 2 * r * fs ≤ 2 * R₀ * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hrl two_pos.le) hfs_le1 hfs_nn (by positivity)
            _ = 2 * R₀ := mul_one _
        exact mul_le_mul h2rfs hQd_s (abs_nonneg _) (by positivity)
      linarith only [ht1, ht2]
    have h2 : |((k : ℝ) - a r) * f r / r| ≤ ((k : ℝ) + B) * (1 + B) := by
      rw [hka_eq, abs_div, abs_of_pos (by positivity : 0 < 1 + s), abs_mul]
      have hfr_r : |f r / r| ≤ 1 + B := by
        rw [show f r / r = (fs / r) * (1 + Q s) by dsimp [f, fs, s]; ring, abs_mul, abs_of_nonneg (by positivity)]
        have hdiv1 : fs / r ≤ 1 := (div_le_one hr).mpr hfs_le_r
        have hb : |1 + Q s| ≤ 1 + B := by have := abs_add_le (1 : ℝ) (Q s); rw [abs_one] at this; linarith only [this, hQ_s]
        exact (mul_le_mul hdiv1 hb (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      have h1' : |(k : ℝ) - s * P s| / (1 + s) ≤ (k : ℝ) + B := by
        rw [div_le_iff₀ (by positivity)]
        have htri := abs_sub (k : ℝ) (s * P s)
        rw [abs_of_pos (by positivity : 0 < (k : ℝ)), abs_mul, abs_of_nonneg (sq_nonneg r)] at htri
        have hsP : s * |P s| ≤ s * B := mul_le_mul_of_nonneg_left hP_s (sq_nonneg r)
        have hks : (k : ℝ) + s * B ≤ ((k : ℝ) + B) * (1 + s) := by
          have : 0 ≤ (k : ℝ) * s := by positivity
          linarith only [this, hB]
        linarith only [htri, hsP, hks]
      calc |(k : ℝ) - s * P s| * |f r / r| / (1 + s)
          = (|(k : ℝ) - s * P s| / (1 + s)) * |f r / r| := by ring
        _ ≤ ((k : ℝ) + B) * (1 + B) := mul_le_mul h1' hfr_r (abs_nonneg _) (by positivity)
    have h3 : |deriv a r / r| ≤ 2 * ((k : ℝ) + B + L) := by
      rw [hda_eq]; refine (abs_add_le _ _).trans ?_
      have ht1 : |2 * ((k : ℝ) + P s) / (1 + s) ^ 2| ≤ 2 * ((k : ℝ) + B) := by
        rw [abs_div, abs_of_pos (by positivity : 0 < (1 + s) ^ 2), abs_mul, abs_of_pos two_pos]
        have hkp : |(k : ℝ) + P s| ≤ (k : ℝ) + B := by
          have := abs_add_le (k : ℝ) (P s); rw [abs_of_pos (by positivity : 0 < (k : ℝ))] at this; linarith only [this, hP_s]
        have hden1 : (1 : ℝ) ≤ (1 + s) ^ 2 := by
          have : (1 : ℝ) ≤ 1 + s := by dsimp [s]; linarith only [sq_nonneg r]
          exact one_le_pow₀ this
        exact (div_le_self (by positivity) hden1).trans (by linarith only [hkp])
      have ht2 : |2 * s * deriv P s / (1 + s)| ≤ 2 * L := by
        rw [abs_div, abs_of_pos (by positivity : 0 < 1 + s), abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * s)]
        have : 2 * s / (1 + s) ≤ 2 := by rw [div_le_iff₀ (by positivity)]; dsimp [s]; linarith
        calc 2 * s * |deriv P s| / (1 + s) = (2 * s / (1 + s)) * |deriv P s| := by ring
          _ ≤ 2 * L := mul_le_mul this hPd_s (abs_nonneg _) two_pos.le
      linarith
    have h4 : |wPot (f r)| ≤ 1 + (1 + B) ^ 2 := by
      unfold wPot; rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
      have hf_bd : |f r| ≤ 1 + B := by
        dsimp [f]; rw [abs_mul, abs_of_nonneg hfs_nn]
        have hb : |1 + Q s| ≤ 1 + B := by have := abs_add_le (1 : ℝ) (Q s); rw [abs_one] at this; linarith only [this, hQ_s]
        exact (mul_le_mul hfs_le1 hb (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      have hsq : f r ^ 2 ≤ (1 + B) ^ 2 := by
        have := mul_le_mul hf_bd hf_bd (abs_nonneg _) (by positivity)
        rwa [← sq, ← sq, sq_abs] at this
      have htri := abs_sub (1 : ℝ) (f r ^ 2); rw [abs_one, abs_of_nonneg (sq_nonneg (f r))] at htri
      linarith only [htri, hsq, sq_nonneg (f r)]
    have hR2 : 1 ≤ R₀ ^ 2 := by nlinarith only [hR₀_ge1]
    have hS : (k : ℝ) + B + L + 1 ≤ ((k : ℝ) + B + L + 1) ^ 2 := by
      have h1_le : 1 ≤ (k : ℝ) + B + L + 1 := by linarith only [hk_r, hB, hL]
      have := mul_le_mul_of_nonneg_left h1_le (show 0 ≤ (k : ℝ) + B + L + 1 by positivity)
      rwa [← sq, mul_one] at this
    have hK_ge : ((k : ℝ) + B + L + 1) ^ 2 ≤ K_loc := by
      dsimp only [K_loc]
      have h1 : ((k : ℝ) + B + L + 1) ^ 2 ≤ 4 * ((k : ℝ) + B + L + 1) ^ 2 := by nlinarith only [sq_nonneg ((k : ℝ) + B + L + 1)]
      have h2 := mul_le_mul_of_nonneg_left hR2 (show 0 ≤ 4 * ((k : ℝ) + B + L + 1) ^ 2 by positivity)
      linarith only [h1, h2]
    have hK1 : |deriv f r| ≤ K_loc := h1.trans (by
      have ha : (k : ℝ) * (1 + B) ≤ ((k : ℝ) + B + L + 1) ^ 2 := by
        have := mul_le_mul (show (k : ℝ) ≤ (k : ℝ) + B + L + 1 by linarith only [hB, hL])
          (show 1 + B ≤ (k : ℝ) + B + L + 1 by linarith only [hk_r, hL]) (by positivity) (by positivity)
        rwa [← sq] at this
      have hb : 2 * R₀ * L ≤ 2 * R₀ ^ 2 * ((k : ℝ) + B + L + 1) ^ 2 := by
        have hR_le : R₀ ≤ R₀ ^ 2 := by nlinarith only [hR₀_ge1]
        have hL_le : L ≤ ((k : ℝ) + B + L + 1) ^ 2 := (show L ≤ (k : ℝ) + B + L + 1 by linarith only [hk_r, hB]).trans hS
        have := mul_le_mul (mul_le_mul_of_nonneg_left hR_le two_pos.le) hL_le hL (by positivity)
        linarith only [this]
      have hc : ((k : ℝ) + B + L + 1) ^ 2 ≤ ((k : ℝ) + B + L + 1) ^ 2 * R₀ ^ 2 := by
        have := mul_le_mul_of_nonneg_left hR2 (show 0 ≤ ((k : ℝ) + B + L + 1) ^ 2 by positivity)
        rwa [mul_one] at this
      have hK_eq : K_loc = 4 * (((k : ℝ) + B + L + 1) ^ 2 * R₀ ^ 2) := by dsimp only [K_loc]; ring
      rw [hK_eq]
      have hb' : 2 * R₀ * L ≤ 2 * (((k : ℝ) + B + L + 1) ^ 2 * R₀ ^ 2) :=
        hb.trans_eq (by ring)
      have hS2R2_nn : 0 ≤ ((k : ℝ) + B + L + 1) ^ 2 * R₀ ^ 2 := by positivity
      linarith only [ha, hb', hc, hS2R2_nn])
    have hK2 : |((k : ℝ) - a r) * f r / r| ≤ K_loc := h2.trans (by
      have ha : ((k : ℝ) + B) * (1 + B) ≤ ((k : ℝ) + B + L + 1) ^ 2 := by
        have := mul_le_mul (show (k : ℝ) + B ≤ (k : ℝ) + B + L + 1 by linarith only [hL])
          (show 1 + B ≤ (k : ℝ) + B + L + 1 by linarith only [hk_r, hL]) (by positivity) (by positivity)
        rwa [← sq] at this
      exact ha.trans hK_ge)
    have hK3 : |deriv a r / r| ≤ K_loc := h3.trans (by
      have ha : 2 * ((k : ℝ) + B + L) ≤ 4 * ((k : ℝ) + B + L + 1) ^ 2 := by linarith only [hS, hk_r, hB, hL]
      have hb : 4 * ((k : ℝ) + B + L + 1) ^ 2 ≤ 4 * ((k : ℝ) + B + L + 1) ^ 2 * R₀ ^ 2 := by
        have := mul_le_mul_of_nonneg_left hR2 (show 0 ≤ 4 * ((k : ℝ) + B + L + 1) ^ 2 by positivity)
        rwa [mul_one] at this
      dsimp only [K_loc]; linarith only [ha, hb])
    have hK4 : |wPot (f r)| ≤ K_loc := h4.trans (by
      have h1b : (1 + B) ^ 2 ≤ ((k : ℝ) + B + L + 1) ^ 2 := by
        have := mul_le_mul (show 1 + B ≤ (k : ℝ) + B + L + 1 by linarith only [hk_r, hL])
          (show 1 + B ≤ (k : ℝ) + B + L + 1 by linarith only [hk_r, hL]) (by positivity) (by positivity)
        rw [← sq, ← sq] at this; exact this
      have ha : 1 + (1 + B) ^ 2 ≤ 2 * ((k : ℝ) + B + L + 1) ^ 2 := by linarith only [h1b, hS, hk_r, hB, hL]
      have hb : 4 * ((k : ℝ) + B + L + 1) ^ 2 ≤ 4 * ((k : ℝ) + B + L + 1) ^ 2 * R₀ ^ 2 := by
        have := mul_le_mul_of_nonneg_left hR2 (show 0 ≤ 4 * ((k : ℝ) + B + L + 1) ^ 2 by positivity)
        rwa [mul_one] at this
      dsimp only [K_loc]; linarith only [ha, hb, sq_nonneg ((k : ℝ) + B + L + 1)])
    have hsq_abs_le : ∀ {x y : ℝ}, |x| ≤ y → x ^ 2 ≤ y ^ 2 := fun h => by
      have := mul_le_mul h h (abs_nonneg _) (le_trans (abs_nonneg _) h)
      rw [← sq, ← sq, sq_abs] at this; exact this
    have hsum_le : deriv f r ^ 2 + ((k : ℝ) - a r) ^ 2 * f r ^ 2 / r ^ 2 + (deriv a r / r) ^ 2 + ell * wPot (f r) ^ 2 ≤
        4 * K_loc ^ 2 + ell * K_loc ^ 2 := by
      have hs1 : deriv f r ^ 2 ≤ K_loc ^ 2 := hsq_abs_le hK1
      have hs2 : ((k : ℝ) - a r) ^ 2 * f r ^ 2 / r ^ 2 ≤ K_loc ^ 2 := by
        rw [show ((k : ℝ) - a r) ^ 2 * f r ^ 2 / r ^ 2 = (((k : ℝ) - a r) * f r / r) ^ 2 by ring]
        exact hsq_abs_le hK2
      have hs3 : (deriv a r / r) ^ 2 ≤ K_loc ^ 2 := hsq_abs_le hK3
      have hs4 : ell * wPot (f r) ^ 2 ≤ ell * K_loc ^ 2 := mul_le_mul_of_nonneg_left (hsq_abs_le hK4) hell.le
      linarith only [hs1, hs2, hs3, hs4, sq_nonneg K_loc]
    have h1s_le : (1 + s) ^ 2 ≤ (1 + R₀ ^ 2) ^ 2 := by
      have hs_le : s ≤ R₀ ^ 2 := by dsimp [s]; exact pow_le_pow_left₀ hr.le hrl 2
      exact pow_le_pow_left₀ (by positivity) (by linarith only [hs_le]) 2
    have hC_loc_le : C_loc ≤ max C_loc C_tail := le_max_left _ _
    calc r * (deriv f r ^ 2 + ((k : ℝ) - a r) ^ 2 * f r ^ 2 / r ^ 2 + (deriv a r / r) ^ 2 + ell * wPot (f r) ^ 2)
        ≤ r * (4 * K_loc ^ 2 + ell * K_loc ^ 2) := mul_le_mul_of_nonneg_left hsum_le hr.le
      _ = C_loc * (r / (1 + R₀ ^ 2) ^ 2) := by dsimp [C_loc]; field_simp [show (1 + R₀ ^ 2 : ℝ) ^ 2 ≠ 0 by positivity]
      _ ≤ max C_loc C_tail * (r / (1 + s) ^ 2) := mul_le_mul hC_loc_le (div_le_div_of_nonneg_left hr.le (by positivity) h1s_le) (by positivity) (by positivity)
  · -- Tail region `r > R₀`: `s = r^2 > 2M + 2`, so `s - M ≥ (1 + s) / 2 ≥ 1`
    have hs_gt : 2 * M + 2 < s := by
      have hRsq : R₀ ^ 2 = 2 * M + 2 := Real.sq_sqrt (by linarith only [hM])
      have hlt : R₀ ^ 2 < s := by dsimp [s]; exact pow_lt_pow_left₀ (lt_of_not_ge hrl) (by linarith only [hR₀_ge1]) (by norm_num)
      linarith only [hRsq, hlt]
    have hsm_ge1 : M + 1 ≤ s := by linarith only [hs_gt, hM]
    have hsm_half : (1 + s) / 2 ≤ s - M := by linarith only [hs_gt]
    have hsm_ge_one : 1 ≤ s - M := by linarith only [hsm_half, hsm_ge1, hM]
    have hexp_d : Real.exp (-(s - M) ^ 2 / 2) ≤ 128 / (1 + s) ^ 4 := by
      have h1 := exp_neg_sq_le_inv_pow4 (u := s - M)
      have h2 : (1 + s) ^ 4 / 16 ≤ (1 + (s - M) ^ 2) ^ 2 := by
        have h3 : (1 + s) ^ 2 / 4 ≤ (s - M) ^ 2 := by
          calc (1 + s) ^ 2 / 4 = ((1 + s) / 2) ^ 2 := by ring
            _ ≤ (s - M) ^ 2 := pow_le_pow_left₀ (by positivity) hsm_half 2
        calc (1 + s) ^ 4 / 16 = ((1 + s) ^ 2 / 4) ^ 2 := by ring
          _ ≤ (1 + (s - M) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith only [h3]) 2
      calc Real.exp (-(s - M) ^ 2 / 2) ≤ 8 / (1 + (s - M) ^ 2) ^ 2 := h1
        _ ≤ 8 / ((1 + s) ^ 4 / 16) := by gcongr
        _ = 128 / (1 + s) ^ 4 := by rw [div_div_eq_mul_div]; ring
    have hQt := gConv_tail_bounds hq_c (by linarith) hB hε0 hε1 hq_supp hq_bd hsm_ge1
    have hPt := gConv_tail_bounds hp_c (by linarith) hB hε0 hε1 hp_supp hp_bd hsm_ge1
    have hQ_bd1 : |Q s| ≤ A_t / (1 + s) ^ 4 := by
      have := hQt.1.trans (mul_le_mul_of_nonneg_left hexp_d (by positivity))
      calc |Q s| ≤ 2 * M * B * (128 / (1 + s) ^ 4) := this
        _ = A_t / (1 + s) ^ 4 := by dsimp [A_t]; ring
    have hP_bd1 : |P s| ≤ A_t / (1 + s) ^ 4 := by
      have := hPt.1.trans (mul_le_mul_of_nonneg_left hexp_d (by positivity))
      calc |P s| ≤ 2 * M * B * (128 / (1 + s) ^ 4) := this
        _ = A_t / (1 + s) ^ 4 := by dsimp [A_t]; ring
    have hQd_bd1 : |deriv Q s| ≤ 8192 * M * B / (1 + s) ^ 3 := by
      have hsm_le : s + M ≤ 2 * (1 + s) := by linarith
      calc |deriv Q s| ≤ 32 * M * B * (s + M) * Real.exp (-(s - M) ^ 2 / 2) := hQt.2
        _ ≤ 32 * M * B * (2 * (1 + s)) * (128 / (1 + s) ^ 4) := by gcongr
        _ = 8192 * M * B / (1 + s) ^ 3 := by field_simp [show (1 + s : ℝ) ≠ 0 by positivity]; ring
    have hPd_bd1 : |deriv P s| ≤ 8192 * M * B / (1 + s) ^ 3 := by
      have hsm_le : s + M ≤ 2 * (1 + s) := by linarith
      calc |deriv P s| ≤ 32 * M * B * (s + M) * Real.exp (-(s - M) ^ 2 / 2) := hPt.2
        _ ≤ 32 * M * B * (2 * (1 + s)) * (128 / (1 + s) ^ 4) := by gcongr
        _ = 8192 * M * B / (1 + s) ^ 3 := by field_simp [show (1 + s : ℝ) ≠ 0 by positivity]; ring
    have h1s_ge1 : 1 ≤ 1 + s := by dsimp [s]; linarith only [sq_nonneg r]
    have h1s_pos : 0 < 1 + s := by linarith only [h1s_ge1]
    have hAt_nn : 0 ≤ A_t := mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hM])) hB
    have h1s4_ge1 : 1 ≤ (1 + s) ^ 4 := one_le_pow₀ h1s_ge1
    have h1s4_ge : 1 + s ≤ (1 + s) ^ 4 := le_self_pow₀ h1s_ge1 (by norm_num : 4 ≠ 0)
    have hQ_le_At : |Q s| ≤ A_t := hQ_bd1.trans (div_le_self hAt_nn h1s4_ge1)
    have hP_le_At : |P s| ≤ A_t := hP_bd1.trans (div_le_self hAt_nn h1s4_ge1)
    have hQ_le_1s : |Q s| ≤ A_t / (1 + s) :=
      hQ_bd1.trans (div_le_div_of_nonneg_left hAt_nn h1s_pos h1s4_ge)
    have h1s_sq_ge : 1 + s ≤ (1 + s) ^ 2 := le_self_pow₀ h1s_ge1 (by norm_num : 2 ≠ 0)
    have h1s_cube_ge : 1 + s ≤ (1 + s) ^ 3 := le_self_pow₀ h1s_ge1 (by norm_num : 3 ≠ 0)
    have ht1 : |deriv f r| ≤ K_tail / (1 + s) := by
      rw [hdf_eq]; refine (abs_add_le _ _).trans ?_
      have ha : |(k : ℝ) * r ^ (k - 1) * (1 + s) ^ (-(k : ℝ) / 2 - 1) * (1 + Q s)| ≤ (k : ℝ) * (1 + A_t) / (1 + s) := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        have h1q : |1 + Q s| ≤ 1 + A_t := by have := abs_add_le (1 : ℝ) (Q s); rw [abs_one] at this; linarith only [this, hQ_le_At]
        calc (k : ℝ) * r ^ (k - 1) * (1 + s) ^ (-(k : ℝ) / 2 - 1) * |1 + Q s|
            ≤ ((k : ℝ) / (1 + s)) * (1 + A_t) := mul_le_mul hfs_d_le h1q (abs_nonneg _) (by positivity)
          _ = _ := by ring
      have hb : |2 * r * fs * deriv Q s| ≤ 16384 * M * B / (1 + s) := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        have hr_le : r ≤ 1 + s := by dsimp [s]; nlinarith only [sq_nonneg (r - 1)]
        have h2rfs : 2 * r * fs ≤ 2 * (1 + s) := by
          calc 2 * r * fs ≤ 2 * (1 + s) * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hr_le two_pos.le) hfs_le1 hfs_nn (by positivity)
            _ = 2 * (1 + s) := mul_one _
        calc 2 * r * fs * |deriv Q s|
            ≤ (2 * (1 + s)) * (8192 * M * B / (1 + s) ^ 3) := mul_le_mul h2rfs hQd_bd1 (abs_nonneg _) (by positivity)
          _ = 16384 * M * B / (1 + s) ^ 2 := by field_simp [h1s_pos.ne']; ring
          _ ≤ 16384 * M * B / (1 + s) := div_le_div_of_nonneg_left (by positivity) h1s_pos h1s_sq_ge
      have hsum : (k : ℝ) * (1 + A_t) + 16384 * M * B ≤ K_tail := by
        have h1' : (k : ℝ) * (1 + A_t) ≤ ((k : ℝ) + A_t + 1) ^ 2 := by
          have := mul_le_mul (show (k : ℝ) ≤ (k : ℝ) + A_t + 1 by linarith only [hAt_nn])
            (show 1 + A_t ≤ (k : ℝ) + A_t + 1 by linarith only [hk_r]) (by positivity) (by positivity)
          rwa [← sq] at this
        dsimp only [K_tail]; linarith only [h1', hk_r]
      exact (add_le_add ha hb).trans (by rw [← add_div]; exact div_le_div_of_nonneg_right hsum h1s_pos.le)
    have ht2 : |((k : ℝ) - a r) * f r / r| ≤ K_tail / (1 + s) := by
      rw [hka_eq, abs_div, abs_of_pos h1s_pos, abs_mul]
      have hsP : |s * P s| ≤ A_t := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
        have hs_le : s ≤ (1 + s) ^ 4 := (show s ≤ 1 + s by linarith only []).trans h1s4_ge
        calc s * |P s| ≤ (1 + s) ^ 4 * (A_t / (1 + s) ^ 4) := mul_le_mul hs_le hP_bd1 (abs_nonneg _) (by positivity)
          _ = A_t := mul_div_cancel₀ _ (by positivity)
      have hka_n : |(k : ℝ) - s * P s| ≤ (k : ℝ) + A_t := by
        have := abs_sub (k : ℝ) (s * P s); rw [abs_of_pos (by linarith only [hk_r] : 0 < (k : ℝ))] at this; linarith only [this, hsP]
      have hfr_r : |f r / r| ≤ 1 + A_t := by
        rw [show f r / r = (fs / r) * (1 + Q s) by dsimp [f, fs, s]; ring, abs_mul, abs_of_nonneg (by positivity)]
        have hdiv1 : fs / r ≤ 1 := (div_le_one hr).mpr hfs_le_r
        have h1q : |1 + Q s| ≤ 1 + A_t := by have := abs_add_le (1 : ℝ) (Q s); rw [abs_one] at this; linarith only [this, hQ_le_At]
        exact (mul_le_mul hdiv1 h1q (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      have hprod : ((k : ℝ) + A_t) * (1 + A_t) ≤ K_tail := by
        have h1' : ((k : ℝ) + A_t) * (1 + A_t) ≤ ((k : ℝ) + A_t + 1) ^ 2 := by
          have := mul_le_mul (show (k : ℝ) + A_t ≤ (k : ℝ) + A_t + 1 by linarith only [])
            (show 1 + A_t ≤ (k : ℝ) + A_t + 1 by linarith only [hk_r]) (by positivity) (by positivity)
          rwa [← sq] at this
        have hmb : 0 ≤ M * B := mul_nonneg (by linarith only [hM]) hB
        dsimp only [K_tail]; linarith only [h1', hmb, hk_r, sq_nonneg ((k : ℝ) + A_t + 1)]
      exact div_le_div_of_nonneg_right ((mul_le_mul hka_n hfr_r (abs_nonneg _) (by positivity)).trans hprod) h1s_pos.le
    have ht3 : |deriv a r / r| ≤ K_tail / (1 + s) := by
      rw [hda_eq]; refine (abs_add_le _ _).trans ?_
      have ha : |2 * ((k : ℝ) + P s) / (1 + s) ^ 2| ≤ 2 * ((k : ℝ) + A_t) / (1 + s) := by
        rw [abs_div, abs_of_pos (pow_pos h1s_pos 2), abs_mul, abs_of_pos two_pos]
        have hkp : |(k : ℝ) + P s| ≤ (k : ℝ) + A_t := by
          have := abs_add_le (k : ℝ) (P s); rw [abs_of_pos (by linarith only [hk_r] : 0 < (k : ℝ))] at this; linarith only [this, hP_le_At]
        calc 2 * |(k : ℝ) + P s| / (1 + s) ^ 2
            ≤ 2 * ((k : ℝ) + A_t) / (1 + s) ^ 2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hkp two_pos.le) (by positivity)
          _ ≤ 2 * ((k : ℝ) + A_t) / (1 + s) := div_le_div_of_nonneg_left (by positivity) h1s_pos h1s_sq_ge
      have hb : |2 * s * deriv P s / (1 + s)| ≤ 16384 * M * B / (1 + s) := by
        rw [abs_div, abs_of_pos h1s_pos, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * s)]
        have h2s : 2 * s / (1 + s) ≤ 2 := by rw [div_le_iff₀ h1s_pos]; dsimp [s]; linarith only []
        calc 2 * s * |deriv P s| / (1 + s) = (2 * s / (1 + s)) * |deriv P s| := by ring
          _ ≤ 2 * (8192 * M * B / (1 + s) ^ 3) := mul_le_mul h2s hPd_bd1 (abs_nonneg _) two_pos.le
          _ = 16384 * M * B / (1 + s) ^ 3 := by ring
          _ ≤ 16384 * M * B / (1 + s) := div_le_div_of_nonneg_left (by positivity) h1s_pos h1s_cube_ge
      have hsum : 2 * ((k : ℝ) + A_t) + 16384 * M * B ≤ K_tail := by
        have h1' : 2 * ((k : ℝ) + A_t) ≤ ((k : ℝ) + A_t + 1) ^ 2 + 2 * (k : ℝ) := by
          have : 2 * A_t ≤ ((k : ℝ) + A_t + 1) ^ 2 := by
            have := mul_le_mul (show 2 ≤ 2 + 2 * A_t by linarith only [hAt_nn])
              (show (0 : ℝ) ≤ 0 from le_rfl) le_rfl (by positivity)
            nlinarith only [sq_nonneg (A_t), hk_r, hAt_nn]
          linarith only [this]
        dsimp only [K_tail]; linarith only [h1']
      exact (add_le_add ha hb).trans (by rw [← add_div]; exact div_le_div_of_nonneg_right hsum h1s_pos.le)
    have ht4 : |wPot (f r)| ≤ K_tail / (1 + s) := by
      unfold wPot; rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
      have hfs_sq_diff : 1 - fs ^ 2 ≤ (k : ℝ) / (1 + s) := by
        rw [hfs_sq, show s / (1 + s) = 1 - 1 / (1 + s) by field_simp [h1s_pos.ne']; ring]
        simpa [div_eq_mul_inv] using one_sub_pow_le_mul (by positivity : 0 ≤ 1 / (1 + s)) (div_le_one_of_le₀ h1s_ge1 h1s_pos.le) k
      have hfs_sq_le1 : fs ^ 2 ≤ 1 := by
        have := mul_le_mul hfs_le1 hfs_le1 hfs_nn zero_le_one
        rwa [← sq, one_mul] at this
      have hfs_sq_nn : 0 ≤ 1 - fs ^ 2 := by linarith only [hfs_sq_le1]
      have hrew : 1 - f r ^ 2 = (1 - fs ^ 2) - fs ^ 2 * (2 * Q s + Q s ^ 2) := by dsimp [f]; ring
      rw [hrew]
      have htri := abs_sub (1 - fs ^ 2) (fs ^ 2 * (2 * Q s + Q s ^ 2))
      rw [abs_of_nonneg hfs_sq_nn, abs_mul, abs_of_nonneg (sq_nonneg fs)] at htri
      have hq_term : fs ^ 2 * |2 * Q s + Q s ^ 2| ≤ (2 + A_t) * A_t / (1 + s) := by
        have h1' : |2 * Q s + Q s ^ 2| ≤ (2 + A_t) * |Q s| := by
          rw [show 2 * Q s + Q s ^ 2 = (2 + Q s) * Q s by ring, abs_mul]
          have : |2 + Q s| ≤ 2 + A_t := by have := abs_add_le (2 : ℝ) (Q s); rw [show |(2 : ℝ)| = 2 by norm_num] at this; linarith only [this, hQ_le_At]
          exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
        calc fs ^ 2 * |2 * Q s + Q s ^ 2| ≤ 1 * ((2 + A_t) * |Q s|) := mul_le_mul hfs_sq_le1 h1' (abs_nonneg _) zero_le_one
          _ ≤ (2 + A_t) * (A_t / (1 + s)) := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hQ_le_1s (by positivity)
          _ = _ := by ring
      have hsum : ((k : ℝ) + (2 + A_t) * A_t) / 2 ≤ K_tail := by
        have h1' : (2 + A_t) * A_t ≤ ((k : ℝ) + A_t + 1) ^ 2 := by
          have := mul_le_mul (show 2 + A_t ≤ (k : ℝ) + A_t + 1 by linarith only [hk_r])
            (show A_t ≤ (k : ℝ) + A_t + 1 by linarith only [hk_r]) hAt_nn (by positivity)
          rwa [← sq] at this
        have hmb : 0 ≤ M * B := mul_nonneg (by linarith only [hM]) hB
        dsimp only [K_tail]; linarith only [h1', hmb, hk_r, sq_nonneg ((k : ℝ) + A_t + 1)]
      calc |1 - fs ^ 2 - fs ^ 2 * (2 * Q s + Q s ^ 2)| / 2
          ≤ ((k : ℝ) / (1 + s) + (2 + A_t) * A_t / (1 + s)) / 2 :=
            div_le_div_of_nonneg_right (by linarith only [htri, hfs_sq_diff, hq_term]) two_pos.le
        _ = (((k : ℝ) + (2 + A_t) * A_t) / 2) / (1 + s) := by ring
        _ ≤ K_tail / (1 + s) := div_le_div_of_nonneg_right hsum h1s_pos.le
    have hsq_le : ∀ x : ℝ, |x| ≤ K_tail / (1 + s) → x ^ 2 ≤ K_tail ^ 2 / (1 + s) ^ 2 := fun x hx => by
      have := mul_le_mul hx hx (abs_nonneg _) (le_trans (abs_nonneg _) hx)
      rw [← sq, ← sq, sq_abs, div_pow] at this; exact this
    have hs1 := hsq_le _ ht1
    have hs2 : ((k : ℝ) - a r) ^ 2 * f r ^ 2 / r ^ 2 ≤ K_tail ^ 2 / (1 + s) ^ 2 := by
      have heq : ((k : ℝ) - a r) ^ 2 * f r ^ 2 / r ^ 2 = (((k : ℝ) - a r) * f r / r) ^ 2 := by ring
      rw [heq]; exact hsq_le _ ht2
    have hs3 := hsq_le _ ht3
    have hs4 := mul_le_mul_of_nonneg_left (hsq_le _ ht4) hell.le
    have hC_tail_le : C_tail ≤ max C_loc C_tail := le_max_right _ _
    have hsum_t : deriv f r ^ 2 + ((k : ℝ) - a r) ^ 2 * f r ^ 2 / r ^ 2 + (deriv a r / r) ^ 2 + ell * wPot (f r) ^ 2 ≤
        (3 + ell) * (K_tail ^ 2 / (1 + s) ^ 2) := by linarith only [hs1, hs2, hs3, hs4]
    calc r * (deriv f r ^ 2 + ((k : ℝ) - a r) ^ 2 * f r ^ 2 / r ^ 2 + (deriv a r / r) ^ 2 + ell * wPot (f r) ^ 2)
        ≤ r * ((3 + ell) * (K_tail ^ 2 / (1 + s) ^ 2)) := mul_le_mul_of_nonneg_left hsum_t hr.le
      _ = C_tail * (r / (1 + s) ^ 2) := by dsimp [C_tail]; ring
      _ ≤ max C_loc C_tail * (r / (1 + s) ^ 2) := mul_le_mul_of_nonneg_right hC_tail_le (by positivity)

private lemma radFieldOf_dens_integrable {ell : ℝ} (hell : 0 < ell) {k : ℕ} (hk : 0 < k)
    {q p : ℝ → ℝ} (hq_c : Continuous q) (hp_c : Continuous p)
    {M B L ε : ℝ} (hM : 1 ≤ M) (hB : 0 ≤ B) (hL : 0 ≤ L) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hq_supp : ∀ t : ℝ, M < |t| → q t = 0) (hp_supp : ∀ t : ℝ, M < |t| → p t = 0)
    (hq_bd : ∀ t : ℝ, |q t| ≤ B) (hp_bd : ∀ t : ℝ, |p t| ≤ B)
    (hq_lip : ∀ x y : ℝ, |q x - q y| ≤ L * |x - y|)
    (hp_lip : ∀ x y : ℝ, |p x - p y| ≤ L * |x - y|) :
    let U := radFieldOf k (gConv ε q) (gConv ε p)
    Integrable (dens ell U) volume := by
  intro U
  obtain ⟨C, hC, hbd⟩ := radFieldOf_dens_uniform_bound hell hk hq_c hp_c hM hB hL hq_supp hp_supp hq_bd hp_bd hq_lip hp_lip
  have hQ_cd := gConv_contDiff_top hq_c (by linarith) hε0 hq_supp
  have hP_cd := gConv_contDiff_top hp_c (by linarith) hε0 hp_supp
  have hok := radFieldOf_ok k hQ_cd hP_cd
  have hcont : Continuous (dens ell U) := by
    have hdx_c : Continuous (fun z => deriv (fun t : ℝ => U.1 (z + (t : ℂ))) 0) := by
      rw [show (fun z => deriv (fun t : ℝ => U.1 (z + (t : ℂ))) 0) = fun z => fderiv ℝ U.1 z 1 from
        funext fun z => by simpa using deriv_line_eq_fderiv (hok.1.differentiable (by simp)) z 1]
      exact (hok.1.continuous_fderiv (by simp)).clm_apply continuous_const
    have hdy_c : Continuous (fun z => deriv (fun t : ℝ => U.1 (z + Complex.I * (t : ℂ))) 0) := by
      rw [show (fun z => deriv (fun t : ℝ => U.1 (z + Complex.I * (t : ℂ))) 0) = fun z => fderiv ℝ U.1 z Complex.I from
        funext fun z => deriv_line_eq_fderiv (hok.1.differentiable (by simp)) z Complex.I]
      exact (hok.1.continuous_fderiv (by simp)).clm_apply continuous_const
    have hX : Continuous (covX U) := hdx_c.sub ((continuous_const.mul (Complex.continuous_ofReal.comp hok.2.1.continuous)).mul hok.1.continuous)
    have hY : Continuous (covY U) := hdy_c.sub ((continuous_const.mul (Complex.continuous_ofReal.comp hok.2.2.continuous)).mul hok.1.continuous)
    unfold dens
    exact (((((continuous_norm.comp hX).pow 2).add ((continuous_norm.comp hY).pow 2)).add
      ((magB_continuous (ok_to_okS hok)).pow 2)).add ((continuous_const.mul ((continuous_const.sub ((continuous_norm.comp hok.1.continuous).pow 2)).pow 2)).div_const 4)).div_const 2
  refine polar_integrable_of_radial_bound hcont.aestronglyMeasurable
    (g := fun r => (C / 2) / (1 + r ^ 2) ^ 2)
    (continuous_const.div ((continuous_const.add (continuous_id.pow 2)).pow 2)
      (fun r => pow_ne_zero 2 (show (1 : ℝ) + r ^ 2 ≠ 0 by positivity))).measurable
    (integrableOn_r_div_one_add_sq_sq' (div_nonneg hC two_pos.le)) ?_
  intro z
  by_cases hz : z = 0
  · subst hz
    have ht : Tendsto (fun n : ℕ => ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp h1
    have hnz : ∀ n : ℕ, ‖dens ell U ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)‖ ≤ (C / 2) / (1 + ‖((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)‖ ^ 2) ^ 2 := fun n => by
      set zn : ℂ := ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)
      have hne : zn ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      have hr : 0 < ‖zn‖ := norm_pos_iff.mpr hne
      have hz_eq : zn = (‖zn‖ : ℂ) * Complex.exp (Complex.I * (Complex.arg zn : ℂ)) := by
        simpa [mul_comm] using (Complex.norm_mul_exp_arg_mul_I zn).symm
      have hdeq := radFieldOf_dens_eq (ell := ell) hk hQ_cd hP_cd hr (Complex.arg zn)
      rw [← hz_eq] at hdeq
      have hb := hbd hε0 hε1 ‖zn‖ hr
      rw [Real.norm_of_nonneg (dens_nonneg hell.le U _)]
      have h1 : ‖zn‖ * dens ell U zn ≤ C * (‖zn‖ / (1 + ‖zn‖ ^ 2) ^ 2) / 2 := by
        rw [hdeq]; have := (le_abs_self _).trans hb; linarith
      calc dens ell U zn = ‖zn‖ * dens ell U zn / ‖zn‖ := by field_simp [hr.ne']
        _ ≤ C * (‖zn‖ / (1 + ‖zn‖ ^ 2) ^ 2) / 2 / ‖zn‖ := div_le_div_of_nonneg_right h1 hr.le
        _ = (C / 2) / (1 + ‖zn‖ ^ 2) ^ 2 := by field_simp [hr.ne']
    exact le_of_tendsto_of_tendsto
      ((continuous_norm.comp hcont).continuousAt.tendsto.comp ht)
      ((continuous_const.div ((continuous_const.add (continuous_norm.pow 2)).pow 2)
        (fun w => pow_ne_zero 2 (show (1 : ℝ) + ‖w‖ ^ 2 ≠ 0 by positivity))).continuousAt.tendsto.comp ht)
      (Eventually.of_forall hnz)
  · have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hz_eq : z = (‖z‖ : ℂ) * Complex.exp (Complex.I * (Complex.arg z : ℂ)) := by
      simpa [mul_comm] using (Complex.norm_mul_exp_arg_mul_I z).symm
    have hdeq := radFieldOf_dens_eq (ell := ell) hk hQ_cd hP_cd hr (Complex.arg z)
    rw [← hz_eq] at hdeq
    have hb := hbd hε0 hε1 ‖z‖ hr
    have hnn := dens_nonneg hell.le U z
    rw [Real.norm_of_nonneg hnn]
    have h1 : ‖z‖ * dens ell U z ≤ C * (‖z‖ / (1 + ‖z‖ ^ 2) ^ 2) / 2 := by
      rw [hdeq]; have := (le_abs_self _).trans hb; linarith
    have := div_le_div_of_nonneg_right h1 hr.le
    calc dens ell U z = ‖z‖ * dens ell U z / ‖z‖ := by field_simp [hr.ne']
      _ ≤ C * (‖z‖ / (1 + ‖z‖ ^ 2) ^ 2) / 2 / ‖z‖ := this
      _ = (C / 2) / (1 + ‖z‖ ^ 2) ^ 2 := by field_simp [hr.ne']

private lemma continuousAt_deriv_trunc_gt {U : Field} (hok : ok U) {z : ℂ}
    (hgt : 1 < ‖U.1 z‖) (d : ℂ) :
    ContinuousAt (fun w : ℂ => deriv (fun t : ℝ => trunc U (w + d * (t : ℂ))) 0) z := by
  have hO : IsOpen {w : ℂ | 1 < ‖U.1 w‖} := isOpen_lt continuous_const (continuous_norm.comp hok.1.continuous)
  have hU1 : ContDiff ℝ 1 U.1 := hok.1.of_le (by simp)
  let ψ : ℂ → ℂ := fun w => (‖U.1 w‖)⁻¹ • U.1 w
  have hψ_at_all : ∀ w ∈ {w : ℂ | 1 < ‖U.1 w‖}, ContDiffAt ℝ 1 ψ w := fun w hw => by
    have hw' : 1 < ‖U.1 w‖ := hw
    have hre : ContDiff ℝ 1 (fun x : ℂ => (U.1 x).re) := Complex.reCLM.contDiff.comp hU1
    have him : ContDiff ℝ 1 (fun x : ℂ => (U.1 x).im) := Complex.imCLM.contDiff.comp hU1
    have hsq_cd : ContDiff ℝ 1 (fun x : ℂ => (U.1 x).re ^ 2 + (U.1 x).im ^ 2) := (hre.pow 2).add (him.pow 2)
    have hne : (U.1 w).re ^ 2 + (U.1 w).im ^ 2 ≠ 0 := by
      rw [sq, sq, ← Complex.normSq_apply, ← Complex.sq_norm]
      exact pow_ne_zero 2 (lt_trans one_pos hw').ne'
    have hnm_eq : (fun x : ℂ => ‖U.1 x‖) = fun x : ℂ => Real.sqrt ((U.1 x).re ^ 2 + (U.1 x).im ^ 2) :=
      funext fun x => by rw [sq, sq, ← Complex.normSq_apply, ← Complex.sq_norm, Real.sqrt_sq (norm_nonneg _)]
    have hnm : ContDiffAt ℝ 1 (fun x : ℂ => ‖U.1 x‖) w := by
      rw [hnm_eq]; exact (Real.contDiffAt_sqrt hne).comp w hsq_cd.contDiffAt
    exact (hnm.inv (lt_trans one_pos hw').ne').smul hU1.contDiffAt
  have hψ_fderiv_c : ContinuousAt (fun w : ℂ => fderiv ℝ ψ w d) z :=
    ((hψ_at_all z hgt).continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
  have hev : (fun w : ℂ => deriv (fun t : ℝ => trunc U (w + d * (t : ℂ))) 0) =ᶠ[nhds z]
      fun w => fderiv ℝ ψ w d := by
    filter_upwards [hO.mem_nhds hgt] with w hw
    have hev_t : (fun t : ℝ => trunc U (w + d * (t : ℂ))) =ᶠ[nhds 0] fun t => ψ (w + d * (t : ℂ)) := by
      have hc : Continuous (fun t : ℝ => ‖U.1 (w + d * (t : ℂ))‖) :=
        continuous_norm.comp (hok.1.continuous.comp (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)))
      filter_upwards [(isOpen_lt continuous_const hc).mem_nhds (by simpa using hw)] with t ht
      unfold trunc; rw [ite_eq_right (not_le_of_gt ht)]; dsimp only [ψ]
      rw [Complex.real_smul, Complex.ofReal_inv, inv_mul_eq_div]
    rw [hev_t.deriv_eq]
    have hψ_at : DifferentiableAt ℝ ψ w := (hψ_at_all w hw).differentiableAt (by norm_num)
    have hln : HasDerivAt (fun t : ℝ => w + d * (t : ℂ)) d 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul d).const_add w
    have hcomp : HasDerivAt (fun t : ℝ => ψ (w + d * (t : ℂ))) (fderiv ℝ ψ w d) 0 := by
      have hf : HasFDerivAt ψ (fderiv ℝ ψ w) (w + d * ((0 : ℝ) : ℂ)) := by simpa using hψ_at.hasFDerivAt
      simpa [Function.comp_def] using hf.comp_hasDerivAt (0 : ℝ) hln
    exact hcomp.deriv
  exact hψ_fderiv_c.congr hev.symm

lemma radFieldOf_integrable_and_deg {ell : ℝ} (hell : 0 < ell) {k : ℕ} (hk : 0 < k)
    {q p : ℝ → ℝ} (hq_c : Continuous q) (hp_c : Continuous p)
    {M B L ε : ℝ} (hM : 1 ≤ M) (hB : 0 ≤ B) (hL : 0 ≤ L) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hq_supp : ∀ t : ℝ, M < |t| → q t = 0) (hp_supp : ∀ t : ℝ, M < |t| → p t = 0)
    (hq_bd : ∀ t : ℝ, |q t| ≤ B) (hp_bd : ∀ t : ℝ, |p t| ≤ B)
    (hq_lip : ∀ x y : ℝ, |q x - q y| ≤ L * |x - y|)
    (hp_lip : ∀ x y : ℝ, |p x - p y| ≤ L * |x - y|) :
    let U := radFieldOf k (gConv ε q) (gConv ε p)
    Integrable (dens ell U) volume ∧ Integrable (degreeDensity U) volume ∧ deg U = (k : ℝ) := by
  intro U
  have hden := radFieldOf_dens_integrable hell hk hq_c hp_c hM hB hL hε0 hε1 hq_supp hp_supp hq_bd hp_bd hq_lip hp_lip
  have hden1 := radFieldOf_dens_integrable one_pos hk hq_c hp_c hM hB hL hε0 hε1 hq_supp hp_supp hq_bd hp_bd hq_lip hp_lip
  have hQ_cd := gConv_contDiff_top hq_c (by linarith) hε0 hq_supp
  have hP_cd := gConv_contDiff_top hp_c (by linarith) hε0 hp_supp
  have hok := radFieldOf_ok k hQ_cd hP_cd
  have hnull : volume {z : ℂ | ‖U.1 z‖ = 1} = 0 := volume_norm_eq_one_radFieldOf hk hq_c (by linarith) hε0 hq_supp
  let S : Set ℂ := {z : ℂ | ‖U.1 z‖ ≠ 1}
  have hS_open : IsOpen S := isOpen_ne.preimage (continuous_norm.comp hok.1.continuous)
  have hdd_cont : ContinuousOn (degreeDensity U) S := by
    intro z hz
    have hdir_c : ∀ (d : ℂ), ContinuousAt (fun w : ℂ => deriv (fun t : ℝ => trunc U (w + d * (t : ℂ))) 0) z := fun d => by
      rcases lt_or_gt_of_ne hz with hlt | hgt
      · have hO : IsOpen {w : ℂ | ‖U.1 w‖ < 1} := isOpen_Iio.preimage (continuous_norm.comp hok.1.continuous)
        have hev : (fun w : ℂ => deriv (fun t : ℝ => trunc U (w + d * (t : ℂ))) 0) =ᶠ[nhds z]
            fun w => fderiv ℝ U.1 w d := by
          filter_upwards [hO.mem_nhds hlt] with w hw
          have hev_t : (fun t : ℝ => trunc U (w + d * (t : ℂ))) =ᶠ[nhds 0] fun t => U.1 (w + d * (t : ℂ)) := by
            have hc : Continuous (fun t : ℝ => ‖U.1 (w + d * (t : ℂ))‖) :=
              continuous_norm.comp (hok.1.continuous.comp (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)))
            filter_upwards [(isOpen_Iio.preimage hc).mem_nhds (by simpa using hw)] with t ht
            unfold trunc; exact ite_eq_left (le_of_lt ht)
          rw [hev_t.deriv_eq, deriv_line_eq_fderiv (hok.1.differentiable (by simp)) w d]
        exact ((hok.1.continuous_fderiv (by simp)).clm_apply continuous_const).continuousAt.congr hev.symm
      · exact continuousAt_deriv_trunc_gt hok hgt d
    have htr_c : ContinuousAt (trunc U) z := by
      have hc : (trunc U) = fun w => (min 1 ‖U.1 w‖ / ‖U.1 w‖ : ℝ) • U.1 w := by
        funext w; unfold trunc; split_ifs with h
        · by_cases hw0 : ‖U.1 w‖ = 0
          · have : U.1 w = 0 := norm_eq_zero.mp hw0; simp [this]
          · rw [min_eq_right h, div_self hw0, one_smul]
        · rw [min_eq_left (le_of_not_ge h), Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, one_div, inv_mul_eq_div]
      by_cases hz0 : ‖U.1 z‖ < 1
      · have hO : IsOpen {w : ℂ | ‖U.1 w‖ < 1} := isOpen_Iio.preimage (continuous_norm.comp hok.1.continuous)
        exact hok.1.continuous.continuousAt.congr (by filter_upwards [hO.mem_nhds hz0] with w hw; unfold trunc; exact (ite_eq_left hw.le).symm)
      · have hz1 : 1 < ‖U.1 z‖ := lt_of_le_of_ne (le_of_not_gt hz0) (Ne.symm hz)
        have hO : IsOpen {w : ℂ | 1 < ‖U.1 w‖} := isOpen_lt continuous_const (continuous_norm.comp hok.1.continuous)
        have hnorm_ne : (‖U.1 z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (lt_trans one_pos hz1).ne'
        have hdiv_c : ContinuousAt (fun w : ℂ => U.1 w / (‖U.1 w‖ : ℂ)) z :=
          hok.1.continuous.continuousAt.div
            (Complex.continuous_ofReal.continuousAt.comp (continuous_norm.continuousAt.comp hok.1.continuous.continuousAt)) hnorm_ne
        exact hdiv_c.congr (by
          filter_upwards [hO.mem_nhds hz1] with w hw
          unfold trunc; exact (ite_eq_right (not_le_of_gt hw)).symm)
    have hdxT_c : ContinuousAt (dxT U) z := by
      have h1 : ContinuousAt (fun w : ℂ => deriv (fun t : ℝ => trunc U (w + (t : ℂ))) 0) z := by
        simpa using hdir_c 1
      exact h1.sub ((continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp hok.2.1.continuous.continuousAt)).mul htr_c)
    have hdyT_c : ContinuousAt (dyT U) z :=
      (hdir_c Complex.I).sub ((continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp hok.2.2.continuous.continuousAt)).mul htr_c)
    have hdd_at : ContinuousAt (degreeDensity U) z := by
      unfold degreeDensity
      exact (((magB_continuous (ok_to_okS hok)).continuousAt.mul (continuousAt_const.sub ((continuous_norm.continuousAt.comp htr_c).pow 2))).add
        (continuousAt_const.mul (Complex.continuous_im.continuousAt.comp ((Complex.continuous_conj.continuousAt.comp hdxT_c).mul hdyT_c)))).div_const _
    exact hdd_at.continuousWithinAt
  have hdd_meas : AEStronglyMeasurable (degreeDensity U) volume := by
    have hrest : volume.restrict S = volume := Measure.restrict_eq_self_of_ae_mem (by
      rw [ae_iff]; simpa [S] using hnull)
    rw [← hrest]; exact hdd_cont.aestronglyMeasurable hS_open.measurableSet
  have hdeg_int : Integrable (degreeDensity U) volume :=
    (hden1.div_const Real.pi).mono' hdd_meas (by
      filter_upwards [show ∀ᵐ z : ℂ, ‖U.1 z‖ ≠ 1 by rw [ae_iff]; simpa using hnull] with z hz
      rw [Real.norm_eq_abs]; exact abs_degreeDensity_le_of_ne_one hok hz)
  refine ⟨hden, hdeg_int, ?_⟩
  -- Compute `deg U = k` via `smooth_trunc_green_disc` on `R → ∞`!
  let Q := gConv ε q
  let P := gConv ε p
  let f : ℝ → ℝ := fun r => r ^ k * (1 + r ^ 2) ^ (-(k : ℝ) / 2) * (1 + Q (r ^ 2))
  let a : ℝ → ℝ := fun r => r ^ 2 * ((k : ℝ) + P (r ^ 2)) / (1 + r ^ 2)
  let Ideg : ℝ → ℝ := fun r => r * ∫ θ in (0 : ℝ)..(2 * Real.pi), degreeDensity U ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
  have hIdeg_int : IntegrableOn Ideg (Ioi 0) volume := by
    have hpol := polar_integrableOn_of_integrable hdeg_int
    change IntegrableOn (fun p : ℝ × ℝ => p.1 • degreeDensity U (Complex.polarCoord.symm p))
      (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) volume at hpol
    rw [IntegrableOn, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      ← Measure.prod_restrict] at hpol
    have hprod_int := hpol.integral_prod_left
    have hIdeg_eq : ∀ r : ℝ,
        (∫ θ in Ioo (-Real.pi) Real.pi, r • degreeDensity U (Complex.polarCoord.symm (r, θ))) = Ideg r := by
      intro r
      have hsym : ∀ θ : ℝ, Complex.polarCoord.symm (r, θ) = (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := fun θ => by
        change Complex.equivRealProdCLM.symm (r * Real.cos θ, r * Real.sin θ) = _
        apply Complex.ext <;> simp [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
      have h1 : (∫ θ in Ioo (-Real.pi) Real.pi, r • degreeDensity U (Complex.polarCoord.symm (r, θ))) =
          r * ∫ θ in Ioo (-Real.pi) Real.pi, degreeDensity U ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
        rw [smul_eq_mul, hsym θ]
      rw [h1]; dsimp only [Ideg]; congr 1
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
      have hper : Function.Periodic (fun θ : ℝ => degreeDensity U ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) (2 * Real.pi) := by
        intro θ; dsimp only
        have hexp : Complex.exp (Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ)) = Complex.exp (Complex.I * (θ : ℂ)) := by
          rw [show Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ) = Complex.I * (θ : ℂ) + 2 * Real.pi * Complex.I by push_cast; ring,
            Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
        rw [hexp]
      simpa [sub_eq_add_neg, add_comm, two_mul] using hper.intervalIntegral_add_eq (-Real.pi) 0
    exact hprod_int.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun r _ => hIdeg_eq r)
  have hdeg_lim : Tendsto (fun R : ℝ => ∫ r in (0 : ℝ)..R, Ideg r) atTop (nhds (deg U)) := by
    have heq_deg : deg U = ∫ r in Ioi (0 : ℝ), Ideg r := polar_integral_eq hdeg_int
    rw [heq_deg]
    have ht := tendsto_integral_filter_of_dominated_convergence (fun r => ‖Ideg r‖)
      (F := fun R r => (Ioc (0 : ℝ) R).indicator Ideg r) (f := Ideg)
      (μ := volume.restrict (Ioi 0)) (l := atTop)
      (Eventually.of_forall fun R => hIdeg_int.aestronglyMeasurable.indicator measurableSet_Ioc)
      (Eventually.of_forall fun R => Eventually.of_forall fun r => by
        by_cases h : r ∈ Ioc (0 : ℝ) R <;> simp [Set.indicator, h])
      hIdeg_int.norm
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_ge_atTop r] with R hR
          exact (Set.indicator_of_mem (show r ∈ Ioc 0 R from ⟨hr, hR⟩) _).symm)
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    rw [intervalIntegral.integral_of_le hR, MeasureTheory.setIntegral_indicator measurableSet_Ioc,
      inter_eq_self_of_subset_right Ioc_subset_Ioi_self]
  have hQ_lim : Tendsto (fun R : ℝ => Q (R ^ 2)) atTop (nhds 0) := by
    refine squeeze_zero_norm' (a := fun R => 2 * M * B * Real.exp (-(R ^ 2 - M) ^ 2 / 2)) ?_ ?_
    · filter_upwards [eventually_ge_atTop (Real.sqrt (M + 1))] with R hR
      have hs : M + 1 ≤ R ^ 2 := by have := Real.sq_sqrt (by linarith : 0 ≤ M + 1); nlinarith [Real.sqrt_nonneg (M + 1)]
      rw [Real.norm_eq_abs]; exact (gConv_tail_bounds hq_c (by linarith) hB hε0 hε1 hq_supp hq_bd hs).1
    · have h1 : Tendsto (fun R : ℝ => -(R ^ 2 - M) ^ 2 / 2) atTop atBot := by
        have hsub : Tendsto (fun R : ℝ => R ^ 2 - M) atTop atTop :=
          tendsto_atTop_add_const_right _ (-M) (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
        have hsq := (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hsub
        have hneg : Tendsto (fun R : ℝ => -((R ^ 2 - M) ^ 2 / 2)) atTop atBot :=
          tendsto_neg_atTop_atBot.comp (hsq.atTop_div_const two_pos)
        exact hneg.congr fun R => by ring
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (2 * M * B)
  have hP_lim : Tendsto (fun R : ℝ => P (R ^ 2)) atTop (nhds 0) := by
    refine squeeze_zero_norm' (a := fun R => 2 * M * B * Real.exp (-(R ^ 2 - M) ^ 2 / 2)) ?_ ?_
    · filter_upwards [eventually_ge_atTop (Real.sqrt (M + 1))] with R hR
      have hs : M + 1 ≤ R ^ 2 := by have := Real.sq_sqrt (by linarith : 0 ≤ M + 1); nlinarith [Real.sqrt_nonneg (M + 1)]
      rw [Real.norm_eq_abs]; exact (gConv_tail_bounds hp_c (by linarith) hB hε0 hε1 hp_supp hp_bd hs).1
    · have h1 : Tendsto (fun R : ℝ => -(R ^ 2 - M) ^ 2 / 2) atTop atBot := by
        have hsub : Tendsto (fun R : ℝ => R ^ 2 - M) atTop atTop :=
          tendsto_atTop_add_const_right _ (-M) (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
        have hsq := (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hsub
        have hneg : Tendsto (fun R : ℝ => -((R ^ 2 - M) ^ 2 / 2)) atTop atBot :=
          tendsto_neg_atTop_atBot.comp (hsq.atTop_div_const two_pos)
        exact hneg.congr fun R => by ring
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (2 * M * B)
  have hfrac_lim : Tendsto (fun R : ℝ => R ^ 2 / (1 + R ^ 2)) atTop (nhds 1) := by
    have heq : ∀ R : ℝ, R ^ 2 / (1 + R ^ 2) = 1 - (1 + R ^ 2)⁻¹ := fun R => by
      field_simp [show (1 + R ^ 2 : ℝ) ≠ 0 by positivity]; ring
    simp_rw [heq]
    have hinv : Tendsto (fun R : ℝ => (1 + R ^ 2)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
  have hf_lim : Tendsto f atTop (nhds 1) := by
    have hfs : Tendsto (fun R : ℝ => R ^ k * (1 + R ^ 2) ^ (-(k : ℝ) / 2)) atTop (nhds 1) := by
      have heq : ∀ᶠ R : ℝ in atTop, R ^ k * (1 + R ^ 2) ^ (-(k : ℝ) / 2) = Real.sqrt ((R ^ 2 / (1 + R ^ 2)) ^ k) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
        rw [← Real.sqrt_sq (by positivity : 0 ≤ R ^ k * (1 + R ^ 2) ^ (-(k : ℝ) / 2))]
        congr 1
        rw [mul_pow, show ((1 + R ^ 2) ^ (-(k : ℝ) / 2)) ^ 2 = (1 + R ^ 2) ^ (-(k : ℝ)) by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring,
          Real.rpow_neg (by positivity), Real.rpow_natCast, div_pow, show (R ^ k) ^ 2 = (R ^ 2) ^ k by ring,
          div_eq_mul_inv]
      have hpow1 : Tendsto (fun R : ℝ => (R ^ 2 / (1 + R ^ 2)) ^ k) atTop (nhds 1) := by
        simpa using hfrac_lim.pow k
      have hsqrt1 : Tendsto (fun R : ℝ => Real.sqrt ((R ^ 2 / (1 + R ^ 2)) ^ k)) atTop (nhds 1) := by
        have := (Real.continuous_sqrt.tendsto 1).comp hpow1
        simpa [Function.comp_def] using this
      exact hsqrt1.congr' (heq.mono fun _ h => h.symm)
    simpa using hfs.mul ((tendsto_const_nhds (x := (1 : ℝ))).add hQ_lim)
  have ha_lim : Tendsto a atTop (nhds (k : ℝ)) := by
    have heq : a = fun R => (R ^ 2 / (1 + R ^ 2)) * ((k : ℝ) + P (R ^ 2)) := funext fun R => by dsimp [a]; ring
    rw [heq]; simpa using hfrac_lim.mul ((tendsto_const_nhds (x := (k : ℝ))).add hP_lim)
  have hgreen_lim : Tendsto (fun R : ℝ => ∫ r in (0 : ℝ)..R, Ideg r) atTop (nhds (k : ℝ)) := by
    have hev_eq : ∀ᶠ R : ℝ in atTop, ∫ r in (0 : ℝ)..R, Ideg r =
        (1 - min 1 (f R ^ 2)) * a R + min 1 (f R ^ 2) * (k : ℝ) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ), hf_lim.eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))] with R hR hfR
      have hne1 : ∃ z : ℂ, ‖U.1 z‖ ^ 2 ≠ 1 := ⟨0, by dsimp [U, radFieldOf]; rw [zero_pow hk.ne', zero_mul]; norm_num⟩
      have hcirc : ∀ θ : ℝ, (1 / 2 : ℝ) < ‖U.1 ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ := fun θ => by
        have hnm : ‖U.1 ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ = |f R| := by
          dsimp [U, radFieldOf, f]
          simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
            mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one,
            abs_of_pos (Real.rpow_pos_of_pos (by positivity : 0 < 1 + R ^ 2) _)]
          rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hR.le k),
            abs_of_pos (Real.rpow_pos_of_pos (by positivity : 0 < 1 + R ^ 2) _), mul_assoc]
        rw [hnm, abs_of_pos (by linarith [hfR])]; exact hfR
      have hgreen := smooth_trunc_green_disc (ok_to_okS hok) hne1 hR (by norm_num : (0 : ℝ) < 1 / 2) hcirc
      rw [hgreen]
      have hpt_eq : ∀ θ : ℝ,
          (let z := (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
           let ψ := U.1 z / (‖U.1 z‖ : ℂ)
           let dψ := deriv (fun t : ℝ => U.1 ((R : ℂ) * Complex.exp (Complex.I * (t : ℂ))) /
             (‖U.1 ((R : ℂ) * Complex.exp (Complex.I * (t : ℂ)))‖ : ℂ)) θ
           let Aτ := -U.2.1 z * Real.sin θ + U.2.2 z * Real.cos θ
           (1 - ‖trunc U z‖ ^ 2) * (R * Aτ) + ‖trunc U z‖ ^ 2 * (starRingEnd ℂ ψ * dψ).im) =
          (1 - min 1 (f R ^ 2)) * a R + min 1 (f R ^ 2) * (k : ℝ) := fun θ => by
        have hψ_fn : (fun t : ℝ => U.1 ((R : ℂ) * Complex.exp (Complex.I * (t : ℂ))) /
            (‖U.1 ((R : ℂ) * Complex.exp (Complex.I * (t : ℂ)))‖ : ℂ)) =
            fun t : ℝ => Complex.exp (Complex.I * ((k : ℂ) * (t : ℂ))) := funext fun t => by
          have hf_pos : 0 < f R := by linarith [hfR]
          dsimp [U, radFieldOf, f]
          have hnm : ‖((R : ℂ) * Complex.exp (Complex.I * (t : ℂ))) ^ k *
              ((((1 + ‖(R : ℂ) * Complex.exp (Complex.I * (t : ℂ))‖ ^ 2) ^ (-(k : ℝ) / 2) *
                (1 + Q (‖(R : ℂ) * Complex.exp (Complex.I * (t : ℂ))‖ ^ 2))) : ℝ) : ℂ)‖ = f R := by
            simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
              mul_comm Complex.I (t : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
            have hq_pos : 0 < 1 + Q (R ^ 2) := by
              by_contra hle; push Not at hle; dsimp [f] at hf_pos
              have : 0 ≤ R ^ k * (1 + R ^ 2) ^ (-(k : ℝ) / 2) := by positivity
              nlinarith only [hf_pos, hle, this]
            rw [abs_of_pos (Real.rpow_pos_of_pos (by positivity : 0 < 1 + R ^ 2) _), abs_of_pos hq_pos]
            dsimp [f]; ring
          rw [hnm, mul_pow, ← Complex.exp_nat_mul]
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
            mul_comm Complex.I (t : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
          have hfr_ne : (f R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hf_pos.ne'
          rw [mul_comm (t : ℂ) Complex.I, show ((R : ℂ) ^ k * Complex.exp ((k : ℕ) * (Complex.I * (t : ℂ)))) *
              ((((1 + R ^ 2) ^ (-(k : ℝ) / 2) * (1 + Q (R ^ 2))) : ℝ) : ℂ) =
              Complex.exp (Complex.I * ((k : ℂ) * (t : ℂ))) * (f R : ℂ) by dsimp [f]; push_cast; ring_nf]
          exact mul_div_cancel_right₀ _ hfr_ne
        have hdψ : (starRingEnd ℂ (Complex.exp (Complex.I * ((k : ℂ) * (θ : ℂ)))) *
            deriv (fun t : ℝ => Complex.exp (Complex.I * ((k : ℂ) * (t : ℂ)))) θ).im = (k : ℝ) := by
          have hd : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * ((k : ℂ) * (t : ℂ))))
              (Complex.I * (k : ℂ) * Complex.exp (Complex.I * ((k : ℂ) * (θ : ℂ)))) θ := by
            have h1 : HasDerivAt (fun t : ℝ => Complex.I * ((k : ℂ) * (t : ℂ))) (Complex.I * (k : ℂ)) θ := by
              simpa using ((hasDerivAt_id θ).ofReal_comp.const_mul (k : ℂ)).const_mul Complex.I
            exact (h1.cexp).congr_deriv (by ring)
          rw [hd.deriv, show starRingEnd ℂ (Complex.exp (Complex.I * ((k : ℂ) * (θ : ℂ)))) *
              (Complex.I * (k : ℂ) * Complex.exp (Complex.I * ((k : ℂ) * (θ : ℂ)))) =
              Complex.I * (k : ℂ) * (starRingEnd ℂ (Complex.exp (Complex.I * ((k : ℂ) * (θ : ℂ)))) *
                Complex.exp (Complex.I * ((k : ℂ) * (θ : ℂ)))) by ring,
            mul_comm (starRingEnd ℂ _), Complex.mul_conj',
            show ‖Complex.exp (Complex.I * ((k : ℂ) * (θ : ℂ)))‖ = 1 by
              rw [show Complex.I * ((k : ℂ) * (θ : ℂ)) = (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
                Complex.norm_exp_ofReal_mul_I]]
          simp [Complex.mul_im]
        have htr_sq : ‖trunc U ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 = min 1 (f R ^ 2) := by
          have hnm : ‖U.1 ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ = f R := by
            dsimp [U, radFieldOf, f]
            simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
              mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
            have hf_pos : 0 < f R := by linarith [hfR]
            have hq_pos : 0 < 1 + Q (R ^ 2) := by
              by_contra hle; push Not at hle; dsimp [f] at hf_pos
              have : 0 ≤ R ^ k * (1 + R ^ 2) ^ (-(k : ℝ) / 2) := by positivity
              nlinarith only [hf_pos, hle, this]
            rw [abs_of_pos (Real.rpow_pos_of_pos (by positivity : 0 < 1 + R ^ 2) _), abs_of_pos hq_pos]; ring
          have hf_pos : 0 < f R := by linarith [hfR]
          unfold trunc; rw [hnm]; split_ifs with h
          · have hsq1 : f R ^ 2 ≤ 1 := by
              rw [show (1 : ℝ) = 1 * 1 by norm_num, sq]
              exact mul_le_mul h h hf_pos.le zero_le_one
            rw [hnm]; exact (min_eq_right hsq1).symm
          · have h1f : 1 ≤ f R := le_of_not_ge h
            have hsq1 : 1 ≤ f R ^ 2 := by
              rw [show (1 : ℝ) = 1 * 1 by norm_num, sq]
              exact mul_le_mul h1f h1f zero_le_one hf_pos.le
            rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hf_pos.le, hnm,
              div_self hf_pos.ne', one_pow, min_eq_left hsq1]
        have hAτ : R * (-U.2.1 ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) * Real.sin θ +
            U.2.2 ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) * Real.cos θ) = a R := by
          set z := (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
          have hnz : ‖z‖ = R := by simp [z, Complex.norm_real, Real.norm_of_nonneg hR.le, mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I]
          have hzr : z.re = R * Real.cos θ := by simp [z, mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I, Complex.cos_ofReal_re]
          have hzi : z.im = R * Real.sin θ := by simp [z, mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I, Complex.sin_ofReal_re]
          dsimp [U, radFieldOf, a]; rw [hnz, hzr, hzi]
          have hcs := Real.cos_sq_add_sin_sq θ
          field_simp [show (1 + R ^ 2 : ℝ) ≠ 0 by positivity]
          rw [show Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 by linarith only [hcs]]; ring
        dsimp only
        rw [show U.1 ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) / (‖U.1 ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ : ℂ) =
          Complex.exp (Complex.I * ((k : ℂ) * (θ : ℂ))) from congrFun hψ_fn θ,
          hψ_fn, hdψ, htr_sq, hAτ]
      rw [intervalIntegral.integral_congr (fun θ _ => hpt_eq θ)]
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      field_simp [Real.pi_pos.ne']
    have hmin_lim : Tendsto (fun R : ℝ => min 1 (f R ^ 2)) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).min (hf_lim.pow 2)
    have hrhs : Tendsto (fun R : ℝ => (1 - min 1 (f R ^ 2)) * a R + min 1 (f R ^ 2) * (k : ℝ)) atTop (nhds (k : ℝ)) := by
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub hmin_lim).mul ha_lim).add (hmin_lim.mul tendsto_const_nhds)
    exact hrhs.congr' (hev_eq.mono fun _ h => h.symm)
  exact tendsto_nhds_unique hdeg_lim hgreen_lim

end GeoSmoothTypeOne

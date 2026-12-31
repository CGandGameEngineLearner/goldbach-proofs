import Conjectures.EdgePublic.GeoSmoothTypeOneRadialAttainment.SmoothTrunc

noncomputable section
namespace GeoSmoothTypeOne

open MeasureTheory Set Filter Topology Real Complex
open scoped BigOperators Classical ENNReal


/-- Integer quantization of the winding integral of a smooth `2π`-periodic unit-circle map:
    `(1 / 2π) * ∫_0^{2π} Im(conj ψ * ψ') ∈ ℤ`. -/
lemma winding_eq_int {ψ : ℝ → ℂ} (hψ_cd : ContDiff ℝ 1 ψ)
    (hψ_unit : ∀ θ : ℝ, ‖ψ θ‖ = 1) (hψ_per : ψ (2 * Real.pi) = ψ 0) :
    ∃ m : ℤ, ∫ θ in (0 : ℝ)..(2 * Real.pi), (starRingEnd ℂ (ψ θ) * deriv ψ θ).im = 2 * Real.pi * (m : ℝ) := by
  let ω : ℝ → ℝ := fun θ => (starRingEnd ℂ (ψ θ) * deriv ψ θ).im
  let φ : ℝ → ℝ := fun θ => ∫ t in (0 : ℝ)..θ, ω t
  have hω_cont : Continuous ω :=
    Complex.continuous_im.comp ((Complex.continuous_conj.comp hψ_cd.continuous).mul (hψ_cd.continuous_deriv le_rfl))
  have hφ_deriv : ∀ θ : ℝ, HasDerivAt φ (ω θ) θ := fun θ =>
    intervalIntegral.integral_hasDerivAt_right (hω_cont.intervalIntegrable _ _)
      (hω_cont.stronglyMeasurableAtFilter _ _) hω_cont.continuousAt
  have hre0 : ∀ θ : ℝ, (starRingEnd ℂ (ψ θ) * deriv ψ θ).re = 0 := by
    intro θ
    have hd : HasDerivAt (fun t : ℝ => (ψ t).re ^ 2 + (ψ t).im ^ 2) 0 θ := by
      have heq : (fun t : ℝ => (ψ t).re ^ 2 + (ψ t).im ^ 2) = fun _ => (1 : ℝ) :=
        funext fun t => by rw [sq, sq, ← Complex.normSq_apply, ← Complex.sq_norm, hψ_unit t, one_pow]
      rw [heq]; exact hasDerivAt_const θ 1
    have h1 := ((hasDerivAt_pow 2 (ψ θ).re).comp θ
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ (hψ_cd.differentiable one_ne_zero θ).hasDerivAt)).add
      ((hasDerivAt_pow 2 (ψ θ).im).comp θ
        (Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ (hψ_cd.differentiable one_ne_zero θ).hasDerivAt))
    have h0 := h1.unique hd
    simp only [Complex.reCLM_apply, Complex.imCLM_apply, Nat.cast_ofNat, Nat.add_one_sub_one,
      pow_one] at h0
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; linarith
  have hratio_const : ∀ θ : ℝ, ψ θ * Complex.exp (-Complex.I * (φ θ : ℂ)) = ψ 0 := by
    have hd : ∀ θ : ℝ, HasDerivAt (fun t : ℝ => ψ t * Complex.exp (-Complex.I * (φ t : ℂ))) 0 θ := by
      intro θ
      have h1 := (hψ_cd.differentiable one_ne_zero θ).hasDerivAt
      have h2 := ((hφ_deriv θ).ofReal_comp.const_mul (-Complex.I)).cexp
      refine (h1.mul h2).congr_deriv ?_
      have hval : deriv ψ θ = Complex.I * (ω θ : ℂ) * ψ θ := by
        have hmul : starRingEnd ℂ (ψ θ) * deriv ψ θ = Complex.I * (ω θ : ℂ) := by
          apply Complex.ext <;> simp [ω, hre0 θ]
        calc deriv ψ θ = (ψ θ * starRingEnd ℂ (ψ θ)) * deriv ψ θ := by
              rw [Complex.mul_conj', ← Complex.ofReal_pow, hψ_unit θ]; simp
          _ = ψ θ * (starRingEnd ℂ (ψ θ) * deriv ψ θ) := mul_assoc _ _ _
          _ = Complex.I * (ω θ : ℂ) * ψ θ := by rw [hmul]; ring
      rw [hval]; ring
    intro θ
    have hc := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) θ 0
    simpa [φ] using hc
  have hexp_one : Complex.exp (Complex.I * (φ (2 * Real.pi) : ℂ)) = 1 := by
    have h1 := hratio_const (2 * Real.pi); rw [hψ_per] at h1
    have hne : ψ 0 ≠ 0 := by intro h; have := hψ_unit 0; simp [h] at this
    have h2 : Complex.exp (-Complex.I * (φ (2 * Real.pi) : ℂ)) = 1 := mul_left_cancel₀ hne (by simpa using h1)
    have := congrArg (fun z => z * Complex.exp (Complex.I * (φ (2 * Real.pi) : ℂ))) h2
    simp only [← Complex.exp_add, one_mul] at this
    convert this.symm using 1; simp
  rw [show Complex.I * (φ (2 * Real.pi) : ℂ) = (φ (2 * Real.pi) : ℂ) * Complex.I by ring,
    Complex.exp_eq_one_iff] at hexp_one
  rcases hexp_one with ⟨m, hm⟩
  refine ⟨m, ?_⟩
  have hre_m : φ (2 * Real.pi) = 2 * Real.pi * (m : ℝ) := by
    have := congrArg Complex.im hm
    have hR_im : ((m : ℂ) * (2 * ↑Real.pi * Complex.I)).im = 2 * Real.pi * (m : ℝ) := by
      rw [show (m : ℂ) * (2 * ↑Real.pi * Complex.I) = ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      simp [Complex.mul_im]
    have hL_im : ((φ (2 * Real.pi) : ℂ) * Complex.I).im = φ (2 * Real.pi) := by
      simp [Complex.mul_im]
    linarith
  exact hre_m

private def circleDτ (U : Field) (R θ : ℝ) : ℂ :=
  let ptR := fun t : ℝ => (R : ℂ) * Complex.exp (Complex.I * (t : ℂ))
  deriv (fun t : ℝ => U.1 (ptR t)) θ -
    Complex.I * (R * (-U.2.1 (ptR θ) * Real.sin θ + U.2.2 (ptR θ) * Real.cos θ) : ℂ) * U.1 (ptR θ)

private lemma smTop_ne_zero : (WithTop.some (⊤ : WithTop ℕ) : WithTop ℕ∞) ≠ 0 :=
  WithTop.coe_ne_zero.mpr ENat.top_ne_zero

private lemma one_le_smTop : (1 : WithTop ℕ∞) ≤ WithTop.some (⊤ : WithTop ℕ) :=
  WithTop.coe_le_coe.mpr le_top

private lemma continuous_Dτ {U : Field} (hok : okS U) (R : ℝ) :
    Continuous (circleDτ U R) := by
  let ptR : ℝ → ℂ := fun t => (R : ℂ) * Complex.exp (Complex.I * (t : ℂ))
  have hpr : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) ptR :=
    (contDiff_const.mul (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff))).of_le le_top
  have h1 : Continuous (fun θ : ℝ => deriv (fun t : ℝ => U.1 (ptR t)) θ) :=
    (hok.1.comp hpr).continuous_deriv one_le_smTop
  have h2 : Continuous (fun θ : ℝ => (R : ℂ) * (-(U.2.1 (ptR θ) : ℂ) * (Real.sin θ : ℂ) +
      (U.2.2 (ptR θ) : ℂ) * (Real.cos θ : ℂ))) :=
    continuous_const.mul
      (((Complex.continuous_ofReal.comp (hok.2.1.continuous.comp hpr.continuous)).neg.mul
          (Complex.continuous_ofReal.comp Real.continuous_sin)).add
        ((Complex.continuous_ofReal.comp (hok.2.2.continuous.comp hpr.continuous)).mul
          (Complex.continuous_ofReal.comp Real.continuous_cos)))
  exact h1.sub ((continuous_const.mul h2).mul (hok.1.continuous.comp hpr.continuous))

private lemma circle_norm_diff_le {U : Field} (hok : okS U) (R a b : ℝ) (hab : a ≤ b) :
    |‖U.1 ((R : ℂ) * Complex.exp (Complex.I * (b : ℂ)))‖ -
     ‖U.1 ((R : ℂ) * Complex.exp (Complex.I * (a : ℂ)))‖| ≤
    ∫ u in a..b, ‖circleDτ U R u‖ := by
  let ptR := fun t : ℝ => (R : ℂ) * Complex.exp (Complex.I * (t : ℂ))
  let Dτ : ℝ → ℂ := circleDτ U R
  change |‖U.1 (ptR b)‖ - ‖U.1 (ptR a)‖| ≤ ∫ u in a..b, ‖Dτ u‖
  have hpr_cd : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) ptR :=
    (contDiff_const.mul (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff))).of_le le_top
  have hDτ_cont : Continuous Dτ := continuous_Dτ hok R
  have hη : ∀ η : ℝ, 0 < η →
      |Real.sqrt (‖U.1 (ptR b)‖ ^ 2 + η ^ 2) - Real.sqrt (‖U.1 (ptR a)‖ ^ 2 + η ^ 2)| ≤ ∫ u in a..b, ‖Dτ u‖ := by
    intro η hηp
    let g := fun u : ℝ => Real.sqrt (‖U.1 (ptR u)‖ ^ 2 + η ^ 2)
    have hgd : ∀ u : ℝ, HasDerivAt g ((starRingEnd ℂ (U.1 (ptR u)) * Dτ u).re / g u) u := by
      intro u
      have hU_u : HasDerivAt (fun t : ℝ => U.1 (ptR t)) (deriv (fun t : ℝ => U.1 (ptR t)) u) u :=
        ((hok.1.comp hpr_cd).differentiable smTop_ne_zero u).hasDerivAt
      have hre : HasDerivAt (fun t : ℝ => (U.1 (ptR t)).re) (deriv (fun t : ℝ => U.1 (ptR t)) u).re u :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hU_u
      have him : HasDerivAt (fun t : ℝ => (U.1 (ptR t)).im) (deriv (fun t : ℝ => U.1 (ptR t)) u).im u :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt u hU_u
      have hns_u : HasDerivAt (fun t : ℝ => ‖U.1 (ptR t)‖ ^ 2 + η ^ 2)
          (2 * (starRingEnd ℂ (U.1 (ptR u)) * deriv (fun t : ℝ => U.1 (ptR t)) u).re) u := by
        have heq : (fun t : ℝ => ‖U.1 (ptR t)‖ ^ 2 + η ^ 2) =
            fun t => (U.1 (ptR t)).re ^ 2 + (U.1 (ptR t)).im ^ 2 + η ^ 2 :=
          funext fun t => by rw [Complex.sq_norm, Complex.normSq_apply]; ring
        rw [heq]
        have h1 := (hasDerivAt_pow 2 (U.1 (ptR u)).re).comp u hre
        have h2 := (hasDerivAt_pow 2 (U.1 (ptR u)).im).comp u him
        exact ((h1.add h2).add_const (η ^ 2)).congr_deriv (by
          simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Nat.cast_ofNat,
            Nat.add_one_sub_one, pow_one]; ring)
      have hrt := hns_u.sqrt (by positivity)
      refine hrt.congr_deriv ?_
      have hA_re : (starRingEnd ℂ (U.1 (ptR u)) * Dτ u).re =
          (starRingEnd ℂ (U.1 (ptR u)) * deriv (fun t : ℝ => U.1 (ptR t)) u).re := by
        dsimp only [Dτ, circleDτ]
        have hsq_re : starRingEnd ℂ (U.1 (ptR u)) * U.1 (ptR u) = ((‖U.1 (ptR u)‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj', Complex.ofReal_pow]
        rw [mul_sub, Complex.sub_re]
        have hz : (starRingEnd ℂ (U.1 (ptR u)) *
            (Complex.I * ((R : ℂ) * (-(U.2.1 (ptR u) : ℂ) * (Real.sin u : ℂ) +
              (U.2.2 (ptR u) : ℂ) * (Real.cos u : ℂ))) * U.1 (ptR u))).re = 0 := by
          rw [show starRingEnd ℂ (U.1 (ptR u)) *
              (Complex.I * ((R : ℂ) * (-(U.2.1 (ptR u) : ℂ) * (Real.sin u : ℂ) +
                (U.2.2 (ptR u) : ℂ) * (Real.cos u : ℂ))) * U.1 (ptR u)) =
              Complex.I * ((R * (-U.2.1 (ptR u) * Real.sin u + U.2.2 (ptR u) * Real.cos u) : ℝ) : ℂ) *
                (starRingEnd ℂ (U.1 (ptR u)) * U.1 (ptR u)) by push_cast; ring, hsq_re]
          simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
            Complex.ofReal_im]; ring
        linarith
      rw [hA_re]; dsimp only [g]; field_simp [show Real.sqrt (‖U.1 (ptR u)‖ ^ 2 + η ^ 2) ≠ 0 by positivity]
    have hg_c : Continuous g :=
      Real.continuous_sqrt.comp (((continuous_norm.comp (hok.1.continuous.comp hpr_cd.continuous)).pow 2).add continuous_const)
    have hgc : Continuous (fun u => (starRingEnd ℂ (U.1 (ptR u)) * Dτ u).re / g u) :=
      (Complex.continuous_re.comp ((Complex.continuous_conj.comp (hok.1.continuous.comp hpr_cd.continuous)).mul hDτ_cont)).div
        hg_c fun u => (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hgd u) (hgc.intervalIntegrable _ _)]
    calc |∫ u in a..b, (starRingEnd ℂ (U.1 (ptR u)) * Dτ u).re / g u|
        ≤ ∫ u in a..b, |(starRingEnd ℂ (U.1 (ptR u)) * Dτ u).re / g u| :=
          intervalIntegral.abs_integral_le_integral_abs hab
      _ ≤ ∫ u in a..b, ‖Dτ u‖ :=
          intervalIntegral.integral_mono_on hab (hgc.abs.intervalIntegrable _ _)
            ((continuous_norm.comp hDτ_cont).intervalIntegrable _ _) fun u _ => by
            rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity)),
              div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
            calc |(starRingEnd ℂ (U.1 (ptR u)) * Dτ u).re|
                ≤ ‖starRingEnd ℂ (U.1 (ptR u)) * Dτ u‖ := Complex.abs_re_le_norm _
              _ = ‖U.1 (ptR u)‖ * ‖Dτ u‖ := by rw [norm_mul, Complex.norm_conj]
              _ ≤ ‖Dτ u‖ * g u := by
                  rw [mul_comm]; gcongr; dsimp [g]; exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg η])
  have hlim : Tendsto (fun m : ℕ => |Real.sqrt (‖U.1 (ptR b)‖ ^ 2 + (1 / ((m : ℝ) + 1)) ^ 2) -
      Real.sqrt (‖U.1 (ptR a)‖ ^ 2 + (1 / ((m : ℝ) + 1)) ^ 2)|) atTop
      (nhds |‖U.1 (ptR b)‖ - ‖U.1 (ptR a)‖|) := by
    have ht0 : Tendsto (fun m : ℕ => (1 / ((m : ℝ) + 1)) ^ 2) atTop (nhds 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
      rwa [zero_pow (by norm_num : 2 ≠ 0)] at this
    have hb : Tendsto (fun m : ℕ => Real.sqrt (‖U.1 (ptR b)‖ ^ 2 + (1 / ((m : ℝ) + 1)) ^ 2)) atTop (nhds ‖U.1 (ptR b)‖) := by
      have h1 := (Real.continuous_sqrt.tendsto (‖U.1 (ptR b)‖ ^ 2 + 0)).comp
        ((tendsto_const_nhds (x := ‖U.1 (ptR b)‖ ^ 2)).add ht0)
      rwa [add_zero, Real.sqrt_sq (norm_nonneg _)] at h1
    have ha : Tendsto (fun m : ℕ => Real.sqrt (‖U.1 (ptR a)‖ ^ 2 + (1 / ((m : ℝ) + 1)) ^ 2)) atTop (nhds ‖U.1 (ptR a)‖) := by
      have h1 := (Real.continuous_sqrt.tendsto (‖U.1 (ptR a)‖ ^ 2 + 0)).comp
        ((tendsto_const_nhds (x := ‖U.1 (ptR a)‖ ^ 2)).add ht0)
      rwa [add_zero, Real.sqrt_sq (norm_nonneg _)] at h1
    exact (hb.sub ha).abs
  exact le_of_tendsto hlim (Eventually.of_forall fun m => hη _ (by positivity))

private lemma deg_eq_zero_of_norm_eq_one {U : Field} (hok : okS U) (hall : ∀ z : ℂ, ‖U.1 z‖ ^ 2 = 1) :
    deg U = 0 := by
  have hdd0 : ∀ z : ℂ, degreeDensity U z = 0 := by
    intro z
    have htr : trunc U = U.1 := funext fun w => by
      unfold trunc; exact ite_eq_left (by nlinarith [hall w, norm_nonneg (U.1 w)])
    unfold degreeDensity dxT dyT; rw [htr, hall z, sub_self, mul_zero, zero_add]
    have horth : ∀ (d : ℂ), (starRingEnd ℂ (U.1 z) *
        (deriv (fun t : ℝ => U.1 (z + d * (t : ℂ))) 0 -
          Complex.I * (((if d = 1 then U.2.1 z else U.2.2 z) : ℝ) : ℂ) * U.1 z)).re = 0 := by
      intro d
      have hd : HasDerivAt (fun t : ℝ => ‖U.1 (z + d * (t : ℂ))‖ ^ 2) 0 0 := by
        rw [show (fun t : ℝ => ‖U.1 (z + d * (t : ℂ))‖ ^ 2) = fun _ => (1 : ℝ) from funext fun _ => hall _]
        exact hasDerivAt_const 0 1
      have hU_t : HasDerivAt (fun t : ℝ => U.1 (z + d * (t : ℂ)))
          (deriv (fun t : ℝ => U.1 (z + d * (t : ℂ))) 0) 0 := by
        rw [deriv_line_eq_fderiv (hok.1.differentiable smTop_ne_zero) z d]
        exact hasDerivAt_line (hok.1.differentiable smTop_ne_zero) z d
      have hre : HasDerivAt (fun t : ℝ => (U.1 (z + d * (t : ℂ))).re)
          ((deriv (fun t : ℝ => U.1 (z + d * (t : ℂ))) 0).re) 0 :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hU_t
      have him : HasDerivAt (fun t : ℝ => (U.1 (z + d * (t : ℂ))).im)
          ((deriv (fun t : ℝ => U.1 (z + d * (t : ℂ))) 0).im) 0 :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hU_t
      have hre2 := (hasDerivAt_pow 2 (U.1 (z + d * ((0 : ℝ) : ℂ))).re).comp (0 : ℝ) hre
      have him2 := (hasDerivAt_pow 2 (U.1 (z + d * ((0 : ℝ) : ℂ))).im).comp (0 : ℝ) him
      have hns_t : HasDerivAt (fun t : ℝ => (U.1 (z + d * (t : ℂ))).re ^ 2 + (U.1 (z + d * (t : ℂ))).im ^ 2)
          (2 * (starRingEnd ℂ (U.1 z) * deriv (fun t : ℝ => U.1 (z + d * (t : ℂ))) 0).re) 0 := by
        refine (hre2.add him2).congr_deriv ?_
        simp only [Complex.ofReal_zero, mul_zero, add_zero, Complex.mul_re, Complex.conj_re,
          Complex.conj_im, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
        ring
      have h0 := hns_t.unique (by
        convert hd using 1; funext t; rw [Complex.sq_norm, Complex.normSq_apply]; ring)
      rw [mul_sub, Complex.sub_re]
      have hsq : starRingEnd ℂ (U.1 z) * U.1 z = 1 := by
        rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, hall z]; simp
      have hiz : (starRingEnd ℂ (U.1 z) *
          (Complex.I * (((if d = 1 then U.2.1 z else U.2.2 z) : ℝ) : ℂ) * U.1 z)).re = 0 := by
        rw [show starRingEnd ℂ (U.1 z) * (Complex.I * (((if d = 1 then U.2.1 z else U.2.2 z) : ℝ) : ℂ) * U.1 z) =
          Complex.I * (((if d = 1 then U.2.1 z else U.2.2 z) : ℝ) : ℂ) * (starRingEnd ℂ (U.1 z) * U.1 z) by ring, hsq, mul_one]
        simp [Complex.mul_re]
      linarith
    have hx0 := horth 1
    have hy0 := horth Complex.I
    simp only [ite_true, one_mul, ite_eq_right (by intro h; have := congrArg Complex.im h; simp at this : Complex.I ≠ 1)] at hx0 hy0
    set u := U.1 z
    set Xz := deriv (fun t : ℝ => U.1 (z + (t : ℂ))) 0 - Complex.I * (U.2.1 z : ℂ) * u
    set Yz := deriv (fun t : ℝ => U.1 (z + Complex.I * (t : ℂ))) 0 - Complex.I * (U.2.2 z : ℂ) * u
    have hX_eq : Xz = Complex.I * ((starRingEnd ℂ u * Xz).im : ℂ) * u := by
      have hm : starRingEnd ℂ u * Xz = Complex.I * ((starRingEnd ℂ u * Xz).im : ℂ) := by
        apply Complex.ext
        · simpa [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using hx0
        · simp [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      calc Xz = (u * starRingEnd ℂ u) * Xz := by rw [Complex.mul_conj', ← Complex.ofReal_pow, hall z]; simp
        _ = u * (starRingEnd ℂ u * Xz) := mul_assoc _ _ _
        _ = u * (Complex.I * ((starRingEnd ℂ u * Xz).im : ℂ)) := by congr 1
        _ = Complex.I * ((starRingEnd ℂ u * Xz).im : ℂ) * u := by ring
    have hY_eq : Yz = Complex.I * ((starRingEnd ℂ u * Yz).im : ℂ) * u := by
      have hm : starRingEnd ℂ u * Yz = Complex.I * ((starRingEnd ℂ u * Yz).im : ℂ) := by
        apply Complex.ext
        · simpa [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using hy0
        · simp [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      calc Yz = (u * starRingEnd ℂ u) * Yz := by rw [Complex.mul_conj', ← Complex.ofReal_pow, hall z]; simp
        _ = u * (starRingEnd ℂ u * Yz) := mul_assoc _ _ _
        _ = u * (Complex.I * ((starRingEnd ℂ u * Yz).im : ℂ)) := by congr 1
        _ = Complex.I * ((starRingEnd ℂ u * Yz).im : ℂ) * u := by ring
    have him0 : (starRingEnd ℂ Xz * Yz).im = 0 := by
      rw [hX_eq, hY_eq]
      have hsq : starRingEnd ℂ u * u = 1 := by rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, hall z]; simp
      have heq : starRingEnd ℂ (Complex.I * ((starRingEnd ℂ u * Xz).im : ℂ) * u) *
          (Complex.I * ((starRingEnd ℂ u * Yz).im : ℂ) * u) =
          (((starRingEnd ℂ u * Xz).im * (starRingEnd ℂ u * Yz).im : ℝ) : ℂ) * (starRingEnd ℂ u * u) := by
        simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; push_cast; ring_nf; rw [Complex.I_sq]; ring
      rw [heq, hsq, mul_one, Complex.ofReal_im]
    simp [him0]
  unfold deg; simp [hdd0]

private lemma circle_norm_gt_of_point {U : Field} (hok : okS U) {R t₀ θ₀ : ℝ}
    (hθ₀_mem : θ₀ ∈ Icc (0 : ℝ) (2 * Real.pi)) (hθ₀_gt : (1 + t₀) / 2 < ‖U.1 ((R : ℂ) * Complex.exp (Complex.I * (θ₀ : ℂ)))‖)
    (hDτ_cont : Continuous (circleDτ U R))
    (hL1 : (∫ t in (0 : ℝ)..(2 * Real.pi), ‖circleDτ U R t‖) < (1 - t₀) / 2) :
    ∀ θ : ℝ, t₀ < ‖U.1 ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ := by
  let pt : ℝ → ℂ := fun t => (R : ℂ) * Complex.exp (Complex.I * (t : ℂ))
  have hIoc_int : IntegrableOn (fun u => ‖circleDτ U R u‖) (Ioc (0 : ℝ) (2 * Real.pi)) volume :=
    (continuous_norm.comp hDτ_cont).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hsub_le : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) (2 * Real.pi) → b ∈ Icc (0 : ℝ) (2 * Real.pi) → a ≤ b →
      (∫ u in a..b, ‖circleDτ U R u‖) ≤ ∫ u in (0 : ℝ)..(2 * Real.pi), ‖circleDτ U R u‖ := by
    intro a b ha hb hab
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    have hsub : Ioc a b ≤ᵐ[volume] Ioc (0 : ℝ) (2 * Real.pi) :=
      ae_of_all _ fun u (hu : u ∈ Ioc a b) => ⟨lt_of_le_of_lt ha.1 hu.1, hu.2.trans hb.2⟩
    exact setIntegral_mono_set hIoc_int (ae_of_all _ fun _ => norm_nonneg _) hsub
  have hIcc : ∀ s ∈ Icc (0 : ℝ) (2 * Real.pi), t₀ < ‖U.1 (pt s)‖ := by
    intro s hs
    have hlip : |‖U.1 (pt s)‖ - ‖U.1 (pt θ₀)‖| ≤ ∫ t in (0 : ℝ)..(2 * Real.pi), ‖circleDτ U R t‖ := by
      rcases le_total θ₀ s with h | h
      · have h1 := circle_norm_diff_le hok R θ₀ s h
        have h2 := hsub_le θ₀ s hθ₀_mem hs h
        dsimp only [pt]; linarith
      · have h1 := circle_norm_diff_le hok R s θ₀ h
        have h2 := hsub_le s θ₀ hs hθ₀_mem h
        rw [abs_sub_comm]; dsimp only [pt]; linarith
    have hlt := lt_of_le_of_lt hlip hL1
    linarith [(abs_lt.mp hlt).1]
  intro θ
  have hper_norm : ‖U.1 (pt θ)‖ = ‖U.1 (pt (θ - 2 * Real.pi * ⌊θ / (2 * Real.pi)⌋))‖ := by
    congr 2; dsimp only [pt]
    have : Complex.I * ((θ - 2 * Real.pi * ⌊θ / (2 * Real.pi)⌋ : ℝ) : ℂ) =
        Complex.I * (θ : ℂ) + (-(⌊θ / (2 * Real.pi)⌋ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [this, Complex.exp_add, show (-(⌊θ / (2 * Real.pi)⌋ : ℤ) : ℂ) = ((-⌊θ / (2 * Real.pi)⌋ : ℤ) : ℂ) by push_cast; rfl,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hper_norm]; apply hIcc
  have h2pi : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
  have hf := Int.fract_nonneg (θ / (2 * Real.pi))
  have hfl := Int.fract_lt_one (θ / (2 * Real.pi))
  have heq : θ - 2 * Real.pi * ⌊θ / (2 * Real.pi)⌋ = 2 * Real.pi * Int.fract (θ / (2 * Real.pi)) := by
    unfold Int.fract; field_simp [h2pi.ne']
  rw [heq]; exact ⟨by positivity, by nlinarith⟩

private lemma unit_proj_contDiff {γ : ℝ → ℂ} (hγ : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) γ) (hpos : ∀ t : ℝ, 0 < ‖γ t‖) :
    ContDiff ℝ 1 (fun t : ℝ => γ t / (‖γ t‖ : ℂ)) := by
  have hre : ContDiff ℝ 1 (fun t : ℝ => (γ t).re) := ((Complex.reCLM.contDiff.of_le le_top).comp hγ).of_le one_le_smTop
  have him : ContDiff ℝ 1 (fun t : ℝ => (γ t).im) := ((Complex.imCLM.contDiff.of_le le_top).comp hγ).of_le one_le_smTop
  have hns : ContDiff ℝ 1 (fun t : ℝ => (γ t).re ^ 2 + (γ t).im ^ 2) := (hre.pow 2).add (him.pow 2)
  have hnm : ContDiff ℝ 1 (fun t : ℝ => ‖γ t‖) := by
    rw [contDiff_iff_contDiffAt]; intro t
    have heq : (fun s : ℝ => ‖γ s‖) = fun s => Real.sqrt ((γ s).re ^ 2 + (γ s).im ^ 2) :=
      funext fun s => by rw [sq, sq, ← Complex.normSq_apply, ← Complex.sq_norm, Real.sqrt_sq (norm_nonneg _)]
    have hne : (γ t).re ^ 2 + (γ t).im ^ 2 ≠ 0 := by
      rw [sq, sq, ← Complex.normSq_apply, ← Complex.sq_norm]; positivity [hpos t]
    rw [heq]; exact (Real.contDiffAt_sqrt hne).comp t hns.contDiffAt
  have heq : (fun t : ℝ => γ t / (‖γ t‖ : ℂ)) = fun t : ℝ => (‖γ t‖)⁻¹ • γ t := funext fun t => by
    rw [Complex.real_smul, Complex.ofReal_inv, inv_mul_eq_div]
  rw [heq]
  exact (hnm.inv fun t => (hpos t).ne').smul (hγ.of_le one_le_smTop)

private lemma unit_proj_im_eq (γ : ℝ → ℂ) (θ : ℝ)
    (hγ : HasDerivAt γ (deriv γ θ) θ) (hpos : 0 < ‖γ θ‖) :
    (starRingEnd ℂ (γ θ / (‖γ θ‖ : ℂ)) * deriv (fun t : ℝ => γ t / (‖γ t‖ : ℂ)) θ).im =
    (starRingEnd ℂ (γ θ) * deriv γ θ).im / ‖γ θ‖ ^ 2 := by
  have hnm : HasDerivAt (fun t : ℝ => ‖γ t‖) (deriv (fun t : ℝ => ‖γ t‖) θ) θ := by
    have heq : (fun t : ℝ => ‖γ t‖) = fun t => Real.sqrt ((γ t).re ^ 2 + (γ t).im ^ 2) :=
      funext fun t => by rw [sq, sq, ← Complex.normSq_apply, ← Complex.sq_norm, Real.sqrt_sq (norm_nonneg _)]
    have hne : (γ θ).re ^ 2 + (γ θ).im ^ 2 ≠ 0 := by
      rw [sq, sq, ← Complex.normSq_apply, ← Complex.sq_norm]; positivity
    have hd_ns : DifferentiableAt ℝ (fun t : ℝ => (γ t).re ^ 2 + (γ t).im ^ 2) θ :=
      ((Complex.reCLM.differentiableAt.comp θ hγ.differentiableAt).pow 2).add
        ((Complex.imCLM.differentiableAt.comp θ hγ.differentiableAt).pow 2)
    exact (heq ▸ hd_ns.sqrt hne).hasDerivAt
  have hd : deriv (fun t : ℝ => γ t / (‖γ t‖ : ℂ)) θ =
      (deriv γ θ * (‖γ θ‖ : ℂ) - γ θ * ((deriv (fun t : ℝ => ‖γ t‖) θ : ℝ) : ℂ)) / (‖γ θ‖ : ℂ) ^ 2 := by
    change deriv (γ / fun y => (‖γ y‖ : ℂ)) θ = _
    exact (hγ.div hnm.ofReal_comp (Complex.ofReal_ne_zero.mpr hpos.ne')).deriv
  set u : ℂ := γ θ
  set du : ℂ := deriv γ θ
  set r : ℝ := ‖γ θ‖
  set dr : ℝ := deriv (fun t : ℝ => ‖γ t‖) θ
  have hr : r ≠ 0 := hpos.ne'
  have hsq_im : (starRingEnd ℂ u * u).im = 0 := by rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_im]
  rw [hd]
  have hfact : starRingEnd ℂ (u / (r : ℂ)) * ((du * (r : ℂ) - u * (dr : ℂ)) / (r : ℂ) ^ 2) =
      (((r ^ 2)⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ u * du) - (((dr / r ^ 3 : ℝ) : ℂ) * (starRingEnd ℂ u * u)) := by
    simp only [map_div₀, Complex.conj_ofReal]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hr]
  rw [hfact, Complex.sub_im]
  have h1 : ((((r ^ 2)⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ u * du)).im = (starRingEnd ℂ u * du).im / r ^ 2 := by
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  have h2 : (((dr / r ^ 3 : ℝ) : ℂ) * (starRingEnd ℂ u * u)).im = 0 := by
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hsq_im]; ring
  rw [h1, h2, sub_zero]

private lemma int_eq_of_close (x : ℝ) (a b : ℤ) (ha : |x - (a : ℝ)| < 1 / 4) (hb : |x - (b : ℝ)| < 1 / 4) :
    a = b := by
  have h1 := abs_lt.mp ha; have h2 := abs_lt.mp hb
  have hlt : |a - b| < 1 := by
    have hr : ((|a - b| : ℤ) : ℝ) < 1 := by
      rw [Int.cast_abs, Int.cast_sub]; exact abs_lt.mpr ⟨by linarith, by linarith⟩
    exact_mod_cast hr
  have hlt' : -(1 : ℤ) < a - b ∧ a - b < 1 := abs_lt.mp hlt
  omega

/-- Good-circle extraction (V01 JT1): for any admissible `U` with `deg U = n > 0`,
    any `t₀ ∈ (0, 1)`, and any `R₀ > 0`, there exists `R ≥ R₀` such that:
    1. `∀ θ, t₀ < ‖U.1 (R e^{iθ})‖`,
    2. `‖U.1‖^2` is not identically `1`,
    3. `∫_0^{2π} Im(conj ψ * ∂_θ ψ) dθ = 2π * n` where `ψ(θ) = U.1(R e^{iθ}) / ‖U.1(R e^{iθ})‖`. -/
lemma exists_good_circle {ell : ℝ} (hell : 0 < ell) {n : ℤ} (hn : 0 < n)
    {U : Field} (hok : okS U) (hden : Integrable (dens ell U))
    (hdeg_int : Integrable (degreeDensity U)) (hdeg : deg U = (n : ℝ))
    {t₀ : ℝ} (ht₀ : 0 < t₀) (ht₀1 : t₀ < 1) (R₀ : ℝ) :
    ∃ R : ℝ, max R₀ 1 ≤ R ∧
      (∃ z : ℂ, ‖U.1 z‖ ^ 2 ≠ 1) ∧
      (∀ θ : ℝ, t₀ < ‖U.1 ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖) ∧
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (starRingEnd ℂ (U.1 ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) /
            (‖U.1 ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ : ℂ)) *
          deriv (fun t : ℝ => U.1 ((R : ℂ) * Complex.exp (Complex.I * (t : ℂ))) /
            (‖U.1 ((R : ℂ) * Complex.exp (Complex.I * (t : ℂ)))‖ : ℂ)) θ).im) =
        2 * Real.pi * (n : ℝ) := by
  let pt : ℝ → ℝ → ℂ := fun r θ => (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  let Ien : ℝ → ℝ := fun r => r * ∫ θ in (0 : ℝ)..(2 * Real.pi), dens ell U (pt r θ)
  let Ideg : ℝ → ℝ := fun r => r * ∫ θ in (0 : ℝ)..(2 * Real.pi), degreeDensity U (pt r θ)
  have hIen_int : IntegrableOn Ien (Ioi 0) := by
    have hp := polar_integrableOn_of_integrable hden
    have hset : (polarCoord.target : Set (ℝ × ℝ)) = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := rfl
    rw [hset, IntegrableOn, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      ← Measure.prod_restrict] at hp
    have hi := hp.integral_prod_left
    refine hi.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun r _ => ?_)
    dsimp only [Ien]
    have h1 : (∫ θ in Ioo (-Real.pi) Real.pi, r • dens ell U (Complex.polarCoord.symm (r, θ))) =
        r * ∫ θ in Ioo (-Real.pi) Real.pi, dens ell U (pt r θ) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
      rw [smul_eq_mul, polar_symm_eq_exp]
    rw [h1]; congr 1
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    have hper : Function.Periodic (fun θ : ℝ => dens ell U (pt r θ)) (2 * Real.pi) := fun θ => by
      dsimp only [pt]
      rw [show Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ) = Complex.I * (θ : ℂ) + 2 * Real.pi * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] using hper.intervalIntegral_add_eq (-Real.pi) 0
  have hIdeg_int : IntegrableOn Ideg (Ioi 0) := by
    have hp := polar_integrableOn_of_integrable hdeg_int
    have hset : (polarCoord.target : Set (ℝ × ℝ)) = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := rfl
    rw [hset, IntegrableOn, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      ← Measure.prod_restrict] at hp
    refine hp.integral_prod_left.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun r _ => ?_)
    dsimp only [Ideg]
    have h1 : (∫ θ in Ioo (-Real.pi) Real.pi, r • degreeDensity U (Complex.polarCoord.symm (r, θ))) =
        r * ∫ θ in Ioo (-Real.pi) Real.pi, degreeDensity U (pt r θ) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
      rw [smul_eq_mul, polar_symm_eq_exp]
    rw [h1]; congr 1
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    have hper : Function.Periodic (fun θ : ℝ => degreeDensity U (pt r θ)) (2 * Real.pi) := fun θ => by
      dsimp only [pt]
      rw [show Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ) = Complex.I * (θ : ℂ) + 2 * Real.pi * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] using hper.intervalIntegral_add_eq (-Real.pi) 0
  -- Choose `R₁ ≥ max R₀ 1` so both tail energy `∫_{R₁}^∞ Ien < ε` and `|n - ∫_0^r Ideg| < 1/4` for all `r ≥ R₁`.
  have htail_en : Tendsto (fun M : ℝ => ∫ r in Ioi M, Ien r) atTop (nhds 0) := by
    have := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioi (0 : ℝ)))
      (F := fun M r => (Ioi M).indicator Ien r) (f := fun _ => (0 : ℝ)) (bound := Ien)
      (Eventually.of_forall fun M => (hIen_int.aestronglyMeasurable.indicator measurableSet_Ioi))
      (Eventually.of_forall fun M => ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => by
        by_cases hm : r ∈ Ioi M
        · rw [Set.indicator_of_mem hm, Real.norm_of_nonneg (mul_nonneg hr.le (intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun _ _ => dens_nonneg hell.le U _))]
        · rw [Set.indicator_of_notMem hm, norm_zero]
          exact mul_nonneg hr.le (intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun _ _ => dens_nonneg hell.le U _))
      hIen_int
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r _ =>
        tendsto_const_nhds.congr' (by
          filter_upwards [eventually_ge_atTop r] with M hM
          exact (Set.indicator_of_notMem (not_lt_of_ge hM) Ien).symm))
    have h0 : (∫ r in Ioi (0 : ℝ), (0 : ℝ)) = 0 := integral_zero _ _
    rw [h0] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with M hM
    rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      Ioi_inter_Ioi, max_eq_left hM]
  have htail_deg : Tendsto (fun M : ℝ => ∫ r in Ioc (0 : ℝ) M, Ideg r) atTop (nhds (n : ℝ)) := by
    have htot : (∫ r in Ioi (0 : ℝ), Ideg r) = (n : ℝ) := by
      rw [← hdeg]; unfold deg; exact (polar_integral_eq hdeg_int).symm
    rw [← htot]
    have := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioi (0 : ℝ)))
      (F := fun M r => (Ioc (0 : ℝ) M).indicator Ideg r) (f := Ideg) (bound := fun r => ‖Ideg r‖)
      (Eventually.of_forall fun M => hIdeg_int.aestronglyMeasurable.indicator measurableSet_Ioc)
      (Eventually.of_forall fun M => ae_restrict_of_forall_mem measurableSet_Ioi fun r _ => by
        by_cases hm : r ∈ Ioc (0 : ℝ) M <;> simp [Set.indicator, hm])
      hIdeg_int.norm
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr =>
        tendsto_const_nhds.congr' (by
          filter_upwards [eventually_ge_atTop r] with M hM
          exact (Set.indicator_of_mem (show r ∈ Ioc (0 : ℝ) M from ⟨hr, hM⟩) Ideg).symm))
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with M _
    rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr Ioc_subset_Ioi_self]
  -- Pick `ε > 0` small enough for all 3 estimates simultaneously!
  let ε : ℝ := min (((1 - t₀) / 2) ^ 2 / (16 * Real.pi))
    (min (ell * Real.pi * ((1 - t₀) / 2) ^ 2 / 8) (1 / (64 * Real.pi * (1 / t₀) ^ 2)))
  have hε_pos : 0 < ε := by dsimp [ε]; positivity [sub_pos.mpr ht₀1]
  have h1 := (htail_en.eventually (gt_mem_nhds hε_pos))
  have h2 := (htail_deg.eventually (Metric.ball_mem_nhds (n : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)))
  obtain ⟨M₂, hM₂⟩ := Filter.eventually_atTop.mp h2
  obtain ⟨R₁, hR₁_ge, hR₁_en⟩ := ((eventually_ge_atTop (max (max R₀ 1) M₂)).and h1).exists
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hR₁_ge))
  -- Markov on `[R₁, 2 R₁]`: exists `R ∈ [R₁, 2 R₁]` with `R * Ien R ≤ 2 * ∫_{R₁}^{2R₁} Ien < 2 ε`!
  have hmarkov : ∃ R ∈ Icc R₁ (2 * R₁), R * Ien R ≤ 2 * ∫ r in Ioi R₁, Ien r := by
    by_contra hall; push Not at hall
    have hlow : ∀ r ∈ Ioc R₁ (2 * R₁), (2 * ∫ s in Ioi R₁, Ien s) / (2 * R₁) < Ien r := by
      intro r hr
      have hgt := hall r (Ioc_subset_Icc_self hr)
      have hrp : 0 < r := lt_trans hR₁_pos hr.1
      have hIen_nn : 0 ≤ Ien r := mul_nonneg hrp.le
        (intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun θ _ => dens_nonneg hell.le U (pt r θ))
      rw [div_lt_iff₀ (by linarith)]
      nlinarith [hr.2, hIen_nn]
    have hsub : Ioc R₁ (2 * R₁) ⊆ Ioi R₁ := fun r hr => hr.1
    have hpos_int : (∫ r in Ioc R₁ (2 * R₁), Ien r) ≤ ∫ r in Ioi R₁, Ien r :=
      setIntegral_mono_set (hIen_int.mono_set (fun r hr => lt_trans hR₁_pos hr))
        (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => mul_nonneg (lt_trans hR₁_pos hr).le
          (intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun _ _ => dens_nonneg hell.le U _))
        (Eventually.of_forall hsub)
    have hstrict : (∫ r in Ioc R₁ (2 * R₁), (2 * ∫ s in Ioi R₁, Ien s) / (2 * R₁)) <
        ∫ r in Ioc R₁ (2 * R₁), Ien r := by
      let c : ℝ := (2 * ∫ s in Ioi R₁, Ien s) / (2 * R₁)
      have hc_int : IntegrableOn (fun _ => c) (Ioc R₁ (2 * R₁)) :=
        integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
      have hI_int := hIen_int.mono_set (fun (r : ℝ) (hr : r ∈ Ioc R₁ (2 * R₁)) => lt_trans hR₁_pos hr.1)
      have hdiff_pos : 0 < ∫ r in Ioc R₁ (2 * R₁), (Ien r - c) := by
        rw [setIntegral_pos_iff_support_of_nonneg_ae
          (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => sub_nonneg.mpr (hlow r hr).le)
          (hI_int.sub hc_int)]
        have hsup : Ioc R₁ (2 * R₁) ⊆ Function.support (fun r => Ien r - c) ∩ Ioc R₁ (2 * R₁) :=
          fun r hr => ⟨ne_of_gt (sub_pos.mpr (hlow r hr)), hr⟩
        exact lt_of_lt_of_le (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_pos.mpr (by linarith))
          (measure_mono hsup)
      rw [integral_sub hI_int hc_int] at hdiff_pos; linarith
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith)] at hstrict
    have hval : (2 * R₁ - R₁) * ((2 * ∫ s in Ioi R₁, Ien s) / (2 * R₁)) = ∫ s in Ioi R₁, Ien s := by
      field_simp [hR₁_pos.ne']; ring
    rw [hval] at hstrict
    linarith
  obtain ⟨R, hR_mem, hR_bd⟩ := hmarkov
  have hR_pos : 0 < R := lt_of_lt_of_le hR₁_pos hR_mem.1
  have hR_ge1 : 1 ≤ R := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans hR₁_ge (hR_mem.1 |> fun h => by linarith)))
  have hR_en : R * Ien R < 2 * ε := lt_of_le_of_lt hR_bd (by linarith)
  have hdens_c : Continuous (fun θ : ℝ => dens ell U (pt R θ)) := by
    have hcx : Continuous (covX U) := by
      have heq : covX U = fun w => fderiv ℝ U.1 w 1 - Complex.I * (U.2.1 w : ℂ) * U.1 w :=
        funext fun w => by unfold covX; rw [deriv_x_eq_fderiv (hok.1.differentiable smTop_ne_zero) w]
      rw [heq]
      exact ((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.comp (hok.1.continuous_fderiv smTop_ne_zero)).sub
        ((continuous_const.mul (Complex.continuous_ofReal.comp hok.2.1.continuous)).mul hok.1.continuous)
    have hcy : Continuous (covY U) := by
      have heq : covY U = fun w => fderiv ℝ U.1 w Complex.I - Complex.I * (U.2.2 w : ℂ) * U.1 w :=
        funext fun w => by unfold covY; rw [deriv_line_eq_fderiv (hok.1.differentiable smTop_ne_zero) w Complex.I]
      rw [heq]
      exact ((ContinuousLinearMap.apply ℝ ℂ Complex.I).continuous.comp (hok.1.continuous_fderiv smTop_ne_zero)).sub
        ((continuous_const.mul (Complex.continuous_ofReal.comp hok.2.2.continuous)).mul hok.1.continuous)
    have hB : Continuous (magB U) := magB_continuous hok
    have hpr : Continuous (fun θ : ℝ => pt R θ) := by fun_prop
    unfold dens
    exact ((((continuous_norm.comp (hcx.comp hpr)).pow 2).add ((continuous_norm.comp (hcy.comp hpr)).pow 2)).add
      ((hB.comp hpr).pow 2) |>.add
      ((continuous_const.mul ((continuous_const.sub ((continuous_norm.comp (hok.1.continuous.comp hpr)).pow 2)).pow 2)).div_const 4)).div_const 2
  -- Estimate `∫_0^{2π} r |D_{A,τ} φ| ≤ √(4π * R * Ien R)`!
  let Dτ : ℝ → ℂ := circleDτ U R
  have hDτ_sq_le : ∀ θ : ℝ, ‖Dτ θ‖ ^ 2 ≤ 2 * R ^ 2 * dens ell U (pt R θ) := by
    intro θ
    have hd_ang : HasDerivAt (fun t : ℝ => pt R t)
        ((R : ℂ) * Complex.I * Complex.exp (Complex.I * (θ : ℂ))) θ := by
      simpa [pt, mul_assoc, mul_left_comm, mul_comm] using
        (((hasDerivAt_id θ).ofReal_comp.const_mul Complex.I).cexp.const_mul (R : ℂ))
    have hdx_eq : deriv (fun t : ℝ => U.1 (pt R θ + (t : ℂ))) 0 = fderiv ℝ U.1 (pt R θ) 1 :=
      deriv_x_eq_fderiv (hok.1.differentiable smTop_ne_zero) (pt R θ)
    have hdy_eq : deriv (fun t : ℝ => U.1 (pt R θ + Complex.I * (t : ℂ))) 0 = fderiv ℝ U.1 (pt R θ) Complex.I :=
      deriv_line_eq_fderiv (hok.1.differentiable smTop_ne_zero) (pt R θ) Complex.I
    have hde : ((R : ℂ) * Complex.I * Complex.exp (Complex.I * (θ : ℂ))) =
        (-R * Real.sin θ) • (1 : ℂ) + (R * Real.cos θ) • Complex.I := by
      rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I]
      apply Complex.ext <;> simp <;> ring
    have hDτ_eq : Dτ θ = (-R * Real.sin θ : ℝ) • covX U (pt R θ) + (R * Real.cos θ : ℝ) • covY U (pt R θ) := by
      dsimp only [Dτ, circleDτ]
      have hU_ang : HasDerivAt (fun t : ℝ => U.1 (pt R t))
          (fderiv ℝ U.1 (pt R θ) ((R : ℂ) * Complex.I * Complex.exp (Complex.I * (θ : ℂ)))) θ :=
        HasFDerivAt.comp_hasDerivAt θ ((hok.1.differentiable smTop_ne_zero (pt R θ)).hasFDerivAt) hd_ang
      rw [hU_ang.deriv, hde, map_add, map_smul, map_smul]
      unfold covX covY; rw [hdx_eq, hdy_eq]; simp only [Complex.real_smul]; push_cast; ring
    rw [hDτ_eq]
    have htri := norm_add_le ((-R * Real.sin θ : ℝ) • covX U (pt R θ)) ((R * Real.cos θ : ℝ) • covY U (pt R θ))
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos hR_pos] at htri
    have hcs : (R * |Real.sin θ| * ‖covX U (pt R θ)‖ + R * |Real.cos θ| * ‖covY U (pt R θ)‖) ^ 2 ≤
        R ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) * (‖covX U (pt R θ)‖ ^ 2 + ‖covY U (pt R θ)‖ ^ 2) := by
      have hsq : R ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) * (‖covX U (pt R θ)‖ ^ 2 + ‖covY U (pt R θ)‖ ^ 2) -
          (R * |Real.sin θ| * ‖covX U (pt R θ)‖ + R * |Real.cos θ| * ‖covY U (pt R θ)‖) ^ 2 =
          R ^ 2 * (|Real.sin θ| * ‖covY U (pt R θ)‖ - |Real.cos θ| * ‖covX U (pt R θ)‖) ^ 2 := by
        rw [← sq_abs (Real.sin θ), ← sq_abs (Real.cos θ)]; ring
      linarith [mul_nonneg (sq_nonneg R) (sq_nonneg (|Real.sin θ| * ‖covY U (pt R θ)‖ - |Real.cos θ| * ‖covX U (pt R θ)‖))]
    rw [Real.sin_sq_add_cos_sq, mul_one] at hcs
    unfold dens
    nlinarith [norm_nonneg ((-R * Real.sin θ : ℝ) • covX U (pt R θ) + (R * Real.cos θ : ℝ) • covY U (pt R θ)),
      sq_nonneg (magB U (pt R θ)), mul_nonneg hell.le (sq_nonneg (1 - ‖U.1 (pt R θ)‖ ^ 2))]
  have hDτ_cont : Continuous Dτ := continuous_Dτ hok R
  have hL1_Dτ : (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖Dτ θ‖) ≤ Real.sqrt (4 * Real.pi * (R * Ien R)) := by
    have hcs_int : (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖Dτ θ‖) ^ 2 ≤
        (2 * Real.pi) * (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖Dτ θ‖ ^ 2) := by
      let c := (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖Dτ θ‖) / (2 * Real.pi)
      have hnn : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), (‖Dτ θ‖ - c) ^ 2 :=
        intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun _ _ => sq_nonneg _
      have hexp : (∫ θ in (0 : ℝ)..(2 * Real.pi), (‖Dτ θ‖ - c) ^ 2) =
          (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖Dτ θ‖ ^ 2) - 2 * c * (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖Dτ θ‖) +
          (2 * Real.pi) * c ^ 2 := by
        have h1 : ∀ θ, (‖Dτ θ‖ - c) ^ 2 = (‖Dτ θ‖ ^ 2 - 2 * c * ‖Dτ θ‖) + c ^ 2 := fun θ => by ring
        simp_rw [h1]
        have hi_sq : IntervalIntegrable (fun θ => ‖Dτ θ‖ ^ 2) volume 0 (2 * Real.pi) :=
          ((continuous_norm.comp hDτ_cont).pow 2).intervalIntegrable _ _
        have hi_lin : IntervalIntegrable (fun θ => 2 * c * ‖Dτ θ‖) volume 0 (2 * Real.pi) :=
          (continuous_const.mul (continuous_norm.comp hDτ_cont)).intervalIntegrable _ _
        rw [intervalIntegral.integral_add (hi_sq.sub hi_lin) intervalIntegrable_const,
          intervalIntegral.integral_sub hi_sq hi_lin,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      rw [hexp] at hnn; dsimp only [c] at hnn
      field_simp [Real.pi_pos.ne'] at hnn; linarith
    have hsq_bd : (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖Dτ θ‖ ^ 2) ≤ 2 * (R * Ien R) := by
      have hi1 : IntervalIntegrable (fun θ => ‖Dτ θ‖ ^ 2) volume 0 (2 * Real.pi) :=
        ((continuous_norm.comp hDτ_cont).pow 2).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun θ => 2 * R ^ 2 * dens ell U (pt R θ)) volume 0 (2 * Real.pi) :=
        (continuous_const.mul hdens_c).intervalIntegrable _ _
      have h1 := intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) hi1 hi2 fun θ _ => hDτ_sq_le θ
      rw [intervalIntegral.integral_const_mul] at h1
      dsimp only [Ien]; linarith
    have htot : (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖Dτ θ‖) ^ 2 ≤ 4 * Real.pi * (R * Ien R) := by
      nlinarith [Real.pi_pos]
    exact Real.le_sqrt_of_sq_le htot
  -- Step 1: find `θ₀ ∈ [0, 2π]` with `(1 - ‖U.1 (pt R θ₀)‖^2)^2 ≤ 4 * Ien R / (π * ell * R)`
  have hθ₀ : ∃ θ₀ ∈ Icc (0 : ℝ) (2 * Real.pi), (1 + t₀) / 2 < ‖U.1 (pt R θ₀)‖ := by
    have hptR_c : Continuous (fun θ : ℝ => pt R θ) :=
      continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    have hpot_c : Continuous (fun θ : ℝ => (1 - ‖U.1 (pt R θ)‖ ^ 2) ^ 2) :=
      (continuous_const.sub ((continuous_norm.comp (hok.1.continuous.comp hptR_c)).pow 2)).pow 2
    have hpot_int : (∫ θ in (0 : ℝ)..(2 * Real.pi), (1 - ‖U.1 (pt R θ)‖ ^ 2) ^ 2) ≤
        (8 / ell) * (Ien R / R) := by
      have hpt_le : ∀ θ : ℝ, (1 - ‖U.1 (pt R θ)‖ ^ 2) ^ 2 ≤ (8 / ell) * dens ell U (pt R θ) := fun θ => by
        unfold dens
        have hnn : 0 ≤ ‖covX U (pt R θ)‖ ^ 2 + ‖covY U (pt R θ)‖ ^ 2 + magB U (pt R θ) ^ 2 := by positivity
        field_simp [hell.ne']; linarith
      have hi1 : IntervalIntegrable (fun θ => (1 - ‖U.1 (pt R θ)‖ ^ 2) ^ 2) volume 0 (2 * Real.pi) :=
        hpot_c.intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun θ => (8 / ell) * dens ell U (pt R θ)) volume 0 (2 * Real.pi) :=
        (continuous_const.mul hdens_c).intervalIntegrable _ _
      have h1 := intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) hi1 hi2 fun θ _ => hpt_le θ
      rw [intervalIntegral.integral_const_mul] at h1
      have : Ien R / R = ∫ θ in (0 : ℝ)..(2 * Real.pi), dens ell U (pt R θ) := by
        dsimp only [Ien]; field_simp [hR_pos.ne']
      rw [this]; exact h1
    by_contra hall; push Not at hall
    have hlow : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), ((1 - t₀) / 2) ^ 2 ≤ (1 - ‖U.1 (pt R θ)‖ ^ 2) ^ 2 := by
      intro θ hθ
      have hle := hall θ hθ
      have h1 : (1 - t₀) / 2 ≤ 1 - ‖U.1 (pt R θ)‖ ^ 2 := by nlinarith [norm_nonneg (U.1 (pt R θ))]
      nlinarith
    have hi_c : IntervalIntegrable (fun _ : ℝ => ((1 - t₀) / 2) ^ 2) volume 0 (2 * Real.pi) :=
      intervalIntegrable_const
    have hi_p : IntervalIntegrable (fun θ : ℝ => (1 - ‖U.1 (pt R θ)‖ ^ 2) ^ 2) volume 0 (2 * Real.pi) :=
      hpot_c.intervalIntegrable _ _
    have hlb := intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) hi_c hi_p hlow
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hlb
    have hIen_nn : 0 ≤ Ien R := mul_nonneg hR_pos.le
      (intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun θ _ => dens_nonneg hell.le U _)
    have hIen_small : Ien R / R < 2 * ε := by
      have : Ien R / R = (R * Ien R) / R ^ 2 := by field_simp [hR_pos.ne']
      rw [this]
      calc (R * Ien R) / R ^ 2 ≤ (R * Ien R) / 1 :=
            div_le_div_of_nonneg_left (mul_nonneg hR_pos.le hIen_nn) one_pos (by nlinarith)
        _ = R * Ien R := div_one _
        _ < 2 * ε := hR_en
    have hε2 : ε ≤ ell * Real.pi * ((1 - t₀) / 2) ^ 2 / 8 :=
      le_trans (min_le_right _ _) (min_le_left _ _)
    have hcontra : (8 / ell) * (Ien R / R) < 2 * Real.pi * ((1 - t₀) / 2) ^ 2 := by
      have hmul : (8 / ell) * (2 * ε) ≤ 2 * Real.pi * ((1 - t₀) / 2) ^ 2 := by
        field_simp [hell.ne']; linarith
      exact lt_of_lt_of_le (by gcongr) hmul
    linarith
  obtain ⟨θ₀, hθ₀_mem, hθ₀_gt⟩ := hθ₀
  -- Step 2: `|‖U.1 (pt R θ)‖ - ‖U.1 (pt R θ₀)‖| ≤ ∫_0^{2π} ‖Dτ‖ ≤ √(8π ε) < (1 - t₀)/2`!
  have hcirc : ∀ θ : ℝ, t₀ < ‖U.1 (pt R θ)‖ := by
    have hε1 : ε ≤ ((1 - t₀) / 2) ^ 2 / (16 * Real.pi) := min_le_left _ _
    have hsmall : Real.sqrt (4 * Real.pi * (R * Ien R)) < (1 - t₀) / 2 := by
      rw [Real.sqrt_lt' (by linarith)]
      have h1 : 4 * Real.pi * (2 * ε) ≤ ((1 - t₀) / 2) ^ 2 := by
        calc 4 * Real.pi * (2 * ε) = (8 * Real.pi) * ε := by ring
          _ ≤ (8 * Real.pi) * (((1 - t₀) / 2) ^ 2 / (16 * Real.pi)) := by gcongr
          _ = ((1 - t₀) / 2) ^ 2 / 2 := by field_simp [Real.pi_pos.ne']; ring
          _ ≤ ((1 - t₀) / 2) ^ 2 := by linarith [sq_nonneg ((1 - t₀) / 2)]
      have h2 : 4 * Real.pi * (R * Ien R) < 4 * Real.pi * (2 * ε) := by gcongr
      exact lt_of_lt_of_le h2 h1
    exact circle_norm_gt_of_point hok hθ₀_mem hθ₀_gt hDτ_cont (lt_of_le_of_lt hL1_Dτ hsmall)
  -- Step 3: `hne1 : ∃ z, ‖U.1 z‖^2 ≠ 1` (if `‖U.1‖^2 ≡ 1`, `deg U = 0`, contradicting `n > 0`!)
  have hne1 : ∃ z : ℂ, ‖U.1 z‖ ^ 2 ≠ 1 := by
    by_contra hall; push Not at hall
    have h0 : deg U = 0 := deg_eq_zero_of_norm_eq_one hok hall
    rw [h0] at hdeg
    exact absurd (by exact_mod_cast hdeg.symm : n = 0) hn.ne'
  -- Step 4: compare winding number `W = (1 / 2π) ∫ Im(conj ψ * ∂_θ ψ) ∈ ℤ` with `n`!
  let ψ : ℝ → ℂ := fun θ => U.1 (pt R θ) / (‖U.1 (pt R θ)‖ : ℂ)
  have hpr : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (fun t : ℝ => pt R t) :=
    (contDiff_const.mul (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff))).of_le le_top
  have hψ_cd : ContDiff ℝ 1 ψ := unit_proj_contDiff (hok.1.comp hpr) fun t => lt_trans ht₀ (hcirc t)
  have hψ_unit : ∀ θ, ‖ψ θ‖ = 1 := fun θ => by
    dsimp only [ψ]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (lt_trans ht₀ (hcirc θ)).ne']
  have hψ_per : ψ (2 * Real.pi) = ψ 0 := by
    dsimp only [ψ, pt]
    rw [show Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_two_pi_mul_I, show ((0 : ℝ) : ℂ) = 0 by simp, mul_zero, Complex.exp_zero]
  obtain ⟨m, hm⟩ := winding_eq_int hψ_cd hψ_unit hψ_per
  have hgreen := smooth_trunc_green_disc hok hne1 hR_pos ht₀ hcirc
  have hdiff_wind : |(∫ r in (0 : ℝ)..R, Ideg r) - (m : ℝ)| < 1 / 4 := by
    have h1 : (∫ r in (0 : ℝ)..R, Ideg r) - (m : ℝ) =
        (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (1 - ‖trunc U (pt R θ)‖ ^ 2) *
            (R * (-U.2.1 (pt R θ) * Real.sin θ + U.2.2 (pt R θ) * Real.cos θ) - (starRingEnd ℂ (ψ θ) * deriv ψ θ).im) := by
      have hm_eq : (m : ℝ) = (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), (starRingEnd ℂ (ψ θ) * deriv ψ θ).im := by
        rw [hm]; field_simp [Real.pi_pos.ne']
      rw [show (∫ r in (0 : ℝ)..R, Ideg r) = _ from hgreen, hm_eq, ← mul_sub]
      congr 1
      have hct1 : Continuous (fun θ : ℝ =>
          (1 - ‖trunc U (pt R θ)‖ ^ 2) * (R * (-U.2.1 (pt R θ) * Real.sin θ + U.2.2 (pt R θ) * Real.cos θ)) +
          ‖trunc U (pt R θ)‖ ^ 2 * (starRingEnd ℂ (ψ θ) * deriv ψ θ).im) := by
        have htr_c : Continuous (fun θ : ℝ => ‖trunc U (pt R θ)‖) := by
          have : (fun θ : ℝ => ‖trunc U (pt R θ)‖) = fun θ => min 1 ‖U.1 (pt R θ)‖ := funext fun θ => by
            unfold trunc; split_ifs with h
            · exact (min_eq_right h).symm
            · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
                div_self (lt_trans ht₀ (hcirc θ)).ne', min_eq_left (le_of_not_ge h)]
          rw [this]; exact continuous_const.min (continuous_norm.comp (hok.1.continuous.comp hpr.continuous))
        have hA_c : Continuous (fun θ : ℝ => R * (-U.2.1 (pt R θ) * Real.sin θ + U.2.2 (pt R θ) * Real.cos θ)) :=
          continuous_const.mul (((hok.2.1.continuous.comp hpr.continuous).neg.mul Real.continuous_sin).add
            ((hok.2.2.continuous.comp hpr.continuous).mul Real.continuous_cos))
        have hψ_ic : Continuous (fun θ : ℝ => (starRingEnd ℂ (ψ θ) * deriv ψ θ).im) :=
          Complex.continuous_im.comp ((Complex.continuous_conj.comp hψ_cd.continuous).mul (hψ_cd.continuous_deriv le_rfl))
        exact ((continuous_const.sub (htr_c.pow 2)).mul hA_c).add ((htr_c.pow 2).mul hψ_ic)
      have hct2 : Continuous (fun θ : ℝ => (starRingEnd ℂ (ψ θ) * deriv ψ θ).im) :=
        Complex.continuous_im.comp ((Complex.continuous_conj.comp hψ_cd.continuous).mul (hψ_cd.continuous_deriv le_rfl))
      rw [← intervalIntegral.integral_sub (hct1.intervalIntegrable _ _) (hct2.intervalIntegrable _ _)]
      refine intervalIntegral.integral_congr fun θ _ => by ring
    have hpt_bd : ∀ θ : ℝ,
        |(1 - ‖trunc U (pt R θ)‖ ^ 2) *
          (R * (-U.2.1 (pt R θ) * Real.sin θ + U.2.2 (pt R θ) * Real.cos θ) - (starRingEnd ℂ (ψ θ) * deriv ψ θ).im)| ≤
        (1 / t₀) * ‖Dτ θ‖ := by
      intro θ
      have htr_le : 0 ≤ 1 - ‖trunc U (pt R θ)‖ ^ 2 ∧ 1 - ‖trunc U (pt R θ)‖ ^ 2 ≤ 1 := by
        have h1 : ‖trunc U (pt R θ)‖ ≤ 1 := by
          unfold trunc; split_ifs with h
          · exact h
          · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self (lt_trans ht₀ (hcirc θ)).ne']
        exact ⟨by nlinarith [norm_nonneg (trunc U (pt R θ))], by nlinarith [norm_nonneg (trunc U (pt R θ))]⟩
      have hrel : (starRingEnd ℂ (ψ θ) * deriv ψ θ).im -
          R * (-U.2.1 (pt R θ) * Real.sin θ + U.2.2 (pt R θ) * Real.cos θ) =
          (starRingEnd ℂ (U.1 (pt R θ)) * Dτ θ).im / ‖U.1 (pt R θ)‖ ^ 2 := by
        have hpos_u : 0 < ‖U.1 (pt R θ)‖ := lt_trans ht₀ (hcirc θ)
        have hU_diff : HasDerivAt (fun t : ℝ => U.1 (pt R t)) (deriv (fun t : ℝ => U.1 (pt R t)) θ) θ :=
          ((hok.1.differentiable smTop_ne_zero (pt R θ)).comp θ (hpr.differentiable smTop_ne_zero θ)).hasDerivAt
        have hψ_im : (starRingEnd ℂ (ψ θ) * deriv ψ θ).im =
            (starRingEnd ℂ (U.1 (pt R θ)) * deriv (fun t : ℝ => U.1 (pt R t)) θ).im / ‖U.1 (pt R θ)‖ ^ 2 :=
          unit_proj_im_eq (fun t => U.1 (pt R t)) θ hU_diff hpos_u
        rw [hψ_im]
        have hsq_u : starRingEnd ℂ (U.1 (pt R θ)) * U.1 (pt R θ) = ((‖U.1 (pt R θ)‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow]
        have hdτ_eq : (starRingEnd ℂ (U.1 (pt R θ)) * Dτ θ).im =
            (starRingEnd ℂ (U.1 (pt R θ)) * deriv (fun t : ℝ => U.1 (pt R t)) θ).im -
            R * (-U.2.1 (pt R θ) * Real.sin θ + U.2.2 (pt R θ) * Real.cos θ) * ‖U.1 (pt R θ)‖ ^ 2 := by
          dsimp only [Dτ, circleDτ]
          rw [mul_sub, Complex.sub_im, show starRingEnd ℂ (U.1 (pt R θ)) *
              (Complex.I * ((R : ℂ) * (-(U.2.1 (pt R θ) : ℂ) * (Real.sin θ : ℂ) +
                (U.2.2 (pt R θ) : ℂ) * (Real.cos θ : ℂ))) * U.1 (pt R θ)) =
              Complex.I * ((R * (-U.2.1 (pt R θ) * Real.sin θ + U.2.2 (pt R θ) * Real.cos θ) : ℝ) : ℂ) *
                (starRingEnd ℂ (U.1 (pt R θ)) * U.1 (pt R θ)) by push_cast; ring, hsq_u]
          simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
        rw [hdτ_eq]; field_simp [hpos_u.ne']
      rw [abs_mul, abs_of_nonneg htr_le.1, abs_sub_comm, hrel, abs_div, abs_of_pos (sq_pos_of_pos (lt_trans ht₀ (hcirc θ)))]
      calc (1 - ‖trunc U (pt R θ)‖ ^ 2) * (|(starRingEnd ℂ (U.1 (pt R θ)) * Dτ θ).im| / ‖U.1 (pt R θ)‖ ^ 2)
          ≤ 1 * (‖U.1 (pt R θ)‖ * ‖Dτ θ‖ / ‖U.1 (pt R θ)‖ ^ 2) := by
            gcongr; exact htr_le.2
            exact (Complex.abs_im_le_norm _).trans (by rw [norm_mul, Complex.norm_conj])
        _ = ‖Dτ θ‖ / ‖U.1 (pt R θ)‖ := by field_simp [(lt_trans ht₀ (hcirc θ)).ne']
        _ ≤ (1 / t₀) * ‖Dτ θ‖ := by rw [one_div_mul_eq_div]; gcongr; exact (hcirc θ).le
    rw [h1, abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi))]
    have hcont_l : Continuous (fun θ : ℝ =>
        (1 - ‖trunc U (pt R θ)‖ ^ 2) *
          (R * (-U.2.1 (pt R θ) * Real.sin θ + U.2.2 (pt R θ) * Real.cos θ) - (starRingEnd ℂ (ψ θ) * deriv ψ θ).im)) := by
      have htr_c : Continuous (fun θ : ℝ => ‖trunc U (pt R θ)‖) := by
        have : (fun θ : ℝ => ‖trunc U (pt R θ)‖) = fun θ => min 1 ‖U.1 (pt R θ)‖ := funext fun θ => by
          unfold trunc; split_ifs with h
          · exact (min_eq_right h).symm
          · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
              div_self (lt_trans ht₀ (hcirc θ)).ne', min_eq_left (le_of_not_ge h)]
        rw [this]; exact continuous_const.min (continuous_norm.comp (hok.1.continuous.comp hpr.continuous))
      have hA_c : Continuous (fun θ : ℝ => R * (-U.2.1 (pt R θ) * Real.sin θ + U.2.2 (pt R θ) * Real.cos θ)) :=
        continuous_const.mul (((hok.2.1.continuous.comp hpr.continuous).neg.mul Real.continuous_sin).add
          ((hok.2.2.continuous.comp hpr.continuous).mul Real.continuous_cos))
      have hψ_ic : Continuous (fun θ : ℝ => (starRingEnd ℂ (ψ θ) * deriv ψ θ).im) :=
        Complex.continuous_im.comp ((Complex.continuous_conj.comp hψ_cd.continuous).mul (hψ_cd.continuous_deriv le_rfl))
      exact (continuous_const.sub (htr_c.pow 2)).mul (hA_c.sub hψ_ic)
    have hbd1 : |∫ θ in (0 : ℝ)..(2 * Real.pi),
        (1 - ‖trunc U (pt R θ)‖ ^ 2) *
          (R * (-U.2.1 (pt R θ) * Real.sin θ + U.2.2 (pt R θ) * Real.cos θ) - (starRingEnd ℂ (ψ θ) * deriv ψ θ).im)| ≤
        (1 / t₀) * Real.sqrt (4 * Real.pi * (R * Ien R)) := by
      calc |∫ θ in (0 : ℝ)..(2 * Real.pi), _|
          ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), |_| := intervalIntegral.abs_integral_le_integral_abs (by linarith [Real.pi_pos])
        _ ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), (1 / t₀) * ‖Dτ θ‖ :=
            intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) (hcont_l.abs.intervalIntegrable _ _)
              ((continuous_const.mul (continuous_norm.comp hDτ_cont)).intervalIntegrable _ _) fun θ _ => hpt_bd θ
        _ = (1 / t₀) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖Dτ θ‖ := intervalIntegral.integral_const_mul _ _
        _ ≤ (1 / t₀) * Real.sqrt (4 * Real.pi * (R * Ien R)) := by gcongr
    have hε3 : ε ≤ 1 / (64 * Real.pi * (1 / t₀) ^ 2) :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    have hsmall : (1 / (2 * Real.pi)) * ((1 / t₀) * Real.sqrt (4 * Real.pi * (R * Ien R))) < 1 / 4 := by
      have hsq : ((1 / (2 * Real.pi)) * ((1 / t₀) * Real.sqrt (4 * Real.pi * (R * Ien R)))) ^ 2 < (1 / 4) ^ 2 := by
        have hIen_nn : 0 ≤ Ien R := mul_nonneg hR_pos.le
          (intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun _ _ => dens_nonneg hell.le U _)
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
        have hlt_r : 4 * Real.pi * (R * Ien R) < 8 * Real.pi * ε := by nlinarith [Real.pi_pos]
        have hbound : (1 / (2 * Real.pi)) ^ 2 * ((1 / t₀) ^ 2 * (8 * Real.pi * ε)) ≤ (1 / 4) ^ 2 := by
          have h8 : 8 * Real.pi * ε ≤ 8 * Real.pi / (64 * Real.pi * (1 / t₀) ^ 2) := by
            have := mul_le_mul_of_nonneg_left hε3 (show 0 ≤ 8 * Real.pi by positivity)
            rwa [mul_one_div] at this
          calc (1 / (2 * Real.pi)) ^ 2 * ((1 / t₀) ^ 2 * (8 * Real.pi * ε))
              ≤ (1 / (2 * Real.pi)) ^ 2 * ((1 / t₀) ^ 2 * (8 * Real.pi / (64 * Real.pi * (1 / t₀) ^ 2))) := by gcongr
            _ = 1 / (32 * Real.pi ^ 2) := by field_simp [Real.pi_pos.ne', ht₀.ne']; ring
            _ ≤ (1 / 4) ^ 2 := by
                have hpi : 3 ≤ Real.pi := by linarith [Real.pi_gt_three]
                rw [show (1 / 4 : ℝ) ^ 2 = 1 / 16 by norm_num, div_le_div_iff₀ (by positivity) (by norm_num)]
                nlinarith
        have : (1 / (2 * Real.pi)) ^ 2 * ((1 / t₀) ^ 2 * (4 * Real.pi * (R * Ien R))) <
            (1 / (2 * Real.pi)) ^ 2 * ((1 / t₀) ^ 2 * (8 * Real.pi * ε)) := by gcongr
        linarith
      have h_sq_lt : ((1 / (2 * Real.pi)) * ((1 / t₀) * Real.sqrt (4 * Real.pi * (R * Ien R)))) ^ 2 < (1 / 4 : ℝ) ^ 2 := hsq
      exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) h_sq_lt
    exact lt_of_le_of_lt (by gcongr) hsmall
  have hdeg_close : |(∫ r in (0 : ℝ)..R, Ideg r) - (n : ℝ)| < 1 / 4 := by
    rw [intervalIntegral.integral_of_le hR_pos.le]
    have hM := hM₂ R (le_trans (le_max_right _ _) (le_trans hR₁_ge hR_mem.1))
    rwa [Real.dist_eq] at hM
  have hm_eq_n : m = n := int_eq_of_close (∫ r in (0 : ℝ)..R, Ideg r) m n hdiff_wind hdeg_close
  refine ⟨R, le_trans (le_max_left _ _) (le_trans hR₁_ge hR_mem.1), hne1, hcirc, ?_⟩
  rw [hm, hm_eq_n]

end GeoSmoothTypeOne

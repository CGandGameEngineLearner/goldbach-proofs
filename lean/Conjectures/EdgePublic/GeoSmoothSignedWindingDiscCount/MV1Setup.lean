import Mathlib
import Conjectures.EdgePublic.GeoMovingDiscOscillation.MP2Boundary
import Conjectures.EdgePublic.GeoSampleFieldSecondTerm.InteriorBound
import Conjectures.EdgePublic.GeoMovingDiscOscillation.HomogDefs
import Conjectures.EdgePublic.GeoSmoothSignedWindingDiscCount.MV1AnalyticBase

open MeasureTheory Filter Topology Real
open scoped ContDiff

namespace GeoMV1

open GeoFreeBdy

/-- `a priori` interior bounds for `MV1` (`0 < l ≤ u < 1`, `h = b κ²`, `K = √2 κ`). -/
theorem mv1_a_priori {Ω : Set ℂ} (hΩ : SmoothDom Ω) {l u : ℝ}
    (hl : 0 < l) (hlu : l ≤ u) (_hu : u < 1) :
    ∃ C_ψ C_m D₀ M₀ : ℝ, 0 < C_ψ ∧ 0 < C_m ∧ 10 ≤ D₀ ∧ 1 ≤ M₀ ∧
      ∀ {κ b : ℝ}, M₀ ≤ κ → b ∈ Set.Icc l u →
        let h := b * κ ^ 2
        let K := Real.sqrt 2 * κ
        ∀ {U : Field}, GeoMovingDisc.hMin Ω K h U →
        ∀ (z : ℂ) (R : ℝ), 0 < R → Metric.ball z ((R + D₀) / Real.sqrt h) ⊆ Ω →
        (∀ x ∈ closure Ω, ‖U.1 x‖ ≤ 1) ∧
        (∀ x ∈ closure Ω, ‖covX U x‖ ^ 2 + ‖covY U x‖ ^ 2 ≤ C_ψ ^ 2 * h) ∧
        (∀ x ∈ Metric.ball z ((R + 9) / Real.sqrt h), |B U x - h| ≤ C_m) := by
  have hu_pos : 0 < u := lt_of_lt_of_le hl hlu
  set A : ℝ := u / 2
  have hA : 0 < A := by dsimp [A]; positivity
  obtain ⟨K₀, C_g, hK₀1, hCg_pos, hmp2⟩ := GeoMovingDisc.mp2_grad_bound hΩ hA
  obtain ⟨C_d, H_0, C_int, hCd1, _hCd_sA, hH01, hCint1, hmt⟩ :=
    GeoAnMI1.mt_interior_bound hΩ hA hCg_pos
  set L_max : ℝ := max 2 (Real.log (Real.sqrt (2 / l)))
  have hLmax_ge2 : 2 ≤ L_max := le_max_left _ _
  have hLmax_pos : 0 < L_max := by linarith
  set C_ψ : ℝ := C_g * Real.sqrt (2 / l)
  set C_m : ℝ := (1 / 2 : ℝ) * Real.log (Real.sqrt (2 / l) * C_d * Real.sqrt L_max) + C_int + 1
  set D₀ : ℝ := 16 * C_d * Real.sqrt L_max + 10
  set M₀ : ℝ := max (max 1 K₀) (Real.sqrt (H_0 * L_max / l) + 1)
  have hCψ_pos : 0 < C_ψ := by dsimp [C_ψ]; positivity
  have hCm_pos : 0 < C_m := by
    dsimp [C_m]
    have harg : 1 ≤ Real.sqrt (2 / l) * C_d * Real.sqrt L_max := by
      have h1 : 1 ≤ Real.sqrt (2 / l) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by rw [le_div_iff₀ hl]; linarith)
      have h2 : 1 ≤ Real.sqrt L_max := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
      calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
        _ ≤ Real.sqrt (2 / l) * C_d * Real.sqrt L_max := by
            exact mul_le_mul (mul_le_mul h1 hCd1 zero_le_one (by linarith)) h2 zero_le_one (by positivity)
    have := Real.log_nonneg harg; linarith
  refine ⟨C_ψ, C_m, D₀, M₀, hCψ_pos, hCm_pos, by
    dsimp [D₀]; linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) (by linarith : 0 ≤ C_d)) (Real.sqrt_nonneg L_max)],
    le_trans (le_max_left _ _) (le_max_left _ _), ?_⟩
  intro κ b hκ hb h K U hm z R hR hball
  have hκ1 : 1 ≤ κ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hκ
  have hκ_pos : 0 < κ := lt_of_lt_of_le one_pos hκ1
  have hb_pos : 0 < b := lt_of_lt_of_le hl hb.1
  have hh_pos : 0 < h := by dsimp [h]; positivity
  have hsh_pos : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh_pos
  have hK_geK0 : K₀ ≤ K := by
    have hs2 : 1 ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have hκK0 : K₀ ≤ κ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hκ
    dsimp [K]; nlinarith
  have hK_ge1 : 1 ≤ K := le_trans hK₀1 hK_geK0
  have hK_pos : 0 < K := lt_of_lt_of_le one_pos hK_ge1
  have hKsq : K ^ 2 = 2 * κ ^ 2 := by
    dsimp [K]; rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hh_le_AK2 : h ≤ A * K ^ 2 := by
    rw [hKsq]; dsimp [h, A]; nlinarith [hb.2, sq_nonneg κ]
  have hQ_eq : K / Real.sqrt h = Real.sqrt (2 / b) := by
    have h1 : (K / Real.sqrt h) ^ 2 = 2 / b := by
      rw [div_pow, hKsq, Real.sq_sqrt hh_pos.le]; dsimp [h]; field_simp [hb_pos.ne', hκ_pos.ne']
    rw [← Real.sqrt_sq (by positivity : 0 ≤ K / Real.sqrt h), h1]
  have hQ_le : K / Real.sqrt h ≤ Real.sqrt (2 / l) := by
    rw [hQ_eq]; exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by norm_num) hl hb.1)
  have hL_le : max 2 (Real.log (K / Real.sqrt h)) ≤ L_max :=
    max_le_max_left 2 (Real.log_le_log (by positivity) hQ_le)
  have hH0L : H_0 * max 2 (Real.log (K / Real.sqrt h)) ≤ h := by
    have h1 : Real.sqrt (H_0 * L_max / l) ≤ κ :=
      le_trans (by linarith [le_max_right (max 1 K₀) (Real.sqrt (H_0 * L_max / l) + 1)]) hκ
    have h2 : H_0 * L_max / l ≤ κ ^ 2 := by
      rw [← Real.sq_sqrt (by positivity : 0 ≤ H_0 * L_max / l)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    have h3 : H_0 * L_max ≤ l * κ ^ 2 := by rw [div_le_iff₀ hl] at h2; linarith
    have h4 : l * κ ^ 2 ≤ h := by dsimp [h]; nlinarith [hb.1, sq_nonneg κ]
    exact (mul_le_mul_of_nonneg_left hL_le (by linarith)).trans (h3.trans h4)
  have hgrad := hmp2 hK_geK0 hh_pos hh_le_AK2 hm
  refine ⟨GeoMovingDisc.hP_norm_le_one hΩ hK_pos hm, ?_, ?_⟩
  · intro x hx
    have h1 := hgrad x hx
    have hK2_le : K ^ 2 ≤ (2 / l) * h := by
      rw [hKsq]; dsimp [h]; rw [div_mul_eq_mul_div, le_div_iff₀ hl]; nlinarith [hb.1, sq_nonneg κ]
    have hCψ_sq : C_ψ ^ 2 = C_g ^ 2 * (2 / l) := by
      dsimp [C_ψ]; rw [mul_pow, Real.sq_sqrt (by positivity)]
    rw [hCψ_sq]; nlinarith [sq_nonneg C_g]
  · intro x hx
    set L := max 2 (Real.log (K / Real.sqrt h))
    set d := C_d * Real.sqrt (L / h)
    have hd_le : d ≤ C_d * Real.sqrt L_max / Real.sqrt h := by
      dsimp [d]
      rw [Real.sqrt_div (by positivity : 0 ≤ L), mul_div_assoc]
      gcongr
    have hcb : Metric.closedBall x (16 * d) ⊆ Ω := fun y hy => by
      apply hball
      rw [Metric.mem_ball] at hx ⊢
      rw [Metric.mem_closedBall] at hy
      have htri := dist_triangle y x z
      have h16 : 16 * d ≤ 16 * C_d * Real.sqrt L_max / Real.sqrt h := by
        calc 16 * d ≤ 16 * (C_d * Real.sqrt L_max / Real.sqrt h) := by linarith
          _ = 16 * C_d * Real.sqrt L_max / Real.sqrt h := by ring
      have : (R + 9) / Real.sqrt h + 16 * C_d * Real.sqrt L_max / Real.sqrt h ≤
          (R + D₀) / Real.sqrt h := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (by dsimp [D₀]; linarith) hsh_pos.le
      linarith
    have hxΩ : x ∈ Ω := hcb (Metric.mem_closedBall_self (by dsimp [d]; positivity))
    have hmt_x := hmt hK_ge1 hh_pos hh_le_AK2 hH0L hm hgrad hxΩ hcb
    have hKd_le : K * d ≤ Real.sqrt (2 / l) * C_d * Real.sqrt L_max := by
      calc K * d ≤ K * (C_d * Real.sqrt L_max / Real.sqrt h) := by gcongr
        _ = (K / Real.sqrt h) * C_d * Real.sqrt L_max := by ring
        _ ≤ Real.sqrt (2 / l) * C_d * Real.sqrt L_max := by gcongr
    have hlog : Real.log (K * d) ≤ Real.log (Real.sqrt (2 / l) * C_d * Real.sqrt L_max) :=
      Real.log_le_log (by dsimp [d]; positivity) hKd_le
    dsimp [C_m]; linarith

/-- Magnetic-length rescaling centered at `x₀` with scale `√h`. -/
noncomputable def rescaleField (U : Field) (x₀ : ℂ) (h : ℝ) : Field :=
  (fun X => U.1 (x₀ + X / (Real.sqrt h : ℂ)),
   fun X => U.2.1 (x₀ + X / (Real.sqrt h : ℂ)) / Real.sqrt h,
   fun X => U.2.2 (x₀ + X / (Real.sqrt h : ℂ)) / Real.sqrt h)

lemma okS_rescaleField {U : Field} (hU : okS U) (x₀ : ℂ) (h : ℝ) :
    okS (rescaleField U x₀ h) := by
  have hm : ContDiff ℝ sm (fun X : ℂ => x₀ + X / (Real.sqrt h : ℂ)) :=
    contDiff_const.add (contDiff_id.div_const _)
  exact ⟨hU.1.comp hm, (hU.2.1.comp hm).div_const _, (hU.2.2.comp hm).div_const _⟩

lemma covX_rescaleField {U : Field} (hU : okS U) (x₀ : ℂ) {h : ℝ} (hh : 0 < h) (X : ℂ) :
    covX (rescaleField U x₀ h) X = covX U (x₀ + X / (Real.sqrt h : ℂ)) / (Real.sqrt h : ℂ) := by
  have hsh : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  unfold covX rescaleField
  have hd : HasDerivAt (fun t : ℝ => U.1 (x₀ + (X + (t : ℂ)) / (Real.sqrt h : ℂ)))
      (dxc U.1 (x₀ + X / (Real.sqrt h : ℂ)) / (Real.sqrt h : ℂ)) 0 := by
    have hg : HasDerivAt (fun t : ℝ => (x₀ + X / (Real.sqrt h : ℂ)) + ((t / Real.sqrt h : ℝ) : ℂ))
        (((1 / Real.sqrt h : ℝ) : ℂ)) 0 := by
      have h1 := ((hasDerivAt_id (0 : ℝ)).div_const (Real.sqrt h))
      simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 h1).const_add (x₀ + X / (Real.sqrt h : ℂ))
    have hfd := HasFDerivAt.comp_hasDerivAt 0
      (by simpa using (diff_of_sm hU.1 (x₀ + X / (Real.sqrt h : ℂ))).hasFDerivAt) hg
    have hval : fderiv ℝ U.1 (x₀ + X / (Real.sqrt h : ℂ)) (((1 / Real.sqrt h : ℝ) : ℂ)) =
        dxc U.1 (x₀ + X / (Real.sqrt h : ℂ)) / (Real.sqrt h : ℂ) := by
      rw [show (((1 / Real.sqrt h : ℝ) : ℂ)) = (1 / Real.sqrt h : ℝ) • (1 : ℂ) by
        simp [Complex.real_smul]]
      rw [map_smul, Complex.real_smul, ← deriv_x_eq_fderiv (diff_of_sm hU.1 _)]
      unfold dxc; push_cast; ring
    rw [hval] at hfd
    refine hfd.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    simp only [Function.comp_apply]; push_cast; ring
  rw [hd.deriv]; unfold dxc; push_cast; ring

lemma covY_rescaleField {U : Field} (hU : okS U) (x₀ : ℂ) {h : ℝ} (hh : 0 < h) (X : ℂ) :
    covY (rescaleField U x₀ h) X = covY U (x₀ + X / (Real.sqrt h : ℂ)) / (Real.sqrt h : ℂ) := by
  have hsh : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  unfold covY rescaleField
  have hd : HasDerivAt (fun t : ℝ => U.1 (x₀ + (X + Complex.I * (t : ℂ)) / (Real.sqrt h : ℂ)))
      (dyc U.1 (x₀ + X / (Real.sqrt h : ℂ)) / (Real.sqrt h : ℂ)) 0 := by
    have hg : HasDerivAt (fun t : ℝ => (x₀ + X / (Real.sqrt h : ℂ)) + Complex.I * ((t / Real.sqrt h : ℝ) : ℂ))
        ((1 / Real.sqrt h : ℝ) • Complex.I) 0 := by
      have h1 := ((hasDerivAt_id (0 : ℝ)).div_const (Real.sqrt h))
      have h2 := ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 h1).const_mul Complex.I).const_add (x₀ + X / (Real.sqrt h : ℂ))
      simpa [Complex.real_smul, mul_comm] using h2
    have hfd := HasFDerivAt.comp_hasDerivAt 0
      (by simpa using (diff_of_sm hU.1 (x₀ + X / (Real.sqrt h : ℂ))).hasFDerivAt) hg
    have hval : fderiv ℝ U.1 (x₀ + X / (Real.sqrt h : ℂ)) ((1 / Real.sqrt h : ℝ) • Complex.I) =
        dyc U.1 (x₀ + X / (Real.sqrt h : ℂ)) / (Real.sqrt h : ℂ) := by
      rw [map_smul, Complex.real_smul, ← deriv_y_eq_fderiv (diff_of_sm hU.1 _)]
      unfold dyc; push_cast; ring
    rw [hval] at hfd
    refine hfd.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    simp only [Function.comp_apply]; push_cast; ring
  rw [hd.deriv]; unfold dyc; push_cast; ring

lemma B_rescaleField {U : Field} (hU : okS U) (x₀ : ℂ) {h : ℝ} (hh : 0 < h) (X : ℂ) :
    B (rescaleField U x₀ h) X = B U (x₀ + X / (Real.sqrt h : ℂ)) / h := by
  have hsh : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  have hdx_s : ∀ f : ℂ → ℝ, ContDiff ℝ sm f →
      dx (fun Y => f (x₀ + Y / (Real.sqrt h : ℂ)) / Real.sqrt h) X =
        dx f (x₀ + X / (Real.sqrt h : ℂ)) / h := fun f hf => by
    have hg : HasDerivAt (fun t : ℝ => (x₀ + X / (Real.sqrt h : ℂ)) + ((t / Real.sqrt h : ℝ) : ℂ))
        (((1 / Real.sqrt h : ℝ) : ℂ)) 0 :=
      (HasDerivAt.ofReal_comp ((hasDerivAt_id (0 : ℝ)).div_const (Real.sqrt h))).const_add _
    have hfd := HasFDerivAt.comp_hasDerivAt 0
      (by simpa only [zero_div, Complex.ofReal_zero, add_zero] using
        (diff_of_sm hf (x₀ + X / (Real.sqrt h : ℂ))).hasFDerivAt) hg
    have hval0 : fderiv ℝ f (x₀ + X / (Real.sqrt h : ℂ)) (((1 / Real.sqrt h : ℝ) : ℂ)) =
        dx f (x₀ + X / (Real.sqrt h : ℂ)) / Real.sqrt h := by
      rw [show (((1 / Real.sqrt h : ℝ) : ℂ)) = (1 / Real.sqrt h : ℝ) • (1 : ℂ) by simp [Complex.real_smul],
          map_smul, smul_eq_mul, ← dx_eq_fderiv (diff_of_sm hf _)]; ring
    rw [hval0] at hfd
    have h2' : HasDerivAt (fun t : ℝ => f (x₀ + (X + (t : ℂ)) / (Real.sqrt h : ℂ)) / Real.sqrt h)
        (dx f (x₀ + X / (Real.sqrt h : ℂ)) / Real.sqrt h / Real.sqrt h) 0 :=
      (hfd.div_const (Real.sqrt h)).congr_of_eventuallyEq (Eventually.of_forall fun t => by
        simp only [Function.comp_apply]; exact congrArg (fun z => f z / Real.sqrt h) (by push_cast; ring))
    change deriv (fun t : ℝ => f (x₀ + (X + (t : ℂ)) / (Real.sqrt h : ℂ)) / Real.sqrt h) 0 = _
    rw [h2'.deriv, div_div, Real.mul_self_sqrt hh.le]
  have hdy_s : ∀ f : ℂ → ℝ, ContDiff ℝ sm f →
      dy (fun Y => f (x₀ + Y / (Real.sqrt h : ℂ)) / Real.sqrt h) X =
        dy f (x₀ + X / (Real.sqrt h : ℂ)) / h := fun f hf => by
    have hg : HasDerivAt (fun t : ℝ => (x₀ + X / (Real.sqrt h : ℂ)) + Complex.I * ((t / Real.sqrt h : ℝ) : ℂ))
        ((1 / Real.sqrt h : ℝ) • Complex.I) 0 := by
      have h1 := (HasDerivAt.ofReal_comp ((hasDerivAt_id (0 : ℝ)).div_const (Real.sqrt h))).const_mul Complex.I
      exact (h1.const_add _).congr_deriv (by rw [Complex.real_smul]; push_cast; ring)
    have hfd := HasFDerivAt.comp_hasDerivAt 0
      (by simpa only [zero_div, Complex.ofReal_zero, mul_zero, add_zero] using
        (diff_of_sm hf (x₀ + X / (Real.sqrt h : ℂ))).hasFDerivAt) hg
    have hval0 : fderiv ℝ f (x₀ + X / (Real.sqrt h : ℂ)) ((1 / Real.sqrt h : ℝ) • Complex.I) =
        dy f (x₀ + X / (Real.sqrt h : ℂ)) / Real.sqrt h := by
      rw [map_smul, smul_eq_mul, ← dy_eq_fderiv (diff_of_sm hf _)]; ring
    rw [hval0] at hfd
    have h2' : HasDerivAt (fun t : ℝ => f (x₀ + (X + Complex.I * (t : ℂ)) / (Real.sqrt h : ℂ)) / Real.sqrt h)
        (dy f (x₀ + X / (Real.sqrt h : ℂ)) / Real.sqrt h / Real.sqrt h) 0 :=
      (hfd.div_const (Real.sqrt h)).congr_of_eventuallyEq (Eventually.of_forall fun t => by
        simp only [Function.comp_apply]; exact congrArg (fun z => f z / Real.sqrt h) (by push_cast; ring))
    change deriv (fun t : ℝ => f (x₀ + (X + Complex.I * (t : ℂ)) / (Real.sqrt h : ℂ)) / Real.sqrt h) 0 = _
    rw [h2'.deriv, div_div, Real.mul_self_sqrt hh.le]
  unfold B rescaleField
  rw [hdx_s U.2.2 hU.2.2, hdy_s U.2.1 hU.2.1]; ring

/-- Radial gauge phase `φ(X) = ∫_0^1 (X.re * a₁(tX) + X.im * a₂(tX)) dt`. -/
noncomputable def radGaugePhase (W : Field) (X : ℂ) : ℝ :=
  ∫ t in (0 : ℝ)..1, (X.re * W.2.1 ((t : ℂ) * X) + X.im * W.2.2 ((t : ℂ) * X))

/-- Radial gauge transformation centered at `0`. -/
noncomputable def radGauge (W : Field) : Field :=
  (fun X => Complex.exp (-Complex.I * (radGaugePhase W X : ℂ)) * W.1 X,
   fun X => -X.im * ∫ t in (0 : ℝ)..1, t * B W ((t : ℂ) * X),
   fun X => X.re * ∫ t in (0 : ℝ)..1, t * B W ((t : ℂ) * X))

lemma contDiff_radGauge_int (f : ℂ → ℝ) (hf : ContDiff ℝ sm f) :
    ContDiff ℝ sm (fun X : ℂ => ∫ t in (0 : ℝ)..1, t * f ((t : ℂ) * X)) := by
  have hc : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℂ × ℝ => p.2 * f ((p.2 : ℂ) * p.1)) :=
    contDiff_snd.mul (hf.comp ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_fst))
  exact hc.parametric_intervalIntegral

lemma contDiff_radGaugePhase {W : Field} (hW : okS W) : ContDiff ℝ sm (radGaugePhase W) := by
  have hc : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℂ × ℝ =>
      p.1.re * W.2.1 ((p.2 : ℂ) * p.1) + p.1.im * W.2.2 ((p.2 : ℂ) * p.1)) :=
    ((Complex.reCLM.contDiff.comp contDiff_fst).mul
      (hW.2.1.comp ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_fst))).add
    ((Complex.imCLM.contDiff.comp contDiff_fst).mul
      (hW.2.2.comp ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_fst)))
  exact hc.parametric_intervalIntegral

lemma okS_radGauge {W : Field} (hW : okS W) : okS (radGauge W) := by
  have hφ := contDiff_radGaugePhase hW
  have hB := contDiff_radGauge_int (B W) (contDiff_B hW)
  refine ⟨(Complex.contDiff_exp.comp (contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp hφ))).mul hW.1,
    Complex.imCLM.contDiff.neg.mul hB,
    Complex.reCLM.contDiff.mul hB⟩

/-- Exact radial-gauge identity: `dx (radGaugePhase W) = a₁ - a₁'` and `dy (radGaugePhase W) = a₂ - a₂'`. -/
lemma grad_radGaugePhase {W : Field} (hW : okS W) (X : ℂ) :
    W.2.1 X - dx (radGaugePhase W) X = (radGauge W).2.1 X ∧
    W.2.2 X - dy (radGaugePhase W) X = (radGauge W).2.2 X := by
  -- Differentiate `∫_0^1 (X.re * a₁(tX) + X.im * a₂(tX)) dt` in `X.re`:
  -- `∫_0^1 (a₁(tX) + t X.re ∂_x a₁(tX) + t X.im ∂_x a₂(tX)) dt`
  -- `= ∫_0^1 d/dt (t a₁(tX)) dt + X.im ∫_0^1 t (∂_x a₂(tX) - ∂_y a₁(tX)) dt`
  -- `= a₁(X) + X.im ∫_0^1 t B(tX) dt`.
  have hdx_pt : HasDerivAt (fun s : ℝ => radGaugePhase W (X + (s : ℂ)))
      (W.2.1 X + X.im * ∫ t in (0 : ℝ)..1, t * B W ((t : ℂ) * X)) 0 := by
    let F : ℝ → ℝ → ℝ := fun s t =>
      (X.re + s) * W.2.1 ((t : ℂ) * (X + (s : ℂ))) + X.im * W.2.2 ((t : ℂ) * (X + (s : ℂ)))
    let F' : ℝ → ℝ → ℝ := fun s t =>
      W.2.1 ((t : ℂ) * (X + (s : ℂ))) +
      t * (X.re + s) * dx W.2.1 ((t : ℂ) * (X + (s : ℂ))) +
      t * X.im * dx W.2.2 ((t : ℂ) * (X + (s : ℂ)))
    have hK_c : IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
      isCompact_Icc.prod isCompact_Icc
    have hF'_cont : Continuous (Function.uncurry F') := by
      dsimp [F', Function.uncurry]
      have harg : Continuous (fun p : ℝ × ℝ => (p.2 : ℂ) * (X + (p.1 : ℂ))) := by fun_prop
      exact (((cont_of_sm hW.2.1).comp harg).add
        ((continuous_snd.mul (continuous_const.add continuous_fst)).mul
          ((cont_of_sm (contDiff_dx hW.2.1)).comp harg))).add
        ((continuous_snd.mul continuous_const).mul
          ((cont_of_sm (contDiff_dx hW.2.2)).comp harg))
    obtain ⟨M, hM⟩ := hK_c.exists_bound_of_continuousOn hF'_cont.continuousOn
    have hd_s : ∀ s ∈ Metric.ball (0 : ℝ) 1, ∀ t ∈ Set.uIoc (0 : ℝ) 1,
        HasDerivAt (fun u => F u t) (F' s t) s := fun s _ t _ => by
      have hlin : ∀ f : ℂ → ℝ, ContDiff ℝ sm f →
          HasDerivAt (fun u : ℝ => f ((t : ℂ) * (X + (u : ℂ))))
            (t * dx f ((t : ℂ) * (X + (s : ℂ)))) s := fun f hf => by
        have h1 := hasDerivAt_x hf ((t : ℂ) * X) (t * s)
        have h2 := h1.comp s ((hasDerivAt_id s).const_mul t)
        have heq_pt : (t : ℂ) * X + ((t * s : ℝ) : ℂ) = (t : ℂ) * (X + (s : ℂ)) := by push_cast; ring
        refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun u => by
          simp only [Function.comp_apply]; exact congrArg f (by push_cast; ring))).congr_deriv ?_
        rw [heq_pt]; ring
      have h1 : HasDerivAt (fun u : ℝ => (X.re + u) * W.2.1 ((t : ℂ) * (X + (u : ℂ))))
          (1 * W.2.1 ((t : ℂ) * (X + (s : ℂ))) + (X.re + s) * (t * dx W.2.1 ((t : ℂ) * (X + (s : ℂ))))) s :=
        ((hasDerivAt_id s).const_add X.re).mul (hlin W.2.1 hW.2.1)
      have h2 : HasDerivAt (fun u : ℝ => X.im * W.2.2 ((t : ℂ) * (X + (u : ℂ))))
          (X.im * (t * dx W.2.2 ((t : ℂ) * (X + (s : ℂ))))) s :=
        (hlin W.2.2 hW.2.2).const_mul X.im
      exact (h1.add h2).congr_deriv (by dsimp [F']; ring)
    have hbd : ∀ s ∈ Metric.ball (0 : ℝ) 1, ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖F' s t‖ ≤ M :=
      fun s hs t ht => by
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
        exact hM (s, t) ⟨⟨by linarith [abs_lt.mp hs], by linarith [abs_lt.mp hs]⟩,
          ⟨ht.1.le, ht.2⟩⟩
    have hF_cont : ∀ s : ℝ, Continuous (fun t : ℝ => F s t) := fun s => by
      dsimp [F]
      have harg : Continuous (fun t : ℝ => (t : ℂ) * (X + (s : ℂ))) := by fun_prop
      exact (continuous_const.mul ((cont_of_sm hW.2.1).comp harg)).add
        (continuous_const.mul ((cont_of_sm hW.2.2).comp harg))
    have hdiff := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds 0 one_pos)
      (Eventually.of_forall fun s => (hF_cont s).aestronglyMeasurable)
      ((hF_cont 0).intervalIntegrable 0 1)
      ((hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall fun t ht s hs => hbd s hs t ht)
      (intervalIntegrable_const (μ := volume))
      (Eventually.of_forall fun t ht s hs => hd_s s hs t ht)).2
    have hftc : ∫ t in (0 : ℝ)..1,
        (W.2.1 ((t : ℂ) * X) + t * X.re * dx W.2.1 ((t : ℂ) * X) +
         t * X.im * dy W.2.1 ((t : ℂ) * X)) = W.2.1 X := by
      have hd_t : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun r : ℝ => r * W.2.1 ((r : ℂ) * X))
            (W.2.1 ((t : ℂ) * X) + t * X.re * dx W.2.1 ((t : ℂ) * X) +
             t * X.im * dy W.2.1 ((t : ℂ) * X)) t := fun t _ => by
        have hlin : HasDerivAt (fun r : ℝ => (r : ℂ) * X) X t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const X
        have h1 : HasDerivAt (fun r : ℝ => W.2.1 ((r : ℂ) * X))
            (X.re * dx W.2.1 ((t : ℂ) * X) + X.im * dy W.2.1 ((t : ℂ) * X)) t := by
          refine (HasFDerivAt.comp_hasDerivAt t (diff_of_sm hW.2.1 _).hasFDerivAt hlin).congr_deriv ?_
          have hX : X = X.re • (1 : ℂ) + X.im • Complex.I := by apply Complex.ext <;> simp
          conv_lhs => rw [hX]
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
              ← dx_eq_fderiv (diff_of_sm hW.2.1 _), ← dy_eq_fderiv (diff_of_sm hW.2.1 _), ← hX]
        exact ((hasDerivAt_id t).mul h1).congr_deriv (by dsimp only [id]; ring)
      have harg : Continuous (fun t : ℝ => (t : ℂ) * X) := by fun_prop
      have hci : IntervalIntegrable (fun t : ℝ =>
          W.2.1 ((t : ℂ) * X) + t * X.re * dx W.2.1 ((t : ℂ) * X) +
          t * X.im * dy W.2.1 ((t : ℂ) * X)) volume 0 1 :=
        ((((cont_of_sm hW.2.1).comp harg).add
          ((continuous_id.mul continuous_const).mul ((cont_of_sm (contDiff_dx hW.2.1)).comp harg))).add
          ((continuous_id.mul continuous_const).mul ((cont_of_sm (contDiff_dy hW.2.1)).comp harg))).intervalIntegrable 0 1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_t hci]; simp
    have hval_int : ∫ t in (0 : ℝ)..1, F' 0 t =
        W.2.1 X + X.im * ∫ t in (0 : ℝ)..1, t * B W ((t : ℂ) * X) := by
      have hrew : (fun t : ℝ => F' 0 t) = fun t : ℝ =>
          (W.2.1 ((t : ℂ) * X) + t * X.re * dx W.2.1 ((t : ℂ) * X) +
           t * X.im * dy W.2.1 ((t : ℂ) * X)) +
          X.im * (t * B W ((t : ℂ) * X)) := funext fun t => by
        dsimp [F', B]; simp; ring
      have harg : Continuous (fun t : ℝ => (t : ℂ) * X) := by fun_prop
      have hi1 : IntervalIntegrable (fun t : ℝ =>
          W.2.1 ((t : ℂ) * X) + t * X.re * dx W.2.1 ((t : ℂ) * X) +
          t * X.im * dy W.2.1 ((t : ℂ) * X)) volume 0 1 :=
        ((((cont_of_sm hW.2.1).comp harg).add
          ((continuous_id.mul continuous_const).mul ((cont_of_sm (contDiff_dx hW.2.1)).comp harg))).add
          ((continuous_id.mul continuous_const).mul ((cont_of_sm (contDiff_dy hW.2.1)).comp harg))).intervalIntegrable 0 1
      have hi2 : IntervalIntegrable (fun t : ℝ => X.im * (t * B W ((t : ℂ) * X))) volume 0 1 :=
        (continuous_const.mul (continuous_id.mul ((cont_of_sm (contDiff_B hW)).comp harg))).intervalIntegrable 0 1
      rw [hrew, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul, hftc]
    rw [hval_int] at hdiff
    exact hdiff.congr_of_eventuallyEq (Eventually.of_forall fun s => by
      dsimp [radGaugePhase, F]; congr 1; ext t; simp)
  have hdy_pt : HasDerivAt (fun s : ℝ => radGaugePhase W (X + Complex.I * (s : ℂ)))
      (W.2.2 X - X.re * ∫ t in (0 : ℝ)..1, t * B W ((t : ℂ) * X)) 0 := by
    let F : ℝ → ℝ → ℝ := fun s t =>
      X.re * W.2.1 ((t : ℂ) * (X + Complex.I * (s : ℂ))) +
      (X.im + s) * W.2.2 ((t : ℂ) * (X + Complex.I * (s : ℂ)))
    let F' : ℝ → ℝ → ℝ := fun s t =>
      W.2.2 ((t : ℂ) * (X + Complex.I * (s : ℂ))) +
      t * X.re * dy W.2.1 ((t : ℂ) * (X + Complex.I * (s : ℂ))) +
      t * (X.im + s) * dy W.2.2 ((t : ℂ) * (X + Complex.I * (s : ℂ)))
    have hK_c : IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
      isCompact_Icc.prod isCompact_Icc
    have hF'_cont : Continuous (Function.uncurry F') := by
      dsimp [F', Function.uncurry]
      have harg : Continuous (fun p : ℝ × ℝ => (p.2 : ℂ) * (X + Complex.I * (p.1 : ℂ))) := by fun_prop
      exact (((cont_of_sm hW.2.2).comp harg).add
        ((continuous_snd.mul continuous_const).mul
          ((cont_of_sm (contDiff_dy hW.2.1)).comp harg))).add
        ((continuous_snd.mul (continuous_const.add continuous_fst)).mul
          ((cont_of_sm (contDiff_dy hW.2.2)).comp harg))
    obtain ⟨M, hM⟩ := hK_c.exists_bound_of_continuousOn hF'_cont.continuousOn
    have hd_s : ∀ s ∈ Metric.ball (0 : ℝ) 1, ∀ t ∈ Set.uIoc (0 : ℝ) 1,
        HasDerivAt (fun u => F u t) (F' s t) s := fun s _ t _ => by
      have hlin : ∀ f : ℂ → ℝ, ContDiff ℝ sm f →
          HasDerivAt (fun u : ℝ => f ((t : ℂ) * (X + Complex.I * (u : ℂ))))
            (t * dy f ((t : ℂ) * (X + Complex.I * (s : ℂ)))) s := fun f hf => by
        have h1 := hasDerivAt_y hf ((t : ℂ) * X) (t * s)
        have h2 := h1.comp s ((hasDerivAt_id s).const_mul t)
        have heq_pt : (t : ℂ) * X + Complex.I * ((t * s : ℝ) : ℂ) =
            (t : ℂ) * (X + Complex.I * (s : ℂ)) := by push_cast; ring
        refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun u => by
          simp only [Function.comp_apply]; exact congrArg f (by push_cast; ring))).congr_deriv ?_
        rw [heq_pt]; ring
      have h1 : HasDerivAt (fun u : ℝ => X.re * W.2.1 ((t : ℂ) * (X + Complex.I * (u : ℂ))))
          (X.re * (t * dy W.2.1 ((t : ℂ) * (X + Complex.I * (s : ℂ))))) s :=
        (hlin W.2.1 hW.2.1).const_mul X.re
      have h2 : HasDerivAt (fun u : ℝ => (X.im + u) * W.2.2 ((t : ℂ) * (X + Complex.I * (u : ℂ))))
          (1 * W.2.2 ((t : ℂ) * (X + Complex.I * (s : ℂ))) +
            (X.im + s) * (t * dy W.2.2 ((t : ℂ) * (X + Complex.I * (s : ℂ))))) s :=
        ((hasDerivAt_id s).const_add X.im).mul (hlin W.2.2 hW.2.2)
      exact (h1.add h2).congr_deriv (by dsimp [F']; ring)
    have hbd : ∀ s ∈ Metric.ball (0 : ℝ) 1, ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖F' s t‖ ≤ M :=
      fun s hs t ht => by
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
        exact hM (s, t) ⟨⟨by linarith [abs_lt.mp hs], by linarith [abs_lt.mp hs]⟩,
          ⟨ht.1.le, ht.2⟩⟩
    have hF_cont : ∀ s : ℝ, Continuous (fun t : ℝ => F s t) := fun s => by
      dsimp [F]
      have harg : Continuous (fun t : ℝ => (t : ℂ) * (X + Complex.I * (s : ℂ))) := by fun_prop
      exact (continuous_const.mul ((cont_of_sm hW.2.1).comp harg)).add
        (continuous_const.mul ((cont_of_sm hW.2.2).comp harg))
    have hdiff := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds 0 one_pos)
      (Eventually.of_forall fun s => (hF_cont s).aestronglyMeasurable)
      ((hF_cont 0).intervalIntegrable 0 1)
      ((hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall fun t ht s hs => hbd s hs t ht)
      (intervalIntegrable_const (μ := volume))
      (Eventually.of_forall fun t ht s hs => hd_s s hs t ht)).2
    have hftc : ∫ t in (0 : ℝ)..1,
        (W.2.2 ((t : ℂ) * X) + t * X.re * dx W.2.2 ((t : ℂ) * X) +
         t * X.im * dy W.2.2 ((t : ℂ) * X)) = W.2.2 X := by
      have hd_t : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun r : ℝ => r * W.2.2 ((r : ℂ) * X))
            (W.2.2 ((t : ℂ) * X) + t * X.re * dx W.2.2 ((t : ℂ) * X) +
             t * X.im * dy W.2.2 ((t : ℂ) * X)) t := fun t _ => by
        have hlin : HasDerivAt (fun r : ℝ => (r : ℂ) * X) X t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const X
        have h1 : HasDerivAt (fun r : ℝ => W.2.2 ((r : ℂ) * X))
            (X.re * dx W.2.2 ((t : ℂ) * X) + X.im * dy W.2.2 ((t : ℂ) * X)) t := by
          refine (HasFDerivAt.comp_hasDerivAt t (diff_of_sm hW.2.2 _).hasFDerivAt hlin).congr_deriv ?_
          have hX : X = X.re • (1 : ℂ) + X.im • Complex.I := by apply Complex.ext <;> simp
          conv_lhs => rw [hX]
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
              ← dx_eq_fderiv (diff_of_sm hW.2.2 _), ← dy_eq_fderiv (diff_of_sm hW.2.2 _), ← hX]
        exact ((hasDerivAt_id t).mul h1).congr_deriv (by dsimp only [id]; ring)
      have harg : Continuous (fun t : ℝ => (t : ℂ) * X) := by fun_prop
      have hci : IntervalIntegrable (fun t : ℝ =>
          W.2.2 ((t : ℂ) * X) + t * X.re * dx W.2.2 ((t : ℂ) * X) +
          t * X.im * dy W.2.2 ((t : ℂ) * X)) volume 0 1 :=
        ((((cont_of_sm hW.2.2).comp harg).add
          ((continuous_id.mul continuous_const).mul ((cont_of_sm (contDiff_dx hW.2.2)).comp harg))).add
          ((continuous_id.mul continuous_const).mul ((cont_of_sm (contDiff_dy hW.2.2)).comp harg))).intervalIntegrable 0 1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_t hci]; simp
    have hval_int : ∫ t in (0 : ℝ)..1, F' 0 t =
        W.2.2 X - X.re * ∫ t in (0 : ℝ)..1, t * B W ((t : ℂ) * X) := by
      have hrew : (fun t : ℝ => F' 0 t) = fun t : ℝ =>
          (W.2.2 ((t : ℂ) * X) + t * X.re * dx W.2.2 ((t : ℂ) * X) +
           t * X.im * dy W.2.2 ((t : ℂ) * X)) -
          X.re * (t * B W ((t : ℂ) * X)) := funext fun t => by
        dsimp [F', B]; simp; ring
      have harg : Continuous (fun t : ℝ => (t : ℂ) * X) := by fun_prop
      have hi1 : IntervalIntegrable (fun t : ℝ =>
          W.2.2 ((t : ℂ) * X) + t * X.re * dx W.2.2 ((t : ℂ) * X) +
          t * X.im * dy W.2.2 ((t : ℂ) * X)) volume 0 1 :=
        ((((cont_of_sm hW.2.2).comp harg).add
          ((continuous_id.mul continuous_const).mul ((cont_of_sm (contDiff_dx hW.2.2)).comp harg))).add
          ((continuous_id.mul continuous_const).mul ((cont_of_sm (contDiff_dy hW.2.2)).comp harg))).intervalIntegrable 0 1
      have hi2 : IntervalIntegrable (fun t : ℝ => X.re * (t * B W ((t : ℂ) * X))) volume 0 1 :=
        (continuous_const.mul (continuous_id.mul ((cont_of_sm (contDiff_B hW)).comp harg))).intervalIntegrable 0 1
      rw [hrew, intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul, hftc]
    rw [hval_int] at hdiff
    exact hdiff.congr_of_eventuallyEq (Eventually.of_forall fun s => by
      dsimp [radGaugePhase, F]; congr 1; ext t; simp)
  constructor
  · change W.2.1 X - deriv (fun s : ℝ => radGaugePhase W (X + (s : ℂ))) 0 = _
    rw [hdx_pt.deriv]; dsimp [radGauge]; ring
  · change W.2.2 X - deriv (fun s : ℝ => radGaugePhase W (X + Complex.I * (s : ℂ))) 0 = _
    rw [hdy_pt.deriv]; dsimp [radGauge]; ring

lemma norm_radGauge (W : Field) (X : ℂ) : ‖(radGauge W).1 X‖ = ‖W.1 X‖ := by
  dsimp [radGauge]
  rw [show -Complex.I * (radGaugePhase W X : ℂ) = Complex.I * ((-radGaugePhase W X : ℝ) : ℂ) by
    push_cast; ring, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]

lemma radGauge_eq_zero_iff (W : Field) (X : ℂ) : (radGauge W).1 X = 0 ↔ W.1 X = 0 := by
  dsimp [radGauge]; rw [mul_eq_zero, or_iff_right (Complex.exp_ne_zero _)]

/-- Winding number definition matching `L-edge-public-geo-signed-winding-disc-count`. -/
noncomputable def windingNum (f : ℂ → ℂ) (z : ℂ) (r : ℝ) : ℝ :=
  let g := fun t : ℝ => f (z + (r : ℂ) * Complex.exp (Complex.I * (t : ℂ)))
  (∫ t in (0 : ℝ)..(2 * Real.pi), (deriv g t / g t).im) / (2 * Real.pi)

private lemma hasDerivAt_cexp_I_mul_real (a : ℝ) {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * ((a * f s : ℝ) : ℂ)))
      (Complex.exp (Complex.I * ((a * f t : ℝ) : ℂ)) * (Complex.I * ((a * f' : ℝ) : ℂ))) t := by
  have heq : (fun s : ℝ => Complex.exp (Complex.I * ((a * f s : ℝ) : ℂ))) =
      fun s : ℝ => (Real.cos (a * f s) : ℂ) + (Real.sin (a * f s) : ℂ) * Complex.I :=
    funext fun s => by rw [mul_comm Complex.I, Complex.exp_mul_I]; push_cast; ring
  rw [heq]
  have ha : HasDerivAt (fun s : ℝ => a * f s) (a * f') t := hf.const_mul a
  have hc : HasDerivAt (fun s : ℝ => (Real.cos (a * f s) : ℂ))
      ((-Real.sin (a * f t) * (a * f') : ℝ) : ℂ) t := ha.cos.ofReal_comp
  have hs : HasDerivAt (fun s : ℝ => (Real.sin (a * f s) : ℂ) * Complex.I)
      (((Real.cos (a * f t) * (a * f') : ℝ) : ℂ) * Complex.I) t :=
    ha.sin.ofReal_comp.mul_const Complex.I
  exact (hc.add hs).congr_deriv (by
    rw [mul_comm Complex.I ((a * f t : ℝ) : ℂ), Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring_nf; rw [Complex.I_sq]; ring)

private lemma cderiv_mul {f g : ℝ → ℂ} {f' g' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    deriv (fun s : ℝ => f s * g s) t = f' * g t + f t * g' := by
  have h : HasDerivAt (fun s : ℝ => f s * g s) (f' * g t + f t * g') t := by
    convert hf.mul hg using 1
  exact h.deriv

/-- Gauge invariance of `windingNum`: multiplying `f` by `exp(i φ)` leaves `windingNum` unchanged. -/
lemma windingNum_exp_mul {f : ℂ → ℂ} {φ : ℂ → ℝ} (hf : ContDiff ℝ sm f) (hφ : ContDiff ℝ sm φ)
    {z : ℂ} {r : ℝ} (hr : 0 < r) (hnz : ∀ w : ℂ, dist w z = r → f w ≠ 0) :
    windingNum (fun w => Complex.exp (Complex.I * (φ w : ℂ)) * f w) z r = windingNum f z r := by
  unfold windingNum
  congr 1
  set γ : ℝ → ℂ := fun t => z + (r : ℂ) * Complex.exp (Complex.I * (t : ℂ))
  have hγ_dist : ∀ t : ℝ, dist (γ t) z = r := fun t => by
    rw [dist_eq_norm, show γ t - z = (r : ℂ) * Complex.exp (Complex.I * (t : ℂ)) by dsimp [γ]; ring,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
        Complex.norm_exp_I_mul_ofReal, mul_one]
  have hγ_cd : ContDiff ℝ sm γ :=
    contDiff_const.add (contDiff_const.mul
      ((Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)).of_le smTop_le_top))
  have hφ_cd : ContDiff ℝ sm (fun t : ℝ => φ (γ t)) := hφ.comp hγ_cd
  have hf_cd : ContDiff ℝ sm (fun t : ℝ => f (γ t)) := hf.comp hγ_cd
  have hpt : ∀ t : ℝ,
      (deriv (fun s => Complex.exp (Complex.I * (φ (γ s) : ℂ)) * f (γ s)) t /
        (Complex.exp (Complex.I * (φ (γ t) : ℂ)) * f (γ t))).im =
      deriv (fun s => φ (γ s)) t + (deriv (fun s => f (γ s)) t / f (γ t)).im := fun t => by
    have hft := hnz (γ t) (hγ_dist t)
    have hd_φ : HasDerivAt (fun s => φ (γ s)) (deriv (fun s => φ (γ s)) t) t :=
      (hφ_cd.differentiable smTop_ne_zero t).hasDerivAt
    have hd_e : HasDerivAt (fun s => Complex.exp (Complex.I * (φ (γ s) : ℂ)))
        (Complex.exp (Complex.I * (φ (γ t) : ℂ)) * (Complex.I * ((deriv (fun s => φ (γ s)) t : ℝ) : ℂ))) t := by
      have h := hasDerivAt_cexp_I_mul_real 1 hd_φ
      exact (h.congr_of_eventuallyEq (Eventually.of_forall fun s => by simp only [one_mul])).congr_deriv
        (by rw [show (1 * φ (γ t) : ℝ) = φ (γ t) from one_mul _,
                show (1 * deriv (fun s => φ (γ s)) t : ℝ) = deriv (fun s => φ (γ s)) t from one_mul _])
    have hd_f : HasDerivAt (fun s => f (γ s)) (deriv (fun s => f (γ s)) t) t :=
      (hf_cd.differentiable smTop_ne_zero t).hasDerivAt
    rw [cderiv_mul hd_e hd_f]
    have he_nz := Complex.exp_ne_zero (Complex.I * (φ (γ t) : ℂ))
    have hdiv : (Complex.exp (Complex.I * (φ (γ t) : ℂ)) * (Complex.I * ((deriv (fun s => φ (γ s)) t : ℝ) : ℂ)) *
        f (γ t) + Complex.exp (Complex.I * (φ (γ t) : ℂ)) * deriv (fun s => f (γ s)) t) /
        (Complex.exp (Complex.I * (φ (γ t) : ℂ)) * f (γ t)) =
        Complex.I * ((deriv (fun s => φ (γ s)) t : ℝ) : ℂ) + deriv (fun s => f (γ s)) t / f (γ t) := by
      field_simp [he_nz, hft]
    rw [hdiv]; simp
  dsimp only
  rw [intervalIntegral.integral_congr fun t _ => hpt t]
  have hi1 : IntervalIntegrable (fun t => deriv (fun s => φ (γ s)) t) volume 0 (2 * Real.pi) :=
    (hφ_cd.continuous_deriv one_le_smTop).intervalIntegrable 0 (2 * Real.pi)
  have hi2 : IntervalIntegrable (fun t => (deriv (fun s => f (γ s)) t / f (γ t)).im) volume 0 (2 * Real.pi) :=
    (Complex.continuous_im.comp ((hf_cd.continuous_deriv one_le_smTop).div hf_cd.continuous
      fun t => hnz (γ t) (hγ_dist t))).intervalIntegrable 0 (2 * Real.pi)
  rw [intervalIntegral.integral_add hi1 hi2]
  have hftc : ∫ t in (0 : ℝ)..(2 * Real.pi), deriv (fun s => φ (γ s)) t = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => (hφ_cd.differentiable smTop_ne_zero t).hasDerivAt) hi1]
    have hper : γ (2 * Real.pi) = γ 0 := by
      dsimp [γ]
      rw [show Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I by push_cast; ring,
          Complex.exp_two_pi_mul_I]; simp
    rw [hper, sub_self]
  rw [hftc, zero_add]

lemma covX_radGauge {W : Field} (hW : okS W) (X : ℂ) :
    covX (radGauge W) X = Complex.exp (-Complex.I * (radGaugePhase W X : ℂ)) * covX W X := by
  have hφ := contDiff_radGaugePhase hW
  obtain ⟨hgx, _⟩ := grad_radGaugePhase hW X
  unfold covX; dsimp [radGauge]
  have hd_φ : HasDerivAt (fun t : ℝ => radGaugePhase W (X + (t : ℂ))) (dx (radGaugePhase W) X) 0 := by
    simpa using hasDerivAt_x hφ X 0
  have hd_e : HasDerivAt (fun t : ℝ => Complex.exp (-Complex.I * (radGaugePhase W (X + (t : ℂ)) : ℂ)))
      (Complex.exp (-Complex.I * (radGaugePhase W X : ℂ)) *
        (-Complex.I * (dx (radGaugePhase W) X : ℂ))) 0 := by
    have h := hasDerivAt_cexp_I_mul_real (-1) hd_φ
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun t => by congr 1; push_cast; ring)).congr_deriv ?_
    push_cast; simp only [add_zero]; ring
  have hd_w : HasDerivAt (fun t : ℝ => W.1 (X + (t : ℂ))) (dxc W.1 X) 0 := by
    have hg : HasDerivAt (fun t : ℝ => X + (t : ℂ)) (1 : ℂ) 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add X
    have hfd := HasFDerivAt.comp_hasDerivAt 0 (by simpa using (diff_of_sm hW.1 X).hasFDerivAt) hg
    rw [← deriv_x_eq_fderiv (diff_of_sm hW.1 X)] at hfd; exact hfd
  rw [cderiv_mul hd_e hd_w]; simp only [Complex.ofReal_zero, add_zero]
  have hgx' : ((radGauge W).2.1 X : ℂ) = (W.2.1 X : ℂ) - (dx (radGaugePhase W) X : ℂ) := by
    exact_mod_cast hgx.symm
  dsimp [radGauge] at hgx'
  rw [hgx']; unfold dxc; ring

lemma covY_radGauge {W : Field} (hW : okS W) (X : ℂ) :
    covY (radGauge W) X = Complex.exp (-Complex.I * (radGaugePhase W X : ℂ)) * covY W X := by
  have hφ := contDiff_radGaugePhase hW
  obtain ⟨_, hgy⟩ := grad_radGaugePhase hW X
  unfold covY; dsimp [radGauge]
  have hd_φ : HasDerivAt (fun t : ℝ => radGaugePhase W (X + Complex.I * (t : ℂ)))
      (dy (radGaugePhase W) X) 0 := by
    simpa using hasDerivAt_y hφ X 0
  have hd_e : HasDerivAt (fun t : ℝ => Complex.exp (-Complex.I * (radGaugePhase W (X + Complex.I * (t : ℂ)) : ℂ)))
      (Complex.exp (-Complex.I * (radGaugePhase W X : ℂ)) *
        (-Complex.I * (dy (radGaugePhase W) X : ℂ))) 0 := by
    have h := hasDerivAt_cexp_I_mul_real (-1) hd_φ
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun t => by congr 1; push_cast; ring)).congr_deriv ?_
    push_cast; simp only [mul_zero, add_zero]; ring
  have hd_w : HasDerivAt (fun t : ℝ => W.1 (X + Complex.I * (t : ℂ))) (dyc W.1 X) 0 := by
    have hg : HasDerivAt (fun t : ℝ => X + Complex.I * (t : ℂ)) Complex.I 0 := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul Complex.I).const_add X
    have hfd := HasFDerivAt.comp_hasDerivAt 0 (by simpa using (diff_of_sm hW.1 X).hasFDerivAt) hg
    rw [← deriv_y_eq_fderiv (diff_of_sm hW.1 X)] at hfd; exact hfd
  rw [cderiv_mul hd_e hd_w]; simp only [Complex.ofReal_zero, mul_zero, add_zero]
  have hgy' : ((radGauge W).2.2 X : ℂ) = (W.2.2 X : ℂ) - (dy (radGaugePhase W) X : ℂ) := by
    exact_mod_cast hgy.symm
  dsimp [radGauge] at hgy'
  rw [hgy']; unfold dyc; ring

lemma B_radGauge {W : Field} (hW : okS W) (X : ℂ) : B (radGauge W) X = B W X := by
  have hφ := contDiff_radGaugePhase hW
  have h1 : (radGauge W).2.1 = fun Y => W.2.1 Y - dx (radGaugePhase W) Y :=
    funext fun Y => (grad_radGaugePhase hW Y).1.symm
  have h2 : (radGauge W).2.2 = fun Y => W.2.2 Y - dy (radGaugePhase W) Y :=
    funext fun Y => (grad_radGaugePhase hW Y).2.symm
  unfold B; rw [h1, h2, dx_sub hW.2.2 (contDiff_dy hφ), dy_sub hW.2.1 (contDiff_dx hφ),
    dx_dy_comm hφ X]; ring

/-- Complex integration by parts on a ball for a smooth compactly supported test function. -/
lemma integral_ball_mul_dxc_eq_neg {z₀ : ℂ} {R : ℝ} (hR : 0 < R) {f g : ℂ → ℂ}
    (hf : ContDiff ℝ sm f) (hg : ContDiff ℝ sm g)
    (hzero : ∀ z ∉ Metric.ball z₀ R, g z = 0) :
    ∫ z in Metric.ball z₀ R, f z * dxc g z = -∫ z in Metric.ball z₀ R, dxc f z * g z := by
  have hstep : ∀ (u v : ℂ → ℝ), ContDiff ℝ sm u → ContDiff ℝ sm v →
      (∀ z ∉ Metric.ball z₀ R, v z = 0) →
      ∫ z in Metric.ball z₀ R, u z * dx v z = -∫ z in Metric.ball z₀ R, dx u z * v z :=
    fun u v hu hv hz => integral_ball_mul_dx hR hu hv (fun z h => by rw [hz z h, mul_zero])
  have hfg_r : ∀ z, (f z * dxc g z).re = (f z).re * dx (fun w => (g w).re) z -
      (f z).im * dx (fun w => (g w).im) z := fun z => by
    simp [Complex.mul_re, dx_re hg, dx_im hg]
  have hfg_i : ∀ z, (f z * dxc g z).im = (f z).re * dx (fun w => (g w).im) z +
      (f z).im * dx (fun w => (g w).re) z := fun z => by
    simp [Complex.mul_im, dx_re hg, dx_im hg]
  have hgf_r : ∀ z, (dxc f z * g z).re = dx (fun w => (f w).re) z * (g z).re -
      dx (fun w => (f w).im) z * (g z).im := fun z => by
    simp [Complex.mul_re, dx_re hf, dx_im hf]
  have hgf_i : ∀ z, (dxc f z * g z).im = dx (fun w => (f w).re) z * (g z).im +
      dx (fun w => (f w).im) z * (g z).re := fun z => by
    simp [Complex.mul_im, dx_re hf, dx_im hf]
  have hi_l : IntegrableOn (fun z => f z * dxc g z) (Metric.ball z₀ R) :=
    ((cont_of_sm hf).mul (cont_of_sm (contDiff_dxc hg))).continuousOn.integrableOn_compact
      (isCompact_closedBall z₀ R) |>.mono_set Metric.ball_subset_closedBall
  have hi_r : IntegrableOn (fun z => dxc f z * g z) (Metric.ball z₀ R) :=
    ((cont_of_sm (contDiff_dxc hf)).mul (cont_of_sm hg)).continuousOn.integrableOn_compact
      (isCompact_closedBall z₀ R) |>.mono_set Metric.ball_subset_closedBall
  have hi_c : ∀ u v : ℂ → ℝ, ContDiff ℝ sm u → ContDiff ℝ sm v →
      IntegrableOn (fun z => u z * v z) (Metric.ball z₀ R) := fun u v hu hv =>
    ((cont_of_sm hu).mul (cont_of_sm hv)).continuousOn.integrableOn_compact
      (isCompact_closedBall z₀ R) |>.mono_set Metric.ball_subset_closedBall
  have hfr : ContDiff ℝ sm (fun w => (f w).re) := Complex.reCLM.contDiff.comp hf
  have hfi : ContDiff ℝ sm (fun w => (f w).im) := Complex.imCLM.contDiff.comp hf
  have hgr : ContDiff ℝ sm (fun w => (g w).re) := Complex.reCLM.contDiff.comp hg
  have hgi : ContDiff ℝ sm (fun w => (g w).im) := Complex.imCLM.contDiff.comp hg
  apply Complex.ext
  · rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hi_l, Complex.neg_re,
        ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hi_r]
    change ∫ z in Metric.ball z₀ R, (f z * dxc g z).re = -∫ z in Metric.ball z₀ R, (dxc f z * g z).re
    simp_rw [hfg_r, hgf_r]
    rw [integral_sub (hi_c _ _ hfr (contDiff_dx hgr)) (hi_c _ _ hfi (contDiff_dx hgi)),
        integral_sub (hi_c _ _ (contDiff_dx hfr) hgr) (hi_c _ _ (contDiff_dx hfi) hgi),
        hstep _ _ hfr hgr (fun z hz => by simp [hzero z hz]),
        hstep _ _ hfi hgi (fun z hz => by simp [hzero z hz])]
    ring
  · rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hi_l, Complex.neg_im,
        ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hi_r]
    change ∫ z in Metric.ball z₀ R, (f z * dxc g z).im = -∫ z in Metric.ball z₀ R, (dxc f z * g z).im
    simp_rw [hfg_i, hgf_i]
    rw [integral_add (hi_c _ _ hfr (contDiff_dx hgi)) (hi_c _ _ hfi (contDiff_dx hgr)),
        integral_add (hi_c _ _ (contDiff_dx hfr) hgi) (hi_c _ _ (contDiff_dx hfi) hgr),
        hstep _ _ hfr hgi (fun z hz => by simp [hzero z hz]),
        hstep _ _ hfi hgr (fun z hz => by simp [hzero z hz])]
    ring

lemma integral_ball_mul_dyc_eq_neg {z₀ : ℂ} {R : ℝ} (hR : 0 < R) {f g : ℂ → ℂ}
    (hf : ContDiff ℝ sm f) (hg : ContDiff ℝ sm g)
    (hzero : ∀ z ∉ Metric.ball z₀ R, g z = 0) :
    ∫ z in Metric.ball z₀ R, f z * dyc g z = -∫ z in Metric.ball z₀ R, dyc f z * g z := by
  have hstep : ∀ (u v : ℂ → ℝ), ContDiff ℝ sm u → ContDiff ℝ sm v →
      (∀ z ∉ Metric.ball z₀ R, v z = 0) →
      ∫ z in Metric.ball z₀ R, u z * dy v z = -∫ z in Metric.ball z₀ R, dy u z * v z :=
    fun u v hu hv hz => integral_ball_mul_dy hR hu hv (fun z h => by rw [hz z h, mul_zero])
  have hfg_r : ∀ z, (f z * dyc g z).re = (f z).re * dy (fun w => (g w).re) z -
      (f z).im * dy (fun w => (g w).im) z := fun z => by
    simp [Complex.mul_re, dy_re hg, dy_im hg]
  have hfg_i : ∀ z, (f z * dyc g z).im = (f z).re * dy (fun w => (g w).im) z +
      (f z).im * dy (fun w => (g w).re) z := fun z => by
    simp [Complex.mul_im, dy_re hg, dy_im hg]
  have hgf_r : ∀ z, (dyc f z * g z).re = dy (fun w => (f w).re) z * (g z).re -
      dy (fun w => (f w).im) z * (g z).im := fun z => by
    simp [Complex.mul_re, dy_re hf, dy_im hf]
  have hgf_i : ∀ z, (dyc f z * g z).im = dy (fun w => (f w).re) z * (g z).im +
      dy (fun w => (f w).im) z * (g z).re := fun z => by
    simp [Complex.mul_im, dy_re hf, dy_im hf]
  have hi_l : IntegrableOn (fun z => f z * dyc g z) (Metric.ball z₀ R) :=
    ((cont_of_sm hf).mul (cont_of_sm (contDiff_dyc hg))).continuousOn.integrableOn_compact
      (isCompact_closedBall z₀ R) |>.mono_set Metric.ball_subset_closedBall
  have hi_r : IntegrableOn (fun z => dyc f z * g z) (Metric.ball z₀ R) :=
    ((cont_of_sm (contDiff_dyc hf)).mul (cont_of_sm hg)).continuousOn.integrableOn_compact
      (isCompact_closedBall z₀ R) |>.mono_set Metric.ball_subset_closedBall
  have hi_c : ∀ u v : ℂ → ℝ, ContDiff ℝ sm u → ContDiff ℝ sm v →
      IntegrableOn (fun z => u z * v z) (Metric.ball z₀ R) := fun u v hu hv =>
    ((cont_of_sm hu).mul (cont_of_sm hv)).continuousOn.integrableOn_compact
      (isCompact_closedBall z₀ R) |>.mono_set Metric.ball_subset_closedBall
  have hfr : ContDiff ℝ sm (fun w => (f w).re) := Complex.reCLM.contDiff.comp hf
  have hfi : ContDiff ℝ sm (fun w => (f w).im) := Complex.imCLM.contDiff.comp hf
  have hgr : ContDiff ℝ sm (fun w => (g w).re) := Complex.reCLM.contDiff.comp hg
  have hgi : ContDiff ℝ sm (fun w => (g w).im) := Complex.imCLM.contDiff.comp hg
  apply Complex.ext
  · rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hi_l, Complex.neg_re,
        ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hi_r]
    change ∫ z in Metric.ball z₀ R, (f z * dyc g z).re = -∫ z in Metric.ball z₀ R, (dyc f z * g z).re
    simp_rw [hfg_r, hgf_r]
    rw [integral_sub (hi_c _ _ hfr (contDiff_dy hgr)) (hi_c _ _ hfi (contDiff_dy hgi)),
        integral_sub (hi_c _ _ (contDiff_dy hfr) hgr) (hi_c _ _ (contDiff_dy hfi) hgi),
        hstep _ _ hfr hgr (fun z hz => by simp [hzero z hz]),
        hstep _ _ hfi hgi (fun z hz => by simp [hzero z hz])]
    ring
  · rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hi_l, Complex.neg_im,
        ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hi_r]
    change ∫ z in Metric.ball z₀ R, (f z * dyc g z).im = -∫ z in Metric.ball z₀ R, (dyc f z * g z).im
    simp_rw [hfg_i, hgf_i]
    rw [integral_add (hi_c _ _ hfr (contDiff_dy hgi)) (hi_c _ _ hfi (contDiff_dy hgr)),
        integral_add (hi_c _ _ (contDiff_dy hfr) hgi) (hi_c _ _ (contDiff_dy hfi) hgr),
        hstep _ _ hfr hgi (fun z hz => by simp [hzero z hz]),
        hstep _ _ hfi hgr (fun z hz => by simp [hzero z hz])]
    ring

/-- Strong scalar Euler–Lagrange equation extracted from weak first variation on an open set `Ω`. -/
lemma strong_gl_pde_of_weak {Ω : Set ℂ} (hΩ_open : IsOpen Ω) {c_pot : ℝ} {W : Field} (hW : okS W)
    (hweak : ∀ Q : ℂ → ℂ, ContDiff ℝ sm Q → (∀ z ∉ Ω, Q z = 0) →
      ∫ z in Ω, ((covX W z * starRingEnd ℂ (covX (Q, W.2.1, W.2.2) z)).re +
        (covY W z * starRingEnd ℂ (covY (Q, W.2.1, W.2.2) z)).re -
        c_pot * (1 - ‖W.1 z‖ ^ 2) * (W.1 z * starRingEnd ℂ (Q z)).re) = 0) :
    ∀ z ∈ Ω, lapc W.1 z =
      2 * Complex.I * ((W.2.1 z : ℂ) * dxc W.1 z + (W.2.2 z : ℂ) * dyc W.1 z) +
      Complex.I * ((dx W.2.1 z + dy W.2.2 z : ℝ) : ℂ) * W.1 z +
      ((W.2.1 z ^ 2 + W.2.2 z ^ 2 : ℝ) : ℂ) * W.1 z -
      ((c_pot * (1 - ‖W.1 z‖ ^ 2) : ℝ) : ℂ) * W.1 z := by
  let R : ℂ → ℂ := fun z =>
    lapc W.1 z -
    2 * Complex.I * ((W.2.1 z : ℂ) * dxc W.1 z + (W.2.2 z : ℂ) * dyc W.1 z) -
    Complex.I * ((dx W.2.1 z + dy W.2.2 z : ℝ) : ℂ) * W.1 z -
    ((W.2.1 z ^ 2 + W.2.2 z ^ 2 : ℝ) : ℂ) * W.1 z +
    ((c_pot * (1 - ‖W.1 z‖ ^ 2) : ℝ) : ℂ) * W.1 z
  have hR_cd : ContDiff ℝ sm R := by
    have hdxc := contDiff_dxc hW.1
    have hdyc := contDiff_dyc hW.1
    have hlap : ContDiff ℝ sm (lapc W.1) := (contDiff_dxc hdxc).add (contDiff_dyc hdyc)
    have hns : ContDiff ℝ sm (fun z => ‖W.1 z‖ ^ 2) := by
      have : (fun z => ‖W.1 z‖ ^ 2) = fun z => (W.1 z).re ^ 2 + (W.1 z).im ^ 2 := funext fun z => by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [this]; exact ((Complex.reCLM.contDiff.comp hW.1).pow 2).add ((Complex.imCLM.contDiff.comp hW.1).pow 2)
    have ha1 : ContDiff ℝ sm (fun z => (W.2.1 z : ℂ)) := Complex.ofRealCLM.contDiff.comp hW.2.1
    have ha2 : ContDiff ℝ sm (fun z => (W.2.2 z : ℂ)) := Complex.ofRealCLM.contDiff.comp hW.2.2
    have hdiv : ContDiff ℝ sm (fun z => ((dx W.2.1 z + dy W.2.2 z : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp ((contDiff_dx hW.2.1).add (contDiff_dy hW.2.2))
    have ha2s : ContDiff ℝ sm (fun z => ((W.2.1 z ^ 2 + W.2.2 z ^ 2 : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp ((hW.2.1.pow 2).add (hW.2.2.pow 2))
    have hpot : ContDiff ℝ sm (fun z => ((c_pot * (1 - ‖W.1 z‖ ^ 2) : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_const.sub hns))
    exact (((hlap.sub (contDiff_const.mul ((ha1.mul hdxc).add (ha2.mul hdyc)))).sub
      ((contDiff_const.mul hdiv).mul hW.1)).sub (ha2s.mul hW.1)).add (hpot.mul hW.1)
  have hDxc : ∀ z, dxc (covX W) z = dxc (dxc W.1) z - Complex.I * (dx W.2.1 z : ℂ) * W.1 z -
      Complex.I * (W.2.1 z : ℂ) * dxc W.1 z := fun z => by
    unfold covX dxc
    have hd1 : HasDerivAt (fun t : ℝ => dxc W.1 (z + (t : ℂ))) (dxc (dxc W.1) z) 0 := by
      have hg : HasDerivAt (fun t : ℝ => z + (t : ℂ)) 1 0 := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add z
      have hfd := HasFDerivAt.comp_hasDerivAt 0
        (by simpa using (diff_of_sm (contDiff_dxc hW.1) z).hasFDerivAt) hg
      rwa [← deriv_x_eq_fderiv (diff_of_sm (contDiff_dxc hW.1) z)] at hfd
    have hd2 : HasDerivAt (fun t : ℝ => (W.2.1 (z + (t : ℂ)) : ℂ)) (dx W.2.1 z : ℂ) 0 :=
      HasDerivAt.ofReal_comp (by simpa only [Complex.ofReal_zero, add_zero] using hasDerivAt_x hW.2.1 z 0)
    have hd3 : HasDerivAt (fun t : ℝ => W.1 (z + (t : ℂ))) (dxc W.1 z) 0 := by
      have hg : HasDerivAt (fun t : ℝ => z + (t : ℂ)) 1 0 := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add z
      have hfd := HasFDerivAt.comp_hasDerivAt 0
        (by simpa using (diff_of_sm hW.1 z).hasFDerivAt) hg
      rwa [← deriv_x_eq_fderiv (diff_of_sm hW.1 z)] at hfd
    have hcomb : HasDerivAt (fun t : ℝ => dxc W.1 (z + (t : ℂ)) - Complex.I * (W.2.1 (z + (t : ℂ)) : ℂ) * W.1 (z + (t : ℂ)))
        (dxc (dxc W.1) z - (Complex.I * (dx W.2.1 z : ℂ) * W.1 z + Complex.I * (W.2.1 z : ℂ) * dxc W.1 z)) 0 :=
      (hd1.sub ((hd2.const_mul Complex.I).mul hd3)).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
        |>.congr_deriv (by simp only [Complex.ofReal_zero, add_zero])
    change deriv (fun t : ℝ => dxc W.1 (z + (t : ℂ)) - Complex.I * (W.2.1 (z + (t : ℂ)) : ℂ) * W.1 (z + (t : ℂ))) 0 = _
    rw [hcomb.deriv]; dsimp only [dxc]; ring
  have hDyc : ∀ z, dyc (covY W) z = dyc (dyc W.1) z - Complex.I * (dy W.2.2 z : ℂ) * W.1 z -
      Complex.I * (W.2.2 z : ℂ) * dyc W.1 z := fun z => by
    unfold covY dyc
    have hd1 : HasDerivAt (fun t : ℝ => dyc W.1 (z + Complex.I * (t : ℂ))) (dyc (dyc W.1) z) 0 := by
      have hg : HasDerivAt (fun t : ℝ => z + Complex.I * (t : ℂ)) Complex.I 0 := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul Complex.I).const_add z
      have hfd := HasFDerivAt.comp_hasDerivAt 0
        (by simpa using (diff_of_sm (contDiff_dyc hW.1) z).hasFDerivAt) hg
      rwa [← deriv_y_eq_fderiv (diff_of_sm (contDiff_dyc hW.1) z)] at hfd
    have hd2 : HasDerivAt (fun t : ℝ => (W.2.2 (z + Complex.I * (t : ℂ)) : ℂ)) (dy W.2.2 z : ℂ) 0 :=
      HasDerivAt.ofReal_comp (by simpa only [Complex.ofReal_zero, mul_zero, add_zero] using hasDerivAt_y hW.2.2 z 0)
    have hd3 : HasDerivAt (fun t : ℝ => W.1 (z + Complex.I * (t : ℂ))) (dyc W.1 z) 0 := by
      have hg : HasDerivAt (fun t : ℝ => z + Complex.I * (t : ℂ)) Complex.I 0 := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul Complex.I).const_add z
      have hfd := HasFDerivAt.comp_hasDerivAt 0
        (by simpa using (diff_of_sm hW.1 z).hasFDerivAt) hg
      rwa [← deriv_y_eq_fderiv (diff_of_sm hW.1 z)] at hfd
    have hcomb : HasDerivAt (fun t : ℝ => dyc W.1 (z + Complex.I * (t : ℂ)) - Complex.I * (W.2.2 (z + Complex.I * (t : ℂ)) : ℂ) * W.1 (z + Complex.I * (t : ℂ)))
        (dyc (dyc W.1) z - (Complex.I * (dy W.2.2 z : ℂ) * W.1 z + Complex.I * (W.2.2 z : ℂ) * dyc W.1 z)) 0 :=
      (hd1.sub ((hd2.const_mul Complex.I).mul hd3)).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
        |>.congr_deriv (by simp only [Complex.ofReal_zero, mul_zero, add_zero])
    change deriv (fun t : ℝ => dyc W.1 (z + Complex.I * (t : ℂ)) - Complex.I * (W.2.2 (z + Complex.I * (t : ℂ)) : ℂ) * W.1 (z + Complex.I * (t : ℂ))) 0 = _
    rw [hcomb.deriv]; dsimp only [dyc]; ring
  have hR_eq_cov : ∀ z, R z =
      (dxc (covX W) z - Complex.I * (W.2.1 z : ℂ) * covX W z) +
      (dyc (covY W) z - Complex.I * (W.2.2 z : ℂ) * covY W z) +
      ((c_pot * (1 - ‖W.1 z‖ ^ 2) : ℝ) : ℂ) * W.1 z := fun z => by
    dsimp [R]; rw [hDxc z, hDyc z]; unfold covX covY lapc dxc dyc
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    push_cast; linear_combination -((W.2.1 z : ℂ) ^ 2 + (W.2.2 z : ℂ) ^ 2) * W.1 z * hI2
  have hR_zero : ∀ z ∈ Ω, R z = 0 := by
    intro z₀ hz₀
    by_contra hne
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ_open z₀ hz₀
    -- Test with `Q(z) = (φ(z) : ℂ) * R z₀` where `φ` vanishes outside `ball z₀ ρ`, `ρ ≤ r / 2`!
    have htest : ∀ {ρ : ℝ} (_hρ : 0 < ρ) (_hρ_lt : ρ < r) (φ : ℂ → ℝ),
        ContDiff ℝ sm φ → (∀ z ∉ Metric.ball z₀ ρ, φ z = 0) →
        ∀ c : ℂ, ∫ z in Metric.ball z₀ r, (R z * starRingEnd ℂ c).re * φ z = 0 := by
      intro ρ hρ hρ_lt φ hφ hφ_out c
      let Q : ℂ → ℂ := fun z => (φ z : ℂ) * c
      have hQ_cd : ContDiff ℝ sm Q := (Complex.ofRealCLM.contDiff.comp hφ).mul contDiff_const
      have hQ_out_ρ : ∀ z ∉ Metric.ball z₀ ρ, Q z = 0 := fun z hz => by simp [Q, hφ_out z hz]
      have hQ_out_r : ∀ z ∉ Metric.ball z₀ r, Q z = 0 :=
        fun z hz => hQ_out_ρ z fun hm => hz (Metric.ball_subset_ball hρ_lt.le hm)
      have hw := hweak Q hQ_cd (fun z hz => hQ_out_r z fun hb => hz (hball hb))
      have hQ_zero_out : ∀ z ∉ Metric.ball z₀ r,
          (covX W z * starRingEnd ℂ (covX (Q, W.2.1, W.2.2) z)).re +
          (covY W z * starRingEnd ℂ (covY (Q, W.2.1, W.2.2) z)).re -
          c_pot * (1 - ‖W.1 z‖ ^ 2) * (W.1 z * starRingEnd ℂ (Q z)).re = 0 := fun z hzn => by
        have hgap : 0 < dist z z₀ - ρ := by
          have : r ≤ dist z z₀ := not_lt.mp (by simpa [Metric.mem_ball] using hzn)
          linarith
        have hQz : Q z = 0 := hQ_out_r z hzn
        have hev_x : (fun t : ℝ => Q (z + (t : ℂ))) =ᶠ[𝓝 0] 0 :=
          Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hgap) fun t ht =>
            hQ_out_ρ _ fun hb => by
              have htri := dist_triangle z (z + (t : ℂ)) z₀
              rw [dist_eq_norm z (z + (t : ℂ)), show z - (z + (t : ℂ)) = -(t : ℂ) by ring, norm_neg,
                  Complex.norm_real, Real.norm_eq_abs] at htri
              rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
              rw [Metric.mem_ball] at hb; linarith
        have hev_y : (fun t : ℝ => Q (z + Complex.I * (t : ℂ))) =ᶠ[𝓝 0] 0 :=
          Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hgap) fun t ht =>
            hQ_out_ρ _ fun hb => by
              have htri := dist_triangle z (z + Complex.I * (t : ℂ)) z₀
              rw [dist_eq_norm z (z + Complex.I * (t : ℂ)), show z - (z + Complex.I * (t : ℂ)) = -(Complex.I * (t : ℂ)) by ring,
                  norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at htri
              rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
              rw [Metric.mem_ball] at hb; linarith
        have hx0 : covX (Q, W.2.1, W.2.2) z = 0 := by
          unfold covX; change deriv (fun t : ℝ => Q (z + (t : ℂ))) 0 - Complex.I * (W.2.1 z : ℂ) * Q z = 0
          rw [hev_x.deriv_eq, hQz]; simp
        have hy0 : covY (Q, W.2.1, W.2.2) z = 0 := by
          unfold covY; change deriv (fun t : ℝ => Q (z + Complex.I * (t : ℂ))) 0 - Complex.I * (W.2.2 z : ℂ) * Q z = 0
          rw [hev_y.deriv_eq, hQz]; simp
        rw [hx0, hy0, hQz]; simp
      have hw_b : ∫ z in Metric.ball z₀ r,
          ((covX W z * starRingEnd ℂ (covX (Q, W.2.1, W.2.2) z)).re +
           (covY W z * starRingEnd ℂ (covY (Q, W.2.1, W.2.2) z)).re -
           c_pot * (1 - ‖W.1 z‖ ^ 2) * (W.1 z * starRingEnd ℂ (Q z)).re) = 0 := by
        rw [← hw, setIntegral_eq_integral_of_forall_compl_eq_zero hQ_zero_out,
            setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => hQ_zero_out z fun hb => hz (hball hb)]
      have hre_conj : ∀ a b : ℂ, (a * starRingEnd ℂ b).re = (starRingEnd ℂ a * b).re := fun a b => by
        simp [Complex.mul_re]
      have hrew_x : ∫ z in Metric.ball z₀ r, (covX W z * starRingEnd ℂ (covX (Q, W.2.1, W.2.2) z)).re =
          -∫ z in Metric.ball z₀ r, ((dxc (covX W) z - Complex.I * (W.2.1 z : ℂ) * covX W z) * starRingEnd ℂ (Q z)).re := by
        have hpt : ∀ z, (covX W z * starRingEnd ℂ (covX (Q, W.2.1, W.2.2) z)).re =
            (covX W z * starRingEnd ℂ (dxc Q z)).re -
            ((-Complex.I * (W.2.1 z : ℂ) * covX W z) * starRingEnd ℂ (Q z)).re := fun z => by
          unfold covX dxc; simp [map_sub, map_mul, Complex.mul_re]; ring
        have hi1 : IntegrableOn (fun z => (covX W z * starRingEnd ℂ (dxc Q z)).re) (Metric.ball z₀ r) :=
          (Complex.continuous_re.comp ((cont_of_sm (contDiff_covX hW)).mul
            (Complex.continuous_conj.comp (cont_of_sm (contDiff_dxc hQ_cd))))).continuousOn.integrableOn_compact
            (isCompact_closedBall z₀ r) |>.mono_set Metric.ball_subset_closedBall
        have hi2 : IntegrableOn (fun z => ((-Complex.I * (W.2.1 z : ℂ) * covX W z) * starRingEnd ℂ (Q z)).re) (Metric.ball z₀ r) :=
          (Complex.continuous_re.comp (((continuous_const.mul (Complex.continuous_ofReal.comp (cont_of_sm hW.2.1))).mul
            (cont_of_sm (contDiff_covX hW))).mul
            (Complex.continuous_conj.comp (cont_of_sm hQ_cd)))).continuousOn.integrableOn_compact
            (isCompact_closedBall z₀ r) |>.mono_set Metric.ball_subset_closedBall
        have hi3 : IntegrableOn (fun z => (dxc (covX W) z * starRingEnd ℂ (Q z)).re) (Metric.ball z₀ r) :=
          (Complex.continuous_re.comp ((cont_of_sm (contDiff_dxc (contDiff_covX hW))).mul
            (Complex.continuous_conj.comp (cont_of_sm hQ_cd)))).continuousOn.integrableOn_compact
            (isCompact_closedBall z₀ r) |>.mono_set Metric.ball_subset_closedBall
        have hibp := integral_ball_mul_dxc_eq_neg hr (show ContDiff ℝ sm (fun z => starRingEnd ℂ (covX W z)) from
            Complex.conjCLE.contDiff.comp (contDiff_covX hW)) hQ_cd hQ_out_r
        have hre_ibp := congrArg Complex.re hibp
        have hil : IntegrableOn (fun z => starRingEnd ℂ (covX W z) * dxc Q z) (Metric.ball z₀ r) :=
          ((Complex.continuous_conj.comp (cont_of_sm (contDiff_covX hW))).mul
            (cont_of_sm (contDiff_dxc hQ_cd))).continuousOn.integrableOn_compact
            (isCompact_closedBall z₀ r) |>.mono_set Metric.ball_subset_closedBall
        have hir : IntegrableOn (fun z => dxc (fun w => starRingEnd ℂ (covX W w)) z * Q z) (Metric.ball z₀ r) :=
          ((cont_of_sm (contDiff_dxc (Complex.conjCLE.contDiff.comp (contDiff_covX hW)))).mul
            (cont_of_sm hQ_cd)).continuousOn.integrableOn_compact
            (isCompact_closedBall z₀ r) |>.mono_set Metric.ball_subset_closedBall
        rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hil, Complex.neg_re,
            ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hir] at hre_ibp
        have hd_conj : ∀ z, dxc (fun w => starRingEnd ℂ (covX W w)) z = starRingEnd ℂ (dxc (covX W) z) := fun z => by
          unfold dxc
          have hd : HasDerivAt (fun t : ℝ => covX W (z + (t : ℂ))) (dxc (covX W) z) 0 := by
            have hg : HasDerivAt (fun t : ℝ => z + (t : ℂ)) 1 0 := by
              simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add z
            have hfd := HasFDerivAt.comp_hasDerivAt 0
              (by simpa using (diff_of_sm (contDiff_covX hW) z).hasFDerivAt) hg
            rwa [← deriv_x_eq_fderiv (diff_of_sm (contDiff_covX hW) z)] at hfd
          exact (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 hd).deriv
        have hstep1 : ∫ z in Metric.ball z₀ r, (covX W z * starRingEnd ℂ (dxc Q z)).re =
            -∫ z in Metric.ball z₀ r, (dxc (covX W) z * starRingEnd ℂ (Q z)).re := by
          have hl : (fun z => (covX W z * starRingEnd ℂ (dxc Q z)).re) =
              fun z => (starRingEnd ℂ (covX W z) * dxc Q z).re := funext fun z => hre_conj _ _
          have hr' : (fun z => (dxc (covX W) z * starRingEnd ℂ (Q z)).re) =
              fun z => (dxc (fun w => starRingEnd ℂ (covX W w)) z * Q z).re :=
            funext fun z => by rw [hd_conj z, hre_conj]
          rw [hl, hr']; exact hre_ibp
        simp_rw [hpt]
        rw [integral_sub hi1 hi2, hstep1]
        have hsub : ∫ z in Metric.ball z₀ r, ((dxc (covX W) z - Complex.I * (W.2.1 z : ℂ) * covX W z) * starRingEnd ℂ (Q z)).re =
            (∫ z in Metric.ball z₀ r, (dxc (covX W) z * starRingEnd ℂ (Q z)).re) +
            ∫ z in Metric.ball z₀ r, ((-Complex.I * (W.2.1 z : ℂ) * covX W z) * starRingEnd ℂ (Q z)).re := by
          rw [← integral_add hi3 hi2]
          congr 1; ext z; simp [Complex.mul_re]; ring
        rw [hsub]; ring
      have hrew_y : ∫ z in Metric.ball z₀ r, (covY W z * starRingEnd ℂ (covY (Q, W.2.1, W.2.2) z)).re =
          -∫ z in Metric.ball z₀ r, ((dyc (covY W) z - Complex.I * (W.2.2 z : ℂ) * covY W z) * starRingEnd ℂ (Q z)).re := by
        have hpt : ∀ z, (covY W z * starRingEnd ℂ (covY (Q, W.2.1, W.2.2) z)).re =
            (covY W z * starRingEnd ℂ (dyc Q z)).re -
            ((-Complex.I * (W.2.2 z : ℂ) * covY W z) * starRingEnd ℂ (Q z)).re := fun z => by
          unfold covY dyc; simp [map_sub, map_mul, Complex.mul_re]; ring
        have hi1 : IntegrableOn (fun z => (covY W z * starRingEnd ℂ (dyc Q z)).re) (Metric.ball z₀ r) :=
          (Complex.continuous_re.comp ((cont_of_sm (contDiff_covY hW)).mul
            (Complex.continuous_conj.comp (cont_of_sm (contDiff_dyc hQ_cd))))).continuousOn.integrableOn_compact
            (isCompact_closedBall z₀ r) |>.mono_set Metric.ball_subset_closedBall
        have hi2 : IntegrableOn (fun z => ((-Complex.I * (W.2.2 z : ℂ) * covY W z) * starRingEnd ℂ (Q z)).re) (Metric.ball z₀ r) :=
          (Complex.continuous_re.comp (((continuous_const.mul (Complex.continuous_ofReal.comp (cont_of_sm hW.2.2))).mul
            (cont_of_sm (contDiff_covY hW))).mul
            (Complex.continuous_conj.comp (cont_of_sm hQ_cd)))).continuousOn.integrableOn_compact
            (isCompact_closedBall z₀ r) |>.mono_set Metric.ball_subset_closedBall
        have hi3 : IntegrableOn (fun z => (dyc (covY W) z * starRingEnd ℂ (Q z)).re) (Metric.ball z₀ r) :=
          (Complex.continuous_re.comp ((cont_of_sm (contDiff_dyc (contDiff_covY hW))).mul
            (Complex.continuous_conj.comp (cont_of_sm hQ_cd)))).continuousOn.integrableOn_compact
            (isCompact_closedBall z₀ r) |>.mono_set Metric.ball_subset_closedBall
        have hibp := integral_ball_mul_dyc_eq_neg hr (show ContDiff ℝ sm (fun z => starRingEnd ℂ (covY W z)) from
          Complex.conjCLE.contDiff.comp (contDiff_covY hW)) hQ_cd hQ_out_r
        have hre_ibp := congrArg Complex.re hibp
        have hil : IntegrableOn (fun z => starRingEnd ℂ (covY W z) * dyc Q z) (Metric.ball z₀ r) :=
          ((Complex.continuous_conj.comp (cont_of_sm (contDiff_covY hW))).mul
            (cont_of_sm (contDiff_dyc hQ_cd))).continuousOn.integrableOn_compact
            (isCompact_closedBall z₀ r) |>.mono_set Metric.ball_subset_closedBall
        have hir : IntegrableOn (fun z => dyc (fun w => starRingEnd ℂ (covY W w)) z * Q z) (Metric.ball z₀ r) :=
          ((cont_of_sm (contDiff_dyc (Complex.conjCLE.contDiff.comp (contDiff_covY hW)))).mul
            (cont_of_sm hQ_cd)).continuousOn.integrableOn_compact
            (isCompact_closedBall z₀ r) |>.mono_set Metric.ball_subset_closedBall
        rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hil, Complex.neg_re,
            ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hir] at hre_ibp
        have hd_conj : ∀ z, dyc (fun w => starRingEnd ℂ (covY W w)) z = starRingEnd ℂ (dyc (covY W) z) := fun z => by
          unfold dyc
          have hd : HasDerivAt (fun t : ℝ => covY W (z + Complex.I * (t : ℂ))) (dyc (covY W) z) 0 := by
            have hg : HasDerivAt (fun t : ℝ => z + Complex.I * (t : ℂ)) Complex.I 0 := by
              simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul Complex.I).const_add z
            have hfd := HasFDerivAt.comp_hasDerivAt 0
              (by simpa using (diff_of_sm (contDiff_covY hW) z).hasFDerivAt) hg
            rwa [← deriv_y_eq_fderiv (diff_of_sm (contDiff_covY hW) z)] at hfd
          exact (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 hd).deriv
        have hstep1 : ∫ z in Metric.ball z₀ r, (covY W z * starRingEnd ℂ (dyc Q z)).re =
            -∫ z in Metric.ball z₀ r, (dyc (covY W) z * starRingEnd ℂ (Q z)).re := by
          have hl : (fun z => (covY W z * starRingEnd ℂ (dyc Q z)).re) =
              fun z => (starRingEnd ℂ (covY W z) * dyc Q z).re := funext fun z => hre_conj _ _
          have hr' : (fun z => (dyc (covY W) z * starRingEnd ℂ (Q z)).re) =
              fun z => (dyc (fun w => starRingEnd ℂ (covY W w)) z * Q z).re :=
            funext fun z => by rw [hd_conj z, hre_conj]
          rw [hl, hr']; exact hre_ibp
        simp_rw [hpt]
        rw [integral_sub hi1 hi2, hstep1]
        have hsub : ∫ z in Metric.ball z₀ r, ((dyc (covY W) z - Complex.I * (W.2.2 z : ℂ) * covY W z) * starRingEnd ℂ (Q z)).re =
            (∫ z in Metric.ball z₀ r, (dyc (covY W) z * starRingEnd ℂ (Q z)).re) +
            ∫ z in Metric.ball z₀ r, ((-Complex.I * (W.2.2 z : ℂ) * covY W z) * starRingEnd ℂ (Q z)).re := by
          rw [← integral_add hi3 hi2]
          congr 1; ext z; simp [Complex.mul_re]; ring
        rw [hsub]; ring
      have hiX : IntegrableOn (fun z => (covX W z * starRingEnd ℂ (covX (Q, W.2.1, W.2.2) z)).re) (Metric.ball z₀ r) :=
        (Complex.continuous_re.comp ((cont_of_sm (contDiff_covX hW)).mul
          (Complex.continuous_conj.comp (cont_of_sm (contDiff_covX (U := (Q, W.2.1, W.2.2)) ⟨hQ_cd, hW.2.1, hW.2.2⟩))))).continuousOn.integrableOn_compact
          (isCompact_closedBall z₀ r) |>.mono_set Metric.ball_subset_closedBall
      have hiY : IntegrableOn (fun z => (covY W z * starRingEnd ℂ (covY (Q, W.2.1, W.2.2) z)).re) (Metric.ball z₀ r) :=
        (Complex.continuous_re.comp ((cont_of_sm (contDiff_covY hW)).mul
          (Complex.continuous_conj.comp (cont_of_sm (contDiff_covY (U := (Q, W.2.1, W.2.2)) ⟨hQ_cd, hW.2.1, hW.2.2⟩))))).continuousOn.integrableOn_compact
          (isCompact_closedBall z₀ r) |>.mono_set Metric.ball_subset_closedBall
      have hiP : IntegrableOn (fun z => c_pot * (1 - ‖W.1 z‖ ^ 2) * (W.1 z * starRingEnd ℂ (Q z)).re) (Metric.ball z₀ r) :=
        ((continuous_const.mul (continuous_const.sub ((cont_of_sm hW.1).norm.pow 2))).mul
          (Complex.continuous_re.comp ((cont_of_sm hW.1).mul (Complex.continuous_conj.comp (cont_of_sm hQ_cd))))).continuousOn.integrableOn_compact
          (isCompact_closedBall z₀ r) |>.mono_set Metric.ball_subset_closedBall
      have hiRx : IntegrableOn (fun z => ((dxc (covX W) z - Complex.I * (W.2.1 z : ℂ) * covX W z) * starRingEnd ℂ (Q z)).re) (Metric.ball z₀ r) :=
        (Complex.continuous_re.comp (((cont_of_sm (contDiff_dxc (contDiff_covX hW))).sub
          ((continuous_const.mul (Complex.continuous_ofReal.comp (cont_of_sm hW.2.1))).mul (cont_of_sm (contDiff_covX hW)))).mul
          (Complex.continuous_conj.comp (cont_of_sm hQ_cd)))).continuousOn.integrableOn_compact
          (isCompact_closedBall z₀ r) |>.mono_set Metric.ball_subset_closedBall
      have hiRy : IntegrableOn (fun z => ((dyc (covY W) z - Complex.I * (W.2.2 z : ℂ) * covY W z) * starRingEnd ℂ (Q z)).re) (Metric.ball z₀ r) :=
        (Complex.continuous_re.comp (((cont_of_sm (contDiff_dyc (contDiff_covY hW))).sub
          ((continuous_const.mul (Complex.continuous_ofReal.comp (cont_of_sm hW.2.2))).mul (cont_of_sm (contDiff_covY hW)))).mul
          (Complex.continuous_conj.comp (cont_of_sm hQ_cd)))).continuousOn.integrableOn_compact
          (isCompact_closedBall z₀ r) |>.mono_set Metric.ball_subset_closedBall
      have hsub_int := integral_sub (hiX.add hiY) hiP
      have hadd_int := integral_add hiX hiY
      dsimp only [Pi.sub_apply, Pi.add_apply] at hsub_int hadd_int
      rw [hsub_int, hadd_int, hrew_x, hrew_y] at hw_b
      have hcomb : ∫ z in Metric.ball z₀ r, (R z * starRingEnd ℂ (Q z)).re =
          (∫ z in Metric.ball z₀ r, ((dxc (covX W) z - Complex.I * (W.2.1 z : ℂ) * covX W z) * starRingEnd ℂ (Q z)).re) +
          (∫ z in Metric.ball z₀ r, ((dyc (covY W) z - Complex.I * (W.2.2 z : ℂ) * covY W z) * starRingEnd ℂ (Q z)).re) +
          ∫ z in Metric.ball z₀ r, c_pot * (1 - ‖W.1 z‖ ^ 2) * (W.1 z * starRingEnd ℂ (Q z)).re := by
        have hadd1 := integral_add hiRx hiRy
        have hadd2 := integral_add (hiRx.add hiRy) hiP
        dsimp only [Pi.add_apply] at hadd1 hadd2
        rw [← hadd1, ← hadd2]
        congr 1; ext z; rw [hR_eq_cov z]
        simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, pow_two]; ring
      have heq_φ : (fun z => (R z * starRingEnd ℂ (Q z)).re) =
          fun z => (R z * starRingEnd ℂ c).re * φ z := funext fun z => by
        dsimp [Q]; simp [Complex.mul_re]; ring
      rw [← heq_φ, hcomb]; linarith
    -- Choose `ρ` small enough that `(R z * conj (R z₀)).re ≥ ‖R z₀‖² / 2 > 0` on `ball z₀ ρ`.
    have hpos_val : 0 < (R z₀ * starRingEnd ℂ (R z₀)).re := by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne)
    obtain ⟨δ, hδ, hδ_c⟩ := Metric.continuousAt_iff.mp
      ((Complex.continuous_re.comp ((cont_of_sm hR_cd).mul (continuous_const (y := starRingEnd ℂ (R z₀))))).continuousAt (x := z₀))
      ((R z₀ * starRingEnd ℂ (R z₀)).re / 2) (by linarith)
    set ρ := min (r / 2) δ
    have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
    have hρ_lt : ρ < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    let φ := ballCut z₀ (ρ / 2) ρ
    obtain ⟨hφ01, hφ1, hφ0⟩ := ballCut_bounds z₀ (by linarith : (0 : ℝ) ≤ ρ / 2) (by linarith : ρ / 2 < ρ)
    have h0 := htest hρ_pos hρ_lt φ (contDiff_ballCut z₀ (ρ / 2) ρ) hφ0 (R z₀)
    have hi_g : IntegrableOn (fun z => (R z * starRingEnd ℂ (R z₀)).re * φ z) (Metric.ball z₀ r) :=
      ((Complex.continuous_re.comp ((cont_of_sm hR_cd).mul (continuous_const (y := starRingEnd ℂ (R z₀))))).mul
        (cont_of_sm (contDiff_ballCut z₀ (ρ / 2) ρ))).continuousOn.integrableOn_compact
        (isCompact_closedBall z₀ r) |>.mono_set Metric.ball_subset_closedBall
    have hnn : ∀ z, 0 ≤ (R z * starRingEnd ℂ (R z₀)).re * φ z := fun z => by
      by_cases hz : z ∈ Metric.ball z₀ ρ
      · have hd := hδ_c (lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_right _ _))
        change dist (R z * starRingEnd ℂ (R z₀)).re (R z₀ * starRingEnd ℂ (R z₀)).re < _ at hd
        rw [Real.dist_eq, abs_lt] at hd
        exact mul_nonneg (by linarith) (hφ01 z).1
      · dsimp only [φ]; rw [hφ0 z hz, mul_zero]
    have hlo : (R z₀ * starRingEnd ℂ (R z₀)).re / 2 * (volume (Metric.ball z₀ (ρ / 2))).toReal ≤
        ∫ z in Metric.ball z₀ (ρ / 2), (R z * starRingEnd ℂ (R z₀)).re * φ z := by
      have hc : ∫ _ in Metric.ball z₀ (ρ / 2), (R z₀ * starRingEnd ℂ (R z₀)).re / 2 =
          (R z₀ * starRingEnd ℂ (R z₀)).re / 2 * (volume (Metric.ball z₀ (ρ / 2))).toReal := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
      rw [← hc]
      refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
        (hi_g.mono_set (Metric.ball_subset_ball (by linarith))) Metric.isOpen_ball.measurableSet fun z hz => ?_
      dsimp only [φ]; rw [hφ1 z (Metric.ball_subset_closedBall hz), mul_one]
      have hd := hδ_c (lt_of_lt_of_le (Metric.mem_ball.mp hz) (by dsimp [ρ]; linarith [min_le_right (r / 2) δ]))
      change dist (R z * starRingEnd ℂ (R z₀)).re (R z₀ * starRingEnd ℂ (R z₀)).re < _ at hd
      rw [Real.dist_eq, abs_lt] at hd; linarith
    have hle := setIntegral_mono_set hi_g (Eventually.of_forall hnn)
      (Filter.Eventually.of_forall fun x hx => Metric.ball_subset_ball (by linarith : ρ / 2 ≤ r) hx)
    have hv_pos : 0 < (volume (Metric.ball z₀ (ρ / 2))).toReal :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume z₀ (by linarith)).ne' measure_ball_lt_top.ne
    linarith [mul_pos (half_pos hpos_val) hv_pos]
  intro z hz
  have h := hR_zero z hz
  dsimp [R] at h
  linear_combination h

/-- Rescaled radial-gauge PDE and `∇B` identity for an `hMin` minimizer (`h = b κ²`, `K = √2 κ`). -/
theorem mv1_pde_and_gradB {Ω : Set ℂ} (hΩ : SmoothDom Ω) {κ b : ℝ} (hκ : 0 < κ) (hb : 0 < b)
    {U : Field} (hm : GeoMovingDisc.hMin Ω (Real.sqrt 2 * κ) (b * κ ^ 2) U)
    (x₀ : ℂ) {R_rad : ℝ} (hR : 0 < R_rad)
    (hball : Metric.ball x₀ (R_rad / Real.sqrt (b * κ ^ 2)) ⊆ Ω) :
    let h := b * κ ^ 2
    let W := radGauge (rescaleField U x₀ h)
    okS W ∧
    (∀ X : ℂ, B W X = B U (x₀ + X / (Real.sqrt h : ℂ)) / h) ∧
    (∀ X ∈ Metric.ball (0 : ℂ) R_rad,
      dx (B W) X = -(starRingEnd ℂ (W.1 X) * covY W X).im / h ∧
      dy (B W) X = (starRingEnd ℂ (W.1 X) * covX W X).im / h ∧
      lapc W.1 X =
        2 * Complex.I * ((W.2.1 X : ℂ) * dxc W.1 X + (W.2.2 X : ℂ) * dyc W.1 X) +
        Complex.I * ((dx W.2.1 X + dy W.2.2 X : ℝ) : ℂ) * W.1 X +
        ((W.2.1 X ^ 2 + W.2.2 X ^ 2 : ℝ) : ℂ) * W.1 X -
        ((1 / b * (1 - ‖W.1 X‖ ^ 2) : ℝ) : ℂ) * W.1 X) := by
  intro h W
  have hh_pos : 0 < h := by dsimp [h]; positivity
  have hsh_pos : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh_pos
  have hK_pos : 0 < Real.sqrt 2 * κ := by positivity
  have hU_rs : okS (rescaleField U x₀ h) := okS_rescaleField hm.1 x₀ h
  have hW_ok : okS W := okS_radGauge hU_rs
  have hBW : ∀ X : ℂ, B W X = B U (x₀ + X / (Real.sqrt h : ℂ)) / h := fun X => by
    rw [B_radGauge hU_rs X, B_rescaleField hm.1 x₀ hh_pos X]
  refine ⟨hW_ok, hBW, ?_⟩
  have hmem_Ω : ∀ X ∈ Metric.ball (0 : ℂ) R_rad, x₀ + X / (Real.sqrt h : ℂ) ∈ Ω := fun X hX => by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_div, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hsh_pos]
    rw [Metric.mem_ball, dist_zero_right] at hX
    exact div_lt_div_of_pos_right hX hsh_pos
  -- Strong PDE for `U` on `Ω`
  have hU_pde := strong_gl_pde_of_weak hΩ.1 (c_pot := κ ^ 2) hm.1 fun Q hQ hQ_out => by
    have hv := EL.first_var_P hΩ (GeoMovingDisc.hCoeffsOk Ω hK_pos h) hm.1 hm.2 hQ
    have hK2 : (Real.sqrt 2 * κ) ^ 2 / 2 = κ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
    simpa [hK2] using hv
  -- Push `hU_pde` through `rescaleField` and `radGauge`!
  have hcov_lap : ∀ (V : Field) (hV : okS V) (φ : ℂ → ℝ) (hφ : ContDiff ℝ sm φ)
      (V' : Field) (hV' : V'.1 = fun X => Complex.exp (-Complex.I * (φ X : ℂ)) * V.1 X)
      (hcx' : ∀ X, covX V' X = Complex.exp (-Complex.I * (φ X : ℂ)) * covX V X)
      (hcy' : ∀ X, covY V' X = Complex.exp (-Complex.I * (φ X : ℂ)) * covY V X)
      (ha1' : ∀ X, V'.2.1 X = V.2.1 X - dx φ X)
      (ha2' : ∀ X, V'.2.2 X = V.2.2 X - dy φ X) (X : ℂ),
      (dxc (covX V') X - Complex.I * (V'.2.1 X : ℂ) * covX V' X) +
      (dyc (covY V') X - Complex.I * (V'.2.2 X : ℂ) * covY V' X) =
      Complex.exp (-Complex.I * (φ X : ℂ)) *
        ((dxc (covX V) X - Complex.I * (V.2.1 X : ℂ) * covX V X) +
         (dyc (covY V) X - Complex.I * (V.2.2 X : ℂ) * covY V X)) := by
    intro V hV φ hφ V' _ hcx' hcy' ha1' ha2' X
    have hdx_e : HasDerivAt (fun t : ℝ => Complex.exp (-Complex.I * (φ (X + (t : ℂ)) : ℂ)))
        (Complex.exp (-Complex.I * (φ X : ℂ)) * (-Complex.I * (dx φ X : ℂ))) 0 := by
      have hx0 : HasDerivAt (fun t : ℝ => φ (X + (t : ℂ))) (dx φ X) 0 := by
        simpa only [Complex.ofReal_zero, add_zero] using hasDerivAt_x hφ X 0
      have h := hasDerivAt_cexp_I_mul_real (-1) hx0
      refine (h.congr_of_eventuallyEq (Eventually.of_forall fun t => by congr 1; push_cast; ring)).congr_deriv ?_
      push_cast; simp only [add_zero]; ring
    have hdy_e : HasDerivAt (fun t : ℝ => Complex.exp (-Complex.I * (φ (X + Complex.I * (t : ℂ)) : ℂ)))
        (Complex.exp (-Complex.I * (φ X : ℂ)) * (-Complex.I * (dy φ X : ℂ))) 0 := by
      have hy0 : HasDerivAt (fun t : ℝ => φ (X + Complex.I * (t : ℂ))) (dy φ X) 0 := by
        simpa only [Complex.ofReal_zero, mul_zero, add_zero] using hasDerivAt_y hφ X 0
      have h := hasDerivAt_cexp_I_mul_real (-1) hy0
      refine (h.congr_of_eventuallyEq (Eventually.of_forall fun t => by congr 1; push_cast; ring)).congr_deriv ?_
      push_cast; simp only [mul_zero, add_zero]; ring
    have hdx_cv : HasDerivAt (fun t : ℝ => covX V (X + (t : ℂ))) (dxc (covX V) X) 0 := by
      have hg : HasDerivAt (fun t : ℝ => X + (t : ℂ)) 1 0 := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add X
      have hfd := HasFDerivAt.comp_hasDerivAt 0
        (by simpa using (diff_of_sm (contDiff_covX hV) X).hasFDerivAt) hg
      rwa [← deriv_x_eq_fderiv (diff_of_sm (contDiff_covX hV) X)] at hfd
    have hdy_cv : HasDerivAt (fun t : ℝ => covY V (X + Complex.I * (t : ℂ))) (dyc (covY V) X) 0 := by
      have hg : HasDerivAt (fun t : ℝ => X + Complex.I * (t : ℂ)) Complex.I 0 := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul Complex.I).const_add X
      have hfd := HasFDerivAt.comp_hasDerivAt 0
        (by simpa using (diff_of_sm (contDiff_covY hV) X).hasFDerivAt) hg
      rwa [← deriv_y_eq_fderiv (diff_of_sm (contDiff_covY hV) X)] at hfd
    have hx_eq : dxc (covX V') X = Complex.exp (-Complex.I * (φ X : ℂ)) *
        (dxc (covX V) X - Complex.I * (dx φ X : ℂ) * covX V X) := by
      unfold dxc; rw [show (fun t : ℝ => covX V' (X + (t : ℂ))) =
        fun t : ℝ => Complex.exp (-Complex.I * (φ (X + (t : ℂ)) : ℂ)) * covX V (X + (t : ℂ)) from
        funext fun t => hcx' _]
      rw [cderiv_mul hdx_e hdx_cv]; simp only [Complex.ofReal_zero, add_zero]; dsimp only [dxc]; ring
    have hy_eq : dyc (covY V') X = Complex.exp (-Complex.I * (φ X : ℂ)) *
        (dyc (covY V) X - Complex.I * (dy φ X : ℂ) * covY V X) := by
      unfold dyc; rw [show (fun t : ℝ => covY V' (X + Complex.I * (t : ℂ))) =
        fun t : ℝ => Complex.exp (-Complex.I * (φ (X + Complex.I * (t : ℂ)) : ℂ)) * covY V (X + Complex.I * (t : ℂ)) from
        funext fun t => hcy' _]
      rw [cderiv_mul hdy_e hdy_cv]; simp only [Complex.ofReal_zero, mul_zero, add_zero]; dsimp only [dyc]; ring
    rw [hx_eq, hy_eq, hcx' X, hcy' X, ha1' X, ha2' X]; push_cast; ring
  have hcov_exp : ∀ (V : Field) (hV : okS V) (X : ℂ),
      (dxc (covX V) X - Complex.I * (V.2.1 X : ℂ) * covX V X) +
      (dyc (covY V) X - Complex.I * (V.2.2 X : ℂ) * covY V X) =
      lapc V.1 X -
      2 * Complex.I * ((V.2.1 X : ℂ) * dxc V.1 X + (V.2.2 X : ℂ) * dyc V.1 X) -
      Complex.I * ((dx V.2.1 X + dy V.2.2 X : ℝ) : ℂ) * V.1 X -
      ((V.2.1 X ^ 2 + V.2.2 X ^ 2 : ℝ) : ℂ) * V.1 X := fun V hV X => by
    have hDxc : dxc (covX V) X = dxc (dxc V.1) X - Complex.I * (dx V.2.1 X : ℂ) * V.1 X -
        Complex.I * (V.2.1 X : ℂ) * dxc V.1 X := by
      unfold covX dxc
      have hd1 : HasDerivAt (fun t : ℝ => dxc V.1 (X + (t : ℂ))) (dxc (dxc V.1) X) 0 := by
        have hg : HasDerivAt (fun t : ℝ => X + (t : ℂ)) 1 0 := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add X
        have hfd := HasFDerivAt.comp_hasDerivAt 0
          (by simpa using (diff_of_sm (contDiff_dxc hV.1) X).hasFDerivAt) hg
        rwa [← deriv_x_eq_fderiv (diff_of_sm (contDiff_dxc hV.1) X)] at hfd
      have hd2 : HasDerivAt (fun t : ℝ => (V.2.1 (X + (t : ℂ)) : ℂ)) (dx V.2.1 X : ℂ) 0 :=
        HasDerivAt.ofReal_comp (by simpa only [Complex.ofReal_zero, add_zero] using hasDerivAt_x hV.2.1 X 0)
      have hd3 : HasDerivAt (fun t : ℝ => V.1 (X + (t : ℂ))) (dxc V.1 X) 0 := by
        have hg : HasDerivAt (fun t : ℝ => X + (t : ℂ)) 1 0 := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add X
        have hfd := HasFDerivAt.comp_hasDerivAt 0
          (by simpa using (diff_of_sm hV.1 X).hasFDerivAt) hg
        rwa [← deriv_x_eq_fderiv (diff_of_sm hV.1 X)] at hfd
      have hcomb : HasDerivAt (fun t : ℝ => dxc V.1 (X + (t : ℂ)) - Complex.I * (V.2.1 (X + (t : ℂ)) : ℂ) * V.1 (X + (t : ℂ)))
          (dxc (dxc V.1) X - (Complex.I * (dx V.2.1 X : ℂ) * V.1 X + Complex.I * (V.2.1 X : ℂ) * dxc V.1 X)) 0 :=
        (hd1.sub ((hd2.const_mul Complex.I).mul hd3)).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
          |>.congr_deriv (by simp only [Complex.ofReal_zero, add_zero])
      change deriv (fun t : ℝ => dxc V.1 (X + (t : ℂ)) - Complex.I * (V.2.1 (X + (t : ℂ)) : ℂ) * V.1 (X + (t : ℂ))) 0 = _
      rw [hcomb.deriv]; dsimp only [dxc]; ring
    have hDyc : dyc (covY V) X = dyc (dyc V.1) X - Complex.I * (dy V.2.2 X : ℂ) * V.1 X -
        Complex.I * (V.2.2 X : ℂ) * dyc V.1 X := by
      unfold covY dyc
      have hd1 : HasDerivAt (fun t : ℝ => dyc V.1 (X + Complex.I * (t : ℂ))) (dyc (dyc V.1) X) 0 := by
        have hg : HasDerivAt (fun t : ℝ => X + Complex.I * (t : ℂ)) Complex.I 0 := by
          simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul Complex.I).const_add X
        have hfd := HasFDerivAt.comp_hasDerivAt 0
          (by simpa using (diff_of_sm (contDiff_dyc hV.1) X).hasFDerivAt) hg
        rwa [← deriv_y_eq_fderiv (diff_of_sm (contDiff_dyc hV.1) X)] at hfd
      have hd2 : HasDerivAt (fun t : ℝ => (V.2.2 (X + Complex.I * (t : ℂ)) : ℂ)) (dy V.2.2 X : ℂ) 0 :=
        HasDerivAt.ofReal_comp (by simpa only [Complex.ofReal_zero, mul_zero, add_zero] using hasDerivAt_y hV.2.2 X 0)
      have hd3 : HasDerivAt (fun t : ℝ => V.1 (X + Complex.I * (t : ℂ))) (dyc V.1 X) 0 := by
        have hg : HasDerivAt (fun t : ℝ => X + Complex.I * (t : ℂ)) Complex.I 0 := by
          simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul Complex.I).const_add X
        have hfd := HasFDerivAt.comp_hasDerivAt 0
          (by simpa using (diff_of_sm hV.1 X).hasFDerivAt) hg
        rwa [← deriv_y_eq_fderiv (diff_of_sm hV.1 X)] at hfd
      have hcomb : HasDerivAt (fun t : ℝ => dyc V.1 (X + Complex.I * (t : ℂ)) - Complex.I * (V.2.2 (X + Complex.I * (t : ℂ)) : ℂ) * V.1 (X + Complex.I * (t : ℂ)))
          (dyc (dyc V.1) X - (Complex.I * (dy V.2.2 X : ℂ) * V.1 X + Complex.I * (V.2.2 X : ℂ) * dyc V.1 X)) 0 :=
        (hd1.sub ((hd2.const_mul Complex.I).mul hd3)).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
          |>.congr_deriv (by simp only [Complex.ofReal_zero, mul_zero, add_zero])
      change deriv (fun t : ℝ => dyc V.1 (X + Complex.I * (t : ℂ)) - Complex.I * (V.2.2 (X + Complex.I * (t : ℂ)) : ℂ) * V.1 (X + Complex.I * (t : ℂ))) 0 = _
      rw [hcomb.deriv]; dsimp only [dyc]; ring
    rw [hDxc, hDyc]; unfold covX covY lapc dxc dyc
    push_cast; ring_nf; simp only [Complex.I_sq]; ring
  intro X hX
  have hXΩ := hmem_Ω X hX
  have hXc : x₀ + X / (Real.sqrt h : ℂ) ∈ closure Ω := subset_closure hXΩ
  have hU_dxB := GeoMovingDisc.hdx_B hΩ hK_pos hm _ hXc
  have hU_dyB := GeoMovingDisc.hdy_B hΩ hK_pos hm _ hXc
  have hBW_dx : dx (B W) X = -(starRingEnd ℂ (W.1 X) * covY W X).im / h := by
    have hg_l : HasDerivAt (fun t : ℝ => (x₀ + X / (Real.sqrt h : ℂ)) + ((t / Real.sqrt h : ℝ) : ℂ))
        (((1 / Real.sqrt h : ℝ) : ℂ)) 0 :=
      (HasDerivAt.ofReal_comp ((hasDerivAt_id (0 : ℝ)).div_const (Real.sqrt h))).const_add _
    have hfd := HasFDerivAt.comp_hasDerivAt 0
      (by simpa only [zero_div, Complex.ofReal_zero, add_zero] using
        (diff_of_sm (contDiff_B hm.1) (x₀ + X / (Real.sqrt h : ℂ))).hasFDerivAt) hg_l
    have hval0 : fderiv ℝ (B U) (x₀ + X / (Real.sqrt h : ℂ)) (((1 / Real.sqrt h : ℝ) : ℂ)) =
        dx (B U) (x₀ + X / (Real.sqrt h : ℂ)) / Real.sqrt h := by
      rw [show (((1 / Real.sqrt h : ℝ) : ℂ)) = (1 / Real.sqrt h : ℝ) • (1 : ℂ) by simp [Complex.real_smul],
          map_smul, smul_eq_mul, ← dx_eq_fderiv (diff_of_sm (contDiff_B hm.1) _)]; ring
    rw [hval0] at hfd
    have hd : dx (B W) X = dx (B U) (x₀ + X / (Real.sqrt h : ℂ)) / (Real.sqrt h * h) := by
      unfold dx; rw [funext hBW]
      have h2' : HasDerivAt (fun t : ℝ => B U (x₀ + (X + (t : ℂ)) / (Real.sqrt h : ℂ)) / h)
          (dx (B U) (x₀ + X / (Real.sqrt h : ℂ)) / Real.sqrt h / h) 0 :=
        (hfd.div_const h).congr_of_eventuallyEq (Eventually.of_forall fun t => by
          simp only [Function.comp_apply]; exact congrArg (fun z => B U z / h) (by push_cast; ring))
      rw [h2'.deriv, div_div]; dsimp only [dx]
    rw [hd, hU_dxB]
    have hg : starRingEnd ℂ (W.1 X) * covY W X =
        starRingEnd ℂ ((rescaleField U x₀ h).1 X) * covY (rescaleField U x₀ h) X := by
      dsimp [W]; rw [covY_radGauge hU_rs X]; dsimp [radGauge]
      have he : starRingEnd ℂ (Complex.exp (-Complex.I * (radGaugePhase (rescaleField U x₀ h) X : ℂ))) *
          Complex.exp (-Complex.I * (radGaugePhase (rescaleField U x₀ h) X : ℂ)) = 1 := by
        rw [← Complex.exp_conj, ← Complex.exp_add]; simp
      calc _ = (starRingEnd ℂ (Complex.exp (-Complex.I * (radGaugePhase (rescaleField U x₀ h) X : ℂ))) *
              Complex.exp (-Complex.I * (radGaugePhase (rescaleField U x₀ h) X : ℂ))) *
              (starRingEnd ℂ ((rescaleField U x₀ h).1 X) * covY (rescaleField U x₀ h) X) := by
            rw [map_mul]; ring
        _ = _ := by rw [he, one_mul]
    rw [hg, covY_rescaleField hm.1 x₀ hh_pos X]; dsimp [rescaleField]
    rw [← mul_div_assoc, Complex.div_ofReal_im]; ring
  have hBW_dy : dy (B W) X = (starRingEnd ℂ (W.1 X) * covX W X).im / h := by
    have hg_l : HasDerivAt (fun t : ℝ => (x₀ + X / (Real.sqrt h : ℂ)) + Complex.I * ((t / Real.sqrt h : ℝ) : ℂ))
        ((1 / Real.sqrt h : ℝ) • Complex.I) 0 := by
      have h1 := (HasDerivAt.ofReal_comp ((hasDerivAt_id (0 : ℝ)).div_const (Real.sqrt h))).const_mul Complex.I
      exact (h1.const_add _).congr_deriv (by rw [Complex.real_smul]; push_cast; ring)
    have hfd := HasFDerivAt.comp_hasDerivAt 0
      (by simpa only [zero_div, Complex.ofReal_zero, mul_zero, add_zero] using
        (diff_of_sm (contDiff_B hm.1) (x₀ + X / (Real.sqrt h : ℂ))).hasFDerivAt) hg_l
    have hval0 : fderiv ℝ (B U) (x₀ + X / (Real.sqrt h : ℂ)) ((1 / Real.sqrt h : ℝ) • Complex.I) =
        dy (B U) (x₀ + X / (Real.sqrt h : ℂ)) / Real.sqrt h := by
      rw [map_smul, smul_eq_mul, ← dy_eq_fderiv (diff_of_sm (contDiff_B hm.1) _)]; ring
    rw [hval0] at hfd
    have hd : dy (B W) X = dy (B U) (x₀ + X / (Real.sqrt h : ℂ)) / (Real.sqrt h * h) := by
      unfold dy; rw [funext hBW]
      have h2' : HasDerivAt (fun t : ℝ => B U (x₀ + (X + Complex.I * (t : ℂ)) / (Real.sqrt h : ℂ)) / h)
          (dy (B U) (x₀ + X / (Real.sqrt h : ℂ)) / Real.sqrt h / h) 0 :=
        (hfd.div_const h).congr_of_eventuallyEq (Eventually.of_forall fun t => by
          simp only [Function.comp_apply]; exact congrArg (fun z => B U z / h) (by push_cast; ring))
      rw [h2'.deriv, div_div]; dsimp only [dy]
    rw [hd, hU_dyB]
    have hg : starRingEnd ℂ (W.1 X) * covX W X =
        starRingEnd ℂ ((rescaleField U x₀ h).1 X) * covX (rescaleField U x₀ h) X := by
      dsimp [W]; rw [covX_radGauge hU_rs X]; dsimp [radGauge]
      have he : starRingEnd ℂ (Complex.exp (-Complex.I * (radGaugePhase (rescaleField U x₀ h) X : ℂ))) *
          Complex.exp (-Complex.I * (radGaugePhase (rescaleField U x₀ h) X : ℂ)) = 1 := by
        rw [← Complex.exp_conj, ← Complex.exp_add]; simp
      calc _ = (starRingEnd ℂ (Complex.exp (-Complex.I * (radGaugePhase (rescaleField U x₀ h) X : ℂ))) *
              Complex.exp (-Complex.I * (radGaugePhase (rescaleField U x₀ h) X : ℂ))) *
              (starRingEnd ℂ ((rescaleField U x₀ h).1 X) * covX (rescaleField U x₀ h) X) := by
            rw [map_mul]; ring
        _ = _ := by rw [he, one_mul]
    rw [hg, covX_rescaleField hm.1 x₀ hh_pos X]; dsimp [rescaleField]
    rw [← mul_div_assoc, Complex.div_ofReal_im]; ring
  have hW_pde : lapc W.1 X =
      2 * Complex.I * ((W.2.1 X : ℂ) * dxc W.1 X + (W.2.2 X : ℂ) * dyc W.1 X) +
      Complex.I * ((dx W.2.1 X + dy W.2.2 X : ℝ) : ℂ) * W.1 X +
      ((W.2.1 X ^ 2 + W.2.2 X ^ 2 : ℝ) : ℂ) * W.1 X -
      ((1 / b * (1 - ‖W.1 X‖ ^ 2) : ℝ) : ℂ) * W.1 X := by
    have hcov_rs_x : dxc (covX (rescaleField U x₀ h)) X =
        dxc (covX U) (x₀ + X / (Real.sqrt h : ℂ)) / (h : ℂ) := by
      unfold dxc; rw [show (fun t : ℝ => covX (rescaleField U x₀ h) (X + (t : ℂ))) =
        fun t : ℝ => covX U (x₀ + (X + (t : ℂ)) / (Real.sqrt h : ℂ)) / (Real.sqrt h : ℂ) from
        funext fun t => covX_rescaleField hm.1 x₀ hh_pos _]
      have hg : HasDerivAt (fun t : ℝ => (x₀ + X / (Real.sqrt h : ℂ)) + ((t / Real.sqrt h : ℝ) : ℂ))
          (((1 / Real.sqrt h : ℝ) : ℂ)) 0 := by
        simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
          ((hasDerivAt_id (0 : ℝ)).div_const (Real.sqrt h))).const_add (x₀ + X / (Real.sqrt h : ℂ))
      have hfd := HasFDerivAt.comp_hasDerivAt 0
        (by simpa using (diff_of_sm (contDiff_covX hm.1) (x₀ + X / (Real.sqrt h : ℂ))).hasFDerivAt) hg
      have hval : fderiv ℝ (covX U) (x₀ + X / (Real.sqrt h : ℂ)) (((1 / Real.sqrt h : ℝ) : ℂ)) =
          dxc (covX U) (x₀ + X / (Real.sqrt h : ℂ)) / (Real.sqrt h : ℂ) := by
        rw [show (((1 / Real.sqrt h : ℝ) : ℂ)) = (1 / Real.sqrt h : ℝ) • (1 : ℂ) by simp [Complex.real_smul],
            map_smul, Complex.real_smul, ← deriv_x_eq_fderiv (diff_of_sm (contDiff_covX hm.1) _)]
        unfold dxc; push_cast; ring
      rw [hval] at hfd
      have hfin : HasDerivAt (fun t : ℝ => covX U (x₀ + (X + (t : ℂ)) / (Real.sqrt h : ℂ)) / (Real.sqrt h : ℂ))
          (dxc (covX U) (x₀ + X / (Real.sqrt h : ℂ)) / (Real.sqrt h : ℂ) / (Real.sqrt h : ℂ)) 0 :=
        (hfd.div_const (Real.sqrt h : ℂ)).congr_of_eventuallyEq
          (Eventually.of_forall fun t => by
            simp only [Function.comp_apply]
            exact congrArg (fun z => covX U z / (Real.sqrt h : ℂ)) (by push_cast; ring))
      rw [hfin.deriv]; have hsq : (Real.sqrt h : ℂ) * (Real.sqrt h : ℂ) = (h : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt hh_pos.le
      rw [div_div, hsq]; rfl
    have hcov_rs_y : dyc (covY (rescaleField U x₀ h)) X =
        dyc (covY U) (x₀ + X / (Real.sqrt h : ℂ)) / (h : ℂ) := by
      unfold dyc; rw [show (fun t : ℝ => covY (rescaleField U x₀ h) (X + Complex.I * (t : ℂ))) =
        fun t : ℝ => covY U (x₀ + (X + Complex.I * (t : ℂ)) / (Real.sqrt h : ℂ)) / (Real.sqrt h : ℂ) from
        funext fun t => covY_rescaleField hm.1 x₀ hh_pos _]
      have hg : HasDerivAt (fun t : ℝ => (x₀ + X / (Real.sqrt h : ℂ)) + Complex.I * ((t / Real.sqrt h : ℝ) : ℂ))
          ((1 / Real.sqrt h : ℝ) • Complex.I) 0 := by
        simpa [Complex.real_smul, mul_comm] using
          ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
            ((hasDerivAt_id (0 : ℝ)).div_const (Real.sqrt h))).const_mul Complex.I).const_add (x₀ + X / (Real.sqrt h : ℂ))
      have hfd := HasFDerivAt.comp_hasDerivAt 0
        (by simpa using (diff_of_sm (contDiff_covY hm.1) (x₀ + X / (Real.sqrt h : ℂ))).hasFDerivAt) hg
      have hval : fderiv ℝ (covY U) (x₀ + X / (Real.sqrt h : ℂ)) ((1 / Real.sqrt h : ℝ) • Complex.I) =
          dyc (covY U) (x₀ + X / (Real.sqrt h : ℂ)) / (Real.sqrt h : ℂ) := by
        rw [map_smul, Complex.real_smul, ← deriv_y_eq_fderiv (diff_of_sm (contDiff_covY hm.1) _)]
        unfold dyc; push_cast; ring
      rw [hval] at hfd
      have hfin : HasDerivAt (fun t : ℝ => covY U (x₀ + (X + Complex.I * (t : ℂ)) / (Real.sqrt h : ℂ)) / (Real.sqrt h : ℂ))
          (dyc (covY U) (x₀ + X / (Real.sqrt h : ℂ)) / (Real.sqrt h : ℂ) / (Real.sqrt h : ℂ)) 0 :=
        (hfd.div_const (Real.sqrt h : ℂ)).congr_of_eventuallyEq
          (Eventually.of_forall fun t => by
            simp only [Function.comp_apply]
            exact congrArg (fun z => covY U z / (Real.sqrt h : ℂ)) (by push_cast; ring))
      rw [hfin.deriv]; have hsq : (Real.sqrt h : ℂ) * (Real.sqrt h : ℂ) = (h : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt hh_pos.le
      rw [div_div, hsq]; rfl
    have hU_cov : (dxc (covX U) (x₀ + X / (Real.sqrt h : ℂ)) -
        Complex.I * (U.2.1 (x₀ + X / (Real.sqrt h : ℂ)) : ℂ) * covX U (x₀ + X / (Real.sqrt h : ℂ))) +
        (dyc (covY U) (x₀ + X / (Real.sqrt h : ℂ)) -
        Complex.I * (U.2.2 (x₀ + X / (Real.sqrt h : ℂ)) : ℂ) * covY U (x₀ + X / (Real.sqrt h : ℂ))) =
        -((κ ^ 2 * (1 - ‖U.1 (x₀ + X / (Real.sqrt h : ℂ))‖ ^ 2) : ℝ) : ℂ) *
          U.1 (x₀ + X / (Real.sqrt h : ℂ)) := by
      rw [hcov_exp U hm.1, hU_pde _ hXΩ]; ring
    have hV_cov : (dxc (covX (rescaleField U x₀ h)) X -
        Complex.I * ((rescaleField U x₀ h).2.1 X : ℂ) * covX (rescaleField U x₀ h) X) +
        (dyc (covY (rescaleField U x₀ h)) X -
        Complex.I * ((rescaleField U x₀ h).2.2 X : ℂ) * covY (rescaleField U x₀ h) X) =
        -((1 / b * (1 - ‖(rescaleField U x₀ h).1 X‖ ^ 2) : ℝ) : ℂ) *
          (rescaleField U x₀ h).1 X := by
      rw [hcov_rs_x, hcov_rs_y, covX_rescaleField hm.1 x₀ hh_pos X, covY_rescaleField hm.1 x₀ hh_pos X]
      dsimp [rescaleField]
      have hsq : (Real.sqrt h : ℂ) * (Real.sqrt h : ℂ) = (h : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt hh_pos.le
      have hdiv : ∀ a b c : ℂ, a / (h : ℂ) - Complex.I * (b / (Real.sqrt h : ℂ)) * (c / (Real.sqrt h : ℂ)) =
          (a - Complex.I * b * c) / (h : ℂ) := fun a b c => by
        rw [show Complex.I * (b / (Real.sqrt h : ℂ)) * (c / (Real.sqrt h : ℂ)) =
          Complex.I * b * c / ((Real.sqrt h : ℂ) * (Real.sqrt h : ℂ)) by ring, hsq, sub_div]
      push_cast; rw [hdiv, hdiv, ← add_div, hU_cov]
      have hkb : κ ^ 2 / h = 1 / b := by dsimp [h]; field_simp [hb.ne', hκ.ne']
      push_cast; rw [show -(κ ^ 2 * (1 - ‖U.1 (x₀ + X / (Real.sqrt h : ℂ))‖ ^ 2) : ℂ) *
          U.1 (x₀ + X / (Real.sqrt h : ℂ)) / (h : ℂ) =
          -((κ ^ 2 / h : ℝ) : ℂ) * (1 - ‖U.1 (x₀ + X / (Real.sqrt h : ℂ))‖ ^ 2) *
          U.1 (x₀ + X / (Real.sqrt h : ℂ)) by push_cast; ring, hkb]; push_cast; ring
    have hg := hcov_lap (rescaleField U x₀ h) hU_rs (radGaugePhase (rescaleField U x₀ h))
      (contDiff_radGaugePhase hU_rs) W rfl (covX_radGauge hU_rs) (covY_radGauge hU_rs)
      (fun Y => (grad_radGaugePhase hU_rs Y).1.symm) (fun Y => (grad_radGaugePhase hU_rs Y).2.symm) X
    rw [hcov_exp W hW_ok X, hV_cov] at hg
    have hnormW : ‖(rescaleField U x₀ h).1 X‖ = ‖W.1 X‖ := (norm_radGauge _ _).symm
    rw [hnormW] at hg
    dsimp [W, radGauge] at hg ⊢
    linear_combination hg
  exact ⟨hBW_dx, hBW_dy, hW_pde⟩

end GeoMV1

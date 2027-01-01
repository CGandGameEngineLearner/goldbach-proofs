import Mathlib
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.Defs
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.MollifyExt
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.WeightedXRow

open MeasureTheory Filter Topology BigOperators
open scoped Classical

namespace GeoFreeBdy
namespace IntProj

open WeightedX

/-! ### Real determinant of an `ℝ`-linear endomorphism of `ℂ` -/

private lemma det_clm_complex_eq (L : ℂ →L[ℝ] ℂ) :
    L.det = (L 1).re * (L Complex.I).im - (L 1).im * (L Complex.I).re := by
  change LinearMap.det L.toLinearMap = _
  rw [← LinearMap.det_toMatrix Complex.basisOneI L.toLinearMap, Matrix.det_fin_two]
  have h00 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI L.toLinearMap 0 0 = (L 1).re := by
    simp [LinearMap.toMatrix_apply]
  have h10 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI L.toLinearMap 1 0 = (L 1).im := by
    simp [LinearMap.toMatrix_apply]
  have h01 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI L.toLinearMap 0 1 = (L Complex.I).re := by
    simp [LinearMap.toMatrix_apply]
  have h11 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI L.toLinearMap 1 1 = (L Complex.I).im := by
    simp [LinearMap.toMatrix_apply]
  rw [h00, h11, h01, h10]; ring

private lemma det_clm_complex_rot (L : ℂ →L[ℝ] ℂ) {e₁ : ℂ} (he₁ : ‖e₁‖ = 1) :
    L.det = ((L e₁).re * e₁.re + (L e₁).im * e₁.im) *
            ((L (Complex.I * e₁)).re * (Complex.I * e₁).re + (L (Complex.I * e₁)).im * (Complex.I * e₁).im) -
            ((L e₁).re * (Complex.I * e₁).re + (L e₁).im * (Complex.I * e₁).im) *
            ((L (Complex.I * e₁)).re * e₁.re + (L (Complex.I * e₁)).im * e₁.im) := by
  let R : ℂ →L[ℝ] ℂ :=
    (Complex.reCLM.smulRight e₁) + (Complex.imCLM.smulRight (Complex.I * e₁))
  have hdetR : R.det = 1 := by
    rw [det_clm_complex_eq]
    have h1 : R 1 = e₁ := by simp [R]
    have hI : R Complex.I = Complex.I * e₁ := by simp [R]
    rw [h1, hI]; simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, zero_add]
    have hns : e₁.re ^ 2 + e₁.im ^ 2 = 1 := by
      have : ‖e₁‖ ^ 2 = 1 := by rw [he₁, one_pow]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at this; linarith
    linarith
  have hdet_mul : (L.comp R).det = L.det * R.det := by
    change LinearMap.det (L.toLinearMap.comp R.toLinearMap) = LinearMap.det L.toLinearMap * LinearMap.det R.toLinearMap
    exact LinearMap.det_comp _ _
  have h1 : (L.comp R) 1 = L e₁ := by simp [R]
  have hI : (L.comp R) Complex.I = L (Complex.I * e₁) := by simp [R]
  have hdetLR : (L.comp R).det = (L e₁).re * (L (Complex.I * e₁)).im - (L e₁).im * (L (Complex.I * e₁)).re := by
    rw [det_clm_complex_eq, h1, hI]
  have hdet_id : (L e₁).re * (L (Complex.I * e₁)).im - (L e₁).im * (L (Complex.I * e₁)).re =
      (((L e₁).re * e₁.re + (L e₁).im * e₁.im) *
       ((L (Complex.I * e₁)).re * (Complex.I * e₁).re + (L (Complex.I * e₁)).im * (Complex.I * e₁).im) -
       ((L e₁).re * (Complex.I * e₁).re + (L e₁).im * (Complex.I * e₁).im) *
       ((L (Complex.I * e₁)).re * e₁.re + (L (Complex.I * e₁)).im * e₁.im)) := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, zero_add]
    have hns : e₁.re ^ 2 + e₁.im ^ 2 = 1 := by
      have : ‖e₁‖ ^ 2 = 1 := by rw [he₁, one_pow]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at this; linarith
    calc (L e₁).re * (L (Complex.I * e₁)).im - (L e₁).im * (L (Complex.I * e₁)).re
        = (e₁.re ^ 2 + e₁.im ^ 2) * ((L e₁).re * (L (Complex.I * e₁)).im - (L e₁).im * (L (Complex.I * e₁)).re) := by
          rw [hns, one_mul]
      _ = _ := by ring
  rw [hdetR, mul_one] at hdet_mul
  exact hdet_mul.symm.trans (hdetLR.trans hdet_id)

/-! ### Smooth monotone collar profile `g : ℝ → ℝ` -/

private noncomputable def cBump (u : ℝ) : ℝ :=
  Real.smoothTransition (2 * u) * Real.smoothTransition (2 * (1 - u))

private lemma cBump_contDiff : ContDiff ℝ smTop cBump :=
  ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_const.mul contDiff_id)).mul
    ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))

private lemma cBump_bounds (u : ℝ) : 0 ≤ cBump u ∧ cBump u ≤ 1 := by
  unfold cBump
  exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    by nlinarith [Real.smoothTransition.nonneg (2 * u), Real.smoothTransition.le_one (2 * u),
                  Real.smoothTransition.nonneg (2 * (1 - u)), Real.smoothTransition.le_one (2 * (1 - u))]⟩

private lemma cBump_zero_of_le {u : ℝ} (hu : u ≤ 0) : cBump u = 0 := by
  unfold cBump; rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

private lemma cBump_zero_of_ge {u : ℝ} (hu : 1 ≤ u) : cBump u = 0 := by
  unfold cBump
  rw [show Real.smoothTransition (2 * (1 - u)) = 0 from Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

private lemma cBumpMass_pos : 0 < ∫ u in (0 : ℝ)..1, cBump u := by
  have hhalf : cBump (1 / 2) = 1 := by
    unfold cBump; rw [Real.smoothTransition.one_of_one_le (by norm_num),
      Real.smoothTransition.one_of_one_le (by norm_num), mul_one]
  exact intervalIntegral.integral_pos (by norm_num) cBump_contDiff.continuous.continuousOn
    (fun u _ => (cBump_bounds u).1) ⟨1 / 2, by norm_num, by linarith⟩

lemma exists_collar_profile :
    ∃ (g : ℝ → ℝ) (M_h : ℝ), 1 ≤ M_h ∧ ContDiff ℝ smTop g ∧
      (∀ u : ℝ, u ≤ 1 → g u = 1 + u / 2) ∧
      (∀ u : ℝ, 3 ≤ u → g u = u) ∧
      (∀ u : ℝ, 1 / 2 ≤ deriv g u ∧ deriv g u ≤ M_h) ∧
      (∀ u : ℝ, 0 ≤ u → 1 ≤ g u) ∧
      (∀ u : ℝ, 0 ≤ u → u ≤ 3 → |g u - u| ≤ 3) := by
  let s' : ℝ → ℝ := fun u => Real.smoothTransition (2 * (u - 5 / 2))
  have hs'_cd : ContDiff ℝ smTop s' :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hs'_b : ∀ u : ℝ, 0 ≤ s' u ∧ s' u ≤ 1 := fun u =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hs'_zero : ∀ u : ℝ, u ≤ 5 / 2 → s' u = 0 := fun u hu =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hs'_one : ∀ u : ℝ, 3 ≤ u → s' u = 1 := fun u hu =>
    Real.smoothTransition.one_of_one_le (by linarith)
  let I_s : ℝ := ∫ u in (1 : ℝ)..3, s' u / 2
  have hIs_le : I_s ≤ 1 / 4 := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      ((hs'_cd.continuous.div_const 2).intervalIntegrable (μ := volume) 1 (5 / 2))
      ((hs'_cd.continuous.div_const 2).intervalIntegrable (μ := volume) (5 / 2) 3)
    have h0 : ∫ u in (1 : ℝ)..(5 / 2), s' u / 2 = 0 := by
      have : ∫ u in (1 : ℝ)..(5 / 2), s' u / 2 = ∫ _ in (1 : ℝ)..(5 / 2), (0 : ℝ) :=
        intervalIntegral.integral_congr fun u hu => by
          rw [Set.uIcc_of_le (by norm_num)] at hu; simp [hs'_zero u hu.2]
      rw [this]; simp
    have hle : ∫ u in (5 / 2 : ℝ)..3, s' u / 2 ≤ ∫ _ in (5 / 2 : ℝ)..3, (1 / 2 : ℝ) :=
      intervalIntegral.integral_mono_on (by norm_num)
        ((hs'_cd.continuous.div_const 2).intervalIntegrable (μ := volume) (5 / 2) 3)
        intervalIntegrable_const fun u _ => by linarith [(hs'_b u).2]
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hle
    dsimp [I_s]; linarith
  let bm : ℝ := ∫ u in (0 : ℝ)..1, cBump u
  have hbm_pos : 0 < bm := cBumpMass_pos
  let c_b : ℝ := (1 / 2 - I_s) / bm
  have hcb_pos : 0 < c_b := div_pos (by linarith) hbm_pos
  let h : ℝ → ℝ := fun u => 1 / 2 + s' u / 2 + c_b * cBump (u - 1)
  have hh_cd : ContDiff ℝ smTop h :=
    (contDiff_const.add (hs'_cd.div_const 2)).add
      (contDiff_const.mul (cBump_contDiff.comp (contDiff_id.sub contDiff_const)))
  have hh_lo : ∀ u : ℝ, 1 / 2 ≤ h u := fun u => by
    dsimp [h]; linarith [(hs'_b u).1, mul_nonneg hcb_pos.le (cBump_bounds (u - 1)).1]
  have hh_hi : ∀ u : ℝ, h u ≤ 1 + c_b := fun u => by
    dsimp [h]; linarith [(hs'_b u).2, mul_le_mul_of_nonneg_left (cBump_bounds (u - 1)).2 hcb_pos.le]
  have hh_left : ∀ u : ℝ, u ≤ 1 → h u = 1 / 2 := fun u hu => by
    dsimp [h]; rw [hs'_zero u (by linarith), cBump_zero_of_le (by linarith)]; ring
  have hh_right : ∀ u : ℝ, 3 ≤ u → h u = 1 := fun u hu => by
    dsimp [h]; rw [hs'_one u hu, cBump_zero_of_ge (by linarith)]; ring
  have hh_int : ∫ u in (1 : ℝ)..3, h u = 3 / 2 := by
    have hi1 : IntervalIntegrable (fun _ : ℝ => (1 / 2 : ℝ)) volume 1 3 := intervalIntegrable_const
    have hi2 : IntervalIntegrable (fun u => s' u / 2) volume 1 3 :=
      (hs'_cd.continuous.div_const 2).intervalIntegrable 1 3
    have hi3 : IntervalIntegrable (fun u => c_b * cBump (u - 1)) volume 1 3 :=
      (continuous_const.mul (cBump_contDiff.continuous.comp (continuous_id.sub continuous_const))).intervalIntegrable 1 3
    have heq1 : ∫ u in (1 : ℝ)..3, h u =
        (∫ _ in (1 : ℝ)..3, (1 / 2 : ℝ)) + (∫ u in (1 : ℝ)..3, s' u / 2) + ∫ u in (1 : ℝ)..3, c_b * cBump (u - 1) := by
      dsimp [h]
      rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2]
    have hshift : ∫ u in (1 : ℝ)..3, cBump (u - 1) = bm := by
      have h1 := intervalIntegral.integral_comp_sub_right cBump (1 : ℝ) (a := (1 : ℝ)) (b := 3)
      simp only [sub_self, show (3 : ℝ) - 1 = 2 by norm_num] at h1
      rw [h1]
      have hsp := intervalIntegral.integral_add_adjacent_intervals
        (cBump_contDiff.continuous.intervalIntegrable (μ := volume) 0 1)
        (cBump_contDiff.continuous.intervalIntegrable (μ := volume) 1 2)
      have hz : ∫ u in (1 : ℝ)..2, cBump u = 0 := by
        have : ∫ u in (1 : ℝ)..2, cBump u = ∫ _ in (1 : ℝ)..2, (0 : ℝ) :=
          intervalIntegral.integral_congr fun u hu => by
            rw [Set.uIcc_of_le (by norm_num)] at hu; exact cBump_zero_of_ge hu.1
        rw [this]; simp
      dsimp [bm]; linarith
    rw [heq1, intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul, hshift]
    dsimp [c_b, I_s]; field_simp [hbm_pos.ne']; ring
  let g : ℝ → ℝ := fun u => 3 / 2 + ∫ v in (1 : ℝ)..u, h v
  have hg_hd : ∀ u : ℝ, HasDerivAt g (h u) u := fun u => by
    have := (intervalIntegral.integral_hasDerivAt_right
      (hh_cd.continuous.intervalIntegrable (μ := volume) 1 u)
      (hh_cd.continuous.stronglyMeasurableAtFilter volume (𝓝 u))
      hh_cd.continuous.continuousAt).const_add (3 / 2)
    simpa [g] using this
  have hg_cd : ContDiff ℝ smTop g := by
    rw [show (smTop : WithTop ℕ∞) = smTop + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun u => (hg_hd u).differentiableAt, fun h0 => absurd h0 WithTop.coe_ne_top, ?_⟩
    rw [show deriv g = h from funext fun u => (hg_hd u).deriv]; exact hh_cd
  have hg_left : ∀ u : ℝ, u ≤ 1 → g u = 1 + u / 2 := fun u hu => by
    dsimp [g]
    have hcongr : ∫ v in (1 : ℝ)..u, h v = ∫ _ in (1 : ℝ)..u, (1 / 2 : ℝ) :=
      intervalIntegral.integral_congr fun v hv => by
        rw [Set.uIcc_of_ge hu] at hv; exact hh_left v hv.2
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]; ring
  have hg_right : ∀ u : ℝ, 3 ≤ u → g u = u := fun u hu => by
    dsimp [g]
    have hsp := intervalIntegral.integral_add_adjacent_intervals
      (hh_cd.continuous.intervalIntegrable (μ := volume) 1 3)
      (hh_cd.continuous.intervalIntegrable (μ := volume) 3 u)
    have hcongr : ∫ v in (3 : ℝ)..u, h v = ∫ _ in (3 : ℝ)..u, (1 : ℝ) :=
      intervalIntegral.integral_congr fun v hv => by
        rw [Set.uIcc_of_le hu] at hv; exact hh_right v hv.1
    rw [← hsp, hh_int, hcongr, intervalIntegral.integral_const, smul_eq_mul]; ring
  have hg_mono : Monotone g := monotone_of_deriv_nonneg (fun u => (hg_hd u).differentiableAt)
    fun u => by rw [(hg_hd u).deriv]; linarith [hh_lo u]
  have hg_0 : g 0 = 1 := by simpa using hg_left 0 (by norm_num)
  have hg_3 : g 3 = 3 := hg_right 3 le_rfl
  exact ⟨g, 1 + c_b, by linarith, hg_cd, hg_left, hg_right,
    fun u => by rw [(hg_hd u).deriv]; exact ⟨hh_lo u, hh_hi u⟩,
    fun u hu => hg_0.symm.trans_le (hg_mono hu),
    fun u hu0 hu3 => by
      have h1 : 1 ≤ g u := hg_0.symm.trans_le (hg_mono hu0)
      have h2 : g u ≤ 3 := (hg_mono hu3).trans_eq hg_3
      exact abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-! ### Smooth collar push-in map `Ψ_η` for a `SmoothDom Ω` -/

private lemma exists_pos_lt_min5 {a₁ a₂ a₃ a₄ a₅ : ℝ}
    (h₁ : 0 < a₁) (h₂ : 0 < a₂) (h₃ : 0 < a₃) (h₄ : 0 < a₄) (h₅ : 0 < a₅) :
    ∃ t : ℝ, 0 < t ∧ t < a₁ ∧ t < a₂ ∧ t ≤ a₃ ∧ t ≤ a₄ ∧ t ≤ a₅ := by
  let t := min (min (a₁ / 2) (a₂ / 2)) (min a₃ (min a₄ a₅))
  exact ⟨t, lt_min (lt_min (half_pos h₁) (half_pos h₂)) (lt_min h₃ (lt_min h₄ h₅)),
    (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self h₁)),
    (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self h₂)),
    (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩

private lemma exists_pos_lt_min8 {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ : ℝ}
    (h₁ : 0 < a₁) (h₂ : 0 < a₂) (h₃ : 0 < a₃) (h₄ : 0 < a₄)
    (h₅ : 0 < a₅) (h₆ : 0 < a₆) (h₇ : 0 < a₇) (h₈ : 0 < a₈) :
    ∃ η : ℝ, 0 < η ∧ η < a₁ ∧ η < a₂ ∧ η < a₃ ∧ η < a₄ ∧ η < a₅ ∧ η < a₆ ∧ η < a₇ ∧ η < a₈ := by
  obtain ⟨t₁, ht₁, h1, h2, h3, h4, h5⟩ := exists_pos_lt_min5 h₁ h₂ (half_pos h₃) (half_pos h₄) (half_pos h₅)
  obtain ⟨t₂, ht₂, h6, h7, h8, _, _⟩ := exists_pos_lt_min5 h₆ h₇ (half_pos h₈) one_pos one_pos
  refine ⟨min t₁ t₂, lt_min ht₁ ht₂,
    (min_le_left _ _).trans_lt h1,
    (min_le_left _ _).trans_lt h2,
    ((min_le_left _ _).trans h3).trans_lt (half_lt_self h₃),
    ((min_le_left _ _).trans h4).trans_lt (half_lt_self h₄),
    ((min_le_left _ _).trans h5).trans_lt (half_lt_self h₅),
    (min_le_right _ _).trans_lt h6,
    (min_le_right _ _).trans_lt h7,
    ((min_le_right _ _).trans h8).trans_lt (half_lt_self h₈)⟩

private lemma hasDerivAt_line {ρ : ℂ → ℝ} (hρ : Differentiable ℝ ρ) (y v : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ρ (y + s • v)) (fderiv ℝ ρ (y + t • v) v) t := by
  have hlin : HasDerivAt (fun s : ℝ => y + s • v) v t := by
    have h1 : HasDerivAt (fun s : ℝ => s • v) ((1 : ℝ) • v) t := (hasDerivAt_id t).smul_const v
    rw [one_smul] at h1
    exact h1.const_add y
  exact (hρ (y + t • v)).hasFDerivAt.comp_hasDerivAt t hlin

private lemma collar_frontier_of_rho_zero {Ω : Set ℂ} {ρ : ℂ → ℝ} {δ₀ : ℝ}
    (hρ_cd : ContDiff ℝ smTop ρ)
    (hiff : ∀ z : ℂ, Metric.infDist z (frontier Ω) < δ₀ → (z ∈ Ω ↔ 0 < ρ z))
    {y v_n : ℂ} (hy_inf : Metric.infDist y (frontier Ω) < δ₀) (hy0 : ρ y = 0)
    (hdu : (1 / 2 : ℝ) ≤ fderiv ℝ ρ y v_n) :
    y ∈ frontier Ω := by
  have hy_no : y ∉ Ω := fun h => by linarith only [(hiff y hy_inf).mp h, hy0]
  refine ⟨Metric.mem_closure_iff.mpr fun ε hε => ?_, fun h => hy_no (interior_subset h)⟩
  have hhd : HasDerivAt (fun s : ℝ => ρ (y + s • v_n)) (fderiv ℝ ρ y v_n) 0 := by
    have h := hasDerivAt_line (hρ_cd.differentiable smTop_ne_zero) y v_n 0
    rwa [zero_smul, add_zero] at h
  have hpos_s : ∀ᶠ s : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < ρ (y + s • v_n) := by
    have ht := (hasDerivAt_iff_tendsto_slope_zero.mp hhd).mono_left
      (nhdsWithin_mono 0 fun _ h => ne_of_gt (Set.mem_Ioi.mp h))
    filter_upwards [ht.eventually (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 4)),
      self_mem_nhdsWithin] with s hsb hs_pos
    have hsp : 0 < s := Set.mem_Ioi.mp hs_pos
    rw [Real.dist_eq, zero_add, zero_smul, add_zero, hy0, sub_zero, smul_eq_mul] at hsb
    have hval : 1 / 4 < s⁻¹ * ρ (y + s • v_n) := by linarith only [(abs_lt.mp hsb).1, hdu]
    have hm := mul_lt_mul_of_pos_left hval hsp
    field_simp [hsp.ne'] at hm; linarith only [hm, hsp]
  obtain ⟨r₃, hr₃_pos, hr₃⟩ := Metric.mem_nhdsWithin_iff.mp hpos_s
  have hvn1_pos : 0 < ‖v_n‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg v_n) one_pos
  let ds : ℝ := 2 * (‖v_n‖ + 1)
  have hds_pos : 0 < ds := mul_pos (by norm_num) hvn1_pos
  obtain ⟨s, hs_pos, hs_r3, hs_ε, hs_δ, _, _⟩ :=
    exists_pos_lt_min5 hr₃_pos (div_pos hε hds_pos) (div_pos (sub_pos.mpr hy_inf) hds_pos) one_pos one_pos
  refine ⟨y + s • v_n, ?_, ?_⟩
  · have hs_ρ : 0 < ρ (y + s • v_n) := hr₃ ⟨Metric.mem_ball.mpr (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]; exact hs_r3), hs_pos⟩
    have hs_inf : Metric.infDist (y + s • v_n) (frontier Ω) < δ₀ := by
      have hl := (Metric.lipschitz_infDist_pt (frontier Ω)).dist_le_mul (y + s • v_n) y
      simp only [NNReal.coe_one, one_mul, dist_eq_norm, add_sub_cancel_left] at hl
      rw [norm_smul, Real.norm_of_nonneg hs_pos.le, Real.norm_eq_abs] at hl
      have hm := mul_le_mul_of_nonneg_right hs_δ hvn1_pos.le
      have hv : (δ₀ - Metric.infDist y (frontier Ω)) / ds * (‖v_n‖ + 1) = (δ₀ - Metric.infDist y (frontier Ω)) / 2 := by
        dsimp [ds]; field_simp [hvn1_pos.ne']
      linarith only [(abs_le.mp hl).2, hm, hv, hs_pos, hy_inf]
    exact (hiff _ hs_inf).mpr hs_ρ
  · rw [dist_eq_norm, show y - (y + s • v_n) = -(s • v_n) by ring, norm_neg, norm_smul, Real.norm_of_nonneg hs_pos.le]
    have hm := mul_le_mul_of_nonneg_right hs_ε.le hvn1_pos.le
    have hv : ε / ds * (‖v_n‖ + 1) = ε / 2 := by dsimp [ds]; field_simp [hvn1_pos.ne']
    linarith only [hm, hv, hs_pos, hε]

private lemma exists_collar_eta {ρ_mid δ₂ δ B1 Bν B2 M_h Bν1 C_s : ℝ}
    (hρ_mid : 0 < ρ_mid) (hδ₂ : 0 < δ₂) (hδ : 0 < δ)
    (hB1 : 0 < B1) (hBν : 0 < Bν) (hB2 : 0 < B2)
    (hMh : 1 ≤ M_h) (hBν1 : 0 < Bν1) (hCs : 0 < C_s) :
    ∃ η₀ : ℝ, 0 < η₀ ∧
      (∀ η, η < η₀ → 3 * η < ρ_mid) ∧
      (∀ η, 0 < η → η < η₀ → C_s * η < δ₂) ∧
      (∀ η, η < η₀ → η < δ / (16 * (B1 + 1))) ∧
      (∀ η, η < η₀ → η < δ / (16 * (Bν + 1))) ∧
      (∀ η, η < η₀ → η < 1 / (36 * (B2 * Bν ^ 2 + 1))) ∧
      (∀ η, η < η₀ → η < 1 / (12 * (M_h + 1) * (Bν1 + 1))) ∧
      (∀ η, η < η₀ → η < 1 / (24 * (M_h + 1) * Bν * B1 * Bν1 + 12 * Bν1 + 1)) ∧
      (∀ η, η < η₀ → η < 1) := by
  have hCs1 : 0 < C_s + 1 := add_pos hCs one_pos
  have hB11 : 0 < B1 + 1 := add_pos hB1 one_pos
  have hBν1' : 0 < Bν + 1 := add_pos hBν one_pos
  have hMh1 : 0 < M_h + 1 := add_pos (by linarith only [hMh]) one_pos
  have hBν11 : 0 < Bν1 + 1 := add_pos hBν1 one_pos
  have hden1 : 0 < 36 * (B2 * Bν ^ 2 + 1) :=
    mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (mul_nonneg hB2.le (sq_nonneg Bν)) one_pos)
  have hden2 : 0 < 24 * (M_h + 1) * Bν * B1 * Bν1 + 12 * Bν1 + 1 := add_pos_of_nonneg_of_pos (add_nonneg (by positivity) (by positivity)) one_pos
  obtain ⟨η₀, hη₀, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    exists_pos_lt_min8
      (div_pos hρ_mid (show (0 : ℝ) < 6 by norm_num))
      (div_pos hδ₂ (mul_pos (show (0 : ℝ) < 2 by norm_num) hCs1))
      (div_pos hδ (mul_pos (show (0 : ℝ) < 16 by norm_num) hB11))
      (div_pos hδ (mul_pos (show (0 : ℝ) < 16 by norm_num) hBν1'))
      (one_div_pos.mpr hden1)
      (one_div_pos.mpr (mul_pos (mul_pos (show (0 : ℝ) < 12 by norm_num) hMh1) hBν11))
      (one_div_pos.mpr hden2)
      one_pos
  refine ⟨η₀, hη₀,
    fun η h => by linarith only [h.trans h1, hρ_mid],
    fun η h0 h => ?_,
    fun η h => h.trans h3,
    fun η h => h.trans h4,
    fun η h => h.trans h5,
    fun η h => h.trans h6,
    fun η h => h.trans h7,
    fun η h => h.trans h8⟩
  calc C_s * η ≤ (C_s + 1) * η := mul_le_mul_of_nonneg_right (by linarith only []) h0.le
    _ < (C_s + 1) * (δ₂ / (2 * (C_s + 1))) := mul_lt_mul_of_pos_left (h.trans h2) hCs1
    _ = δ₂ / 2 := by field_simp [hCs1.ne']
    _ < δ₂ := half_lt_self hδ₂

private lemma collar_ivt_zero {f : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hf_d : ∀ u : ℝ, HasDerivAt f (deriv f u) u)
    (hf_c : Continuous f) (hge : ∀ u ∈ Set.Icc (-a) a, (1 / 2 : ℝ) ≤ deriv f u)
    (h0 : |f 0| ≤ a / 2) :
    ∃ u ∈ Set.Icc (-a) a, f u = 0 := by
  have hpos_top : 0 ≤ f a := by
    obtain ⟨c, hc, hsl⟩ := exists_deriv_eq_slope f ha hf_c.continuousOn
      (fun u _ => (hf_d u).differentiableAt.differentiableWithinAt)
    have h1 : (1 / 2 : ℝ) ≤ (f a - f 0) / (a - 0) := hsl ▸ hge c ⟨by linarith only [hc.1, ha], hc.2.le⟩
    rw [sub_zero, le_div_iff₀ ha] at h1
    linarith only [h1, (abs_le.mp h0).1]
  have hneg_bot : f (-a) ≤ 0 := by
    obtain ⟨c, hc, hsl⟩ := exists_deriv_eq_slope f (by linarith only [ha] : -a < 0) hf_c.continuousOn
      (fun u _ => (hf_d u).differentiableAt.differentiableWithinAt)
    have h1 : (1 / 2 : ℝ) ≤ (f 0 - f (-a)) / (0 - (-a)) := hsl ▸ hge c ⟨hc.1.le, by linarith only [hc.2, ha]⟩
    rw [zero_sub, neg_neg, le_div_iff₀ ha] at h1
    linarith only [h1, (abs_le.mp h0).2]
  exact intermediate_value_Icc (by linarith only [ha]) hf_c.continuousOn ⟨hneg_bot, hpos_top⟩

private lemma collar_find_r1 {ρ : ℂ → ℝ} (hρ_cd : ContDiff ℝ smTop ρ) {w v_n τ : ℂ}
    (hgrad_vn : fderiv ℝ ρ w v_n = 1) {sgn : ℝ} :
    ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ t u : ℝ, |t| < r₁ → |u| < r₁ →
      (1 / 2 : ℝ) < fderiv ℝ ρ (w + (t * sgn) • τ + u • v_n) v_n := by
  let F : ℝ × ℝ → ℝ := fun p => fderiv ℝ ρ (w + (p.1 * sgn) • τ + p.2 • v_n) v_n
  have hF_c : Continuous F :=
    ((hρ_cd.continuous_fderiv smTop_ne_zero).comp
      ((continuous_const.add ((continuous_fst.mul continuous_const).smul continuous_const)).add
        (continuous_snd.smul continuous_const))).clm_apply continuous_const
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.continuousAt_iff.mp (hF_c.continuousAt (x := (0, 0))) (1 / 2) (by norm_num)
  refine ⟨r₁, hr₁_pos, fun t u ht hu => ?_⟩
  have hd : dist (t, u) (0, 0) < r₁ := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]; exact max_lt ht hu
  have hball := hr₁ hd
  have hF0 : F (0, 0) = 1 := by
    change fderiv ℝ ρ (w + (0 * sgn) • τ + (0 : ℝ) • v_n) v_n = 1
    rw [zero_mul, zero_smul, add_zero, zero_smul, add_zero, hgrad_vn]
  rw [hF0, Real.dist_eq] at hball
  linarith only [(abs_lt.mp hball).1]

private lemma collar_find_r2 {ρ : ℂ → ℝ} (hρ_cd : ContDiff ℝ smTop ρ) {w τ : ℂ}
    (hτ_orth : fderiv ℝ ρ w τ = 0) {sgn ε_lin : ℝ} (hε_lin_pos : 0 < ε_lin) :
    ∃ r₂ : ℝ, 0 < r₂ ∧ ∀ t : ℝ, 0 < t → t < r₂ →
      |ρ (w + (t * sgn) • τ) - ρ w| ≤ (ε_lin / 2) * t := by
  have hd_t0 : HasDerivAt (fun t : ℝ => ρ (w + t • (sgn • τ))) 0 0 := by
    have h := hasDerivAt_line (hρ_cd.differentiable smTop_ne_zero) w (sgn • τ) 0
    rw [zero_smul, add_zero, map_smul, smul_eq_mul, hτ_orth, mul_zero] at h
    exact h
  have ht := (hasDerivAt_iff_tendsto_slope_zero.mp hd_t0).mono_left
    (nhdsWithin_mono 0 fun _ h => ne_of_gt (Set.mem_Ioi.mp h))
  have hslope : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), |ρ (w + (t * sgn) • τ) - ρ w| ≤ (ε_lin / 2) * t := by
    filter_upwards [ht.eventually (Metric.ball_mem_nhds (0 : ℝ) (half_pos hε_lin_pos)),
      self_mem_nhdsWithin] with t htb ht_pos
    have htp : 0 < t := Set.mem_Ioi.mp ht_pos
    have htb' : t⁻¹ * |ρ (w + (t * sgn) • τ) - ρ w| < ε_lin / 2 := by
      have hsm : (t * sgn) • τ = t • (sgn • τ) := mul_smul t sgn τ
      rw [hsm]; simpa only [Real.dist_eq, sub_zero, zero_add, zero_smul, add_zero, smul_eq_mul,
        abs_mul, abs_inv, abs_of_pos htp] using htb
    calc |ρ (w + (t * sgn) • τ) - ρ w| = t * (t⁻¹ * |ρ (w + (t * sgn) • τ) - ρ w|) := by field_simp [htp.ne']
      _ ≤ t * (ε_lin / 2) := mul_le_mul_of_nonneg_left htb'.le htp.le
      _ = (ε_lin / 2) * t := mul_comm _ _
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.mem_nhdsWithin_iff.mp hslope
  refine ⟨r₂, hr₂_pos, fun t htp ht2 => hr₂ ⟨Metric.mem_ball.mpr ?_, htp⟩⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos htp]; exact ht2

private lemma collar_find_r_bounds {ρ : ℂ → ℝ}
    (hρ_cd : ContDiff ℝ smTop ρ) {w v_n τ : ℂ}
    (hgrad_vn : fderiv ℝ ρ w v_n = 1) (hτ_orth : fderiv ℝ ρ w τ = 0)
    {sgn ε_lin : ℝ} (hε_lin_pos : 0 < ε_lin) :
    ∃ r₁ r₂ : ℝ, 0 < r₁ ∧ 0 < r₂ ∧
      (∀ t u : ℝ, |t| < r₁ → |u| < r₁ →
        (1 / 2 : ℝ) < fderiv ℝ ρ (w + (t * sgn) • τ + u • v_n) v_n) ∧
      (∀ t : ℝ, 0 < t → t < r₂ →
        |ρ (w + (t * sgn) • τ) - ρ w| ≤ (ε_lin / 2) * t) := by
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := collar_find_r1 hρ_cd hgrad_vn (τ := τ) (sgn := sgn)
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := collar_find_r2 hρ_cd hτ_orth hε_lin_pos (sgn := sgn)
  exact ⟨r₁, r₂, hr₁_pos, hr₂_pos, hr₁, hr₂⟩

private lemma collar_find_frontier_pt {Ω : Set ℂ} {ρ : ℂ → ℝ} {δ₀ δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ δ₀ / 2)
    (hρ_cd : ContDiff ℝ smTop ρ)
    (hfr_ρ : ∀ z ∈ frontier Ω, ρ z = 0 ∧ (dx ρ z ≠ 0 ∨ dy ρ z ≠ 0))
    (hiff : ∀ z : ℂ, Metric.infDist z (frontier Ω) < δ₀ → (z ∈ Ω ↔ 0 < ρ z))
    {w v_n τ : ℂ} (hw : w ∈ frontier Ω)
    (hgrad_vn : fderiv ℝ ρ w v_n = 1) (hτ_orth : fderiv ℝ ρ w τ = 0)
    {sgn ε_lin c_dot : ℝ} (hs : |sgn| = 1) (hε_lin_pos : 0 < ε_lin) (hcdot_pos : 0 < c_dot) :
    ∃ (t u : ℝ), 0 < t ∧ |u| ≤ ε_lin * t ∧
      t ^ 2 * (2 * (‖τ‖ ^ 2 + ε_lin ^ 2 * ‖v_n‖ ^ 2 + 1)) ≤ c_dot * t ∧
      w + (t * sgn) • τ + u • v_n ∈ frontier Ω := by
  have hρ0 : ρ w = 0 := (hfr_ρ w hw).1
  obtain ⟨r₁, r₂, hr₁_pos, hr₂_pos, hr₁, hr₂⟩ :=
    collar_find_r_bounds hρ_cd hgrad_vn hτ_orth hε_lin_pos (sgn := sgn)
  have hd2_fac_pos : 0 < ‖τ‖ + ε_lin * ‖v_n‖ + 1 := add_pos_of_nonneg_of_pos (add_nonneg (norm_nonneg τ) (mul_nonneg hε_lin_pos.le (norm_nonneg v_n))) one_pos
  have hd1_pos : 0 < 2 * (ε_lin + 1) := mul_pos (by norm_num) (add_pos hε_lin_pos one_pos)
  have hd2_pos : 0 < 4 * (‖τ‖ + ε_lin * ‖v_n‖ + 1) := mul_pos (by norm_num) hd2_fac_pos
  have hd3_pos : 0 < 2 * (‖τ‖ ^ 2 + ε_lin ^ 2 * ‖v_n‖ ^ 2 + 1) := mul_pos (by norm_num)
    (add_pos_of_nonneg_of_pos (add_nonneg (sq_nonneg ‖τ‖) (mul_nonneg (sq_nonneg ε_lin) (sq_nonneg ‖v_n‖))) one_pos)
  obtain ⟨t, ht_pos, ht_r1, ht_r2, ht_d1, ht_d2, ht_d3⟩ :=
    exists_pos_lt_min5 hr₁_pos hr₂_pos (div_pos hr₁_pos hd1_pos) (div_pos hδ_pos hd2_pos) (div_pos hcdot_pos hd3_pos)
  have het_lt_r1 : ε_lin * t < r₁ := by
    have hm := mul_le_mul_of_nonneg_left ht_d1 (add_pos hε_lin_pos one_pos).le
    have hv : (ε_lin + 1) * (r₁ / (2 * (ε_lin + 1))) = r₁ / 2 := by
      field_simp [(add_pos hε_lin_pos one_pos).ne']
    linarith only [hm, hv, ht_pos, half_lt_self hr₁_pos]
  have hφt0 : |ρ (w + (t * sgn) • τ)| ≤ (ε_lin / 2) * t := by
    have h := hr₂ t ht_pos ht_r2; rwa [hρ0, sub_zero] at h
  have hd_u : ∀ u : ℝ, HasDerivAt (fun u' : ℝ => ρ (w + (t * sgn) • τ + u' • v_n))
      (fderiv ℝ ρ (w + (t * sgn) • τ + u • v_n) v_n) u := fun u =>
    hasDerivAt_line (hρ_cd.differentiable smTop_ne_zero) (w + (t * sgn) • τ) v_n u
  have hdu_ge : ∀ u ∈ Set.Icc (-(ε_lin * t)) (ε_lin * t),
      1 / 2 ≤ fderiv ℝ ρ (w + (t * sgn) • τ + u • v_n) v_n := fun u hu =>
    le_of_lt (hr₁ t u (by rw [abs_of_pos ht_pos]; exact ht_r1) (lt_of_le_of_lt (abs_le.mpr hu) het_lt_r1))
  have hc_u : Continuous (fun u : ℝ => ρ (w + (t * sgn) • τ + u • v_n)) :=
    hρ_cd.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
  obtain ⟨u, hu_mem, hu0⟩ := collar_ivt_zero (mul_pos hε_lin_pos ht_pos)
    (fun u => by rw [(hd_u u).deriv]; exact hd_u u) hc_u
    (fun u hu => by rw [(hd_u u).deriv]; exact hdu_ge u hu)
    (by rw [zero_smul, add_zero]; linarith only [hφt0])
  have hy_dist : dist (w + (t * sgn) • τ + u • v_n) w < δ := by
    have htri : dist (w + (t * sgn) • τ + u • v_n) w ≤ t * ‖τ‖ + |u| * ‖v_n‖ := by
      calc dist (w + (t * sgn) • τ + u • v_n) w = ‖(t * sgn) • τ + u • v_n‖ := by
              rw [dist_eq_norm, add_assoc, add_sub_cancel_left]
        _ ≤ ‖(t * sgn) • τ‖ + ‖u • v_n‖ := norm_add_le _ _
        _ = t * ‖τ‖ + |u| * ‖v_n‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos ht_pos, hs, mul_one, Real.norm_eq_abs]
    have hstep1 : t * ‖τ‖ + |u| * ‖v_n‖ ≤ (‖τ‖ + ε_lin * ‖v_n‖ + 1) * t := by
      have hm := mul_le_mul_of_nonneg_right (abs_le.mpr hu_mem) (norm_nonneg v_n)
      linarith only [hm, ht_pos]
    have hstep2 : (‖τ‖ + ε_lin * ‖v_n‖ + 1) * t ≤ δ / 4 := by
      have hm := mul_le_mul_of_nonneg_left ht_d2 hd2_fac_pos.le
      have hv : (‖τ‖ + ε_lin * ‖v_n‖ + 1) * (δ / (4 * (‖τ‖ + ε_lin * ‖v_n‖ + 1))) = δ / 4 := by
        field_simp [hd2_fac_pos.ne']
      linarith only [hm, hv]
    linarith only [htri, hstep1, hstep2, hδ_pos]
  have hy_inf : Metric.infDist (w + (t * sgn) • τ + u • v_n) (frontier Ω) < δ₀ := by
    have h1 := Metric.infDist_le_dist_of_mem (x := w + (t * sgn) • τ + u • v_n) hw
    linarith only [h1, hy_dist, hδ_le, hδ_pos]
  have htd3 : t * (2 * (‖τ‖ ^ 2 + ε_lin ^ 2 * ‖v_n‖ ^ 2 + 1)) ≤ c_dot := by
    have hm := mul_le_mul_of_nonneg_right ht_d3 hd3_pos.le
    rwa [div_mul_cancel₀ _ hd3_pos.ne'] at hm
  exact ⟨t, u, ht_pos, abs_le.mpr hu_mem, by
    calc t ^ 2 * (2 * (‖τ‖ ^ 2 + ε_lin ^ 2 * ‖v_n‖ ^ 2 + 1))
        = t * (t * (2 * (‖τ‖ ^ 2 + ε_lin ^ 2 * ‖v_n‖ ^ 2 + 1))) := by ring
      _ ≤ t * c_dot := mul_le_mul_of_nonneg_left htd3 ht_pos.le
      _ = c_dot * t := mul_comm _ _,
    collar_frontier_of_rho_zero hρ_cd hiff hy_inf hu0 (hdu_ge u hu_mem)⟩

private lemma collar_par_dot_zero {Ω : Set ℂ} {ρ : ℂ → ℝ} {δ₀ δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ δ₀ / 2)
    (hρ_cd : ContDiff ℝ smTop ρ)
    (hfr_ρ : ∀ z ∈ frontier Ω, ρ z = 0 ∧ (dx ρ z ≠ 0 ∨ dy ρ z ≠ 0))
    (hiff : ∀ z : ℂ, Metric.infDist z (frontier Ω) < δ₀ → (z ∈ Ω ↔ 0 < ρ z))
    {w z v_n : ℂ} (hw : w ∈ frontier Ω) (hdw : Metric.infDist z (frontier Ω) = dist z w)
    (hgrad_vn : fderiv ℝ ρ w v_n = 1) :
    (z.re - w.re) * (-dy ρ w) + (z.im - w.im) * dx ρ w = 0 := by
  let τ : ℂ := ⟨-dy ρ w, dx ρ w⟩
  have hτ_orth : fderiv ℝ ρ w τ = 0 := by
    have hτ_eq : τ = (-dy ρ w) • (1 : ℂ) + (dx ρ w) • Complex.I := by apply Complex.ext <;> simp [τ]
    rw [hτ_eq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      ← dx_eq_fderiv (hρ_cd.differentiable smTop_ne_zero w),
      ← dy_eq_fderiv (hρ_cd.differentiable smTop_ne_zero w)]; ring
  by_contra hne
  let sgn : ℝ := if 0 < (z.re - w.re) * (-dy ρ w) + (z.im - w.im) * dx ρ w then 1 else -1
  have hs : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  let c_dot : ℝ := |(z.re - w.re) * (-dy ρ w) + (z.im - w.im) * dx ρ w|
  have hcdot_pos : 0 < c_dot := abs_pos.mpr hne
  have hvn1_pos : 0 < ‖v_n‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg v_n) one_pos
  have hzw1_pos : 0 < ‖z - w‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg (z - w)) one_pos
  let ε_lin : ℝ := c_dot / (4 * (‖v_n‖ + 1) * (‖z - w‖ + 1))
  have hε_lin_pos : 0 < ε_lin := div_pos hcdot_pos (mul_pos (mul_pos (by norm_num) hvn1_pos) hzw1_pos)
  obtain ⟨t, u, ht_pos, hu_abs, ht_sq, hy_fr⟩ :=
    collar_find_frontier_pt hδ_pos hδ_le hρ_cd hfr_ρ hiff hw hgrad_vn hτ_orth hs hε_lin_pos hcdot_pos
  let y : ℂ := w + (t * sgn) • τ + u • v_n
  have hmin_yw : ‖z - w‖ ^ 2 ≤ ‖z - y‖ ^ 2 := by
    have h1 : dist z w ≤ dist z y := by rw [← hdw]; exact Metric.infDist_le_dist_of_mem hy_fr
    rw [dist_eq_norm, dist_eq_norm] at h1
    simpa [sq] using mul_self_le_mul_self (norm_nonneg _) h1
  have hnsq : ∀ a b : ℂ, ‖a - b‖ ^ 2 = (a.re - b.re) ^ 2 + (a.im - b.im) ^ 2 := fun a b => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  have hnsq' : ∀ a : ℂ, ‖a‖ ^ 2 = a.re ^ 2 + a.im ^ 2 := fun a => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  have hzy_exp : ‖z - y‖ ^ 2 - ‖z - w‖ ^ 2 =
      -2 * (t * (sgn * ((z.re - w.re) * τ.re + (z.im - w.im) * τ.im)) +
        u * ((z.re - w.re) * v_n.re + (z.im - w.im) * v_n.im)) +
      ‖(t * sgn) • τ + u • v_n‖ ^ 2 := by
    rw [hnsq z y, hnsq z w, hnsq']; dsimp [y]; simp; ring
  have hdot_sgn : sgn * ((z.re - w.re) * τ.re + (z.im - w.im) * τ.im) = c_dot := by
    dsimp [sgn, c_dot, τ]; split_ifs with hp
    · rw [one_mul, abs_of_pos hp]
    · rw [neg_one_mul, abs_of_neg (lt_of_le_of_ne (le_of_not_gt hp) hne)]
  have hnu_term : |u * ((z.re - w.re) * v_n.re + (z.im - w.im) * v_n.im)| ≤ c_dot / 4 * t := by
    have hcs : |(z.re - w.re) * v_n.re + (z.im - w.im) * v_n.im| ≤ ‖z - w‖ * ‖v_n‖ := by
      have hsq : ((z.re - w.re) * v_n.re + (z.im - w.im) * v_n.im) ^ 2 ≤ (‖z - w‖ * ‖v_n‖) ^ 2 := by
        rw [mul_pow, hnsq z w, hnsq' v_n]
        linarith only [sq_nonneg ((z.re - w.re) * v_n.im - (z.im - w.im) * v_n.re)]
      rw [← abs_of_nonneg (mul_nonneg (norm_nonneg (z - w)) (norm_nonneg v_n))]
      exact sq_le_sq.mp hsq
    rw [abs_mul]
    have hmul_et_pos : 0 < ε_lin * t := mul_pos hε_lin_pos ht_pos
    calc |u| * |(z.re - w.re) * v_n.re + (z.im - w.im) * v_n.im|
        ≤ (ε_lin * t) * (‖z - w‖ * ‖v_n‖) := mul_le_mul hu_abs hcs (abs_nonneg _) hmul_et_pos.le
      _ ≤ (ε_lin * t) * ((‖z - w‖ + 1) * (‖v_n‖ + 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (by linarith only []) (by linarith only []) (norm_nonneg v_n) hzw1_pos.le) hmul_et_pos.le
      _ = c_dot / 4 * t := by dsimp [ε_lin]; field_simp [hvn1_pos.ne', hzw1_pos.ne']
  have hsq_term : ‖(t * sgn) • τ + u • v_n‖ ^ 2 ≤ c_dot * t := by
    have htri := norm_add_le ((t * sgn) • τ) (u • v_n)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos ht_pos, hs, mul_one, Real.norm_eq_abs] at htri
    have htri2 : ‖(t * sgn) • τ + u • v_n‖ ≤ t * (‖τ‖ + ε_lin * ‖v_n‖) := by
      have hm := mul_le_mul_of_nonneg_right hu_abs (norm_nonneg v_n)
      linarith only [htri, hm]
    have hsq1 : ‖(t * sgn) • τ + u • v_n‖ ^ 2 ≤ t ^ 2 * (‖τ‖ + ε_lin * ‖v_n‖) ^ 2 := by
      have h := mul_self_le_mul_self (norm_nonneg _) htri2
      calc ‖(t * sgn) • τ + u • v_n‖ ^ 2 = ‖(t * sgn) • τ + u • v_n‖ * ‖(t * sgn) • τ + u • v_n‖ := sq _
        _ ≤ (t * (‖τ‖ + ε_lin * ‖v_n‖)) * (t * (‖τ‖ + ε_lin * ‖v_n‖)) := h
        _ = t ^ 2 * (‖τ‖ + ε_lin * ‖v_n‖) ^ 2 := by ring
    have hsq2 : (‖τ‖ + ε_lin * ‖v_n‖) ^ 2 ≤ 2 * (‖τ‖ ^ 2 + ε_lin ^ 2 * ‖v_n‖ ^ 2 + 1) := by
      linarith only [sq_nonneg (‖τ‖ - ε_lin * ‖v_n‖)]
    exact (hsq1.trans (mul_le_mul_of_nonneg_left hsq2 (sq_nonneg t))).trans ht_sq
  rw [hdot_sgn] at hzy_exp
  linarith only [hmin_yw, hzy_exp, (abs_le.mp hnu_term).1, hsq_term, mul_pos hcdot_pos ht_pos]

private lemma collar_push_in_step {Ω : Set ℂ} {ρ : ℂ → ℝ} {ν : ℂ → ℂ} {g : ℝ → ℝ}
    {δ₀ δ B1 B2 Bν η : ℝ} {z : ℂ}
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ δ₀ / 2)
    (hB1_pos : 0 < B1) (hB1_ge : 1 ≤ B1) (hB2_pos : 0 < B2) (hBν_pos : 0 < Bν)
    (hη_pos : 0 < η) (hη_B1 : η < δ / (16 * (B1 + 1))) (hη_Bν : η < δ / (16 * (Bν + 1)))
    (hη_tay : η < 1 / (36 * (B2 * Bν ^ 2 + 1)))
    (hiff : ∀ w : ℂ, Metric.infDist w (frontier Ω) < δ₀ → (w ∈ Ω ↔ 0 < ρ w))
    (hρ_le_dist : ∀ w : ℂ, Metric.infDist w (frontier Ω) ≤ δ / 2 → ρ w ≤ B1 * Metric.infDist w (frontier Ω))
    (hρ_grad : fderiv ℝ ρ z (ν z) = 1) (hν_bd : ‖ν z‖ ≤ Bν)
    (htay_z : ∀ w : ℂ, Metric.infDist w (frontier Ω) ≤ δ →
      |ρ w - ρ z - fderiv ℝ ρ z (w - z)| ≤ B2 * ‖w - z‖ ^ 2)
    (hg_ge1 : ∀ u : ℝ, 0 ≤ u → 1 ≤ g u)
    (hρ_nn : 0 ≤ ρ z) (hsb : |η * g (ρ z / η) - ρ z| ≤ 3 * η)
    (hz_d : Metric.infDist z (frontier Ω) ≤ δ / 4) :
    let w := z + (η * g (ρ z / η) - ρ z) • ν z
    w ∈ Ω ∧ (1 / (2 * B1)) * η ≤ Metric.infDist w (frontier Ω) := by
  intro w
  let s : ℝ := η * g (ρ z / η) - ρ z
  have hsub : w - z = s • ν z := by dsimp [w, s]; ring
  have hsz_le : ‖s • ν z‖ ≤ 3 * Bν * η := by
    rw [norm_smul, Real.norm_eq_abs]
    have hm := mul_le_mul hsb hν_bd (norm_nonneg (ν z)) (mul_nonneg (by norm_num) hη_pos.le)
    linarith only [hm]
  have h3Bν : 3 * Bν * η ≤ δ / 2 := by
    have hBν1 : 0 < Bν + 1 := add_pos hBν_pos one_pos
    have hm : (3 * Bν) * η ≤ (3 * (Bν + 1)) * (δ / (16 * (Bν + 1))) :=
      mul_le_mul (by linarith only []) hη_Bν.le hη_pos.le (mul_nonneg (by norm_num) hBν1.le)
    have hv : 3 * (Bν + 1) * (δ / (16 * (Bν + 1))) = 3 * δ / 16 := by field_simp [hBν1.ne']
    linarith only [hm, hv, hδ_pos]
  have hψ_inf : Metric.infDist w (frontier Ω) < δ := by
    have hl := (Metric.lipschitz_infDist_pt (frontier Ω)).dist_le_mul w z
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, hsub, Real.norm_eq_abs] at hl
    linarith only [(abs_le.mp hl).2, hsz_le, h3Bν, hz_d, hδ_pos]
  have htay := htay_z w hψ_inf.le
  rw [hsub, map_smul, smul_eq_mul, hρ_grad, mul_one] at htay
  have herr : B2 * ‖s • ν z‖ ^ 2 ≤ η / 2 := by
    have h1' : ‖s • ν z‖ ^ 2 ≤ (3 * Bν * η) ^ 2 := by
      calc ‖s • ν z‖ ^ 2 = ‖s • ν z‖ * ‖s • ν z‖ := sq _
        _ ≤ (3 * Bν * η) * (3 * Bν * η) := mul_self_le_mul_self (norm_nonneg _) hsz_le
        _ = (3 * Bν * η) ^ 2 := (sq _).symm
    have hm1 := mul_le_mul_of_nonneg_left h1' hB2_pos.le
    have hden_pos : 0 < B2 * Bν ^ 2 + 1 := add_pos_of_nonneg_of_pos (mul_nonneg hB2_pos.le (sq_nonneg Bν)) one_pos
    have hm2 : 9 * B2 * Bν ^ 2 * η ≤ 9 * (B2 * Bν ^ 2 + 1) * (1 / (36 * (B2 * Bν ^ 2 + 1))) :=
      mul_le_mul (by linarith only []) hη_tay.le hη_pos.le (mul_nonneg (by norm_num) hden_pos.le)
    have hv : 9 * (B2 * Bν ^ 2 + 1) * (1 / (36 * (B2 * Bν ^ 2 + 1))) = 1 / 4 := by
      field_simp [hden_pos.ne']; ring
    have hm3 := mul_le_mul_of_nonneg_right (hm2.trans_eq hv) hη_pos.le
    linarith only [hm1, hm3, hη_pos]
  have hρ_ψ : η / 2 ≤ ρ w := by
    have hg1 : η ≤ η * g (ρ z / η) := by nlinarith only [hg_ge1 (ρ z / η) (div_nonneg hρ_nn hη_pos.le), hη_pos]
    linarith only [(abs_le.mp htay).1, herr, hg1]
  refine ⟨(hiff w (by linarith only [hψ_inf, hδ_pos, hδ_le])).mpr (by linarith only [hρ_ψ, hη_pos]), ?_⟩
  by_cases hin : Metric.infDist w (frontier Ω) ≤ δ / 2
  · have hle := hρ_le_dist w hin
    rw [show 1 / (2 * B1) * η = (η / 2) / B1 by ring, div_le_iff₀ hB1_pos]
    linarith only [hle, hρ_ψ]
  · have h1' : η ≤ δ / 16 := hη_B1.le.trans
      (div_le_div_of_nonneg_left hδ_pos.le (by norm_num) (by linarith only [hB1_ge]))
    have h2' : 1 / (2 * B1) ≤ 1 / 2 := by
      rw [one_div_le_one_div (mul_pos (by norm_num) hB1_pos) (by norm_num)]; linarith only [hB1_ge]
    nlinarith only [h1', h2', hin, hη_pos, hδ_pos]

private lemma collar_det_ge {ρ : ℂ → ℝ} {ν : ℂ → ℂ} {g : ℝ → ℝ} {ψ : ℂ → ℂ}
    {M_h Bν1 η : ℝ} {z : ℂ}
    (hρ_cd : ContDiff ℝ smTop ρ) (hMh_ge : 1 ≤ M_h) (hBν1_pos : 0 < Bν1) (hη_pos : 0 < η)
    (hgn_pos : 0 < dx ρ z ^ 2 + dy ρ z ^ 2)
    (hν_eq : ν z = ((dx ρ z ^ 2 + dy ρ z ^ 2)⁻¹ : ℝ) • ⟨dx ρ z, dy ρ z⟩)
    (hg_deriv : ∀ u : ℝ, (1 / 2 : ℝ) ≤ deriv g u ∧ deriv g u ≤ M_h)
    (hψ_fd : HasFDerivAt ψ
      (ContinuousLinearMap.id ℝ ℂ +
        ((η * g (ρ z / η) - ρ z) • fderiv ℝ ν z +
          ((deriv g (ρ z / η) - 1) • fderiv ℝ ρ z).smulRight (ν z))) z)
    (hsb : |η * g (ρ z / η) - ρ z| ≤ 3 * η)
    (hBν1_le : ‖fderiv ℝ ν z‖ ≤ Bν1)
    (hη_det : η < 1 / (12 * (M_h + 1) * (Bν1 + 1))) :
    (1 / 4 : ℝ) ≤ |(fderiv ℝ ψ z).det| := by
  let gnz : ℝ := dx ρ z ^ 2 + dy ρ z ^ 2
  let sgn_n : ℝ := Real.sqrt gnz
  have hsgn_pos : 0 < sgn_n := Real.sqrt_pos.mpr hgn_pos
  let e₁ : ℂ := (sgn_n⁻¹ : ℝ) • ⟨dx ρ z, dy ρ z⟩
  have he₁_norm : ‖e₁‖ = 1 := by
    dsimp [e₁]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr hsgn_pos).le]
    have : ‖(⟨dx ρ z, dy ρ z⟩ : ℂ)‖ = sgn_n := by
      dsimp [sgn_n, gnz]; rw [Complex.norm_def, Complex.normSq_apply]; simp [sq]
    rw [this, inv_mul_cancel₀ hsgn_pos.ne']
  let e₂ : ℂ := Complex.I * e₁
  have he₂_norm : ‖e₂‖ = 1 := by dsimp [e₂]; rw [norm_mul, Complex.norm_I, one_mul, he₁_norm]
  have hd_e1 : fderiv ℝ ρ z e₁ = sgn_n := by
    have hv : e₁ = (dx ρ z / sgn_n) • (1 : ℂ) + (dy ρ z / sgn_n) • Complex.I := by
      apply Complex.ext <;> simp [e₁, Complex.real_smul, div_eq_inv_mul]
    rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      ← dx_eq_fderiv (hρ_cd.differentiable smTop_ne_zero z),
      ← dy_eq_fderiv (hρ_cd.differentiable smTop_ne_zero z)]
    have : dx ρ z / sgn_n * dx ρ z + dy ρ z / sgn_n * dy ρ z = gnz / sgn_n := by dsimp [gnz]; ring
    rw [this, div_eq_iff hsgn_pos.ne', Real.mul_self_sqrt hgn_pos.le]
  have hd_e2 : fderiv ℝ ρ z e₂ = 0 := by
    have hv : e₂ = (-dy ρ z / sgn_n) • (1 : ℂ) + (dx ρ z / sgn_n) • Complex.I := by
      apply Complex.ext <;> simp [e₂, e₁, Complex.real_smul, div_eq_inv_mul]
    rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      ← dx_eq_fderiv (hρ_cd.differentiable smTop_ne_zero z),
      ← dy_eq_fderiv (hρ_cd.differentiable smTop_ne_zero z)]; ring
  have hν_e1 : sgn_n • ν z = e₁ := by
    rw [hν_eq, smul_smul]; dsimp [e₁]; congr 1
    have hgn_ne : gnz ≠ 0 := hgn_pos.ne'
    have hmul : sgn_n * gnz⁻¹ * sgn_n = 1 := by
      calc sgn_n * gnz⁻¹ * sgn_n = gnz⁻¹ * (sgn_n * sgn_n) := by ring
        _ = gnz⁻¹ * gnz := by rw [Real.mul_self_sqrt hgn_pos.le]
        _ = 1 := inv_mul_cancel₀ hgn_ne
    exact_mod_cast eq_inv_of_mul_eq_one_left hmul
  let L := fderiv ℝ ψ z
  let lam : ℝ := deriv g (ρ z / η)
  let E : ℂ →L[ℝ] ℂ := (η * g (ρ z / η) - ρ z) • fderiv ℝ ν z
  have hL_eq : L = ContinuousLinearMap.id ℝ ℂ + (E + ((lam - 1) • fderiv ℝ ρ z).smulRight (ν z)) := hψ_fd.fderiv
  have hLe1 : L e₁ = lam • e₁ + E e₁ := by
    rw [hL_eq]; simp only [add_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, smul_apply, hd_e1, smul_eq_mul]
    have hsm : ((lam - 1) * sgn_n) • ν z = (lam - 1) • e₁ := by rw [mul_smul, hν_e1]
    rw [hsm]
    calc e₁ + (E e₁ + (lam - 1) • e₁) = ((1 : ℝ) • e₁ + (lam - 1) • e₁) + E e₁ := by rw [one_smul]; abel
      _ = lam • e₁ + E e₁ := by rw [← add_smul, show (1 : ℝ) + (lam - 1) = lam by ring]
  have hLe2 : L e₂ = e₂ + E e₂ := by
    rw [hL_eq]; simp only [add_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, smul_apply, hd_e2, smul_eq_mul, mul_zero, zero_smul, add_zero]
  let εE : ℝ := 1 / (4 * (M_h + 1))
  have hMh1_pos : 0 < M_h + 1 := by linarith only [hMh_ge]
  have hBν11_pos : 0 < Bν1 + 1 := by linarith only [hBν1_pos]
  have hεE_pos : 0 < εE := div_pos one_pos (mul_pos (by norm_num) hMh1_pos)
  have hE_norm : ‖E‖ ≤ εE := by
    have h1' : ‖E‖ ≤ 3 * η * Bν1 := by
      dsimp [E]; rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hsb hBν1_le (norm_nonneg _) (mul_nonneg (by norm_num) hη_pos.le)
    have h2' : 3 * η * Bν1 ≤ 3 * (1 / (12 * (M_h + 1) * (Bν1 + 1))) * (Bν1 + 1) := by
      have hm1 := mul_le_mul_of_nonneg_left hη_det.le (show (0 : ℝ) ≤ 3 by norm_num)
      exact mul_le_mul hm1 (by linarith only []) hBν1_pos.le
        (mul_nonneg (by norm_num) (div_nonneg zero_le_one (mul_pos (mul_pos (by norm_num) hMh1_pos) hBν11_pos).le))
    have h3' : 3 * (1 / (12 * (M_h + 1) * (Bν1 + 1))) * (Bν1 + 1) = εE := by
      dsimp [εE]; field_simp [hMh1_pos.ne', hBν11_pos.ne']; ring
    linarith only [h1', h2', h3']
  have hcs_e : ∀ u v : ℂ, |u.re * v.re + u.im * v.im| ≤ ‖u‖ * ‖v‖ := fun u v => by
    have hsq : (u.re * v.re + u.im * v.im) ^ 2 ≤ (u.re ^ 2 + u.im ^ 2) * (v.re ^ 2 + v.im ^ 2) := by
      linarith only [sq_nonneg (u.re * v.im - u.im * v.re)]
    have h1 : u.re ^ 2 + u.im ^ 2 = ‖u‖ ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
    have h2 : v.re ^ 2 + v.im ^ 2 = ‖v‖ ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
    rw [h1, h2, ← mul_pow] at hsq
    rw [← abs_of_nonneg (mul_nonneg (norm_nonneg u) (norm_nonneg v))]
    exact sq_le_sq.mp hsq
  let a := (L e₁).re * e₁.re + (L e₁).im * e₁.im
  let b := (L e₁).re * e₂.re + (L e₁).im * e₂.im
  let c := (L e₂).re * e₁.re + (L e₂).im * e₁.im
  let d := (L e₂).re * e₂.re + (L e₂).im * e₂.im
  have hns1 : e₁.re ^ 2 + e₁.im ^ 2 = 1 := by
    have : ‖e₁‖ ^ 2 = 1 := by rw [he₁_norm, one_pow]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at this; linarith only [this]
  have hns2 : e₂.re ^ 2 + e₂.im ^ 2 = 1 := by
    have : ‖e₂‖ ^ 2 = 1 := by rw [he₂_norm, one_pow]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at this; linarith only [this]
  have horth : e₁.re * e₂.re + e₁.im * e₂.im = 0 := by dsimp [e₂]; simp; ring
  have hEe1 : ‖E e₁‖ ≤ εE := (ContinuousLinearMap.le_opNorm E e₁).trans (by rw [he₁_norm, mul_one]; exact hE_norm)
  have hEe2 : ‖E e₂‖ ≤ εE := (ContinuousLinearMap.le_opNorm E e₂).trans (by rw [he₂_norm, mul_one]; exact hE_norm)
  have ha_lo : lam - εE ≤ a := by
    have h : a = lam + ((E e₁).re * e₁.re + (E e₁).im * e₁.im) := by
      dsimp [a]; rw [hLe1]; simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]; linear_combination lam * hns1
    have hb : |(E e₁).re * e₁.re + (E e₁).im * e₁.im| ≤ εE :=
      (hcs_e (E e₁) e₁).trans (by rw [he₁_norm, mul_one]; exact hEe1)
    linarith only [h, (abs_le.mp hb).1]
  have hd_lo : 1 - εE ≤ d := by
    have h : d = 1 + ((E e₂).re * e₂.re + (E e₂).im * e₂.im) := by
      dsimp [d]; rw [hLe2]; simp only [Complex.add_re, Complex.add_im]; linear_combination hns2
    have hb : |(E e₂).re * e₂.re + (E e₂).im * e₂.im| ≤ εE :=
      (hcs_e (E e₂) e₂).trans (by rw [he₂_norm, mul_one]; exact hEe2)
    linarith only [h, (abs_le.mp hb).1]
  have hb_bd : |b| ≤ εE := by
    have h : b = (E e₁).re * e₂.re + (E e₁).im * e₂.im := by
      dsimp [b]; rw [hLe1]; simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]; linear_combination lam * horth
    rw [h]; exact (hcs_e (E e₁) e₂).trans (by rw [he₂_norm, mul_one]; exact hEe1)
  have hc_bd : |c| ≤ εE := by
    have h : c = (E e₂).re * e₁.re + (E e₂).im * e₁.im := by
      dsimp [c]; rw [hLe2]; simp only [Complex.add_re, Complex.add_im]; linear_combination horth
    rw [h]; exact (hcs_e (E e₂) e₁).trans (by rw [he₁_norm, mul_one]; exact hEe2)
  have hlam_b := hg_deriv (ρ z / η)
  have hε_le : εE ≤ 1 / 4 := by
    dsimp [εE]; rw [one_div_le_one_div (mul_pos (by norm_num) hMh1_pos) (by norm_num)]; linarith only [hMh_ge]
  have hdet_eq : L.det = a * d - b * c := det_clm_complex_rot L he₁_norm
  have hdet_lb : (1 / 4 : ℝ) ≤ L.det := by
    rw [hdet_eq]
    have hbc : b * c ≤ εE ^ 2 := by
      have hm : |b * c| ≤ εE ^ 2 := by
        rw [abs_mul, sq]; exact mul_le_mul hb_bd hc_bd (abs_nonneg c) hεE_pos.le
      linarith only [hm, le_abs_self (b * c)]
    have hlam_ge : (1 / 2 : ℝ) ≤ lam := hlam_b.1
    have had : (lam - εE) * (1 - εE) ≤ a * d :=
      mul_le_mul ha_lo hd_lo (by linarith only [hε_le]) (by linarith only [ha_lo, hlam_ge, hε_le])
    have hlin_err : εE * (lam + 1) ≤ 1 / 4 := by
      have hm := mul_le_mul_of_nonneg_left (show lam + 1 ≤ M_h + 1 by linarith only [hlam_b.2]) hεE_pos.le
      have hv : εE * (M_h + 1) = 1 / 4 := by dsimp [εE]; field_simp [hMh1_pos.ne']
      linarith only [hm, hv]
    have h1' : (lam - εE) * (1 - εE) - εE ^ 2 = lam - εE * (lam + 1) := by ring
    linarith only [hbc, had, hlin_err, hlam_b.1, h1']
  exact hdet_lb.trans (le_abs_self _)

private lemma collar_ball_inj_step {ρ : ℂ → ℝ} {ν : ℂ → ℂ} {g : ℝ → ℝ}
    {η B1 B2 Bν Bν1 M_h r_cov : ℝ} {z₁ z₂ : ℂ}
    (hB1_pos : 0 < B1) (hB2_pos : 0 < B2) (hBν_pos : 0 < Bν) (hBν1_pos : 0 < Bν1) (hMh_ge : 1 ≤ M_h)
    (hη_pos : 0 < η) (_hρ_cd : ContDiff ℝ smTop ρ) (hg_cd : ContDiff ℝ smTop g)
    (hg_deriv : ∀ u : ℝ, (1 / 2 : ℝ) ≤ deriv g u ∧ deriv g u ≤ M_h)
    (hgrad_z1 : fderiv ℝ ρ z₁ (ν z₁) = 1)
    (hB1_z1 : ‖fderiv ℝ ρ z₁‖ ≤ B1) (hBν_z1 : ‖ν z₁‖ ≤ Bν)
    (hν_mvt : ‖ν z₂ - ν z₁‖ ≤ Bν1 * ‖z₂ - z₁‖)
    (htaylor : |ρ z₂ - ρ z₁ - fderiv ℝ ρ z₁ (z₂ - z₁)| ≤ B2 * ‖z₂ - z₁‖ ^ 2)
    (hs2_bd : |η * g (ρ z₂ / η) - ρ z₂| ≤ 3 * η)
    (hdist_12 : ‖z₂ - z₁‖ ≤ 2 * r_cov)
    (hr_cov : r_cov ≤ 1 / (16 * (M_h + 1) * Bν * B2 + 1))
    (hη_inj : η < 1 / (24 * (M_h + 1) * Bν * B1 * Bν1 + 12 * Bν1 + 1))
    (heq : z₁ + (η * g (ρ z₁ / η) - ρ z₁) • ν z₁ = z₂ + (η * g (ρ z₂ / η) - ρ z₂) • ν z₂) :
    z₁ = z₂ := by
  let s₁ : ℝ := η * g (ρ z₁ / η) - ρ z₁
  let s₂ : ℝ := η * g (ρ z₂ / η) - ρ z₂
  have hvec0 : (z₂ - z₁) + (s₂ - s₁) • ν z₁ + s₂ • (ν z₂ - ν z₁) = 0 := by
    have : z₂ + s₂ • ν z₂ - (z₁ + s₁ • ν z₁) = 0 := sub_eq_zero.mpr heq.symm
    rw [← this]; simp [sub_smul, smul_sub]; abel
  have hρ_apply : η * g (ρ z₂ / η) - η * g (ρ z₁ / η) =
      (ρ z₂ - ρ z₁ - fderiv ℝ ρ z₁ (z₂ - z₁)) - s₂ * fderiv ℝ ρ z₁ (ν z₂ - ν z₁) := by
    have h0 := congrArg (fderiv ℝ ρ z₁) hvec0
    rw [map_zero, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hgrad_z1, mul_one] at h0
    dsimp [s₁, s₂] at h0; linarith only [h0]
  have hg_lo_12 : (1 / 2 : ℝ) * |ρ z₂ - ρ z₁| ≤ |η * g (ρ z₂ / η) - η * g (ρ z₁ / η)| := by
    have hmvt : ∀ u v : ℝ, u ≤ v → (1 / 2 : ℝ) * (v - u) ≤ g v - g u := fun u v huv => by
      rcases eq_or_lt_of_le huv with rfl | hlt
      · simp
      · obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope g hlt hg_cd.continuous.continuousOn
          (fun x _ => (hg_cd.differentiable smTop_ne_zero x).differentiableWithinAt)
        have h1 : (1 / 2 : ℝ) ≤ (g v - g u) / (v - u) := hc ▸ (hg_deriv c).1
        rwa [le_div_iff₀ (sub_pos.mpr hlt)] at h1
    by_cases hle : ρ z₁ ≤ ρ z₂
    · have h := mul_le_mul_of_nonneg_left (hmvt (ρ z₁ / η) (ρ z₂ / η) (div_le_div_of_nonneg_right hle hη_pos.le)) hη_pos.le
      have heq' : η * (1 / 2 * (ρ z₂ / η - ρ z₁ / η)) = 1 / 2 * (ρ z₂ - ρ z₁) := by field_simp [hη_pos.ne']
      rw [heq', mul_sub] at h
      rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg (by linarith only [h, hle])]
      linarith only [h]
    · push Not at hle
      have h := mul_le_mul_of_nonneg_left (hmvt (ρ z₂ / η) (ρ z₁ / η) (div_le_div_of_nonneg_right hle.le hη_pos.le)) hη_pos.le
      have heq' : η * (1 / 2 * (ρ z₁ / η - ρ z₂ / η)) = 1 / 2 * (ρ z₁ - ρ z₂) := by field_simp [hη_pos.ne']
      rw [heq', mul_sub] at h
      rw [abs_of_neg (sub_neg.mpr hle), abs_of_neg (by linarith only [h, hle])]
      linarith only [h]
  have hρ_lip_12 : |ρ z₂ - ρ z₁| ≤ (4 * B2 * r_cov + 6 * η * B1 * Bν1) * ‖z₂ - z₁‖ := by
    have hfd_ν : |s₂ * fderiv ℝ ρ z₁ (ν z₂ - ν z₁)| ≤ 3 * η * B1 * Bν1 * ‖z₂ - z₁‖ := by
      rw [abs_mul]
      have h1 := (ContinuousLinearMap.le_opNorm (fderiv ℝ ρ z₁) (ν z₂ - ν z₁)).trans
        (mul_le_mul hB1_z1 hν_mvt (norm_nonneg _) hB1_pos.le)
      calc |s₂| * |fderiv ℝ ρ z₁ (ν z₂ - ν z₁)|
          ≤ (3 * η) * (B1 * (Bν1 * ‖z₂ - z₁‖)) :=
            mul_le_mul hs2_bd (by simpa [Real.norm_eq_abs] using h1) (abs_nonneg _) (mul_nonneg (by norm_num) hη_pos.le)
        _ = 3 * η * B1 * Bν1 * ‖z₂ - z₁‖ := by ring
    have hsq : B2 * ‖z₂ - z₁‖ ^ 2 ≤ 2 * B2 * r_cov * ‖z₂ - z₁‖ := by
      have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdist_12 (norm_nonneg (z₂ - z₁))) hB2_pos.le
      linarith only [hm]
    have hrhs : |η * g (ρ z₂ / η) - η * g (ρ z₁ / η)| ≤ (2 * B2 * r_cov + 3 * η * B1 * Bν1) * ‖z₂ - z₁‖ := by
      rw [hρ_apply]
      have htri := (abs_sub _ _).trans (add_le_add htaylor hfd_ν)
      linarith only [htri, hsq]
    linarith only [hg_lo_12, hrhs]
  have hs_lip_12 : |s₂ - s₁| ≤ (M_h + 1) * |ρ z₂ - ρ z₁| := by
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun u : ℝ => g u - u) (s := Set.univ)
      (C := M_h + 1)
      (fun u _ => (hg_cd.differentiable smTop_ne_zero u).sub differentiableAt_id)
      (fun u _ => by
        have hd_u : HasDerivAt (fun x : ℝ => g x - x) (deriv g u - 1) u :=
          (hg_cd.differentiable smTop_ne_zero u).hasDerivAt.sub (hasDerivAt_id u)
        rw [hd_u.deriv, Real.norm_eq_abs]
        have := hg_deriv u; exact abs_le.mpr ⟨by linarith only [this.1, hMh_ge], by linarith only [this.2]⟩)
      convex_univ (Set.mem_univ (ρ z₁ / η)) (Set.mem_univ (ρ z₂ / η))
    have h' := mul_le_mul_of_nonneg_left hmvt hη_pos.le
    simp only [Real.norm_eq_abs] at h'
    have hlhs : η * |(g (ρ z₂ / η) - ρ z₂ / η) - (g (ρ z₁ / η) - ρ z₁ / η)| = |s₂ - s₁| := by
      have hs_eq : s₂ - s₁ = η * ((g (ρ z₂ / η) - ρ z₂ / η) - (g (ρ z₁ / η) - ρ z₁ / η)) := by
        dsimp [s₁, s₂]; field_simp [hη_pos.ne']
      rw [hs_eq, abs_mul, abs_of_pos hη_pos]
    have hrhs : η * ((M_h + 1) * |ρ z₂ / η - ρ z₁ / η|) = (M_h + 1) * |ρ z₂ - ρ z₁| := by
      rw [show ρ z₂ / η - ρ z₁ / η = (ρ z₂ - ρ z₁) / η by ring, abs_div, abs_of_pos hη_pos]
      field_simp [hη_pos.ne']
    linarith only [h', hlhs, hrhs]
  have hzeq : z₂ - z₁ = -((s₂ - s₁) • ν z₁ + s₂ • (ν z₂ - ν z₁)) :=
    eq_neg_of_add_eq_zero_left (by rwa [add_assoc] at hvec0)
  have hnorm : ‖z₂ - z₁‖ ≤ |s₂ - s₁| * ‖ν z₁‖ + |s₂| * ‖ν z₂ - ν z₁‖ := by
    rw [hzeq, norm_neg]
    exact (norm_add_le _ _).trans_eq (by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs])
  have hstep1 : |s₂ - s₁| * ‖ν z₁‖ ≤ (M_h + 1) * Bν * |ρ z₂ - ρ z₁| := by
    calc |s₂ - s₁| * ‖ν z₁‖ ≤ ((M_h + 1) * |ρ z₂ - ρ z₁|) * Bν :=
          mul_le_mul hs_lip_12 hBν_z1 (norm_nonneg _) (mul_nonneg (by linarith only [hMh_ge]) (abs_nonneg _))
      _ = (M_h + 1) * Bν * |ρ z₂ - ρ z₁| := by ring
  have hstep2 : |s₂| * ‖ν z₂ - ν z₁‖ ≤ 3 * η * Bν1 * ‖z₂ - z₁‖ := by
    calc |s₂| * ‖ν z₂ - ν z₁‖ ≤ (3 * η) * (Bν1 * ‖z₂ - z₁‖) :=
          mul_le_mul hs2_bd hν_mvt (norm_nonneg _) (mul_nonneg (by norm_num) hη_pos.le)
      _ = 3 * η * Bν1 * ‖z₂ - z₁‖ := by ring
  have hMh1_nn : 0 ≤ M_h + 1 := by linarith only [hMh_ge]
  have hrc_le : 4 * (M_h + 1) * Bν * B2 * r_cov ≤ 1 / 4 := by
    have hd_pos : 0 < 16 * (M_h + 1) * Bν * B2 + 1 := by positivity
    have hcoeff_nn : 0 ≤ 4 * (M_h + 1) * Bν * B2 := by positivity
    have hm1 := mul_le_mul_of_nonneg_left hr_cov hcoeff_nn
    have hm2 := mul_le_mul_of_nonneg_right
      (show 4 * (M_h + 1) * Bν * B2 ≤ (16 * (M_h + 1) * Bν * B2 + 1) / 4 by linarith only []) (div_nonneg zero_le_one hd_pos.le)
    have hv : (16 * (M_h + 1) * Bν * B2 + 1) / 4 * (1 / (16 * (M_h + 1) * Bν * B2 + 1)) = 1 / 4 := by
      field_simp [hd_pos.ne']
    linarith only [hm1, hm2, hv]
  have hη_le : (6 * (M_h + 1) * Bν * B1 * Bν1 + 3 * Bν1) * η ≤ 1 / 4 := by
    have hd_pos : 0 < 24 * (M_h + 1) * Bν * B1 * Bν1 + 12 * Bν1 + 1 := by positivity
    have hcoeff_nn : 0 ≤ 6 * (M_h + 1) * Bν * B1 * Bν1 + 3 * Bν1 := by positivity
    have hm1 := mul_le_mul_of_nonneg_left hη_inj.le hcoeff_nn
    have hm2 := mul_le_mul_of_nonneg_right
      (show 6 * (M_h + 1) * Bν * B1 * Bν1 + 3 * Bν1 ≤ (24 * (M_h + 1) * Bν * B1 * Bν1 + 12 * Bν1 + 1) / 4 by linarith only [])
      (div_nonneg zero_le_one hd_pos.le)
    have hv : (24 * (M_h + 1) * Bν * B1 * Bν1 + 12 * Bν1 + 1) / 4 *
        (1 / (24 * (M_h + 1) * Bν * B1 * Bν1 + 12 * Bν1 + 1)) = 1 / 4 := by field_simp [hd_pos.ne']
    linarith only [hm1, hm2, hv]
  have hmul := mul_le_mul_of_nonneg_left hρ_lip_12 (mul_nonneg hMh1_nn hBν_pos.le)
  have hcontr : ‖z₂ - z₁‖ ≤ (1 / 2 : ℝ) * ‖z₂ - z₁‖ := by
    have htot : (M_h + 1) * Bν * (4 * B2 * r_cov + 6 * η * B1 * Bν1) + 3 * η * Bν1 ≤ 1 / 2 := by
      linarith only [hrc_le, hη_le]
    nlinarith only [hnorm, hstep1, hstep2, hmul, htot, norm_nonneg (z₂ - z₁)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp (by linarith only [hcontr, norm_nonneg (z₂ - z₁)]))).symm

private lemma collar_deriv_bound {ρ : ℂ → ℝ} {ν : ℂ → ℂ} {g : ℝ → ℝ} {ψ : ℂ → ℂ}
    {M_h B1 Bν Bν1 η : ℝ} {z : ℂ}
    (hB1_pos : 0 < B1) (hBν_pos : 0 < Bν) (hBν1_pos : 0 < Bν1) (hMh_ge : 1 ≤ M_h)
    (_hη_pos : 0 < η) (hη_1 : η ≤ 1)
    (hg_deriv : ∀ u : ℝ, (1 / 2 : ℝ) ≤ deriv g u ∧ deriv g u ≤ M_h)
    (hψ_fd : HasFDerivAt ψ
      (ContinuousLinearMap.id ℝ ℂ +
        ((η * g (ρ z / η) - ρ z) • fderiv ℝ ν z +
          ((deriv g (ρ z / η) - 1) • fderiv ℝ ρ z).smulRight (ν z))) z)
    (hsb : |η * g (ρ z / η) - ρ z| ≤ 3 * η)
    (hB1_le : ‖fderiv ℝ ρ z‖ ≤ B1) (hBν_le : ‖ν z‖ ≤ Bν) (hBν1_le : ‖fderiv ℝ ν z‖ ≤ Bν1) :
    ‖fderiv ℝ ψ z‖ ≤ 1 + (M_h + 1) * B1 * Bν + 3 * Bν1 := by
  rw [hψ_fd.fderiv]
  have hdg : |deriv g (ρ z / η) - 1| ≤ M_h + 1 := by
    have := hg_deriv (ρ z / η); exact abs_le.mpr ⟨by linarith only [this.1, hMh_ge], by linarith only [this.2]⟩
  have hCnn : 0 ≤ 1 + (M_h + 1) * B1 * Bν + 3 * Bν1 := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hCnn fun v => ?_
  simp only [add_apply, ContinuousLinearMap.id_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  have h1v := (ContinuousLinearMap.le_opNorm (fderiv ℝ ν z) v).trans
    (mul_le_mul_of_nonneg_right hBν1_le (norm_nonneg v))
  have h2v := (ContinuousLinearMap.le_opNorm (fderiv ℝ ρ z) v).trans
    (mul_le_mul_of_nonneg_right hB1_le (norm_nonneg v))
  have ha := norm_add_le v ((η * g (ρ z / η) - ρ z) • fderiv ℝ ν z v + ((deriv g (ρ z / η) - 1) * fderiv ℝ ρ z v) • ν z)
  have hb := norm_add_le ((η * g (ρ z / η) - ρ z) • fderiv ℝ ν z v) (((deriv g (ρ z / η) - 1) * fderiv ℝ ρ z v) • ν z)
  simp only [norm_smul, Real.norm_eq_abs, abs_mul] at hb
  have ht1 : |η * g (ρ z / η) - ρ z| * ‖fderiv ℝ ν z v‖ ≤ 3 * Bν1 * ‖v‖ := by
    have hm := mul_le_mul (hsb.trans (show 3 * η ≤ 3 by linarith only [hη_1])) h1v (norm_nonneg _) (by norm_num)
    linarith only [hm]
  have ht2 : |deriv g (ρ z / η) - 1| * |fderiv ℝ ρ z v| * ‖ν z‖ ≤ (M_h + 1) * B1 * Bν * ‖v‖ := by
    have h2v' : |fderiv ℝ ρ z v| ≤ B1 * ‖v‖ := by simpa [Real.norm_eq_abs] using h2v
    have hm1 := mul_le_mul hdg h2v' (abs_nonneg _) (by linarith only [hMh_ge])
    have hm2 := mul_le_mul hm1 hBν_le (norm_nonneg _)
      (mul_nonneg (by linarith only [hMh_ge]) (mul_nonneg hB1_pos.le (norm_nonneg v)))
    linarith only [hm2]
  calc ‖v + ((η * g (ρ z / η) - ρ z) • fderiv ℝ ν z v + ((deriv g (ρ z / η) - 1) * fderiv ℝ ρ z v) • ν z)‖
      ≤ ‖v‖ + (|η * g (ρ z / η) - ρ z| * ‖fderiv ℝ ν z v‖ + |deriv g (ρ z / η) - 1| * |fderiv ℝ ρ z v| * ‖ν z‖) := by
          linarith only [ha, hb]
    _ ≤ (1 + (M_h + 1) * B1 * Bν + 3 * Bν1) * ‖v‖ := by linarith only [ht1, ht2]

private lemma collar_rho_lb_step {Ω : Set ℂ} {ρ : ℂ → ℝ} {δ₀ δ g₀ B2 : ℝ}
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ δ₀ / 2) (hg₀_pos : 0 < g₀) (hB2_pos : 0 < B2)
    (hρ_cd : ContDiff ℝ smTop ρ)
    (hfr_ρ : ∀ z ∈ frontier Ω, ρ z = 0 ∧ (dx ρ z ≠ 0 ∨ dy ρ z ≠ 0))
    (hiff : ∀ z : ℂ, Metric.infDist z (frontier Ω) < δ₀ → (z ∈ Ω ↔ 0 < ρ z))
    {w z : ℂ} (hw : w ∈ frontier Ω) (hdw : Metric.infDist z (frontier Ω) = dist z w)
    (hgn_gt : g₀ < dx ρ w ^ 2 + dy ρ w ^ 2)
    (hz_nn : 0 ≤ ρ z)
    (hzw_le : ‖z - w‖ ≤ Real.sqrt g₀ / (2 * B2))
    (htaylor : |ρ z - ρ w - fderiv ℝ ρ w (z - w)| ≤ B2 * ‖z - w‖ ^ 2) :
    (Real.sqrt g₀ / 2) * Metric.infDist z (frontier Ω) ≤ ρ z := by
  let gnw : ℝ := dx ρ w ^ 2 + dy ρ w ^ 2
  have hgn_pos : 0 < gnw := lt_trans hg₀_pos hgn_gt
  have hgrad_vn : fderiv ℝ ρ w (((gnw⁻¹ : ℝ) • ⟨dx ρ w, dy ρ w⟩ : ℂ)) = 1 := by
    rw [map_smul, smul_eq_mul,
      show (⟨dx ρ w, dy ρ w⟩ : ℂ) = dx ρ w • (1 : ℂ) + dy ρ w • Complex.I by apply Complex.ext <;> simp,
      map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      ← dx_eq_fderiv (hρ_cd.differentiable smTop_ne_zero w),
      ← dy_eq_fderiv (hρ_cd.differentiable smTop_ne_zero w)]
    have hgn_ne : dx ρ w ^ 2 + dy ρ w ^ 2 ≠ 0 := hgn_pos.ne'
    dsimp [gnw]; field_simp [hgn_ne]
  have hpar_dot : (z.re - w.re) * (-dy ρ w) + (z.im - w.im) * dx ρ w = 0 :=
    collar_par_dot_zero hδ_pos hδ_le hρ_cd hfr_ρ hiff hw hdw hgrad_vn
  let s : ℝ := ((z.re - w.re) * dx ρ w + (z.im - w.im) * dy ρ w) / gnw
  have hzw_eq : z - w = s • (⟨dx ρ w, dy ρ w⟩ : ℂ) := by
    have hgn_ne : dx ρ w ^ 2 + dy ρ w ^ 2 ≠ 0 := hgn_pos.ne'
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      dsimp [s, gnw]; field_simp [hgn_ne]; linear_combination -dy ρ w * hpar_dot
    · simp only [Complex.sub_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      dsimp [s, gnw]; field_simp [hgn_ne]; linear_combination dx ρ w * hpar_dot
  have hlin_val : fderiv ℝ ρ w (z - w) = s * gnw := by
    rw [hzw_eq, map_smul, smul_eq_mul,
      show (⟨dx ρ w, dy ρ w⟩ : ℂ) = dx ρ w • (1 : ℂ) + dy ρ w • Complex.I by apply Complex.ext <;> simp,
      map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      ← dx_eq_fderiv (hρ_cd.differentiable smTop_ne_zero w),
      ← dy_eq_fderiv (hρ_cd.differentiable smTop_ne_zero w)]; dsimp [gnw]; ring
  have hnorm_zw : ‖z - w‖ = |s| * Real.sqrt gnw := by
    rw [hzw_eq, norm_smul, Real.norm_eq_abs]; congr 1
    dsimp [gnw]; rw [Complex.norm_def, Complex.normSq_apply]; simp [sq]
  have hB2_le' : B2 * ‖z - w‖ ≤ Real.sqrt g₀ / 2 := by
    calc B2 * ‖z - w‖ ≤ B2 * (Real.sqrt g₀ / (2 * B2)) := mul_le_mul_of_nonneg_left hzw_le hB2_pos.le
      _ = Real.sqrt g₀ / 2 := by field_simp [hB2_pos.ne']
  have hsqrt_le : Real.sqrt g₀ ≤ Real.sqrt gnw := Real.sqrt_le_sqrt hgn_gt.le
  rw [(hfr_ρ w hw).1, sub_zero, hlin_val] at htaylor
  have hs_nn : 0 ≤ s := by
    by_contra hneg; push Not at hneg
    have heq : ‖z - w‖ * Real.sqrt gnw = -(s * gnw) := by
      rw [hnorm_zw, abs_of_neg hneg, mul_assoc, Real.mul_self_sqrt hgn_pos.le]; ring
    have hpos_zw : 0 < ‖z - w‖ := by rw [hnorm_zw, abs_of_neg hneg]; exact mul_pos (by linarith only [hneg]) (Real.sqrt_pos.mpr hgn_pos)
    have h1 := mul_le_mul_of_nonneg_left hsqrt_le hpos_zw.le
    have h2 := mul_le_mul_of_nonneg_right hB2_le' hpos_zw.le
    have h3 : 0 < (Real.sqrt g₀ / 2) * ‖z - w‖ := mul_pos (half_pos (Real.sqrt_pos.mpr hg₀_pos)) hpos_zw
    linarith only [h1, h2, h3, heq, hz_nn, (abs_le.mp htaylor).2]
  have heq : ‖z - w‖ * Real.sqrt gnw = s * gnw := by
    rw [hnorm_zw, abs_of_nonneg hs_nn, mul_assoc, Real.mul_self_sqrt hgn_pos.le]
  have hfin : (Real.sqrt g₀ / 2) * ‖z - w‖ ≤ ρ z := by
    nlinarith only [hB2_le', hsqrt_le, heq, norm_nonneg (z - w), (abs_le.mp htaylor).1]
  rwa [← dist_eq_norm, ← hdw] at hfin

lemma exists_collar_map {Ω : Set ℂ} (hΩ : SmoothDom Ω) :
    ∃ (η₀ c_s C_s C_col C_col' C_Ψ : ℝ) (Ψ : ℝ → ℂ → ℂ),
      0 < η₀ ∧ 0 < c_s ∧ 0 < C_s ∧ 0 < C_col ∧ 0 < C_col' ∧ 0 < C_Ψ ∧
      (∀ η : ℝ, 0 < η → η < η₀ → ContDiff ℝ smTop (Ψ η)) ∧
      (∀ η : ℝ, 0 < η → η < η₀ → ∀ z ∈ closure Ω,
        Ψ η z ∈ Ω ∧ c_s * η ≤ Metric.infDist (Ψ η z) (frontier Ω)) ∧
      (∀ η : ℝ, 0 < η → η < η₀ → ∀ z ∈ Ω,
        C_s * η ≤ Metric.infDist z (frontier Ω) → Ψ η z = z) ∧
      (∀ η : ℝ, 0 < η → η < η₀ → ∀ z ∈ closure Ω,
        ‖fderiv ℝ (Ψ η) z‖ ≤ C_Ψ) ∧
      (∀ η : ℝ, 0 < η → η < η₀ → ∀ F : ℂ → ENNReal,
        ∫⁻ z in {z ∈ Ω | Metric.infDist z (frontier Ω) < C_s * η}, F (Ψ η z) ≤
          ENNReal.ofReal C_col *
            ∫⁻ z in {z ∈ Ω | c_s * η ≤ Metric.infDist z (frontier Ω) ∧
              Metric.infDist z (frontier Ω) < C_col' * η}, F z) := by
  obtain ⟨ρ, δ₀, hδ₀, hρ_cd, hfr_ρ, hiff⟩ := exists_global_bdf hΩ
  obtain ⟨g, M_h, hMh_ge, hg_cd, _, hg_right, hg_deriv, hg_ge1, hg_sub_bd⟩ := exists_collar_profile
  have hfr_ne : (frontier Ω).Nonempty := frontier_nonempty_of_smoothDom hΩ
  have hfr_cpct : IsCompact (frontier Ω) :=
    hΩ.2.2.1.of_isClosed_subset isClosed_frontier frontier_subset_closure
  let gnormSq : ℂ → ℝ := fun z => dx ρ z ^ 2 + dy ρ z ^ 2
  have hgns_c : Continuous gnormSq := ((contDiff_dx hρ_cd).continuous.pow 2).add ((contDiff_dy hρ_cd).continuous.pow 2)
  have hgns_pos : ∀ z ∈ frontier Ω, 0 < gnormSq z := fun z hz => by
    rcases (hfr_ρ z hz).2 with hx | hy
    · dsimp [gnormSq]; positivity
    · dsimp [gnormSq]; positivity
  obtain ⟨z_g, hz_g, hmin_g⟩ := hfr_cpct.exists_isMinOn hfr_ne hgns_c.continuousOn
  let g₀ : ℝ := gnormSq z_g / 2
  have hg₀_pos : 0 < g₀ := half_pos (hgns_pos z_g hz_g)
  have hopen_g : IsOpen {z : ℂ | g₀ < gnormSq z} := isOpen_lt continuous_const hgns_c
  have hfr_sub_g : frontier Ω ⊆ {z : ℂ | g₀ < gnormSq z} := fun z hz => by
    have : gnormSq z_g ≤ gnormSq z := hmin_g hz
    change gnormSq z_g / 2 < gnormSq z; linarith [hgns_pos z_g hz_g]
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := exists_infDist_tube hfr_cpct hfr_ne hopen_g hfr_sub_g
  let δ : ℝ := min (δ₀ / 2) (δ₁ / 2)
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨R₀, hR₀⟩ := hΩ.2.2.1.isBounded.subset_closedBall (0 : ℂ)
  let K_big : Set ℂ := Metric.closedBall (0 : ℂ) (max R₀ 0 + δ + 1)
  have hK_big_cpct : IsCompact K_big := isCompact_closedBall _ _
  have hcl_sub : closure Ω ⊆ K_big :=
    hR₀.trans (Metric.closedBall_subset_closedBall (by linarith [le_max_left R₀ 0]))
  let K_nbd : Set ℂ := {z : ℂ | Metric.infDist z (frontier Ω) ≤ δ}
  have hK_nbd_sub : K_nbd ⊆ K_big := fun z hz => by
    obtain ⟨w, hw, hdw⟩ := hfr_cpct.exists_infDist_eq_dist hfr_ne z
    have hwR := Metric.mem_closedBall.mp (hR₀ (frontier_subset_closure hw))
    have hle : dist z w ≤ δ := by linarith [show Metric.infDist z (frontier Ω) ≤ δ from hz]
    exact Metric.mem_closedBall.mpr ((dist_triangle z w 0).trans (by linarith [le_max_left R₀ 0]))
  have hK_nbd_cpct : IsCompact K_nbd := hK_big_cpct.of_isClosed_subset
    (isClosed_le (Metric.continuous_infDist_pt _) continuous_const) hK_nbd_sub
  have hK_g : ∀ z ∈ K_nbd, g₀ < gnormSq z := fun z hz =>
    hδ₁_sub z (lt_of_le_of_lt hz (by dsimp [δ]; linarith [min_le_right (δ₀ / 2) (δ₁ / 2)]))
  let U_cut : Set ℂ := {z : ℂ | Metric.infDist z (frontier Ω) < 3 * δ / 4}
  have hU_cut_o : IsOpen U_cut := isOpen_lt (Metric.continuous_infDist_pt _) continuous_const
  let K_in : Set ℂ := {z : ℂ | Metric.infDist z (frontier Ω) ≤ δ / 2}
  have hK_in_cpct : IsCompact K_in := hK_nbd_cpct.of_isClosed_subset
    (isClosed_le (Metric.continuous_infDist_pt _) continuous_const)
    fun z hz => by
      change Metric.infDist z (frontier Ω) ≤ δ / 2 at hz
      change Metric.infDist z (frontier Ω) ≤ δ; linarith
  obtain ⟨χN, hχN_cd, _, hχN_one, _, hχN_zero⟩ :=
    Mollify.exists_smooth_cutoff hK_in_cpct hU_cut_o fun z hz => by
      change Metric.infDist z (frontier Ω) ≤ δ / 2 at hz
      change Metric.infDist z (frontier Ω) < 3 * δ / 4; linarith
  let ν : ℂ → ℂ := fun z =>
    if g₀ / 2 < gnormSq z then ((χN z / gnormSq z : ℝ) : ℂ) * ⟨dx ρ z, dy ρ z⟩ else 0
  have hν_cd : ContDiff ℝ smTop ν := by
    rw [contDiff_iff_contDiffAt]; intro z
    by_cases h1 : Metric.infDist z (frontier Ω) < δ
    · have hgz : g₀ / 2 < gnormSq z := by linarith [hK_g z h1.le]
      have hev : ν =ᶠ[nhds z] fun w => ((χN w / gnormSq w : ℝ) : ℂ) * ⟨dx ρ w, dy ρ w⟩ :=
        Filter.eventually_of_mem ((isOpen_lt continuous_const hgns_c).mem_nhds hgz) fun w hw => by
          dsimp [ν]; exact ite_eq_left hw
      have hdiv : ContDiffAt ℝ smTop (fun w => χN w / gnormSq w) z :=
        hχN_cd.contDiffAt.div (((contDiff_dx hρ_cd).pow 2).add ((contDiff_dy hρ_cd).pow 2)).contDiffAt
          (by linarith : gnormSq z ≠ 0)
      have hvec : ContDiffAt ℝ smTop (fun w => (dx ρ w : ℂ) + Complex.I * (dy ρ w : ℂ)) z :=
        (Complex.ofRealCLM.contDiff.comp (contDiff_dx hρ_cd)).contDiffAt.add
          (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_dy hρ_cd)).contDiffAt)
      exact (((Complex.ofRealCLM.contDiff.contDiffAt.comp z hdiv).mul hvec).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w => by apply Complex.ext <;> simp)).congr_of_eventuallyEq hev
    · have hgt : 3 * δ / 4 < Metric.infDist z (frontier Ω) := by linarith [le_of_not_gt h1]
      have hev : ν =ᶠ[nhds z] 0 :=
        Filter.eventually_of_mem ((isOpen_lt continuous_const (Metric.continuous_infDist_pt _)).mem_nhds hgt) fun w hw => by
          have hw' : 3 * δ / 4 < Metric.infDist w (frontier Ω) := hw
          have hn : w ∉ U_cut := by change ¬Metric.infDist w (frontier Ω) < 3 * δ / 4; linarith
          dsimp [ν]; split_ifs <;> simp [hχN_zero w hn]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hν_zero_out : ∀ z : ℂ, δ ≤ Metric.infDist z (frontier Ω) → ν z = 0 := fun z hz => by
    have hn : z ∉ U_cut := by change ¬Metric.infDist z (frontier Ω) < 3 * δ / 4; linarith
    dsimp [ν]; split_ifs <;> simp [hχN_zero z hn]
  have hν_eq : ∀ z ∈ K_in, ν z = ((gnormSq z)⁻¹ : ℂ) * ⟨dx ρ z, dy ρ z⟩ := fun z hz => by
    have hzd : Metric.infDist z (frontier Ω) ≤ δ / 2 := hz
    have hgz : g₀ / 2 < gnormSq z := by linarith [hK_g z (by change Metric.infDist z (frontier Ω) ≤ δ; linarith)]
    dsimp [ν]; rw [ite_eq_left hgz, hχN_one z hz]; simp [div_eq_mul_inv]
  have hρ_grad_ν : ∀ z ∈ K_in, fderiv ℝ ρ z (ν z) = 1 := fun z hz => by
    have hzd : Metric.infDist z (frontier Ω) ≤ δ / 2 := hz
    have hgz : 0 < gnormSq z := lt_trans hg₀_pos (hK_g z (by change Metric.infDist z (frontier Ω) ≤ δ; linarith))
    rw [hν_eq z hz]
    have hvec : ((gnormSq z)⁻¹ : ℂ) * ⟨dx ρ z, dy ρ z⟩ =
        (dx ρ z / gnormSq z) • (1 : ℂ) + (dy ρ z / gnormSq z) • Complex.I := by
      apply Complex.ext <;> simp [div_eq_inv_mul]
    rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      ← dx_eq_fderiv (hρ_cd.differentiable smTop_ne_zero z),
      ← dy_eq_fderiv (hρ_cd.differentiable smTop_ne_zero z)]
    dsimp [gnormSq] at hgz ⊢; field_simp [hgz.ne']
  have hρ_fder_c : Continuous (fderiv ℝ ρ) := hρ_cd.continuous_fderiv smTop_ne_zero
  have hρ_d2_cd : ContDiff ℝ smTop (fderiv ℝ (fderiv ℝ ρ)) := by
    have h1 : ContDiff ℝ smTop (fderiv ℝ ρ) :=
      hρ_cd.fderiv_right (m := smTop)
        (by change WithTop.some (⊤ : WithTop ℕ) + 1 ≤ WithTop.some (⊤ : WithTop ℕ); rfl)
    exact h1.fderiv_right (m := smTop)
      (by change WithTop.some (⊤ : WithTop ℕ) + 1 ≤ WithTop.some (⊤ : WithTop ℕ); rfl)
  have hν_fder_c : Continuous (fderiv ℝ ν) := hν_cd.continuous_fderiv smTop_ne_zero
  obtain ⟨M1, hM1⟩ := hK_big_cpct.exists_bound_of_continuousOn hρ_fder_c.continuousOn
  obtain ⟨Mxx, hMxx⟩ := hK_big_cpct.exists_bound_of_continuousOn
    ((contDiff_dx (contDiff_dx hρ_cd)).continuous.continuousOn)
  obtain ⟨Mxy, hMxy⟩ := hK_big_cpct.exists_bound_of_continuousOn
    ((contDiff_dx (contDiff_dy hρ_cd)).continuous.continuousOn)
  obtain ⟨Myx, hMyx⟩ := hK_big_cpct.exists_bound_of_continuousOn
    ((contDiff_dy (contDiff_dx hρ_cd)).continuous.continuousOn)
  obtain ⟨Myy, hMyy⟩ := hK_big_cpct.exists_bound_of_continuousOn
    ((contDiff_dy (contDiff_dy hρ_cd)).continuous.continuousOn)
  let M2 : ℝ := max Mxx 0 + max Mxy 0 + max Myx 0 + max Myy 0
  have hM2' : ∀ z ∈ K_big, ‖fderiv ℝ (fderiv ℝ ρ) z‖ ≤ M2 := fun z hz => by
    have hd_f : Differentiable ℝ (fderiv ℝ ρ) :=
      (hρ_cd.fderiv_right (m := smTop)
        (by change WithTop.some (⊤ : WithTop ℕ) + 1 ≤ WithTop.some (⊤ : WithTop ℕ); rfl)).differentiable smTop_ne_zero
    have hcomp : ∀ (e₁ e₂ : ℂ), fderiv ℝ (fderiv ℝ ρ) z e₁ e₂ =
        fderiv ℝ (fun w => fderiv ℝ ρ w e₂) z e₁ := fun e₁ e₂ => by
      have h := ((ContinuousLinearMap.apply ℝ ℝ e₂).hasFDerivAt.comp z (hd_f z).hasFDerivAt).fderiv
      have := congrArg (fun L : ℂ →L[ℝ] ℝ => L e₁) h
      simpa [Function.comp_def] using this.symm
    have h1x : ∀ w, fderiv ℝ ρ w (1 : ℂ) = dx ρ w := fun w =>
      (dx_eq_fderiv (hρ_cd.differentiable smTop_ne_zero w)).symm
    have h1y : ∀ w, fderiv ℝ ρ w Complex.I = dy ρ w := fun w =>
      (dy_eq_fderiv (hρ_cd.differentiable smTop_ne_zero w)).symm
    have hxx : fderiv ℝ (fderiv ℝ ρ) z 1 1 = dx (dx ρ) z := by
      rw [hcomp]; simp_rw [h1x]; exact (dx_eq_fderiv ((contDiff_dx hρ_cd).differentiable smTop_ne_zero z)).symm
    have hxy : fderiv ℝ (fderiv ℝ ρ) z 1 Complex.I = dx (dy ρ) z := by
      rw [hcomp]; simp_rw [h1y]; exact (dx_eq_fderiv ((contDiff_dy hρ_cd).differentiable smTop_ne_zero z)).symm
    have hyx : fderiv ℝ (fderiv ℝ ρ) z Complex.I 1 = dy (dx ρ) z := by
      rw [hcomp]; simp_rw [h1x]; exact (dy_eq_fderiv ((contDiff_dx hρ_cd).differentiable smTop_ne_zero z)).symm
    have hyy : fderiv ℝ (fderiv ℝ ρ) z Complex.I Complex.I = dy (dy ρ) z := by
      rw [hcomp]; simp_rw [h1y]; exact (dy_eq_fderiv ((contDiff_dy hρ_cd).differentiable smTop_ne_zero z)).symm
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by apply Complex.ext <;> simp
    have hu : u = u.re • (1 : ℂ) + u.im • Complex.I := by apply Complex.ext <;> simp
    conv_lhs => rw [hv, hu]
    simp only [map_add, map_smul, add_apply, smul_apply,
      smul_eq_mul, hxx, hxy, hyx, hyy, Real.norm_eq_abs]
    have hre_v : |v.re| ≤ ‖v‖ := Complex.abs_re_le_norm v
    have him_v : |v.im| ≤ ‖v‖ := Complex.abs_im_le_norm v
    have hre_u : |u.re| ≤ ‖u‖ := Complex.abs_re_le_norm u
    have him_u : |u.im| ≤ ‖u‖ := Complex.abs_im_le_norm u
    have hbx : |dx (dx ρ) z| ≤ max Mxx 0 := (Real.norm_eq_abs _ ▸ hMxx z hz).trans (le_max_left _ _)
    have hbxy : |dx (dy ρ) z| ≤ max Mxy 0 := (Real.norm_eq_abs _ ▸ hMxy z hz).trans (le_max_left _ _)
    have hbyx : |dy (dx ρ) z| ≤ max Myx 0 := (Real.norm_eq_abs _ ▸ hMyx z hz).trans (le_max_left _ _)
    have hby : |dy (dy ρ) z| ≤ max Myy 0 := (Real.norm_eq_abs _ ▸ hMyy z hz).trans (le_max_left _ _)
    calc |u.re * (v.re * dx (dx ρ) z + v.im * dy (dx ρ) z) +
          u.im * (v.re * dx (dy ρ) z + v.im * dy (dy ρ) z)|
        ≤ |u.re * (v.re * dx (dx ρ) z + v.im * dy (dx ρ) z)| +
          |u.im * (v.re * dx (dy ρ) z + v.im * dy (dy ρ) z)| := abs_add_le _ _
      _ ≤ |u.re| * (|v.re| * |dx (dx ρ) z| + |v.im| * |dy (dx ρ) z|) +
          |u.im| * (|v.re| * |dx (dy ρ) z| + |v.im| * |dy (dy ρ) z|) := by
            refine add_le_add ?_ ?_
            · rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
            · rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
      _ ≤ ‖u‖ * (‖v‖ * max Mxx 0 + ‖v‖ * max Myx 0) +
          ‖u‖ * (‖v‖ * max Mxy 0 + ‖v‖ * max Myy 0) := add_le_add
              (mul_le_mul hre_u
                (add_le_add (mul_le_mul hre_v hbx (abs_nonneg _) (norm_nonneg v))
                            (mul_le_mul him_v hbyx (abs_nonneg _) (norm_nonneg v)))
                (by positivity) (norm_nonneg u))
              (mul_le_mul him_u
                (add_le_add (mul_le_mul hre_v hbxy (abs_nonneg _) (norm_nonneg v))
                            (mul_le_mul him_v hby (abs_nonneg _) (norm_nonneg v)))
                (by positivity) (norm_nonneg u))
      _ = M2 * ‖v‖ * ‖u‖ := by dsimp [M2]; ring
  obtain ⟨Mν, hMν⟩ := hK_big_cpct.exists_bound_of_continuousOn hν_cd.continuous.continuousOn
  obtain ⟨Mν1, hMν1⟩ := hK_big_cpct.exists_bound_of_continuousOn hν_fder_c.continuousOn
  let B1 : ℝ := max M1 1
  let B2 : ℝ := max M2 1
  let Bν : ℝ := max Mν 1
  let Bν1 : ℝ := max Mν1 1
  have hB1_pos : 0 < B1 := by positivity
  have hB2_pos : 0 < B2 := by positivity
  have hBν_pos : 0 < Bν := by positivity
  have hBν1_pos : 0 < Bν1 := by positivity
  have hB1_le : ∀ z ∈ K_big, ‖fderiv ℝ ρ z‖ ≤ B1 := fun z hz => (hM1 z hz).trans (le_max_left _ _)
  have hB2_le : ∀ z ∈ K_big, ‖fderiv ℝ (fderiv ℝ ρ) z‖ ≤ B2 := fun z hz => (hM2' z hz).trans (le_max_left _ _)
  have hBν_le : ∀ z ∈ K_big, ‖ν z‖ ≤ Bν := fun z hz => (hMν z hz).trans (le_max_left _ _)
  have hBν1_le : ∀ z ∈ K_big, ‖fderiv ℝ ν z‖ ≤ Bν1 := fun z hz => (hMν1 z hz).trans (le_max_left _ _)
  have hρ_le_dist : ∀ z ∈ K_in, ρ z ≤ B1 * Metric.infDist z (frontier Ω) := fun z hz => by
    have hzd : Metric.infDist z (frontier Ω) ≤ δ / 2 := hz
    obtain ⟨w, hw, hdw⟩ := hfr_cpct.exists_infDist_eq_dist hfr_ne z
    have hw_big : w ∈ K_big := hK_nbd_sub (by change Metric.infDist w (frontier Ω) ≤ δ; rw [Metric.infDist_zero_of_mem hw]; linarith [hδ_pos])
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := ρ) (s := K_big) (C := B1)
      (fun x _ => hρ_cd.differentiable smTop_ne_zero x) hB1_le (convex_closedBall _ _)
      hw_big (hK_nbd_sub (by change Metric.infDist z (frontier Ω) ≤ δ; linarith [hδ_pos]))
    rw [(hfr_ρ w hw).1, sub_zero, Real.norm_eq_abs] at hmvt
    rw [hdw]; exact (le_abs_self _).trans (by simpa [dist_eq_norm] using hmvt)
  have htaylor_ρ : ∀ {w z : ℂ}, w ∈ K_big → z ∈ K_big →
      |ρ z - ρ w - fderiv ℝ ρ w (z - w)| ≤ B2 * ‖z - w‖ ^ 2 := fun {w z} hw hz => by
    let φ : ℝ → ℝ := fun t => ρ (w + t • (z - w)) - ρ w - t * fderiv ℝ ρ w (z - w)
    have hφ_hd : ∀ t : ℝ, HasDerivAt φ ((fderiv ℝ ρ (w + t • (z - w)) - fderiv ℝ ρ w) (z - w)) t := fun t => by
      have hlin : HasDerivAt (fun t : ℝ => w + t • (z - w)) (z - w) t := by
        simpa using ((hasDerivAt_id t).smul_const (z - w)).const_add w
      have h1d : HasDerivAt (fun t : ℝ => ρ (w + t • (z - w))) (fderiv ℝ ρ (w + t • (z - w)) (z - w)) t :=
        hasDerivAt_line (hρ_cd.differentiable smTop_ne_zero) w (z - w) t
      have h2d : HasDerivAt (fun t : ℝ => ρ (w + t • (z - w)) - ρ w) (fderiv ℝ ρ (w + t • (z - w)) (z - w)) t :=
        h1d.sub_const (ρ w)
      have h3d : HasDerivAt (fun t : ℝ => t * fderiv ℝ ρ w (z - w)) (fderiv ℝ ρ w (z - w)) t := by
        simpa using (hasDerivAt_id t).mul_const (fderiv ℝ ρ w (z - w))
      have hsub : HasDerivAt (fun t : ℝ => (ρ (w + t • (z - w)) - ρ w) - t * fderiv ℝ ρ w (z - w))
          (fderiv ℝ ρ (w + t • (z - w)) (z - w) - fderiv ℝ ρ w (z - w)) t := h2d.sub h3d
      exact hsub
    have hbd_d : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖deriv φ t‖ ≤ B2 * ‖z - w‖ ^ 2 := fun t ht => by
      rw [(hφ_hd t).deriv]
      have hseg : w + t • (z - w) ∈ K_big := by
        rw [show w + t • (z - w) = (1 - t) • w + t • z by simp [sub_smul, smul_sub]; abel]
        exact convex_closedBall _ _ hw hz (by linarith [ht.2]) ht.1 (by ring)
      have hm := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fderiv ℝ ρ) (s := K_big) (C := B2)
        (fun x _ => (hρ_cd.fderiv_right (m := smTop)
          (by change WithTop.some (⊤ : WithTop ℕ) + 1 ≤ WithTop.some (⊤ : WithTop ℕ); rfl)).differentiable smTop_ne_zero x)
        hB2_le (convex_closedBall _ _) hw hseg
      calc ‖(fderiv ℝ ρ (w + t • (z - w)) - fderiv ℝ ρ w) (z - w)‖
          ≤ ‖fderiv ℝ ρ (w + t • (z - w)) - fderiv ℝ ρ w‖ * ‖z - w‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (B2 * ‖t • (z - w)‖) * ‖z - w‖ := by
            simpa [add_sub_cancel_left] using mul_le_mul_of_nonneg_right hm (norm_nonneg _)
        _ ≤ B2 * ‖z - w‖ ^ 2 := by
            rw [norm_smul, Real.norm_of_nonneg ht.1]
            have h1 : t * ‖z - w‖ ≤ ‖z - w‖ := by nlinarith [ht.2, norm_nonneg (z - w)]
            have h2 : B2 * (t * ‖z - w‖) ≤ B2 * ‖z - w‖ := mul_le_mul_of_nonneg_left h1 hB2_pos.le
            calc B2 * (t * ‖z - w‖) * ‖z - w‖
                ≤ B2 * ‖z - w‖ * ‖z - w‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg (z - w))
              _ = B2 * ‖z - w‖ ^ 2 := by ring
    simpa [φ, Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le (f := φ) (s := Set.Icc (0 : ℝ) 1)
      (C := B2 * ‖z - w‖ ^ 2) (fun t _ => (hφ_hd t).differentiableAt) hbd_d (convex_Icc 0 1)
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  -- Lower bound `(√g₀ / 2) * infDist z (frontier Ω) ≤ ρ z` for `z ∈ closure Ω` with `infDist ≤ δ₂`
  let δ₂ : ℝ := min (δ / 4) (Real.sqrt g₀ / (2 * B2))
  have hδ₂_pos : 0 < δ₂ := by positivity
  have hρ_lb_d : ∀ z ∈ closure Ω, Metric.infDist z (frontier Ω) ≤ δ₂ →
      (Real.sqrt g₀ / 2) * Metric.infDist z (frontier Ω) ≤ ρ z := fun z hz hdz => by
    obtain ⟨w, hw, hdw⟩ := hfr_cpct.exists_infDist_eq_dist hfr_ne z
    have hw_big : w ∈ K_big := hK_nbd_sub (by
      change Metric.infDist w (frontier Ω) ≤ δ; rw [Metric.infDist_zero_of_mem hw]; linarith only [hδ_pos])
    have hρz_nn : 0 ≤ ρ z := by
      by_cases hzΩ : z ∈ Ω
      · have hδ₂_le : δ₂ ≤ δ / 4 := min_le_left _ _
        have hδ_le : δ ≤ δ₀ / 2 := min_le_left _ _
        exact ((hiff z (by linarith only [hdz, hδ₂_le, hδ_le, hδ_pos])).mp hzΩ).le
      · rw [(hfr_ρ z ⟨hz, fun hi => hzΩ (interior_subset hi)⟩).1]
    exact collar_rho_lb_step hδ_pos (min_le_left _ _) hg₀_pos hB2_pos hρ_cd hfr_ρ hiff hw hdw
      (hK_g w (by change Metric.infDist w (frontier Ω) ≤ δ; rw [Metric.infDist_zero_of_mem hw]; linarith only [hδ_pos]))
      hρz_nn ((show ‖z - w‖ ≤ δ₂ from by rw [← dist_eq_norm, ← hdw]; exact hdz).trans (min_le_right _ _))
      (htaylor_ρ hw_big (hcl_sub hz))
  -- Lower bound on `ρ` on `K_mid := {z ∈ closure Ω | δ₂ ≤ infDist ≤ δ}`
  let K_mid : Set ℂ := {z ∈ closure Ω | δ₂ ≤ Metric.infDist z (frontier Ω) ∧ Metric.infDist z (frontier Ω) ≤ δ}
  have hK_mid_cpct : IsCompact K_mid := hΩ.2.2.1.of_isClosed_subset
    (isClosed_closure.inter ((isClosed_le continuous_const (Metric.continuous_infDist_pt _)).inter
      (isClosed_le (Metric.continuous_infDist_pt _) continuous_const))) fun _ hz => hz.1
  obtain ⟨ρ_mid, hρ_mid_pos, hρ_mid⟩ : ∃ ρ_mid > 0, ∀ z ∈ K_mid, ρ_mid ≤ ρ z := by
    by_cases hne : K_mid.Nonempty
    · obtain ⟨z₀, hz₀, hmin⟩ := hK_mid_cpct.exists_isMinOn hne hρ_cd.continuous.continuousOn
      have hnfr : z₀ ∉ frontier Ω := fun h => by
        have := hz₀.2.1; rw [Metric.infDist_zero_of_mem h] at this; linarith only [this, hδ₂_pos]
      have hzΩ : z₀ ∈ Ω := hΩ.1.interior_eq ▸ (closure_eq_interior_union_frontier (s := Ω) ▸ hz₀.1).resolve_right hnfr
      have hz_hi : Metric.infDist z₀ (frontier Ω) ≤ δ := hz₀.2.2
      exact ⟨ρ z₀, (hiff z₀ (by have : δ ≤ δ₀ / 2 := min_le_left _ _; linarith only [hz_hi, this, hδ_pos])).mp hzΩ, fun z hz => hmin hz⟩
    · exact ⟨1, one_pos, fun z hz => False.elim (hne ⟨z, hz⟩)⟩
  -- Global smooth `Ψ η z = z + (η * g(ρ z / η) - ρ z) • ν z`
  let Ψ : ℝ → ℂ → ℂ := fun η z => z + (η * g (ρ z / η) - ρ z) • ν z
  let c_s : ℝ := 1 / (2 * B1)
  let C_s : ℝ := 6 / Real.sqrt g₀
  let C_col' : ℝ := C_s + 3 * Bν + 1
  let C_Ψ : ℝ := 1 + (M_h + 1) * B1 * Bν + 3 * Bν1
  let r_cov : ℝ := min (δ / 8) (1 / (16 * (M_h + 1) * Bν * B2 + 1))
  have hr_cov_pos : 0 < r_cov := by positivity
  let K_qr : Set ℂ := {z ∈ closure Ω | Metric.infDist z (frontier Ω) ≤ δ / 4}
  have hK_qr_cpct : IsCompact K_qr := hΩ.2.2.1.of_isClosed_subset
    (isClosed_closure.inter (isClosed_le (Metric.continuous_infDist_pt _) continuous_const)) fun _ hz => hz.1
  obtain ⟨T_cov, hT_sub, hT_cov⟩ := hK_qr_cpct.elim_nhds_subcover (fun z => Metric.ball z r_cov)
    (fun z _ => Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_cov_pos))
  let C_col : ℝ := 4 * (T_cov.card : ℝ) + 1
  obtain ⟨η₀, hη₀_pos, hη_ρ, hη_Cs, hη_B1, hη_Bν, hη_tay, hη_det, hη_inj, hη_1⟩ :=
    exists_collar_eta hρ_mid_pos hδ₂_pos hδ_pos hB1_pos hBν_pos hB2_pos hMh_ge hBν1_pos
      (div_pos (show (0 : ℝ) < 6 by norm_num) (Real.sqrt_pos.mpr hg₀_pos))
  have hΨ_fderiv : ∀ η, 0 < η → ∀ z,
      HasFDerivAt (Ψ η)
        (ContinuousLinearMap.id ℝ ℂ +
          ((η * g (ρ z / η) - ρ z) • fderiv ℝ ν z +
            ((deriv g (ρ z / η) - 1) • fderiv ℝ ρ z).smulRight (ν z))) z := fun η hη_pos z => by
    have h1d : HasFDerivAt (fun w => ρ w / η) ((η⁻¹ : ℝ) • fderiv ℝ ρ z) z := by
      simpa [div_eq_inv_mul] using (hρ_cd.differentiable smTop_ne_zero z).hasFDerivAt.const_mul η⁻¹
    have h2d := ((hg_cd.differentiable smTop_ne_zero (ρ z / η)).hasDerivAt.comp_hasFDerivAt z h1d).const_mul η
    have hφd : HasFDerivAt (fun w => η * g (ρ w / η) - ρ w) ((deriv g (ρ z / η) - 1) • fderiv ℝ ρ z) z := by
      have hsub := h2d.sub (hρ_cd.differentiable smTop_ne_zero z).hasFDerivAt
      have heqL : η • deriv g (ρ z / η) • (η⁻¹ : ℝ) • fderiv ℝ ρ z - fderiv ℝ ρ z =
          (deriv g (ρ z / η) - 1) • fderiv ℝ ρ z := by
        ext v; simp [smul_eq_mul]; field_simp [hη_pos.ne']
      exact heqL ▸ hsub
    exact (hasFDerivAt_id z).add (hφd.smul (hν_cd.differentiable smTop_ne_zero z).hasFDerivAt)
  have hρ_nn_cl : ∀ z ∈ closure Ω, Metric.infDist z (frontier Ω) ≤ δ → 0 ≤ ρ z := fun z hz hdz => by
    by_cases hzΩ : z ∈ Ω
    · exact ((hiff z (by dsimp [δ] at hdz; linarith [min_le_left (δ₀ / 2) (δ₁ / 2)])).mp hzΩ).le
    · rw [(hfr_ρ z ⟨hz, fun hi => hzΩ (interior_subset hi)⟩).1]
  have hs_bd : ∀ η, 0 < η → ∀ z ∈ closure Ω, Metric.infDist z (frontier Ω) ≤ δ →
      |η * g (ρ z / η) - ρ z| ≤ 3 * η := fun η hη_pos z hz hdz => by
    by_cases hρ3 : 3 * η ≤ ρ z
    · rw [hg_right (ρ z / η) (by rw [le_div_iff₀ hη_pos]; linarith), mul_div_cancel₀ _ hη_pos.ne', sub_self, abs_zero]; linarith
    · have hnn := hρ_nn_cl z hz hdz
      rw [show η * g (ρ z / η) - ρ z = η * (g (ρ z / η) - ρ z / η) by field_simp [hη_pos.ne'], abs_mul, abs_of_pos hη_pos]
      nlinarith [hg_sub_bd (ρ z / η) (div_nonneg hnn hη_pos.le) (by rw [div_le_iff₀ hη_pos]; linarith)]
  have hΨ_fix_far : ∀ η, 0 < η → η < η₀ → ∀ z ∈ closure Ω,
      δ₂ ≤ Metric.infDist z (frontier Ω) → Ψ η z = z := fun η hη_pos hη_lt z hz hdz => by
    dsimp [Ψ]
    by_cases hle : Metric.infDist z (frontier Ω) ≤ δ
    · have hρ3 : 3 * η ≤ ρ z := by linarith [hρ_mid z ⟨hz, hdz, hle⟩, hη_ρ η hη_lt]
      rw [hg_right (ρ z / η) (by rw [le_div_iff₀ hη_pos]; linarith), mul_div_cancel₀ _ hη_pos.ne', sub_self]
      simp
    · rw [hν_zero_out z (le_of_not_ge hle)]
      simp
  have hcs_pos : 0 < c_s := div_pos one_pos (mul_pos (by norm_num) hB1_pos)
  have hCs_pos : 0 < C_s := div_pos (by norm_num) (Real.sqrt_pos.mpr hg₀_pos)
  have hCcol_pos : 0 < C_col := by dsimp [C_col]; linarith [Nat.cast_nonneg (α := ℝ) T_cov.card]
  have hCcol'_pos : 0 < C_col' := by dsimp [C_col']; linarith
  have hCΨ_pos : 0 < C_Ψ := by
    dsimp [C_Ψ]
    have h1 : 0 ≤ (M_h + 1) * B1 * Bν := by positivity
    have h2 : 0 ≤ 3 * Bν1 := by positivity
    linarith only [h1, h2]
  refine ⟨η₀, c_s, C_s, C_col, C_col', C_Ψ, Ψ,
    hη₀_pos, hcs_pos, hCs_pos, hCcol_pos, hCcol'_pos, hCΨ_pos,
    ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. `ContDiff ℝ smTop (Ψ η)`
    intro η _ _
    exact contDiff_id.add (((contDiff_const.mul (hg_cd.comp (hρ_cd.div_const η))).sub hρ_cd).smul hν_cd)
  · -- 2. `Ψ η z ∈ Ω ∧ c_s * η ≤ infDist (Ψ η z) (frontier Ω)` for `z ∈ closure Ω`
    intro η hη_pos hη_lt z hz
    by_cases h1 : Metric.infDist z (frontier Ω) < δ / 4
    · by_cases hρ3 : 3 * η ≤ ρ z
      · have hfix : Ψ η z = z := by
          dsimp [Ψ]; rw [hg_right (ρ z / η) (by rw [le_div_iff₀ hη_pos]; linarith only [hρ3]),
            mul_div_cancel₀ _ hη_pos.ne', sub_self]; simp
        rw [hfix]
        refine ⟨(hiff z (by dsimp [δ] at h1; linarith only [h1, hδ_pos, min_le_left (δ₀ / 2) (δ₁ / 2)])).mpr (by linarith only [hρ3, hη_pos]), ?_⟩
        have hle := hρ_le_dist z (by change Metric.infDist z (frontier Ω) ≤ δ / 2; linarith only [h1, hδ_pos])
        dsimp [c_s]; rw [show 1 / (2 * B1) * η = (η / 2) / B1 by ring, div_le_iff₀ hB1_pos]
        linarith only [hle, hρ3, hη_pos]
      · exact collar_push_in_step hδ_pos (min_le_left _ _) hB1_pos (le_max_right M1 1) hB2_pos hBν_pos
          hη_pos (hη_B1 η hη_lt) (hη_Bν η hη_lt) (hη_tay η hη_lt) hiff
          (fun w hw => hρ_le_dist w hw)
          (hρ_grad_ν z (by change Metric.infDist z (frontier Ω) ≤ δ / 2; linarith only [h1, hδ_pos]))
          (hBν_le z (hcl_sub hz))
          (fun w hw => htaylor_ρ (hcl_sub hz) (hK_nbd_sub hw))
          hg_ge1
          (hρ_nn_cl z hz (by linarith only [h1, hδ_pos]))
          (hs_bd η hη_pos z hz (by linarith only [h1, hδ_pos]))
          h1.le
    · rw [hΨ_fix_far η hη_pos hη_lt z hz (by have hle : δ₂ ≤ δ / 4 := min_le_left _ _; linarith only [h1, hle])]
      have hnfr : z ∉ frontier Ω := fun h => by
        rw [Metric.infDist_zero_of_mem h] at h1; linarith only [h1, hδ_pos]
      have hzΩ : z ∈ Ω := hΩ.1.interior_eq ▸ (closure_eq_interior_union_frontier (s := Ω) ▸ hz).resolve_right hnfr
      have h1' : η ≤ δ / 16 := (hη_B1 η hη_lt).le.trans
        (div_le_div_of_nonneg_left hδ_pos.le (by norm_num) (by linarith only [le_max_right M1 1]))
      have h2' : c_s ≤ 1 / 2 := by
        dsimp [c_s]; rw [one_div_le_one_div (mul_pos (by norm_num) hB1_pos) (by norm_num)]
        linarith only [le_max_right M1 1]
      exact ⟨hzΩ, by nlinarith only [h1', h2', h1, hη_pos, hδ_pos]⟩
  · -- 3. `Ψ η z = z` when `C_s * η ≤ infDist z (frontier Ω)`
    intro η hη_pos hη_lt z hz hdist
    by_cases h1 : Metric.infDist z (frontier Ω) ≤ δ₂
    · have hl := hρ_lb_d z (subset_closure hz) h1
      have h3 : 3 * η ≤ (Real.sqrt g₀ / 2) * (C_s * η) := by
        dsimp [C_s]; field_simp [(Real.sqrt_pos.mpr hg₀_pos).ne']; linarith only [hη_pos]
      have hρ3 : 3 * η ≤ ρ z := by nlinarith only [hl, h3, hdist, Real.sqrt_pos.mpr hg₀_pos]
      dsimp [Ψ]; rw [hg_right (ρ z / η) (by rw [le_div_iff₀ hη_pos]; linarith only [hρ3]),
        mul_div_cancel₀ _ hη_pos.ne', sub_self]; simp
    · exact hΨ_fix_far η hη_pos hη_lt z (subset_closure hz) (le_of_not_ge h1)
  · -- 4. Uniform derivative bound `‖fderiv ℝ (Ψ η) z‖ ≤ C_Ψ`
    intro η hη_pos hη_lt z hz
    by_cases h1 : Metric.infDist z (frontier Ω) ≤ δ / 4
    · exact collar_deriv_bound hB1_pos hBν_pos hBν1_pos hMh_ge hη_pos (hη_1 η hη_lt).le hg_deriv
        (hΨ_fderiv η hη_pos z) (hs_bd η hη_pos z hz (by linarith only [h1, hδ_pos]))
        (hB1_le z (hcl_sub hz)) (hBν_le z (hcl_sub hz)) (hBν1_le z (hcl_sub hz))
    · have hdist_gt : δ / 4 < Metric.infDist z (frontier Ω) := lt_of_not_ge h1
      have hzΩ : z ∈ Ω := by
        have hnfr : z ∉ frontier Ω := fun h => by rw [Metric.infDist_zero_of_mem h] at hdist_gt; linarith only [hdist_gt, hδ_pos]
        exact hΩ.1.interior_eq ▸ (closure_eq_interior_union_frontier (s := Ω) ▸ hz).resolve_right hnfr
      have hδ₂_le : δ₂ ≤ δ / 4 := min_le_left _ _
      have hev : Ψ η =ᶠ[nhds z] id :=
        Filter.eventually_of_mem ((hΩ.1.inter (isOpen_lt continuous_const (Metric.continuous_infDist_pt _))).mem_nhds ⟨hzΩ, hdist_gt⟩)
          fun w hw => hΨ_fix_far η hη_pos hη_lt w (subset_closure hw.1) (by
            have hw2 : δ / 4 < Metric.infDist w (frontier Ω) := hw.2
            linarith only [hw2, hδ₂_le])
      rw [hev.fderiv_eq, fderiv_id]
      exact ContinuousLinearMap.norm_id_le.trans (by
        dsimp [C_Ψ]
        have h1' : 0 ≤ (M_h + 1) * B1 * Bν := by positivity
        linarith only [h1', hBν1_pos])
  · -- 5. Uniform collar `lintegral` change-of-variables bound!
    intro η hη_pos hη_lt F
    let S_dom : Set ℂ := {z ∈ Ω | Metric.infDist z (frontier Ω) < C_s * η}
    let S_rng : Set ℂ := {z ∈ Ω | c_s * η ≤ Metric.infDist z (frontier Ω) ∧
      Metric.infDist z (frontier Ω) < C_col' * η}
    have hS_m : MeasurableSet S_dom :=
      hΩ.1.measurableSet.inter (isOpen_lt (Metric.continuous_infDist_pt _) continuous_const).measurableSet
    have hS_sub_Kqr : S_dom ⊆ K_qr := fun z hz =>
      ⟨subset_closure hz.1, hz.2.le.trans ((hη_Cs η hη_pos hη_lt).le.trans (min_le_left _ _))⟩
    have hmaps : ∀ z ∈ S_dom, Ψ η z ∈ S_rng := fun z hz => by
      have hz_cl := subset_closure hz.1
      have hz_d : Metric.infDist z (frontier Ω) ≤ δ / 4 := (hS_sub_Kqr hz).2
      have hpush := collar_push_in_step hδ_pos (min_le_left _ _) hB1_pos (le_max_right M1 1) hB2_pos hBν_pos
        hη_pos (hη_B1 η hη_lt) (hη_Bν η hη_lt) (hη_tay η hη_lt) hiff
        (fun w hw => hρ_le_dist w hw)
        (hρ_grad_ν z (by change Metric.infDist z (frontier Ω) ≤ δ / 2; linarith only [hz_d, hδ_pos]))
        (hBν_le z (hcl_sub hz_cl))
        (fun w hw => htaylor_ρ (hcl_sub hz_cl) (hK_nbd_sub hw))
        hg_ge1
        (hρ_nn_cl z hz_cl (by linarith only [hz_d, hδ_pos]))
        (hs_bd η hη_pos z hz_cl (by linarith only [hz_d, hδ_pos]))
        hz_d
      have hψ_Ω : Ψ η z ∈ Ω := hpush.1
      have hψ_lo : c_s * η ≤ Metric.infDist (Ψ η z) (frontier Ω) := hpush.2
      have hψ_hi : Metric.infDist (Ψ η z) (frontier Ω) < C_col' * η := by
        have hsb := hs_bd η hη_pos z hz_cl (by linarith)
        have hl := (Metric.lipschitz_infDist_pt (frontier Ω)).dist_le_mul (Ψ η z) z
        simp only [NNReal.coe_one, one_mul, dist_eq_norm, show Ψ η z - z = (η * g (ρ z / η) - ρ z) • ν z by dsimp [Ψ]; ring,
          norm_smul, Real.norm_eq_abs] at hl
        have hnu := mul_le_mul hsb (hBν_le z (hcl_sub hz_cl)) (norm_nonneg _) (mul_nonneg (by norm_num) hη_pos.le)
        rw [show C_col' * η = C_s * η + 3 * η * Bν + η by dsimp [C_col']; ring]
        linarith only [hz.2, hnu, (abs_le.mp hl).2, hη_pos]
      exact ⟨hψ_Ω, hψ_lo, hψ_hi⟩
    have hdet_ge : ∀ z ∈ S_dom, (1 / 4 : ℝ) ≤ |(fderiv ℝ (Ψ η) z).det| := fun z hz => by
      have hz_cl := subset_closure hz.1
      have hz_d : Metric.infDist z (frontier Ω) ≤ δ / 4 := (hS_sub_Kqr hz).2
      have hz_in : z ∈ K_in := by change Metric.infDist z (frontier Ω) ≤ δ / 2; linarith only [hz_d, hδ_pos]
      have hν_sm : ν z = (dx ρ z ^ 2 + dy ρ z ^ 2)⁻¹ • (⟨dx ρ z, dy ρ z⟩ : ℂ) := by
        rw [hν_eq z hz_in]; simp [Complex.real_smul, gnormSq]
      exact collar_det_ge hρ_cd hMh_ge hBν1_pos hη_pos
        (lt_trans hg₀_pos (hK_g z (by change Metric.infDist z (frontier Ω) ≤ δ; linarith only [hz_d, hδ_pos])))
        hν_sm hg_deriv (hΨ_fderiv η hη_pos z)
        (hs_bd η hη_pos z hz_cl (by linarith only [hz_d, hδ_pos]))
        (hBν1_le z (hcl_sub hz_cl)) (hη_det η hη_lt)
    have hball_inj : ∀ p ∈ T_cov, Set.InjOn (Ψ η) (S_dom ∩ Metric.ball p r_cov) := fun p _ z₁ hz₁ z₂ hz₂ heq => by
      have hz₁_cl := subset_closure hz₁.1.1
      have hz₂_cl := subset_closure hz₂.1.1
      have hz₁_d : Metric.infDist z₁ (frontier Ω) ≤ δ / 4 := (hS_sub_Kqr hz₁.1).2
      have hz₂_d : Metric.infDist z₂ (frontier Ω) ≤ δ / 4 := (hS_sub_Kqr hz₂.1).2
      have hz₁_in : z₁ ∈ K_in := by change Metric.infDist z₁ (frontier Ω) ≤ δ / 2; linarith only [hz₁_d, hδ_pos]
      have hdist_12 : ‖z₂ - z₁‖ ≤ 2 * r_cov := by
        have d1 : dist z₁ p < r_cov := hz₁.2
        have d2 : dist z₂ p < r_cov := hz₂.2
        rw [← dist_eq_norm]; exact (dist_triangle_right z₂ z₁ p).trans (by linarith only [d1, d2])
      have hν_mvt : ‖ν z₂ - ν z₁‖ ≤ Bν1 * ‖z₂ - z₁‖ :=
        Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := ν) (s := K_big) (C := Bν1)
          (fun x _ => hν_cd.differentiable smTop_ne_zero x) hBν1_le (convex_closedBall _ _)
          (hcl_sub hz₁_cl) (hcl_sub hz₂_cl)
      exact collar_ball_inj_step hB1_pos hB2_pos hBν_pos hBν1_pos hMh_ge hη_pos hρ_cd hg_cd hg_deriv
        (hρ_grad_ν z₁ hz₁_in) (hB1_le z₁ (hcl_sub hz₁_cl)) (hBν_le z₁ (hcl_sub hz₁_cl)) hν_mvt
        (htaylor_ρ (hcl_sub hz₁_cl) (hcl_sub hz₂_cl))
        (hs_bd η hη_pos z₂ hz₂_cl (by linarith only [hz₂_d, hδ_pos])) hdist_12 (min_le_right _ _)
        (hη_inj η hη_lt) heq
    have hcov_S : S_dom ⊆ ⋃ p ∈ T_cov, (S_dom ∩ Metric.ball p r_cov) := fun z hz => by
      obtain ⟨p, hpT, hzp⟩ := Set.mem_iUnion₂.mp (hT_cov (hS_sub_Kqr hz))
      exact Set.mem_iUnion₂.mpr ⟨p, hpT, hz, hzp⟩
    have hball_bd : ∀ p ∈ T_cov,
        ∫⁻ z in S_dom ∩ Metric.ball p r_cov, F (Ψ η z) ≤
          ENNReal.ofReal 4 * ∫⁻ z in S_rng, F z := fun p hp => by
      have hm_p : MeasurableSet (S_dom ∩ Metric.ball p r_cov) := hS_m.inter Metric.isOpen_ball.measurableSet
      have hfderiv_p : ∀ z ∈ S_dom ∩ Metric.ball p r_cov,
          HasFDerivWithinAt (Ψ η) (fderiv ℝ (Ψ η) z) (S_dom ∩ Metric.ball p r_cov) z := fun z _ =>
        ((hΨ_fderiv η hη_pos z).fderiv ▸ hΨ_fderiv η hη_pos z).hasFDerivWithinAt
      have hcov_eq := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hm_p hfderiv_p (hball_inj p hp) F
      have himg_sub : Ψ η '' (S_dom ∩ Metric.ball p r_cov) ⊆ S_rng := by
        rintro _ ⟨z, hz, rfl⟩; exact hmaps z hz.1
      calc ∫⁻ z in S_dom ∩ Metric.ball p r_cov, F (Ψ η z)
          = ∫⁻ z in S_dom ∩ Metric.ball p r_cov, 1 * F (Ψ η z) := by simp
        _ ≤ ∫⁻ z in S_dom ∩ Metric.ball p r_cov, ENNReal.ofReal 4 * (ENNReal.ofReal |(fderiv ℝ (Ψ η) z).det| * F (Ψ η z)) :=
            setLIntegral_mono' hm_p fun z hz => by
              rw [← mul_assoc]
              have h1 : (1 : ENNReal) ≤ ENNReal.ofReal 4 * ENNReal.ofReal |(fderiv ℝ (Ψ η) z).det| := by
                rw [← ENNReal.ofReal_mul (by norm_num)]
                simpa using ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ 4 * |(fderiv ℝ (Ψ η) z).det| by linarith only [hdet_ge z hz.1])
              exact mul_le_mul_left h1 (F (Ψ η z))
        _ = ENNReal.ofReal 4 * ∫⁻ z in S_dom ∩ Metric.ball p r_cov, ENNReal.ofReal |(fderiv ℝ (Ψ η) z).det| * F (Ψ η z) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal 4 * ∫⁻ w in Ψ η '' (S_dom ∩ Metric.ball p r_cov), F w := by rw [hcov_eq]
        _ ≤ ENNReal.ofReal 4 * ∫⁻ w in S_rng, F w := mul_le_mul_right (lintegral_mono_set himg_sub) _
    have hbiUnion_le : ∀ (s : Finset ℂ),
        ∫⁻ z in ⋃ p ∈ s, (S_dom ∩ Metric.ball p r_cov), F (Ψ η z) ≤
          ∑ p ∈ s, ∫⁻ z in S_dom ∩ Metric.ball p r_cov, F (Ψ η z) := fun s => by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a t hat ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert hat]
        exact (lintegral_union_le _ _ _).trans (add_le_add le_rfl ih)
    calc ∫⁻ z in S_dom, F (Ψ η z)
        ≤ ∫⁻ z in ⋃ p ∈ T_cov, (S_dom ∩ Metric.ball p r_cov), F (Ψ η z) := lintegral_mono_set hcov_S
      _ ≤ ∑ p ∈ T_cov, ∫⁻ z in S_dom ∩ Metric.ball p r_cov, F (Ψ η z) := hbiUnion_le T_cov
      _ ≤ ∑ _p ∈ T_cov, ENNReal.ofReal 4 * ∫⁻ z in S_rng, F z := Finset.sum_le_sum hball_bd
      _ = (T_cov.card : ENNReal) * (ENNReal.ofReal 4 * ∫⁻ z in S_rng, F z) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal (4 * (T_cov.card : ℝ)) * ∫⁻ z in S_rng, F z := by
          rw [← mul_assoc, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast, mul_comm (ENNReal.ofReal 4)]
      _ ≤ ENNReal.ofReal C_col * ∫⁻ z in S_rng, F z :=
          mul_le_mul_left (ENNReal.ofReal_le_ofReal (show 4 * (T_cov.card : ℝ) ≤ C_col by dsimp [C_col]; linarith only [])) _

end IntProj
end GeoFreeBdy

import Conjectures.EdgePublic.GeoSmoothSlowFieldLocalEnergyDecay.Collar

noncomputable section
namespace GeoSlowDecay

open MeasureTheory Set Filter Topology Real Complex
open scoped BigOperators Classical

/-! ### Collar integral bounds, radial gauge primitive, and `F(R - 10) ≤ C(s, Hmax) * R^2` -/

/-- Exact integral of `dens s (collarField ...)` over the main collar annulus (where `η₂ = 0`),
    for both inward (`r₀ < r₁ < r`) and outward (`r < r₁ < r₀`) collars and both `c₀ = 0, 1`! -/
lemma collar_main_integral_bound {s Mst : ℝ} (hs : 1 ≤ s)
    (hMst : ∀ (a b q : ℝ), a ≠ b → |deriv (unitRamp a b) q| ≤ Mst / |b - a|) (hMst1 : 1 ≤ Mst)
    {x : ℂ} {r r₀ r₁ : ℝ} {c₀ : ℂ} {W : Field}
    (hr : 1 < r) (hc0 : c₀ = 0 ∨ c₀ = 1)
    (hW1 : ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) W.1 {w | r / 4 < dist w x})
    (hW2 : ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) W.2.1 {w | r / 4 < dist w x})
    (hW3 : ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) W.2.2 {w | r / 4 < dist w x})
    (hbd : ∀ θ : ℝ, ‖W.1 (x + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 ≤ 17)
    (ha_lo : 1 / 16 ≤ |r₁ - r₀|) (ha_hi : |r₁ - r₀| ≤ 1 / 2)
    (hcase : (r / 2 ≤ r₀ ∧ r₀ < r₁ ∧ r₁ < r) ∨ (r < r₁ ∧ r₁ < r₀ ∧ r₀ ≤ r + 1 / 2)) :
    let q_lo := min r₀ r₁
    let q_hi := max r₀ r₁
    let V := collarField x r r₀ r₁ c₀ W
    let E_bdry := ∫ θ in (0 : ℝ)..(2 * Real.pi),
      let zb := x + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
      let aτ := tangA x W zb
      let dθW := deriv (fun φ : ℝ => W.1 (x + (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) θ
      let DτW := (r : ℂ)⁻¹ * dθW - Complex.I * (aτ : ℂ) * W.1 zb
      aτ ^ 2 + ‖DτW‖ ^ 2 + ‖W.1 zb - c₀‖ ^ 2
    (∫ z in Metric.ball x q_hi \ Metric.ball x q_lo, dens s V z) ≤
      (1024 * Mst ^ 2 + 288) * r * E_bdry + (if c₀ = 0 then 256 * Real.pi * s * r else 9 * s * r * E_bdry) := by
  intro q_lo q_hi V E_bdry
  have hr_pos : 0 < r := by linarith
  have hne : r₀ ≠ r₁ := by rcases hcase with ⟨_, h1, _⟩ | ⟨_, h1, _⟩ <;> linarith
  have hql_ge : r / 2 ≤ q_lo := by
    rcases hcase with ⟨h0, h1, _⟩ | ⟨h1, h2, _⟩
    · dsimp [q_lo]; rw [min_eq_left h1.le]; exact h0
    · dsimp [q_lo]; rw [min_eq_right h2.le]; linarith
  have hqh_le : q_hi ≤ 2 * r := by
    rcases hcase with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
    · dsimp [q_hi]; rw [max_eq_right h1.le]; linarith
    · dsimp [q_hi]; rw [max_eq_left h1.le]; linarith
  have hdiff_eq : q_hi - q_lo = |r₁ - r₀| := by
    dsimp [q_hi, q_lo]
    rcases lt_or_gt_of_ne hne with h | h
    · rw [max_eq_right h.le, min_eq_left h.le, abs_of_pos (sub_pos.mpr h)]
    · rw [max_eq_left h.le, min_eq_right h.le, abs_of_neg (sub_neg.mpr h)]; ring
  have hV_cd : ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) V.1 {w | q_lo / 2 < dist w x} ∧
      ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) V.2.1 {w | q_lo / 2 < dist w x} ∧
      ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) V.2.2 {w | q_lo / 2 < dist w x} := by
    have hS_sub : {w : ℂ | q_lo / 2 < dist w x} ⊆ {w : ℂ | r / 4 < dist w x} := fun w hw => by
      change r / 4 < dist w x; change q_lo / 2 < dist w x at hw; linarith
    have hq_pos_lo : 0 < q_lo / 2 := by linarith
    have hR_cd := radialExt_contDiffOn hr_pos (by linarith : 0 < r / 4) hW1 hW2 hW3 (by linarith)
    have hq_cd := norm_sub_contDiffOn x hq_pos_lo
    have hη₁ := (unitRamp_contDiff hne).comp_contDiffOn hq_cd
    have hη₂ := (unitRamp_contDiff (by rcases hcase with ⟨_, _, h2⟩ | ⟨h1, _, _⟩ <;> linarith : r₁ ≠ r)).comp_contDiffOn hq_cd
    have hgt_half : ∀ w ∈ {w : ℂ | q_lo / 2 < dist w x}, 1 / 2 < dist w x → True := fun _ _ _ => trivial
    rcases hcase with ⟨h0, h1, h2⟩ | ⟨h1, h2, h3⟩
    · have hokV := collarField_okS_inward (x := x) (r := r) (r₀ := r₀) (r₁ := r₁) (t := max (1 / 2) (r / 4))
        (c₀ := c₀) (W := W) (le_max_left _ _) (max_lt (by linarith) (by linarith)) h1 h2
        (hW1.mono fun w hw => lt_of_le_of_lt (le_max_right (1 / 2) (r / 4)) hw)
        (hW2.mono fun w hw => lt_of_le_of_lt (le_max_right (1 / 2) (r / 4)) hw)
        (hW3.mono fun w hw => lt_of_le_of_lt (le_max_right (1 / 2) (r / 4)) hw)
      exact ⟨hokV.1.contDiffOn, hokV.2.1.contDiffOn, hokV.2.2.contDiffOn⟩
    · have hokV := collarField_okS_outward (x := x) (r := r) (r₀ := r₀) (r₁ := r₁) (t := max (1 / 2) (r / 4))
        (c₀ := c₀) (W := W) (le_max_left _ _) (max_lt (by linarith) (by linarith)) h1 h2
        (hW1.mono fun w hw => lt_of_le_of_lt (le_max_right (1 / 2) (r / 4)) hw)
        (hW2.mono fun w hw => lt_of_le_of_lt (le_max_right (1 / 2) (r / 4)) hw)
        (hW3.mono fun w hw => lt_of_le_of_lt (le_max_right (1 / 2) (r / 4)) hw)
      exact ⟨hokV.1.mono fun w hw => by
              change max (1 / 2) (r / 4) < dist w x; change q_lo / 2 < dist w x at hw
              dsimp [q_lo] at hw; rw [min_eq_right h2.le] at hw
              exact max_lt (by linarith) (by linarith),
             hokV.2.1.mono fun w hw => by
              change max (1 / 2) (r / 4) < dist w x; change q_lo / 2 < dist w x at hw
              dsimp [q_lo] at hw; rw [min_eq_right h2.le] at hw
              exact max_lt (by linarith) (by linarith),
             hokV.2.2.mono fun w hw => by
              change max (1 / 2) (r / 4) < dist w x; change q_lo / 2 < dist w x at hw
              dsimp [q_lo] at hw; rw [min_eq_right h2.le] at hw
              exact max_lt (by linarith) (by linarith)⟩
  -- Continuity of `dens s V` on the open set `{w | q_lo / 2 < dist w x}` (contains `closedBall x q_hi \ ball x q_lo`)!
  let S : Set ℂ := {w | q_lo / 2 < dist w x}
  have hS_open : IsOpen S := isOpen_lt continuous_const (continuous_id.dist continuous_const)
  have hdens_contOn : ContinuousOn (dens s V) S := by
    have hV_cx : ContinuousOn (covX V) S := by
      have heq : EqOn (covX V) (fun w => fderiv ℝ V.1 w 1 - Complex.I * (V.2.1 w : ℂ) * V.1 w) S := fun w hw => by
        unfold covX; have := hasDerivAt_on_open_line hS_open (hV_cd.1.differentiableOn smTop_ne_zero) hw (1 : ℂ)
        simp only [one_mul] at this; rw [this.deriv]
      refine ContinuousOn.congr ?_ heq
      exact (((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.comp_continuousOn
        ((hV_cd.1.continuousOn_fderiv_of_isOpen hS_open one_le_smTop))).sub
        ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hV_cd.2.1.continuousOn)).mul hV_cd.1.continuousOn))
    have hV_cy : ContinuousOn (covY V) S := by
      have heq : EqOn (covY V) (fun w => fderiv ℝ V.1 w Complex.I - Complex.I * (V.2.2 w : ℂ) * V.1 w) S := fun w hw => by
        unfold covY; rw [(hasDerivAt_on_open_line hS_open (hV_cd.1.differentiableOn smTop_ne_zero) hw Complex.I).deriv]
      refine ContinuousOn.congr ?_ heq
      exact (((ContinuousLinearMap.apply ℝ ℂ Complex.I).continuous.comp_continuousOn
        ((hV_cd.1.continuousOn_fderiv_of_isOpen hS_open one_le_smTop))).sub
        ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hV_cd.2.2.continuousOn)).mul hV_cd.1.continuousOn))
    have hV_B : ContinuousOn (magB V) S := by
      have heq : EqOn (magB V) (fun w => fderiv ℝ V.2.2 w 1 - fderiv ℝ V.2.1 w Complex.I) S := fun w hw => by
        unfold magB dx dy
        have h1 := hasDerivAt_on_open_line hS_open (hV_cd.2.2.differentiableOn smTop_ne_zero) hw (1 : ℂ)
        have h2 := hasDerivAt_on_open_line hS_open (hV_cd.2.1.differentiableOn smTop_ne_zero) hw Complex.I
        simp only [one_mul] at h1; rw [h1.deriv, h2.deriv]
      refine ContinuousOn.congr ?_ heq
      exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).continuous.comp_continuousOn
        (hV_cd.2.2.continuousOn_fderiv_of_isOpen hS_open one_le_smTop)).sub
        ((ContinuousLinearMap.apply ℝ ℝ Complex.I).continuous.comp_continuousOn
        (hV_cd.2.1.continuousOn_fderiv_of_isOpen hS_open one_le_smTop))
    have hV_norm2 : ContinuousOn (fun w => ‖V.1 w‖ ^ 2) S := hV_cd.1.continuousOn.norm.pow 2
    have hpot_c : ContinuousOn (fun w => s * (1 - ‖V.1 w‖ ^ 2) ^ 2 / 4) S :=
      (((continuousOn_const (c := s)).mul (((continuousOn_const (c := (1 : ℝ))).sub hV_norm2).pow 2)).div_const 4)
    exact ((((hV_cx.norm.pow 2).add (hV_cy.norm.pow 2)).add (hV_B.pow 2)).add hpot_c).div_const 2
  -- Rewrite annulus integral in polar coordinates using `polar_integral_eq`!
  let ann : Set ℂ := Metric.ball x q_hi \ Metric.ball x q_lo
  have hsub_S : Metric.closedBall x q_hi \ Metric.ball x q_lo ⊆ S := fun w ⟨_, hw⟩ => by
    change q_lo / 2 < dist w x; have : q_lo ≤ dist w x := by simpa [Metric.mem_ball, not_lt] using hw
    linarith
  have hann_int : Integrable (ann.indicator (fun w => dens s V (w))) := by
    have hcp : IsCompact (Metric.closedBall x q_hi \ Metric.ball x q_lo) :=
      (isCompact_closedBall x q_hi).diff Metric.isOpen_ball
    exact ((hdens_contOn.mono hsub_S).integrableOn_compact hcp |>.mono_set
      (sdiff_subset_sdiff_left Metric.ball_subset_closedBall)).integrable_indicator (measurableSet_ball.diff measurableSet_ball)
  let g_shift : ℂ → ℝ := fun w => ann.indicator (dens s V) (x + w)
  have hshift_eq : (∫ z in ann, dens s V z) = ∫ w : ℂ, g_shift w := by
    rw [← integral_indicator (measurableSet_ball.diff measurableSet_ball),
      ← integral_add_left_eq_self (ann.indicator (dens s V)) x]
  have hgs_int : Integrable g_shift := hann_int.comp_add_left x
  rw [hshift_eq, polar_integral_eq hgs_int]
  -- Pointwise bound on `g_shift (q * exp(i θ))` for `q ∈ Ioo q_lo q_hi`!
  let fn_bd : ℝ → ℝ := fun θ =>
    let zb := x + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    let aτ := tangA x W zb
    let dθW := deriv (fun φ : ℝ => W.1 (x + (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) θ
    let DτW := (r : ℂ)⁻¹ * dθW - Complex.I * (aτ : ℂ) * W.1 zb
    (1024 * Mst ^ 2 + 288) * r * (aτ ^ 2 + ‖DτW‖ ^ 2 + ‖W.1 zb - c₀‖ ^ 2) +
    (if c₀ = 0 then 128 * s * r else 9 * s * r * (aτ ^ 2 + ‖DτW‖ ^ 2 + ‖W.1 zb - c₀‖ ^ 2))
  have hpt_q : ∀ q ∈ Ioo q_lo q_hi, ∀ θ : ℝ,
      q * dens s V (x + (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ≤
      (1024 * Mst ^ 2 + 288) * r * (
        let zb := x + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
        let aτ := tangA x W zb
        let dθW := deriv (fun φ : ℝ => W.1 (x + (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) θ
        let DτW := (r : ℂ)⁻¹ * dθW - Complex.I * (aτ : ℂ) * W.1 zb
        aτ ^ 2 + ‖DτW‖ ^ 2 + ‖W.1 zb - c₀‖ ^ 2) * (1 : ℝ) +
      (if c₀ = 0 then 128 * s * r else 9 * s * r * (
        let zb := x + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
        let aτ := tangA x W zb
        let dθW := deriv (fun φ : ℝ => W.1 (x + (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) θ
        let DτW := (r : ℂ)⁻¹ * dθW - Complex.I * (aτ : ℂ) * W.1 zb
        aτ ^ 2 + ‖DτW‖ ^ 2 + ‖W.1 zb - c₀‖ ^ 2)) := by
    intro q ⟨hql, hqh⟩ θ
    let zb := x + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    have hzb_mem : zb ∈ {w : ℂ | r / 4 < dist w x} := by
      change r / 4 < dist zb x
      rw [dist_eq_norm, show zb - x = (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) by dsimp [zb]; ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
      linarith
    have hSo : IsOpen {w : ℂ | r / 4 < dist w x} := isOpen_lt continuous_const (continuous_id.dist continuous_const)
    have hη₂_0 : ∀ᶠ u : ℝ in nhds q, unitRamp r₁ r u = 0 := by
      rcases hcase with ⟨h0, h1, h2⟩ | ⟨h1, h2, h3⟩
      · have hlt : q < r₁ := by dsimp [q_hi] at hqh; rwa [max_eq_right h1.le] at hqh
        exact Filter.eventually_of_mem (Iio_mem_nhds hlt) fun u hu =>
          unitRamp_eq_zero h2.ne (Or.inl ⟨h2, le_of_lt hu⟩)
      · have hgt : r₁ < q := by dsimp [q_lo] at hql; rwa [min_eq_right h2.le] at hql
        exact Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun u hu =>
          unitRamp_eq_zero h1.ne' (Or.inr ⟨h1, le_of_lt hu⟩)
    obtain ⟨hB, hkin, hp0, hp1⟩ := collar_pointwise_main hs hr (by linarith) hne hη₂_0
      ((hW1.differentiableOn smTop_ne_zero).differentiableAt (hSo.mem_nhds hzb_mem))
      ((hW2.differentiableOn smTop_ne_zero).differentiableAt (hSo.mem_nhds hzb_mem))
      ((hW3.differentiableOn smTop_ne_zero).differentiableAt (hSo.mem_nhds hzb_mem))
      hc0 (hbd θ)
    have hdη : |deriv (unitRamp r₀ r₁) q| ≤ 16 * Mst := by
      have h := hMst r₀ r₁ q hne
      exact h.trans (by
        rw [div_le_iff₀ (by linarith : 0 < |r₁ - r₀|)]
        nlinarith)
    have hdη_sq : deriv (unitRamp r₀ r₁) q ^ 2 ≤ 256 * Mst ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (deriv (unitRamp r₀ r₁) q)]
    have hq_pos : 0 < q := by linarith
    have hq_le : q ≤ 2 * r := by linarith
    have hrq : r / q ≤ 2 := (div_le_iff₀ hq_pos).mpr (by linarith)
    have hB_sq : magB V (x + (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ 2 ≤
        256 * Mst ^ 2 * 4 * (tangA x W zb) ^ 2 := by
      rw [hB]
      have h1 : (r / q) ^ 2 ≤ 4 := by nlinarith only [div_nonneg hr_pos.le hq_pos.le, hrq]
      change (deriv (unitRamp r₀ r₁) q * (r / q) * tangA x W zb) ^ 2 ≤ 256 * Mst ^ 2 * 4 * (tangA x W zb) ^ 2
      have h2 : deriv (unitRamp r₀ r₁) q ^ 2 * (r / q) ^ 2 ≤ 256 * Mst ^ 2 * 4 :=
        mul_le_mul hdη_sq h1 (sq_nonneg _) (by positivity)
      calc (deriv (unitRamp r₀ r₁) q * (r / q) * tangA x W zb) ^ 2
          = (deriv (unitRamp r₀ r₁) q ^ 2 * (r / q) ^ 2) * tangA x W zb ^ 2 := by ring
        _ ≤ (256 * Mst ^ 2 * 4) * tangA x W zb ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    have hdiff_bd : ‖W.1 zb - c₀‖ ^ 2 ≤ 36 := by
      have h1 : ‖W.1 zb‖ ≤ 5 := by nlinarith only [hbd θ, norm_nonneg (W.1 zb)]
      rcases hc0 with rfl | rfl
      · rw [sub_zero]; linarith only [hbd θ]
      · have h2 := norm_sub_le (W.1 zb) 1; rw [norm_one] at h2; nlinarith only [h2, h1, norm_nonneg (W.1 zb - 1)]
    have hq_b : q * (dens s V (x + (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) ≤
        (2 * r) * dens s V (x + (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) :=
      mul_le_mul_of_nonneg_right hq_le (dens_nonneg (by linarith) V _)
    refine hq_b.trans ?_
    unfold dens
    let dθW_v := deriv (fun φ : ℝ => W.1 (x + (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) θ
    let DτW_v := (r : ℂ)⁻¹ * dθW_v - Complex.I * (tangA x W zb : ℂ) * W.1 zb
    have hkin' : ‖covX V (x + (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 +
        ‖covY V (x + (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 ≤
        deriv (unitRamp r₀ r₁) q ^ 2 * ‖W.1 zb - c₀‖ ^ 2 + 8 * ‖DτW_v‖ ^ 2 +
        8 * tangA x W zb ^ 2 * ‖W.1 zb - c₀‖ ^ 2 := hkin
    have hkin_bd : ‖covX V (x + (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 +
        ‖covY V (x + (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 +
        magB V (x + (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ 2 ≤
        (1024 * Mst ^ 2 + 288) * (tangA x W zb ^ 2 + ‖DτW_v‖ ^ 2 + ‖W.1 zb - c₀‖ ^ 2) := by
      have ha1 : deriv (unitRamp r₀ r₁) q ^ 2 * ‖W.1 zb - c₀‖ ^ 2 ≤
          256 * Mst ^ 2 * ‖W.1 zb - c₀‖ ^ 2 := mul_le_mul_of_nonneg_right hdη_sq (sq_nonneg _)
      have ha2 : 8 * tangA x W zb ^ 2 * ‖W.1 zb - c₀‖ ^ 2 ≤ 288 * tangA x W zb ^ 2 := by
        have h := mul_le_mul_of_nonneg_left hdiff_bd (by positivity : 0 ≤ 8 * tangA x W zb ^ 2)
        linarith only [h]
      have hM2 : (1 : ℝ) ≤ Mst ^ 2 := by nlinarith only [hMst1]
      have ha3 : 8 * ‖DτW_v‖ ^ 2 ≤ (1024 * Mst ^ 2 + 288) * ‖DτW_v‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith only [hM2]) (sq_nonneg _)
      have ha4 : 256 * Mst ^ 2 * ‖W.1 zb - c₀‖ ^ 2 ≤ (1024 * Mst ^ 2 + 288) * ‖W.1 zb - c₀‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith only [hM2]) (sq_nonneg _)
      have hB_bd : magB V (x + (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ 2 ≤
          1024 * Mst ^ 2 * tangA x W zb ^ 2 := by linarith only [hB_sq]
      linarith only [hkin', ha1, ha2, ha3, ha4, hB_bd, sq_nonneg (tangA x W zb), sq_nonneg ‖DτW_v‖,
        sq_nonneg ‖W.1 zb - c₀‖, hM2]
    have hpot_bd : s * (1 - ‖V.1 (x + (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2) ^ 2 / 4 ≤
        (if c₀ = 0 then 128 * s else 9 * s * (tangA x W zb ^ 2 + ‖DτW_v‖ ^ 2 + ‖W.1 zb - c₀‖ ^ 2)) := by
      rcases hc0 with rfl | rfl
      · rw [ite_eq_left rfl]; have hp := hp0 rfl; nlinarith only [hs, hp]
      · rw [ite_eq_right one_ne_zero]; have hp := hp1 rfl
        nlinarith only [hs, hp, sq_nonneg (tangA x W zb), sq_nonneg ‖DτW_v‖, sq_nonneg ‖W.1 zb - 1‖]
    change 2 * r * ((‖covX V (x + (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 +
        ‖covY V (x + (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 +
        magB V (x + (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ 2 +
        s * (1 - ‖V.1 (x + (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2) ^ 2 / 4) / 2) ≤
      (1024 * Mst ^ 2 + 288) * r * (tangA x W zb ^ 2 + ‖DτW_v‖ ^ 2 + ‖W.1 zb - c₀‖ ^ 2) * 1 +
      (if c₀ = 0 then 128 * s * r else 9 * s * r * (tangA x W zb ^ 2 + ‖DτW_v‖ ^ 2 + ‖W.1 zb - c₀‖ ^ 2))
    rcases hc0 with rfl | rfl
    · rw [ite_eq_left rfl] at hpot_bd ⊢
      nlinarith only [hr_pos, hkin_bd, hpot_bd]
    · rw [ite_eq_right one_ne_zero] at hpot_bd ⊢
      nlinarith only [hr_pos, hkin_bd, hpot_bd]
  -- Integrate `hpt_q` over `q ∈ Ioo q_lo q_hi` (length `≤ 1/2`!) and `θ ∈ [0, 2π]`!
  have hsplit : (∫ q in Ioi (0 : ℝ), q * ∫ θ in (0 : ℝ)..(2 * Real.pi), g_shift ((q : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) =
      ∫ q in Ioo q_lo q_hi, q * ∫ θ in (0 : ℝ)..(2 * Real.pi), dens s V (x + (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) := by
    rw [← MeasureTheory.integral_Ico_eq_integral_Ioo, ← integral_indicator measurableSet_Ico, ← integral_indicator measurableSet_Ioi]
    congr 1; funext q
    by_cases hq : q ∈ Ico q_lo q_hi
    · rw [Set.indicator_of_mem hq, Set.indicator_of_mem (show 0 < q by linarith [hq.1, hql_ge, hr_pos])]
      congr 1; refine intervalIntegral.integral_congr fun θ _ => ?_
      have hm : x + (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∈ ann := by
        refine ⟨?_, ?_⟩ <;> simp only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg (by linarith [hq.1, hql_ge] : 0 ≤ q), mul_comm Complex.I,
          Complex.norm_exp_ofReal_mul_I, mul_one, not_lt]
        · exact hq.2
        · exact hq.1
      exact Set.indicator_of_mem hm _
    · rw [Set.indicator_of_notMem hq]
      by_cases hpos : 0 < q
      · rw [Set.indicator_of_mem hpos]
        have hnot : ∀ θ : ℝ, x + (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∉ ann := fun θ ⟨h1, h2⟩ => by
          have hnm : dist (x + (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) x = q := by
            rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg hpos.le, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
          rw [Metric.mem_ball, hnm] at h1 h2
          exact hq ⟨not_lt.mp h2, h1⟩
        have : ∀ θ : ℝ, g_shift ((q : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) = 0 := fun θ =>
          Set.indicator_of_notMem (hnot θ) _
        simp [this]
      · rw [Set.indicator_of_notMem hpos]
  rw [hsplit]
  have hE_cont : Continuous (fun θ : ℝ =>
      let zb := x + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
      let aτ := tangA x W zb
      let dθW := deriv (fun φ : ℝ => W.1 (x + (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) θ
      let DτW := (r : ℂ)⁻¹ * dθW - Complex.I * (aτ : ℂ) * W.1 zb
      aτ ^ 2 + ‖DτW‖ ^ 2 + ‖W.1 zb - c₀‖ ^ 2) := by
    let pr : ℝ → ℂ := fun θ => x + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    have hpr_cd : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) pr :=
      contDiff_const.add (contDiff_const.mul ((Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)).of_le le_top))
    have hpr_mem : ∀ θ, pr θ ∈ {w : ℂ | r / 4 < dist w x} := fun θ => by
      change r / 4 < dist (pr θ) x; rw [dist_eq_norm, show pr θ - x = (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) by dsimp [pr]; ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]; linarith
    have hSo : IsOpen {w : ℂ | r / 4 < dist w x} := isOpen_lt continuous_const (continuous_id.dist continuous_const)
    have hW1_pr : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (fun θ => W.1 (pr θ)) :=
      contDiff_iff_contDiffAt.mpr fun θ => (hW1.contDiffAt (hSo.mem_nhds (hpr_mem θ))).comp θ hpr_cd.contDiffAt
    have hW2_pr : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (fun θ => W.2.1 (pr θ)) :=
      contDiff_iff_contDiffAt.mpr fun θ => (hW2.contDiffAt (hSo.mem_nhds (hpr_mem θ))).comp θ hpr_cd.contDiffAt
    have hW3_pr : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (fun θ => W.2.2 (pr θ)) :=
      contDiff_iff_contDiffAt.mpr fun θ => (hW3.contDiffAt (hSo.mem_nhds (hpr_mem θ))).comp θ hpr_cd.contDiffAt
    have haτ_c : Continuous (fun θ => tangA x W (pr θ)) := by
      have heq : (fun θ => tangA x W (pr θ)) = fun θ => (-W.2.1 (pr θ) * (r * Real.sin θ) + W.2.2 (pr θ) * (r * Real.cos θ)) / r :=
        funext fun θ => by
          unfold tangA
          have hsub : pr θ - x = (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by dsimp [pr]; ring
          rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, mul_comm Complex.I,
            Complex.norm_exp_ofReal_mul_I, mul_one, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im]
          simp only [zero_mul, sub_zero, add_zero, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      rw [heq]; exact ((hW2_pr.continuous.neg.mul (continuous_const.mul Real.continuous_sin)).add
        (hW3_pr.continuous.mul (continuous_const.mul Real.continuous_cos))).div_const r
    have hdθ_c : Continuous (deriv (fun φ => W.1 (pr φ))) := hW1_pr.continuous_deriv one_le_smTop
    have hDτ_c : Continuous (fun θ => (r : ℂ)⁻¹ * deriv (fun φ => W.1 (pr φ)) θ - Complex.I * (tangA x W (pr θ) : ℂ) * W.1 (pr θ)) :=
      (continuous_const.mul hdθ_c).sub ((continuous_const.mul (Complex.continuous_ofReal.comp haτ_c)).mul hW1_pr.continuous)
    exact ((haτ_c.pow 2).add (hDτ_c.norm.pow 2)).add ((hW1_pr.continuous.sub continuous_const).norm.pow 2)
  have hRHS_const : (1024 * Mst ^ 2 + 288) * r * E_bdry + (if c₀ = 0 then 256 * Real.pi * s * r else 9 * s * r * E_bdry) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((1024 * Mst ^ 2 + 288) * r * (
          let zb := x + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
          let aτ := tangA x W zb
          let dθW := deriv (fun φ : ℝ => W.1 (x + (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) θ
          let DτW := (r : ℂ)⁻¹ * dθW - Complex.I * (aτ : ℂ) * W.1 zb
          aτ ^ 2 + ‖DτW‖ ^ 2 + ‖W.1 zb - c₀‖ ^ 2) +
        (if c₀ = 0 then 128 * s * r else 9 * s * r * (
          let zb := x + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
          let aτ := tangA x W zb
          let dθW := deriv (fun φ : ℝ => W.1 (x + (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) θ
          let DτW := (r : ℂ)⁻¹ * dθW - Complex.I * (aτ : ℂ) * W.1 zb
          aτ ^ 2 + ‖DτW‖ ^ 2 + ‖W.1 zb - c₀‖ ^ 2))) := by
    let eθ : ℝ → ℝ := fun θ =>
      let zb := x + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
      let aτ := tangA x W zb
      let dθW := deriv (fun φ : ℝ => W.1 (x + (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) θ
      let DτW := (r : ℂ)⁻¹ * dθW - Complex.I * (aτ : ℂ) * W.1 zb
      aτ ^ 2 + ‖DτW‖ ^ 2 + ‖W.1 zb - c₀‖ ^ 2
    have he_int : IntervalIntegrable eθ volume 0 (2 * Real.pi) := hE_cont.intervalIntegrable _ _
    split_ifs
    · rw [intervalIntegral.integral_add (he_int.const_mul _) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]; ring
    · rw [intervalIntegral.integral_add (he_int.const_mul _) (he_int.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have houter_le : ∀ q ∈ Ioo q_lo q_hi,
      q * (∫ θ in (0 : ℝ)..(2 * Real.pi), dens s V (x + (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) ≤
      (1024 * Mst ^ 2 + 288) * r * E_bdry + (if c₀ = 0 then 256 * Real.pi * s * r else 9 * s * r * E_bdry) := by
    intro q hq
    rw [← intervalIntegral.integral_const_mul, hRHS_const]
    have hV_c_q : Continuous (fun θ : ℝ => q * dens s V (x + (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) :=
      continuous_const.mul (hdens_contOn.comp_continuous
        (continuous_const.add (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))))
        fun θ => by
          change q_lo / 2 < dist _ x; rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (by linarith [hq.1] : 0 ≤ q), mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]; linarith [hq.1])
    refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) (hV_c_q.intervalIntegrable _ _)
      ((continuous_const.mul hE_cont |>.add (by split_ifs; exact continuous_const; exact continuous_const.mul hE_cont)).intervalIntegrable _ _)
      fun θ _ => by simpa only [mul_one] using hpt_q q hq θ
  have hLHS_int : IntegrableOn (fun q : ℝ => q * ∫ θ in (0 : ℝ)..(2 * Real.pi), dens s V (x + (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) (Ioo q_lo q_hi) := by
    have hp_raw : Integrable (fun p : ℝ × ℝ => p.1 • g_shift (Complex.polarCoord.symm p))
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
      rw [Measure.prod_restrict]
      exact polar_integrableOn_of_integrable hgs_int
    have hp : IntegrableOn (fun q : ℝ => ∫ θ in Ioo (-Real.pi) Real.pi, q • g_shift (Complex.polarCoord.symm (q, θ))) (Ioi (0 : ℝ)) :=
      hp_raw.integral_prod_left
    exact (hp.mono_set fun q hq => by
      change 0 < q; linarith [hq.1, hql_ge, hr_pos]).congr_fun (fun q hq => by
      have h1 : (∫ θ in Ioo (-Real.pi) Real.pi, q • g_shift (Complex.polarCoord.symm (q, θ))) =
          q * ∫ θ in (0 : ℝ)..(2 * Real.pi), dens s V (x + (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) := by
        rw [show (∫ θ in Ioo (-Real.pi) Real.pi, q • g_shift (Complex.polarCoord.symm (q, θ))) =
            q * ∫ θ in Ioo (-Real.pi) Real.pi, dens s V (x + (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
          rw [smul_eq_mul, polar_symm_eq_exp]
          have hm : x + (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∈ ann := by
            refine ⟨?_, ?_⟩ <;> simp only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul,
              Complex.norm_real, Real.norm_of_nonneg (by linarith [hq.1, hql_ge] : 0 ≤ q), mul_comm Complex.I,
              Complex.norm_exp_ofReal_mul_I, mul_one, not_lt]
            · exact hq.2
            · exact hq.1.le
          dsimp [g_shift]; rw [Set.indicator_of_mem hm]]
        congr 1; rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
        have hper : Function.Periodic (fun θ : ℝ => dens s V (x + (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) (2 * Real.pi) := fun θ => by
          dsimp only; rw [show Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ) = Complex.I * (θ : ℂ) + 2 * Real.pi * Complex.I by push_cast; ring,
            Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
        simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] using hper.intervalIntegral_add_eq (-Real.pi) 0
      exact h1) measurableSet_Ioo
  calc (∫ q in Ioo q_lo q_hi, q * ∫ θ in (0 : ℝ)..(2 * Real.pi), dens s V (x + (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))
      ≤ ∫ _q in Ioo q_lo q_hi, ((1024 * Mst ^ 2 + 288) * r * E_bdry + (if c₀ = 0 then 256 * Real.pi * s * r else 9 * s * r * E_bdry)) :=
          setIntegral_mono_on hLHS_int (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
            measurableSet_Ioo houter_le
    _ = (q_hi - q_lo) * ((1024 * Mst ^ 2 + 288) * r * E_bdry + (if c₀ = 0 then 256 * Real.pi * s * r else 9 * s * r * E_bdry)) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
    _ ≤ 1 * ((1024 * Mst ^ 2 + 288) * r * E_bdry + (if c₀ = 0 then 256 * Real.pi * s * r else 9 * s * r * E_bdry)) := by
          refine mul_le_mul_of_nonneg_right (by linarith) ?_
          have hEnn : 0 ≤ E_bdry := intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun θ _ =>
            by positivity
          split_ifs <;> positivity
    _ = _ := one_mul _

private lemma collar_blend_pointwise {s Mst M L : ℝ} (hs : 1 ≤ s)
    (hMst : ∀ (a b q : ℝ), a ≠ b → |deriv (unitRamp a b) q| ≤ Mst / |b - a|) (hMst1 : 1 ≤ Mst)
    (hM : 0 ≤ M) (hL : 0 ≤ L)
    {x : ℂ} {r r₀ r₁ : ℝ} {c₀ : ℂ} {W : Field}
    (hr : 1 < r) (hne2 : r₁ ≠ r) (hmin_ge : r / 2 ≤ min r₁ r) (hgt_half : 1 / 2 < min r₁ r)
    (hη₁_one : ∀ q : ℝ, min r₁ r < q → q < max r₁ r → ∀ᶠ u : ℝ in nhds q, unitRamp r₀ r₁ u = 1)
    (hW1 : ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) W.1 {w | r / 4 < dist w x})
    (hW2 : ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) W.2.1 {w | r / 4 < dist w x})
    (hW3 : ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) W.2.2 {w | r / 4 < dist w x})
    (hR_cd : ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) (radialExt x r W).1 {w | r / 4 < dist w x} ∧
      ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) (radialExt x r W).2.1 {w | r / 4 < dist w x} ∧
      ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) (radialExt x r W).2.2 {w | r / 4 < dist w x})
    (hbd : ∀ w : ℂ, min r₁ r < dist w x → dist w x < max r₁ r →
      let Wr := radialExt x r W
      ‖W.1 w‖ ≤ M ∧ ‖fderiv ℝ W.1 w 1‖ ≤ M ∧ ‖fderiv ℝ W.1 w Complex.I‖ ≤ M ∧
      |W.2.1 w| ≤ M ∧ |W.2.2 w| ≤ M ∧ |magB W w| ≤ M ∧
      ‖Wr.1 w‖ ≤ M ∧ ‖fderiv ℝ Wr.1 w 1‖ ≤ M ∧ ‖fderiv ℝ Wr.1 w Complex.I‖ ≤ M ∧
      |Wr.2.1 w| ≤ M ∧ |Wr.2.2 w| ≤ M ∧ |magB Wr w| ≤ M ∧
      ‖W.1 w - Wr.1 w‖ ≤ L * |r - r₁| ∧
      |tangA x W w - tangA x Wr w| ≤ L * |r - r₁|)
    {w : ℂ} (hw : w ∈ Metric.ball x (max r₁ r) \ Metric.closedBall x (min r₁ r)) :
    dens s (collarField x r r₀ r₁ c₀ W) w ≤
      (2 * (2 * M + Mst * L + M ^ 2) ^ 2 + (2 * M + 2 * Mst * L) ^ 2 + s * (1 + M ^ 2) ^ 2 / 4) / 2 := by
  let V := collarField x r r₀ r₁ c₀ W
  let δ := |r - r₁|
  have hr_pos : 0 < r := by linarith
  have hδ_pos : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hne2.symm)
  have hSo : IsOpen {z : ℂ | r / 4 < dist z x} := isOpen_lt continuous_const (continuous_id.dist continuous_const)
  obtain ⟨hw1, hw2⟩ := hw
  have hq_lo : min r₁ r < dist w x := lt_of_not_ge fun h => hw2 (Metric.mem_closedBall.mpr h)
  have hq_hi : dist w x < max r₁ r := Metric.mem_ball.mp hw1
  have hq_gt : 1 / 2 < dist w x := lt_trans hgt_half hq_lo
  have hq_pos : 0 < dist w x := by linarith
  have hw_mem : w ∈ {z : ℂ | r / 4 < dist z x} := by change r / 4 < dist w x; linarith
  let Wr := radialExt x r W
  obtain ⟨bW1, bW1x, bW1y, bW2, bW3, bWB,
    bR1, bR1x, bR1y, bR2, bR3, bRB,
    d1, dτ⟩ := hbd w hq_lo hq_hi
  have hη1_ev : ∀ᶠ z : ℂ in nhds w, 1 / 2 < dist z x ∧ unitRamp r₀ r₁ (dist z x) = 1 :=
    ((continuous_id.dist continuous_const).continuousAt.eventually (Ioi_mem_nhds hq_gt)).and
      ((continuous_id.dist continuous_const).continuousAt.eventually (hη₁_one (dist w x) hq_lo hq_hi))
  have hη01 := unitRamp_bounds hne2 (dist w x)
  have hdη_bd : |deriv (unitRamp r₁ r) (dist w x)| ≤ Mst / δ := hMst r₁ r (dist w x) hne2
  have hdist_hd : ∀ d : ℂ, HasDerivAt (fun t : ℝ => dist (w + d * (t : ℂ)) x)
      (((w - x).re * d.re + (w - x).im * d.im) / dist w x) 0 := fun d => by
    have hns : (w - x).re * (w - x).re + (w - x).im * (w - x).im = dist w x ^ 2 := by
      rw [dist_eq_norm, ← Complex.normSq_apply, ← Complex.sq_norm]
    have hlin1 : HasDerivAt (fun t : ℝ => (w - x).re + d.re * t) d.re 0 :=
      ((hasDerivAt_const (0 : ℝ) (w - x).re).add ((hasDerivAt_const (0 : ℝ) d.re).mul (hasDerivAt_id' 0))).congr_deriv (by ring)
    have hlin2 : HasDerivAt (fun t : ℝ => (w - x).im + d.im * t) d.im 0 :=
      ((hasDerivAt_const (0 : ℝ) (w - x).im).add ((hasDerivAt_const (0 : ℝ) d.im).mul (hasDerivAt_id' 0))).congr_deriv (by ring)
    have hsum : HasDerivAt (fun t : ℝ => ((w - x).re + d.re * t) * ((w - x).re + d.re * t) +
        ((w - x).im + d.im * t) * ((w - x).im + d.im * t))
        (d.re * (w - x).re + (w - x).re * d.re + (d.im * (w - x).im + (w - x).im * d.im)) 0 :=
      (((hlin1.mul hlin1).add (hlin2.mul hlin2)).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv (by ring)
    have hne0 : ((w - x).re + d.re * 0) * ((w - x).re + d.re * 0) +
        ((w - x).im + d.im * 0) * ((w - x).im + d.im * 0) ≠ 0 := by
      rw [mul_zero, add_zero, mul_zero, add_zero, hns]; exact (sq_pos_of_pos hq_pos).ne'
    have hsq : HasDerivAt (fun t : ℝ => Real.sqrt (((w - x).re + d.re * t) * ((w - x).re + d.re * t) +
        ((w - x).im + d.im * t) * ((w - x).im + d.im * t)))
        (((w - x).re * d.re + (w - x).im * d.im) / dist w x) 0 := by
      refine (hsum.sqrt hne0).congr_deriv ?_
      rw [mul_zero, add_zero, mul_zero, add_zero, hns, Real.sqrt_sq hq_pos.le]; field_simp [hq_pos.ne']; ring
    have heq : (fun t : ℝ => Real.sqrt (((w - x).re + d.re * t) * ((w - x).re + d.re * t) +
        ((w - x).im + d.im * t) * ((w - x).im + d.im * t))) =
        fun t : ℝ => dist (w + d * (t : ℂ)) x := funext fun t => by
      rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
      congr 1
      have hr' : (w + d * (t : ℂ) - x).re = (w - x).re + d.re * t := by
        simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]; ring
      have hi' : (w + d * (t : ℂ) - x).im = (w - x).im + d.im * t := by
        simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero]; ring
      rw [hr', hi']
    rwa [heq] at hsq
  have hdist_d : ∀ (d : ℂ), ‖d‖ = 1 → |deriv (fun t : ℝ => dist (w + d * (t : ℂ)) x) 0| ≤ 1 := fun d hd => by
    rw [(hdist_hd d).deriv, abs_div, abs_of_pos hq_pos, div_le_one hq_pos]
    have hns : (w - x).re ^ 2 + (w - x).im ^ 2 = dist w x ^ 2 := by
      rw [dist_eq_norm, sq, sq, ← Complex.normSq_apply, ← Complex.sq_norm]
    have hcs : ((w - x).re * d.re + (w - x).im * d.im) ^ 2 ≤
        ((w - x).re ^ 2 + (w - x).im ^ 2) * (d.re ^ 2 + d.im ^ 2) := by
      nlinarith only [sq_nonneg ((w - x).re * d.im - (w - x).im * d.re)]
    have hd1 : d.re ^ 2 + d.im ^ 2 = 1 := by
      have := congr_arg (· ^ 2) hd; rw [Complex.sq_norm, Complex.normSq_apply, one_pow] at this; linarith only [this]
    rw [hns, hd1, mul_one] at hcs
    nlinarith only [hcs, sq_abs ((w - x).re * d.re + (w - x).im * d.im), hq_pos]
  have hη2_d : ∀ (d : ℂ), ‖d‖ = 1 →
      HasDerivAt (fun t : ℝ => unitRamp r₁ r (dist (w + d * (t : ℂ)) x))
        (deriv (unitRamp r₁ r) (dist w x) * deriv (fun t : ℝ => dist (w + d * (t : ℂ)) x) 0) 0 := fun d _ => by
    have hs : HasDerivAt (unitRamp r₁ r) (deriv (unitRamp r₁ r) (dist w x)) (dist w x) :=
      ((unitRamp_contDiff hne2).differentiable smTop_ne_zero (dist w x)).hasDerivAt
    have hs' : HasDerivAt (unitRamp r₁ r) (deriv (unitRamp r₁ r) (dist w x)) (dist (w + d * ((0 : ℝ) : ℂ)) x) := by
      rw [Complex.ofReal_zero, mul_zero, add_zero]; exact hs
    have hc := HasDerivAt.comp (0 : ℝ) hs' (hdist_hd d)
    rwa [← (hdist_hd d).deriv] at hc
  have hV1_bd : ‖V.1 w‖ ≤ M := by
    have hV1w : V.1 w = ((1 - unitRamp r₁ r (dist w x) : ℝ) : ℂ) * Wr.1 w + (unitRamp r₁ r (dist w x) : ℂ) * W.1 w := by
      dsimp [V, Wr, collarField]; rw [ite_eq_right (not_le_of_gt hq_gt), hη1_ev.self_of_nhds.2]; simp
    rw [hV1w]; exact (norm_add_le _ _).trans (by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by linarith only [hη01.2]), Real.norm_of_nonneg hη01.1]
      nlinarith only [bR1, bW1, hη01.1, hη01.2, hM])
  have hV2_bd : |V.2.1 w| ≤ M ∧ |V.2.2 w| ≤ M := by
    have h2w : V.2.1 w = (1 - unitRamp r₁ r (dist w x)) * Wr.2.1 w + unitRamp r₁ r (dist w x) * W.2.1 w := by
      dsimp [V, Wr, collarField]; rw [ite_eq_right (not_le_of_gt hq_gt), hη1_ev.self_of_nhds.2]; ring
    have h3w : V.2.2 w = (1 - unitRamp r₁ r (dist w x)) * Wr.2.2 w + unitRamp r₁ r (dist w x) * W.2.2 w := by
      dsimp [V, Wr, collarField]; rw [ite_eq_right (not_le_of_gt hq_gt), hη1_ev.self_of_nhds.2]; ring
    exact ⟨by rw [h2w]; exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg (by linarith only [hη01.2]), abs_of_nonneg hη01.1]; nlinarith only [bR2, bW2, hη01.1, hη01.2, hM]),
           by rw [h3w]; exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg (by linarith only [hη01.2]), abs_of_nonneg hη01.1]; nlinarith only [bR3, bW3, hη01.1, hη01.2, hM])⟩
  have hd_blend_C : ∀ (d : ℂ), ‖d‖ = 1 →
      ‖fderiv ℝ W.1 w d‖ ≤ M → ‖fderiv ℝ Wr.1 w d‖ ≤ M →
      ‖deriv (fun t : ℝ => V.1 (w + d * (t : ℂ))) 0‖ ≤ 2 * M + Mst * L := fun d hd h1 h2 => by
    have hc0 : ContinuousAt (fun t : ℝ => w + d * (t : ℂ)) 0 := by fun_prop
    have hev : (fun t : ℝ => V.1 (w + d * (t : ℂ))) =ᶠ[nhds 0]
        fun t => ((1 - unitRamp r₁ r (dist (w + d * (t : ℂ)) x) : ℝ) : ℂ) * Wr.1 (w + d * (t : ℂ)) +
          (unitRamp r₁ r (dist (w + d * (t : ℂ)) x) : ℂ) * W.1 (w + d * (t : ℂ)) :=
      (hc0.eventually (show ∀ᶠ z : ℂ in nhds (w + d * ((0 : ℝ) : ℂ)),
        1 / 2 < dist z x ∧ unitRamp r₀ r₁ (dist z x) = 1 by
          rw [Complex.ofReal_zero, mul_zero, add_zero]; exact hη1_ev)).mono fun t ⟨ht1, ht2⟩ => by
        dsimp [V, Wr, collarField]; rw [ite_eq_right (not_le_of_gt ht1), ht2]; simp
    have hηd := hη2_d d hd
    have hWd := hasDerivAt_on_open_line hSo (hW1.differentiableOn smTop_ne_zero) hw_mem d
    have hRd := hasDerivAt_on_open_line hSo (hR_cd.1.differentiableOn smTop_ne_zero) hw_mem d
    have htot := ((((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hηd).ofReal_comp.mul hRd).add
      (hηd.ofReal_comp.mul hWd)).congr_of_eventuallyEq hev
    rw [htot.deriv]
    simp only [Pi.sub_apply, Complex.ofReal_zero, mul_zero, add_zero, sub_eq_add_neg, zero_add]
    set η := unitRamp r₁ r (dist w x)
    set dη := deriv (unitRamp r₁ r) (dist w x) * deriv (fun t : ℝ => dist (w + d * (t : ℂ)) x) 0
    have hdη_L : |dη| * ‖W.1 w - Wr.1 w‖ ≤ Mst * L := by
      have h1' : |dη| ≤ Mst / δ := by
        dsimp [dη]; rw [abs_mul]
        exact (mul_le_mul hdη_bd (hdist_d d hd) (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
      exact (mul_le_mul h1' d1 (norm_nonneg _) (by positivity)).trans_eq (by
        dsimp [δ]; field_simp [abs_ne_zero.mpr (sub_ne_zero.mpr hne2.symm)])
    have hre : ((-(dη : ℂ)) * Wr.1 w + ((1 + -η : ℝ) : ℂ) * fderiv ℝ Wr.1 w d) +
        ((dη : ℂ) * W.1 w + (η : ℂ) * fderiv ℝ W.1 w d) =
        (dη : ℂ) * (W.1 w - Wr.1 w) + ((1 - η : ℝ) : ℂ) * fderiv ℝ Wr.1 w d + (η : ℂ) * fderiv ℝ W.1 w d := by push_cast; ring
    rw [show ((-dη : ℝ) : ℂ) = -(dη : ℂ) by push_cast; rfl, hre]
    refine (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl) |>.trans ?_
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_of_nonneg (by linarith only [hη01.2]), Real.norm_of_nonneg hη01.1]
    nlinarith only [hdη_L, h1, h2, hη01.1, hη01.2, hM]
  have hcx_bd : ‖covX V w‖ ≤ 2 * M + Mst * L + M ^ 2 := by
    unfold covX
    have h1 : ‖deriv (fun t : ℝ => V.1 (w + (t : ℂ))) 0‖ ≤ 2 * M + Mst * L := by
      simpa only [one_mul] using hd_blend_C 1 norm_one bW1x bR1x
    have h2 := norm_sub_le (deriv (fun t : ℝ => V.1 (w + (t : ℂ))) 0) (Complex.I * (V.2.1 w : ℂ) * V.1 w)
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at h2
    nlinarith only [h1, h2, hV2_bd.1, hV1_bd, hM, norm_nonneg (V.1 w), abs_nonneg (V.2.1 w)]
  have hcy_bd : ‖covY V w‖ ≤ 2 * M + Mst * L + M ^ 2 := by
    unfold covY
    have h1 := hd_blend_C Complex.I Complex.norm_I bW1y bR1y
    have h2 := norm_sub_le (deriv (fun t : ℝ => V.1 (w + Complex.I * (t : ℂ))) 0) (Complex.I * (V.2.2 w : ℂ) * V.1 w)
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at h2
    nlinarith only [h1, h2, hV2_bd.2, hV1_bd, hM, norm_nonneg (V.1 w), abs_nonneg (V.2.2 w)]
  have hB_bd : |magB V w| ≤ 2 * M + 2 * Mst * L := by
    unfold magB dx dy
    have hc1 : ContinuousAt (fun t : ℝ => w + (t : ℂ)) 0 := by fun_prop
    have hc2 : ContinuousAt (fun t : ℝ => w + Complex.I * (t : ℂ)) 0 := by fun_prop
    have hev1 : (fun t : ℝ => V.2.2 (w + (t : ℂ))) =ᶠ[nhds 0]
        fun t => (1 - unitRamp r₁ r (dist (w + 1 * (t : ℂ)) x)) * Wr.2.2 (w + 1 * (t : ℂ)) +
          unitRamp r₁ r (dist (w + 1 * (t : ℂ)) x) * W.2.2 (w + 1 * (t : ℂ)) :=
      (hc1.eventually (show ∀ᶠ z : ℂ in nhds (w + ((0 : ℝ) : ℂ)),
        1 / 2 < dist z x ∧ unitRamp r₀ r₁ (dist z x) = 1 by
          rw [Complex.ofReal_zero, add_zero]; exact hη1_ev)).mono fun t ⟨ht1, ht2⟩ => by
        dsimp [V, Wr, collarField]; rw [ite_eq_right (not_le_of_gt ht1), ht2]; simp
    have hev2 : (fun t : ℝ => V.2.1 (w + Complex.I * (t : ℂ))) =ᶠ[nhds 0]
        fun t => (1 - unitRamp r₁ r (dist (w + Complex.I * (t : ℂ)) x)) * Wr.2.1 (w + Complex.I * (t : ℂ)) +
          unitRamp r₁ r (dist (w + Complex.I * (t : ℂ)) x) * W.2.1 (w + Complex.I * (t : ℂ)) :=
      (hc2.eventually (show ∀ᶠ z : ℂ in nhds (w + Complex.I * ((0 : ℝ) : ℂ)),
        1 / 2 < dist z x ∧ unitRamp r₀ r₁ (dist z x) = 1 by
          rw [Complex.ofReal_zero, mul_zero, add_zero]; exact hη1_ev)).mono fun t ⟨ht1, ht2⟩ => by
        dsimp [V, Wr, collarField]; rw [ite_eq_right (not_le_of_gt ht1), ht2]; simp
    have hdx_val : deriv (fun t : ℝ => V.2.2 (w + (t : ℂ))) 0 =
        (deriv (unitRamp r₁ r) (dist w x) * deriv (fun t : ℝ => dist (w + 1 * (t : ℂ)) x) 0) * (W.2.2 w - Wr.2.2 w) +
        (1 - unitRamp r₁ r (dist w x)) * fderiv ℝ Wr.2.2 w 1 +
        unitRamp r₁ r (dist w x) * fderiv ℝ W.2.2 w 1 := by
      rw [hev1.deriv_eq]
      have hηd := hη2_d 1 norm_one
      have hfd := hasDerivAt_on_open_line hSo (hW3.differentiableOn smTop_ne_zero) hw_mem 1
      have hgd := hasDerivAt_on_open_line hSo (hR_cd.2.2.differentiableOn smTop_ne_zero) hw_mem 1
      have htot : HasDerivAt (fun t : ℝ => (1 - unitRamp r₁ r (dist (w + 1 * (t : ℂ)) x)) * Wr.2.2 (w + 1 * (t : ℂ)) +
          unitRamp r₁ r (dist (w + 1 * (t : ℂ)) x) * W.2.2 (w + 1 * (t : ℂ))) _ 0 :=
        ((((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hηd).mul hgd).add (hηd.mul hfd)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ => rfl)
      rw [htot.deriv]
      simp only [Pi.sub_apply, Complex.ofReal_zero, mul_zero, add_zero, zero_sub]; ring
    have hdy_val : deriv (fun t : ℝ => V.2.1 (w + Complex.I * (t : ℂ))) 0 =
        (deriv (unitRamp r₁ r) (dist w x) * deriv (fun t : ℝ => dist (w + Complex.I * (t : ℂ)) x) 0) * (W.2.1 w - Wr.2.1 w) +
        (1 - unitRamp r₁ r (dist w x)) * fderiv ℝ Wr.2.1 w Complex.I +
        unitRamp r₁ r (dist w x) * fderiv ℝ W.2.1 w Complex.I := by
      rw [hev2.deriv_eq]
      have hηd := hη2_d Complex.I Complex.norm_I
      have hfd := hasDerivAt_on_open_line hSo (hW2.differentiableOn smTop_ne_zero) hw_mem Complex.I
      have hgd := hasDerivAt_on_open_line hSo (hR_cd.2.1.differentiableOn smTop_ne_zero) hw_mem Complex.I
      have htot : HasDerivAt (fun t : ℝ => (1 - unitRamp r₁ r (dist (w + Complex.I * (t : ℂ)) x)) * Wr.2.1 (w + Complex.I * (t : ℂ)) +
          unitRamp r₁ r (dist (w + Complex.I * (t : ℂ)) x) * W.2.1 (w + Complex.I * (t : ℂ))) _ 0 :=
        ((((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hηd).mul hgd).add (hηd.mul hfd)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ => rfl)
      rw [htot.deriv]
      simp only [Pi.sub_apply, Complex.ofReal_zero, mul_zero, add_zero, zero_sub]; ring
    have hdist_val : ∀ (d : ℂ),
        deriv (fun t : ℝ => dist (w + d * (t : ℂ)) x) 0 =
        ((w - x).re * d.re + (w - x).im * d.im) / dist w x := fun d => (hdist_hd d).deriv
    have hB_eq : deriv (fun t : ℝ => V.2.2 (w + (t : ℂ))) 0 - deriv (fun t : ℝ => V.2.1 (w + Complex.I * (t : ℂ))) 0 =
        ((1 - unitRamp r₁ r (dist w x)) * magB Wr w + unitRamp r₁ r (dist w x) * magB W w) +
        deriv (unitRamp r₁ r) (dist w x) * (tangA x W w - tangA x Wr w) := by
      rw [hdx_val, hdy_val, hdist_val 1, hdist_val Complex.I]
      simp only [Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
      have hBW : magB W w = fderiv ℝ W.2.2 w 1 - fderiv ℝ W.2.1 w Complex.I := by
        unfold magB dx dy
        have h1 := hasDerivAt_on_open_line hSo (hW3.differentiableOn smTop_ne_zero) hw_mem 1
        have h2 := hasDerivAt_on_open_line hSo (hW2.differentiableOn smTop_ne_zero) hw_mem Complex.I
        simp only [one_mul] at h1; rw [h1.deriv, h2.deriv]
      have hBR : magB Wr w = fderiv ℝ Wr.2.2 w 1 - fderiv ℝ Wr.2.1 w Complex.I := by
        unfold magB dx dy
        have h1 := hasDerivAt_on_open_line hSo (hR_cd.2.2.differentiableOn smTop_ne_zero) hw_mem 1
        have h2 := hasDerivAt_on_open_line hSo (hR_cd.2.1.differentiableOn smTop_ne_zero) hw_mem Complex.I
        simp only [one_mul] at h1; rw [h1.deriv, h2.deriv]
      have hτ : tangA x W w - tangA x Wr w =
          ((w - x).re / dist w x) * (W.2.2 w - Wr.2.2 w) - ((w - x).im / dist w x) * (W.2.1 w - Wr.2.1 w) := by
        unfold tangA; rw [← dist_eq_norm]; ring
      rw [hBW, hBR, hτ]; ring
    rw [hB_eq]
    have ht1 : |(1 - unitRamp r₁ r (dist w x)) * magB Wr w + unitRamp r₁ r (dist w x) * magB W w| ≤ M :=
      (abs_add_le _ _).trans (by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith only [hη01.2]), abs_of_nonneg hη01.1]
        nlinarith only [bRB, bWB, hη01.1, hη01.2, hM])
    have ht2 : |deriv (unitRamp r₁ r) (dist w x) * (tangA x W w - tangA x Wr w)| ≤ Mst * L := by
      rw [abs_mul]
      exact (mul_le_mul hdη_bd dτ (abs_nonneg _) (by positivity)).trans_eq (by
        dsimp [δ]; field_simp [abs_ne_zero.mpr (sub_ne_zero.mpr hne2.symm)])
    exact (abs_add_le _ _).trans (by linarith only [ht1, ht2, hM, mul_nonneg (by linarith only [hMst1] : 0 ≤ Mst) hL])
  have hpot_bd : |1 - ‖V.1 w‖ ^ 2| ≤ 1 + M ^ 2 :=
    (abs_sub _ _).trans (by
      rw [abs_one, abs_of_nonneg (sq_nonneg _)]
      nlinarith only [hV1_bd, norm_nonneg (V.1 w), hM])
  unfold dens
  have hsq1 : ‖covX V w‖ ^ 2 ≤ (2 * M + Mst * L + M ^ 2) ^ 2 := by nlinarith only [hcx_bd, norm_nonneg (covX V w)]
  have hsq2 : ‖covY V w‖ ^ 2 ≤ (2 * M + Mst * L + M ^ 2) ^ 2 := by nlinarith only [hcy_bd, norm_nonneg (covY V w)]
  have hsq3 : magB V w ^ 2 ≤ (2 * M + 2 * Mst * L) ^ 2 := by
    rw [← sq_abs]; nlinarith only [hB_bd, abs_nonneg (magB V w)]
  have hsq4 : (1 - ‖V.1 w‖ ^ 2) ^ 2 ≤ (1 + M ^ 2) ^ 2 := by
    rw [← sq_abs]; nlinarith only [hpot_bd, abs_nonneg (1 - ‖V.1 w‖ ^ 2)]
  nlinarith only [hs, hsq1, hsq2, hsq3, hsq4]

/-- Thin blend annulus bound: on `q ∈ (min r₁ r, max r₁ r)` (`δ = |r - r₁|`),
    since `η₁ = 1` identically and `‖W - W_rad‖ ≤ L * δ`, `dens s V` is uniformly bounded
    by a constant independent of `δ`, so the integral is `O(r * δ) → 0` as `δ → 0+`! -/
lemma collar_blend_integral_bound {s Mst M L : ℝ} (hs : 1 ≤ s)
    (hMst : ∀ (a b q : ℝ), a ≠ b → |deriv (unitRamp a b) q| ≤ Mst / |b - a|) (hMst1 : 1 ≤ Mst)
    (hM : 0 ≤ M) (hL : 0 ≤ L)
    {x : ℂ} {r r₀ r₁ : ℝ} {c₀ : ℂ} {W : Field}
    (hr : 1 < r) (hne2 : r₁ ≠ r) (hδ_hi : |r - r₁| ≤ min (1 / 4) (r / 2))
    (hη₁_one : ∀ q : ℝ, min r₁ r < q → q < max r₁ r → ∀ᶠ u : ℝ in nhds q, unitRamp r₀ r₁ u = 1)
    (hW1 : ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) W.1 {w | r / 4 < dist w x})
    (hW2 : ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) W.2.1 {w | r / 4 < dist w x})
    (hW3 : ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) W.2.2 {w | r / 4 < dist w x})
    (hbd : ∀ w : ℂ, min r₁ r < dist w x → dist w x < max r₁ r →
      let Wr := radialExt x r W
      ‖W.1 w‖ ≤ M ∧ ‖fderiv ℝ W.1 w 1‖ ≤ M ∧ ‖fderiv ℝ W.1 w Complex.I‖ ≤ M ∧
      |W.2.1 w| ≤ M ∧ |W.2.2 w| ≤ M ∧ |magB W w| ≤ M ∧
      ‖Wr.1 w‖ ≤ M ∧ ‖fderiv ℝ Wr.1 w 1‖ ≤ M ∧ ‖fderiv ℝ Wr.1 w Complex.I‖ ≤ M ∧
      |Wr.2.1 w| ≤ M ∧ |Wr.2.2 w| ≤ M ∧ |magB Wr w| ≤ M ∧
      ‖W.1 w - Wr.1 w‖ ≤ L * |r - r₁| ∧
      |tangA x W w - tangA x Wr w| ≤ L * |r - r₁|) :
    let V := collarField x r r₀ r₁ c₀ W
    let δ := |r - r₁|
    let K := (2 * (2 * M + Mst * L + M ^ 2) ^ 2 + (2 * M + 2 * Mst * L) ^ 2 + s * (1 + M ^ 2) ^ 2 / 4) / 2
    (∫ z in Metric.ball x (max r₁ r) \ Metric.ball x (min r₁ r), dens s V z) ≤
      K * (4 * Real.pi * r * δ) := by
  intro V δ K
  have hr_pos : 0 < r := by linarith
  have hδ_pos : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hne2.symm)
  have hmin_ge : r / 2 ≤ min r₁ r := by
    have h1 : |r - r₁| ≤ r / 2 := hδ_hi.trans (min_le_right _ _)
    rcases le_or_gt r₁ r with h | h
    · rw [min_eq_left h]; rw [abs_of_nonneg (sub_nonneg.mpr h)] at h1; linarith
    · rw [min_eq_right h.le]; linarith
  have hmax_le : max r₁ r ≤ 3 * r / 2 := by
    have h1 : |r - r₁| ≤ r / 2 := hδ_hi.trans (min_le_right _ _)
    rcases le_or_gt r₁ r with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h.le]; rw [abs_of_neg (sub_neg.mpr h)] at h1; linarith
  have hgt_half : 1 / 2 < min r₁ r := by linarith
  have hSo : IsOpen {w : ℂ | r / 4 < dist w x} := isOpen_lt continuous_const (continuous_id.dist continuous_const)
  have hR_cd := radialExt_contDiffOn hr_pos (by linarith : 0 < r / 4) hW1 hW2 hW3 (by linarith)
  have hpt : ∀ w ∈ Metric.ball x (max r₁ r) \ Metric.closedBall x (min r₁ r), dens s V w ≤ K := fun w hw =>
    collar_blend_pointwise hs hMst hMst1 hM hL hr hne2 hmin_ge hgt_half hη₁_one hW1 hW2 hW3 hR_cd hbd hw
  -- Integrate `dens s V ≤ K` over the annulus (area `= π * (max^2 - min^2) ≤ 4π r δ`)!
  have hvol_le : volume.real (Metric.ball x (max r₁ r) \ Metric.ball x (min r₁ r)) ≤ 4 * Real.pi * r * δ := by
    have hmin_nn : 0 ≤ min r₁ r := by linarith only [hmin_ge, hr_pos]
    have hmax_nn : 0 ≤ max r₁ r := hmin_nn.trans min_le_max
    rw [Measure.real, measure_sdiff (Metric.ball_subset_ball min_le_max) measurableSet_ball.nullMeasurableSet
      (by rw [Complex.volume_ball]; exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top),
      ENNReal.toReal_sub_of_le (measure_mono (Metric.ball_subset_ball min_le_max))
        (by rw [Complex.volume_ball]; exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top),
      Complex.volume_ball, Complex.volume_ball]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hmax_nn,
      ENNReal.toReal_ofReal hmin_nn, ENNReal.coe_toReal, NNReal.coe_real_pi]
    have hsub_eq : max r₁ r - min r₁ r = δ := by
      dsimp [δ]; rcases le_or_gt r₁ r with h | h
      · rw [max_eq_right h, min_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
      · rw [max_eq_left h.le, min_eq_right h.le, abs_of_neg (sub_neg.mpr h)]; ring
    have hsum_le : max r₁ r + min r₁ r ≤ 4 * r := by linarith
    have hfac : max r₁ r ^ 2 - min r₁ r ^ 2 = (max r₁ r + min r₁ r) * (max r₁ r - min r₁ r) := by ring
    rw [show max r₁ r ^ 2 * Real.pi - min r₁ r ^ 2 * Real.pi = Real.pi * (max r₁ r ^ 2 - min r₁ r ^ 2) by ring, hfac, hsub_eq]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsum_le hδ_pos.le) Real.pi_pos.le).trans_eq (by ring)
  have hae : Metric.ball x (max r₁ r) \ Metric.closedBall x (min r₁ r) =ᵐ[volume]
      Metric.ball x (max r₁ r) \ Metric.ball x (min r₁ r) := by
    have hsub : Metric.ball x (max r₁ r) \ Metric.closedBall x (min r₁ r) ⊆
        Metric.ball x (max r₁ r) \ Metric.ball x (min r₁ r) :=
      sdiff_subset_sdiff_right Metric.ball_subset_closedBall
    have hdiff : (Metric.ball x (max r₁ r) \ Metric.ball x (min r₁ r)) \
        (Metric.ball x (max r₁ r) \ Metric.closedBall x (min r₁ r)) ⊆ Metric.sphere x (min r₁ r) := by
      intro z ⟨⟨_, hnb⟩, hn⟩
      rw [Metric.mem_sphere]
      have hcb : z ∈ Metric.closedBall x (min r₁ r) := by
        by_contra hc; exact hn ⟨‹_›, hc⟩
      exact le_antisymm (Metric.mem_closedBall.mp hcb) (not_lt.mp (by simpa [Metric.mem_ball] using hnb))
    exact ae_eq_set.mpr ⟨by simp [sdiff_eq_empty.mpr hsub],
      measure_mono_null hdiff (MeasureTheory.Measure.addHaar_sphere volume x (min r₁ r))⟩
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  rw [← setIntegral_congr_set hae]
  have hV_int : IntegrableOn (dens s V) (Metric.ball x (max r₁ r) \ Metric.closedBall x (min r₁ r)) := by
    -- Bounded nonneg continuous-on function!
    refine (integrableOn_const (C := K) (by
      exact (lt_of_le_of_lt (measure_mono sdiff_subset) (by rw [Complex.volume_ball]; exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.coe_lt_top)).ne)).mono'
      ?_ (ae_restrict_of_forall_mem (measurableSet_ball.diff measurableSet_closedBall) fun w hw => by
        rw [Real.norm_of_nonneg (dens_nonneg (by linarith) V w)]; exact hpt w hw)
    have hS1 : IsOpen (Metric.ball x (max r₁ r) \ Metric.closedBall x (min r₁ r)) :=
      Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
    have hV_cd : ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) V.1 (Metric.ball x (max r₁ r) \ Metric.closedBall x (min r₁ r)) ∧
        ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) V.2.1 (Metric.ball x (max r₁ r) \ Metric.closedBall x (min r₁ r)) ∧
        ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) V.2.2 (Metric.ball x (max r₁ r) \ Metric.closedBall x (min r₁ r)) := by
      have hsub : Metric.ball x (max r₁ r) \ Metric.closedBall x (min r₁ r) ⊆ {w | r / 4 < dist w x} := fun w ⟨_, hw⟩ => by
        change r / 4 < dist w x
        have hlo : min r₁ r < dist w x := lt_of_not_ge fun h => hw (Metric.mem_closedBall.mpr h)
        linarith
      have hq := norm_sub_contDiffOn x (by linarith : 0 < r / 4)
      have hη2 := (unitRamp_contDiff hne2).comp_contDiffOn hq
      have heq1 : EqOn V.1 (fun w => ((1 - unitRamp r₁ r (dist w x) : ℝ) : ℂ) * (radialExt x r W).1 w +
          (unitRamp r₁ r (dist w x) : ℂ) * W.1 w) (Metric.ball x (max r₁ r) \ Metric.closedBall x (min r₁ r)) := fun w ⟨hw1, hw2⟩ => by
        have hlo : min r₁ r < dist w x := lt_of_not_ge fun h => hw2 (Metric.mem_closedBall.mpr h)
        have hhi : dist w x < max r₁ r := Metric.mem_ball.mp hw1
        dsimp [V, collarField]; rw [ite_eq_right (by linarith), (hη₁_one (dist w x) hlo hhi).self_of_nhds]; simp
      have heq2 : EqOn V.2.1 (fun w => (1 - unitRamp r₁ r (dist w x)) * (radialExt x r W).2.1 w +
          unitRamp r₁ r (dist w x) * W.2.1 w) (Metric.ball x (max r₁ r) \ Metric.closedBall x (min r₁ r)) := fun w ⟨hw1, hw2⟩ => by
        have hlo : min r₁ r < dist w x := lt_of_not_ge fun h => hw2 (Metric.mem_closedBall.mpr h)
        have hhi : dist w x < max r₁ r := Metric.mem_ball.mp hw1
        dsimp [V, collarField]; rw [ite_eq_right (by linarith), (hη₁_one (dist w x) hlo hhi).self_of_nhds]; ring
      have heq3 : EqOn V.2.2 (fun w => (1 - unitRamp r₁ r (dist w x)) * (radialExt x r W).2.2 w +
          unitRamp r₁ r (dist w x) * W.2.2 w) (Metric.ball x (max r₁ r) \ Metric.closedBall x (min r₁ r)) := fun w ⟨hw1, hw2⟩ => by
        have hlo : min r₁ r < dist w x := lt_of_not_ge fun h => hw2 (Metric.mem_closedBall.mpr h)
        have hhi : dist w x < max r₁ r := Metric.mem_ball.mp hw1
        dsimp [V, collarField]; rw [ite_eq_right (by linarith), (hη₁_one (dist w x) hlo hhi).self_of_nhds]; ring
      exact ⟨((((Complex.ofRealCLM.contDiff.of_le le_top).comp_contDiffOn (contDiffOn_const.sub hη2)).mul hR_cd.1).add
          (((Complex.ofRealCLM.contDiff.of_le le_top).comp_contDiffOn hη2).mul hW1)).mono hsub |>.congr heq1,
        (((contDiffOn_const.sub hη2).mul hR_cd.2.1).add (hη2.mul hW2)).mono hsub |>.congr heq2,
        (((contDiffOn_const.sub hη2).mul hR_cd.2.2).add (hη2.mul hW3)).mono hsub |>.congr heq3⟩
    have hcx : ContinuousOn (covX V) (Metric.ball x (max r₁ r) \ Metric.closedBall x (min r₁ r)) := by
      have heq : EqOn (covX V) (fun w => fderiv ℝ V.1 w 1 - Complex.I * (V.2.1 w : ℂ) * V.1 w)
          (Metric.ball x (max r₁ r) \ Metric.closedBall x (min r₁ r)) := fun w hw => by
        unfold covX; have := hasDerivAt_on_open_line hS1 (hV_cd.1.differentiableOn smTop_ne_zero) hw (1 : ℂ)
        simp only [one_mul] at this; rw [this.deriv]
      exact (((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.comp_continuousOn
        (hV_cd.1.continuousOn_fderiv_of_isOpen hS1 one_le_smTop)).sub
        ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hV_cd.2.1.continuousOn)).mul hV_cd.1.continuousOn)).congr heq
    have hcy : ContinuousOn (covY V) (Metric.ball x (max r₁ r) \ Metric.closedBall x (min r₁ r)) := by
      have heq : EqOn (covY V) (fun w => fderiv ℝ V.1 w Complex.I - Complex.I * (V.2.2 w : ℂ) * V.1 w)
          (Metric.ball x (max r₁ r) \ Metric.closedBall x (min r₁ r)) := fun w hw => by
        unfold covY; rw [(hasDerivAt_on_open_line hS1 (hV_cd.1.differentiableOn smTop_ne_zero) hw Complex.I).deriv]
      exact (((ContinuousLinearMap.apply ℝ ℂ Complex.I).continuous.comp_continuousOn
        (hV_cd.1.continuousOn_fderiv_of_isOpen hS1 one_le_smTop)).sub
        ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hV_cd.2.2.continuousOn)).mul hV_cd.1.continuousOn)).congr heq
    have hB : ContinuousOn (magB V) (Metric.ball x (max r₁ r) \ Metric.closedBall x (min r₁ r)) := by
      have heq : EqOn (magB V) (fun w => fderiv ℝ V.2.2 w 1 - fderiv ℝ V.2.1 w Complex.I)
          (Metric.ball x (max r₁ r) \ Metric.closedBall x (min r₁ r)) := fun w hw => by
        unfold magB dx dy
        have h1 := hasDerivAt_on_open_line hS1 (hV_cd.2.2.differentiableOn smTop_ne_zero) hw (1 : ℂ)
        have h2 := hasDerivAt_on_open_line hS1 (hV_cd.2.1.differentiableOn smTop_ne_zero) hw Complex.I
        simp only [one_mul] at h1; rw [h1.deriv, h2.deriv]
      exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).continuous.comp_continuousOn
        (hV_cd.2.2.continuousOn_fderiv_of_isOpen hS1 one_le_smTop)).sub
        ((ContinuousLinearMap.apply ℝ ℝ Complex.I).continuous.comp_continuousOn
        (hV_cd.2.1.continuousOn_fderiv_of_isOpen hS1 one_le_smTop)) |>.congr heq
    have hV_norm2 : ContinuousOn (fun w => ‖V.1 w‖ ^ 2) (Metric.ball x (max r₁ r) \ Metric.closedBall x (min r₁ r)) :=
      hV_cd.1.continuousOn.norm.pow 2
    have hpot_c : ContinuousOn (fun w => s * (1 - ‖V.1 w‖ ^ 2) ^ 2 / 4) (Metric.ball x (max r₁ r) \ Metric.closedBall x (min r₁ r)) :=
      (((continuousOn_const (c := s)).mul (((continuousOn_const (c := (1 : ℝ))).sub hV_norm2).pow 2)).div_const 4)
    exact ((((hcx.norm.pow 2).add (hcy.norm.pow 2)).add (hB.pow 2)).add hpot_c).div_const 2 |>.aestronglyMeasurable
      (measurableSet_ball.diff measurableSet_closedBall)
  calc (∫ z in Metric.ball x (max r₁ r) \ Metric.closedBall x (min r₁ r), dens s V z)
      ≤ ∫ _z in Metric.ball x (max r₁ r) \ Metric.closedBall x (min r₁ r), K :=
          setIntegral_mono_on hV_int
            (integrableOn_const (C := K) (by exact (lt_of_le_of_lt (measure_mono sdiff_subset) (by rw [Complex.volume_ball]; exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.coe_lt_top)).ne))
            (measurableSet_ball.diff measurableSet_closedBall) hpt
    _ = K * volume.real (Metric.ball x (max r₁ r) \ Metric.closedBall x (min r₁ r)) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ = K * volume.real (Metric.ball x (max r₁ r) \ Metric.ball x (min r₁ r)) := by rw [measureReal_congr hae]
    _ ≤ K * (4 * Real.pi * r * δ) := mul_le_mul_of_nonneg_left hvol_le hK_nn

end GeoSlowDecay

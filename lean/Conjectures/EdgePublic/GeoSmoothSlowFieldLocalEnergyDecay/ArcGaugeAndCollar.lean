import Conjectures.EdgePublic.GeoSmoothSlowFieldLocalEnergyDecay.ArcGaugeHelpers

noncomputable section
namespace GeoSlowDecay

open MeasureTheory Set Filter Topology Real Complex
open scoped BigOperators Classical

/-! ### Outward beta bound, inward collar field, and `exists_good_collar_step` -/

private lemma deriv_line_eq_of_nhds_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℂ → E} {z : ℂ} (d : ℂ) (hev : ∀ᶠ w : ℂ in nhds z, f w = g w) :
    deriv (fun a : ℝ => f (z + d * (a : ℂ))) 0 = deriv (fun a : ℝ => g (z + d * (a : ℂ))) 0 := by
  have hc : ContinuousAt (fun a : ℝ => z + d * (a : ℂ)) 0 := by fun_prop
  have heq : (fun a : ℝ => f (z + d * (a : ℂ))) =ᶠ[nhds 0] fun a : ℝ => g (z + d * (a : ℂ)) :=
    Filter.Eventually.mono (hc.eventually (by simpa using hev)) fun _ ha => ha
  exact heq.deriv_eq

/-- Step 3 of `exists_good_collar_step`: outward collar `V_out` proves `2π β(s) |m| ≤ F(ρ) + C_col J`. -/
private lemma collar_step_outward_beta_le {s ρ C₀ Mst J_val M_d : ℝ} {x : ℂ} {U : Field}
    {φ : ℝ → ℝ} {m : ℤ}
    (hs : 1 ≤ s) (hρ_ge4 : 4 ≤ ρ) (hC₀ : 0 < C₀) (hMst1 : 1 ≤ Mst)
    (hMst : ∀ (a b q : ℝ), a ≠ b → |deriv (unitRamp a b) q| ≤ Mst / |b - a|)
    (hok : okS U) (hJnn : 0 ≤ J_val)
    (hU_17 : ∀ z : ℂ, ‖U.1 z‖ ^ 2 ≤ 17)
    (hφ_cd : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) φ)
    (hφ_per : ∀ θ : ℝ, φ (θ + 2 * Real.pi) = φ θ + 2 * Real.pi * (m : ℝ))
    (hEφ_le : ρ * (∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖Complex.exp (-Complex.I * (φ θ : ℂ)) * U.1 (x + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) - 1‖ ^ 2 +
      ‖(ρ : ℂ)⁻¹ * deriv (fun τ : ℝ => U.1 (x + (ρ : ℂ) * Complex.exp (Complex.I * (τ : ℂ)))) θ -
        Complex.I * (tangA x U (x + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) : ℂ) *
        U.1 (x + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 +
      (tangA x U (x + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) - ρ⁻¹ * deriv φ θ) ^ 2) ≤ 4 * C₀ * J_val)
    (hMd1 : 1 ≤ M_d) (hm_le : |(m : ℝ)| ≤ M_d)
    (hMU0 : ∀ z ∈ Metric.closedBall x (ρ + 1), ‖fderiv ℝ U.1 z‖ ≤ M_d)
    (hMA1 : ∀ z ∈ Metric.closedBall x (ρ + 1), |U.2.1 z| ≤ M_d)
    (hMA2 : ∀ z ∈ Metric.closedBall x (ρ + 1), |U.2.2 z| ≤ M_d)
    (hMB0 : ∀ z ∈ Metric.closedBall x (ρ + 1), |magB U z| ≤ M_d)
    (hMdA1 : ∀ z ∈ Metric.closedBall x (ρ + 1), ‖fderiv ℝ U.2.1 z‖ ≤ M_d)
    (hMdA2 : ∀ z ∈ Metric.closedBall x (ρ + 1), ‖fderiv ℝ U.2.2 z‖ ≤ M_d)
    (hψ'_bd : ∀ θ : ℝ, |deriv (fun τ => φ τ - (m : ℝ) * τ) θ| ≤ M_d) :
    let C_col : ℝ := 4 * C₀ * (1024 * Mst ^ 2 + 288 + 9 * s) + 1
    2 * Real.pi * beta s * |(m : ℝ)| ≤ (∫ z in Metric.ball x ρ, dens s U z) + C_col * J_val := by
  intro C_col
  have hρ_pos : 0 < ρ := by linarith
  by_cases hm0 : m = 0
  · subst hm0; simp
    have h1 : 0 ≤ ∫ z in Metric.ball x ρ, dens s U z :=
      setIntegral_nonneg measurableSet_ball fun z _ => dens_nonneg (by linarith) U z
    linarith [mul_nonneg (show 0 ≤ C_col by positivity) hJnn]
  let S_op : Set ℂ := {w : ℂ | ρ / 4 < dist w x}
  have hSo : IsOpen S_op := isOpen_lt continuous_const (continuous_id.dist continuous_const)
  let M_W : ℝ := 100 * M_d + 100
  let L_W : ℝ := 60 * M_d + 60
  let K_bl : ℝ := (2 * (2 * M_W + Mst * L_W + M_W ^ 2) ^ 2 + (2 * M_W + 2 * Mst * L_W) ^ 2 + s * (1 + M_W ^ 2) ^ 2 / 4) / 2
  let K_tot : ℝ := K_bl * (4 * Real.pi * ρ) + (1024 * Mst ^ 2 + 288 + 9 * s) * 2 * Real.pi * (ρ * 110 + 20) * (M_d + 2)
  suffices hε_out : ∀ η : ℝ, 0 < η → η < 1 / 16 →
      2 * Real.pi * beta s * |(m : ℝ)| ≤ (∫ z in Metric.ball x ρ, dens s U z) + C_col * J_val + K_tot * η by
    by_contra hlt; push Not at hlt
    let d := 2 * Real.pi * beta s * |(m : ℝ)| - ((∫ z in Metric.ball x ρ, dens s U z) + C_col * J_val)
    let η := min (d / (2 * (K_tot + 1))) (1 / 32)
    have hη0 : 0 < η := lt_min (by positivity) (by norm_num)
    have hη1 : η < 1 / 16 := (min_le_right _ _).trans_lt (by norm_num)
    have hKη : K_tot * η ≤ d / 2 := (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans
      ((mul_le_mul_of_nonneg_right (by linarith : K_tot ≤ K_tot + 1) (by positivity)).trans_eq
        (by field_simp [(by positivity : K_tot + 1 ≠ 0)]))
    linarith [hε_out η hη0 hη1]
  intro η hη0 hη1
  obtain ⟨T, g, W, hT, hg_cd, hg_unit, hg_dx, hg_dy, hW_rel, hW1_cd, hW2_cd, hW3_cd, hW17, hEW, _hfluxW, hblend_bd⟩ :=
    collar_step_build_W hs hρ_ge4 hC₀ hok hU_17 hφ_cd hφ_per hEφ_le hMd1 hm_le
      hMU0 hMA1 hMA2 hMB0 hMdA1 hMdA2 hψ'_bd hη0 hη1 hη0 hη1
  let V_ext : Field := collarField x ρ (ρ + 1 / 2) (ρ + η) 1 W
  have hVext_cd := collarField_okS_outward (r := ρ) (r₁ := ρ + η) (r₀ := ρ + 1 / 2) (t := ρ / 4) (c₀ := 1)
    (by linarith) (by linarith) (by linarith) (by linarith) hW1_cd hW2_cd hW3_cd
  let ginv : ℂ → ℂ := fun z => starRingEnd ℂ (g z)
  let gx : ℂ → ℝ := fun z => (starRingEnd ℂ (g z) * deriv (fun a : ℝ => g (z + (a : ℂ))) 0).im
  let gy : ℂ → ℝ := fun z => (starRingEnd ℂ (g z) * deriv (fun a : ℝ => g (z + Complex.I * (a : ℂ))) 0).im
  let V_out : Field :=
    (fun w => if dist w x ≤ ρ then U.1 w else ginv w * V_ext.1 w,
     fun w => if dist w x ≤ ρ then U.2.1 w else V_ext.2.1 w - gx w,
     fun w => if dist w x ≤ ρ then U.2.2 w else V_ext.2.2 w - gy w)
  have hginv_cd : ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) ginv S_op :=
    (Complex.conjCLE.toContinuousLinearMap.contDiff.of_le le_top).comp_contDiffOn (hg_cd.of_le le_top)
  have hginv_d : DifferentiableOn ℝ ginv S_op := hginv_cd.differentiableOn smTop_ne_zero
  have hginv_u : ∀ z ∈ S_op, ‖ginv z‖ = 1 := fun z hz => by dsimp [ginv]; rw [Complex.norm_conj, hg_unit z hz]
  have hgx_cd : ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) gx S_op := by
    simpa only [one_mul] using gauge_pot_contDiffOn hSo (hg_cd.of_le le_top) 1
  have hgy_cd : ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) gy S_op :=
    gauge_pot_contDiffOn hSo (hg_cd.of_le le_top) Complex.I
  have hVout_eq_ext : ∀ w ∈ S_op, V_out.1 w = ginv w * V_ext.1 w ∧
      V_out.2.1 w = V_ext.2.1 w - gx w ∧ V_out.2.2 w = V_ext.2.2 w - gy w := fun w hw => by
    by_cases hle : dist w x ≤ ρ
    · have hη1' : unitRamp (ρ + 1 / 2) (ρ + η) (dist w x) = 1 :=
        unitRamp_eq_one (by linarith) (Or.inr ⟨by linarith, by linarith⟩)
      have hη2' : unitRamp (ρ + η) ρ (dist w x) = 1 :=
        unitRamp_eq_one (by linarith) (Or.inr ⟨by linarith, by linarith⟩)
      have hVe : V_ext.1 w = W.1 w ∧ V_ext.2.1 w = W.2.1 w ∧ V_ext.2.2 w = W.2.2 w := by
        have h12 : ¬dist w x ≤ 1 / 2 := by change ρ / 4 < dist w x at hw; linarith
        dsimp only [V_ext, collarField]
        exact ⟨by rw [ite_eq_right h12, hη1', hη2']; simp,
               by rw [ite_eq_right h12, hη1', hη2']; simp,
               by rw [ite_eq_right h12, hη1', hη2']; simp⟩
      have hunit1 : ginv w * g w = 1 := by dsimp [ginv]; rw [mul_comm, Complex.mul_conj', hg_unit w hw]; simp
      exact ⟨by dsimp [V_out]; rw [ite_eq_left hle, hVe.1, (hW_rel w hw).1, ← mul_assoc, hunit1, one_mul],
             by dsimp [V_out]; rw [ite_eq_left hle, hVe.2.1, (hW_rel w hw).2.1]; dsimp [gx]; ring,
             by dsimp [V_out]; rw [ite_eq_left hle, hVe.2.2, (hW_rel w hw).2.2]; dsimp [gy]; ring⟩
    · exact ⟨by dsimp [V_out]; rw [ite_eq_right hle], by dsimp [V_out]; rw [ite_eq_right hle], by dsimp [V_out]; rw [ite_eq_right hle]⟩
  have hok_out : okS V_out := by
    have hcd_all : ∀ w : ℂ, ContDiffAt ℝ (WithTop.some (⊤ : WithTop ℕ)) V_out.1 w ∧
        ContDiffAt ℝ (WithTop.some (⊤ : WithTop ℕ)) V_out.2.1 w ∧
        ContDiffAt ℝ (WithTop.some (⊤ : WithTop ℕ)) V_out.2.2 w := fun w => by
      by_cases hlt : dist w x < ρ
      · have hm : {z : ℂ | dist z x < ρ} ∈ nhds w :=
          (isOpen_lt (continuous_id.dist continuous_const) continuous_const).mem_nhds hlt
        exact ⟨hok.1.contDiffAt.congr_of_eventuallyEq (Filter.eventually_of_mem hm fun z hz => by dsimp [V_out]; rw [ite_eq_left (le_of_lt hz)]),
               hok.2.1.contDiffAt.congr_of_eventuallyEq (Filter.eventually_of_mem hm fun z hz => by dsimp [V_out]; rw [ite_eq_left (le_of_lt hz)]),
               hok.2.2.contDiffAt.congr_of_eventuallyEq (Filter.eventually_of_mem hm fun z hz => by dsimp [V_out]; rw [ite_eq_left (le_of_lt hz)])⟩
      · have hS : w ∈ S_op := by change ρ / 4 < dist w x; linarith [le_of_not_gt hlt]
        have hm := hSo.mem_nhds hS
        exact ⟨((hginv_cd.mul hVext_cd.1).contDiffAt hm).congr_of_eventuallyEq (Filter.eventually_of_mem hm fun z hz => (hVout_eq_ext z hz).1),
               ((hVext_cd.2.1.sub hgx_cd).contDiffAt hm).congr_of_eventuallyEq (Filter.eventually_of_mem hm fun z hz => (hVout_eq_ext z hz).2.1),
               ((hVext_cd.2.2.sub hgy_cd).contDiffAt hm).congr_of_eventuallyEq (Filter.eventually_of_mem hm fun z hz => (hVout_eq_ext z hz).2.2)⟩
    exact ⟨contDiff_iff_contDiffAt.mpr fun w => (hcd_all w).1,
           contDiff_iff_contDiffAt.mpr fun w => (hcd_all w).2.1,
           contDiff_iff_contDiffAt.mpr fun w => (hcd_all w).2.2⟩
  have hgd_rel : ∀ z ∈ S_op, ∀ d : ℂ,
      (starRingEnd ℂ (ginv z) * deriv (fun a : ℝ => ginv (z + d * (a : ℂ))) 0).im =
      -(starRingEnd ℂ (g z) * deriv (fun a : ℝ => g (z + d * (a : ℂ))) 0).im := fun z hz d => by
    have hd := hasDerivAt_on_open_line hSo ((hg_cd.of_le le_top).differentiableOn smTop_ne_zero) hz d
    have hcd : HasDerivAt (fun a : ℝ => ginv (z + d * (a : ℂ))) (starRingEnd ℂ (fderiv ℝ g z d)) 0 :=
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hd
    rw [hcd.deriv, hd.deriv]; dsimp [ginv]; rw [Complex.conj_conj,
      ← show starRingEnd ℂ (starRingEnd ℂ (g z) * fderiv ℝ g z d) = g z * starRingEnd ℂ (fderiv ℝ g z d) by
        rw [map_mul, Complex.conj_conj],
      Complex.conj_im]
  have hVout_ext_ev : ∀ z : ℂ, ρ + 1 / 2 < dist z x →
      ∀ᶠ w : ℂ in nhds z, V_out.1 w = ginv w ∧ V_out.2.1 w = -gx w ∧ V_out.2.2 w = -gy w := fun z hz =>
    Filter.eventually_of_mem ((isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds
      (show ρ + 1 / 2 < dist z x from hz)) fun w hw => by
      change ρ + 1 / 2 < dist w x at hw
      obtain ⟨h1, h2, h3⟩ := hVout_eq_ext w (by change ρ / 4 < dist w x; linarith)
      have hη0' : unitRamp (ρ + 1 / 2) (ρ + η) (dist w x) = 0 :=
        unitRamp_eq_zero (by linarith) (Or.inr ⟨by linarith, by linarith⟩)
      have hVe : V_ext.1 w = 1 ∧ V_ext.2.1 w = 0 ∧ V_ext.2.2 w = 0 := by
        have h12 : ¬dist w x ≤ 1 / 2 := by linarith
        dsimp only [V_ext, collarField]
        exact ⟨by rw [ite_eq_right h12, hη0']; simp,
               by rw [ite_eq_right h12, hη0']; simp,
               by rw [ite_eq_right h12, hη0']; simp⟩
      exact ⟨by rw [h1, hVe.1, mul_one], by rw [h2, hVe.2.1, zero_sub], by rw [h3, hVe.2.2, zero_sub]⟩
  let R₀ : ℝ := ‖x‖ + ρ + 2
  have hcore_fn : ∀ z : ℂ, R₀ ≤ ‖z‖ → ‖V_out.1 z‖ = 1 ∧ covX V_out z = 0 ∧ covY V_out z = 0 ∧ magB V_out z = 0 := fun z hz => by
    have hdist_gt : ρ + 1 / 2 < dist z x := by rw [dist_eq_norm]; linarith [norm_sub_norm_le z x]
    have hpg := pure_gauge_inv_zero hSo (hg_cd.of_le le_top) hg_unit (by change ρ / 4 < dist z x; linarith)
    have hev := hVout_ext_ev z hdist_gt
    have hcx_eq : covX V_out z = covX (ginv, fun w => -gx w, fun w => -gy w) z := by
      unfold covX
      have hd1 := deriv_line_eq_of_nhds_eq (1 : ℂ) (hev.mono fun _ ha => ha.1)
      simp only [one_mul] at hd1
      rw [hd1, hev.self_of_nhds.1, hev.self_of_nhds.2.1]
    have hcy_eq : covY V_out z = covY (ginv, fun w => -gx w, fun w => -gy w) z := by
      unfold covY
      rw [deriv_line_eq_of_nhds_eq Complex.I (hev.mono fun _ ha => ha.1),
        hev.self_of_nhds.1, hev.self_of_nhds.2.2]
    have hB_eq : magB V_out z = magB (ginv, fun w => -gx w, fun w => -gy w) z := by
      unfold magB dx dy
      have hd1 := deriv_line_eq_of_nhds_eq (1 : ℂ) (hev.mono fun _ ha => ha.2.2)
      simp only [one_mul] at hd1
      rw [hd1, deriv_line_eq_of_nhds_eq Complex.I (hev.mono fun _ ha => ha.2.1)]
    exact ⟨by rw [hev.self_of_nhds.1]; exact hpg.1, hcx_eq.trans hpg.2.1, hcy_eq.trans hpg.2.2.1, hB_eq.trans hpg.2.2.2⟩
  have hcore_out : core V_out := ⟨R₀, by positivity, hcore_fn⟩
  have hdeg_out : deg V_out = (m : ℝ) := by
    rw [core_deg_eq_flux hok_out (by positivity) hcore_fn]
    have hsub_b : Metric.ball x (ρ + 1) ⊆ Metric.ball (0 : ℂ) (R₀ + 1) := fun z hz => by
      rw [Metric.mem_ball, dist_zero_right]
      have h1 := Metric.mem_ball.mp hz; rw [dist_eq_norm] at h1
      have h2 := norm_add_le (z - x) x; simp only [sub_add_cancel] at h2
      dsimp [R₀]; linarith
    have heq_flux : (∫ z in Metric.ball (0 : ℂ) (R₀ + 1), magB V_out z) = ∫ z in Metric.ball x (ρ + 1), magB V_out z := by
      have h1 := setIntegral_union (f := magB V_out) disjoint_sdiff_self_right (measurableSet_ball.diff measurableSet_ball)
        (int_on_ball (magB_cont hok_out) x (ρ + 1)) ((int_on_ball (magB_cont hok_out) 0 (R₀ + 1)).mono_set sdiff_subset)
      rw [union_sdiff_cancel hsub_b] at h1
      have h0 : (∫ z in Metric.ball (0 : ℂ) (R₀ + 1) \ Metric.ball x (ρ + 1), magB V_out z) = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun z ⟨_, hz2⟩ => by
          have hgt : ρ + 1 ≤ dist z x := by simpa [Metric.mem_ball, not_lt] using hz2
          have hpg := pure_gauge_inv_zero hSo (hg_cd.of_le le_top) hg_unit (by change ρ / 4 < dist z x; linarith)
          have hev := hVout_ext_ev z (by linarith)
          unfold magB dx dy
          have hd1 := deriv_line_eq_of_nhds_eq (1 : ℂ) (hev.mono fun _ ha => ha.2.2)
          simp only [one_mul] at hd1
          rw [hd1, deriv_line_eq_of_nhds_eq Complex.I (hev.mono fun _ ha => ha.2.1)]
          exact hpg.2.2.2
      linarith
    rw [heq_flux]; change (∫ z in Metric.ball x (ρ + 1), (dx V_out.2.2 z - dy V_out.2.1 z)) / (2 * Real.pi) = (m : ℝ)
    rw [green_disc_center (hok_out.2.1.of_le two_le_smTop) (hok_out.2.2.of_le two_le_smTop) x (by linarith)]
    have hint_eq : ∀ θ : ℝ,
        (ρ + 1) * (-V_out.2.1 (x + ((ρ + 1 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) * Real.sin θ +
          V_out.2.2 (x + ((ρ + 1 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) * Real.cos θ) =
        (m : ℝ) + deriv T θ := fun θ => by
      let z := x + ((ρ + 1 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
      have hdz : dist z x = ρ + 1 := by
        dsimp [z]; rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by linarith), mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hS : z ∈ S_op := by change ρ / 4 < dist z x; linarith
      obtain ⟨_, h2, h3⟩ := (hVout_ext_ev z (by linarith)).self_of_nhds
      have hre : (z - x).re = (ρ + 1) * Real.cos θ := by
        dsimp [z]; rw [add_sub_cancel_left, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
      have him : (z - x).im = (ρ + 1) * Real.sin θ := by
        dsimp [z]; rw [add_sub_cancel_left, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
      have hnm : ‖z - x‖ = ρ + 1 := by rw [← dist_eq_norm, hdz]
      rw [h2, h3]; dsimp [gx, gy]
      rw [hg_dx z hS, hg_dy z hS, hnm, him, hre, deriv_trig_arg_polar hT x (by linarith) θ]
      field_simp [(by linarith : ρ + 1 ≠ 0)]
      have hsc := Real.sin_sq_add_cos_sq θ
      linear_combination ((m : ℝ) + deriv T θ) * hsc
    have hT'_int : ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv T θ = 0 := by
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun θ _ => (hT.contDiff.differentiable (by simp) θ).hasDerivAt)
        ((hT.contDiff.continuous_deriv (by simp)).intervalIntegrable (μ := volume) 0 (2 * Real.pi))
      rw [this, show (2 * Real.pi : ℝ) = 0 + 2 * Real.pi by ring, hT.periodic 0, sub_self]
    rw [intervalIntegral.integral_congr (fun θ _ => hint_eq θ),
      intervalIntegral.integral_add intervalIntegrable_const
        ((hT.contDiff.continuous_deriv (by simp)).intervalIntegrable (μ := volume) 0 (2 * Real.pi)),
      intervalIntegral.integral_const, smul_eq_mul, hT'_int]
    field_simp [Real.pi_pos.ne']; ring
  have hβ_en : 2 * Real.pi * beta s * |(m : ℝ)| ≤ en s V_out := by
    have hbd_below : BddBelow {q : ℝ | ∃ k : ℤ, 0 < k ∧ ∃ F : Field, okS F ∧ core F ∧ deg F = (k : ℝ) ∧ q = en s F / (2 * Real.pi * (k : ℝ))} :=
      ⟨0, fun q ⟨k, hk, F, _, _, _, hq⟩ => by
        rw [hq]; exact div_nonneg (integral_nonneg fun z => dens_nonneg (by linarith) F z)
          (mul_pos (by linarith [Real.pi_pos]) (Int.cast_pos.mpr hk)).le⟩
    rcases lt_or_gt_of_ne hm0 with hneg | hpos
    · have hpos' : (0 : ℤ) < -m := by omega
      have hok_c := conjField_okS hok_out
      have hcore_c := conjField_core hok_out hcore_out
      have hdeg_c : deg (conjField V_out) = ((-m : ℤ) : ℝ) := by
        unfold deg degreeDensity
        have heq : (fun z => (magB (conjField V_out) z * (1 - ‖trunc (conjField V_out) z‖ ^ 2) +
            2 * Complex.im (starRingEnd ℂ (dxT (conjField V_out) z) * dyT (conjField V_out) z)) / (2 * Real.pi)) =
            fun z => -((magB V_out z * (1 - ‖trunc V_out z‖ ^ 2) +
              2 * Complex.im (starRingEnd ℂ (dxT V_out z) * dyT V_out z)) / (2 * Real.pi)) := funext fun z => by
          have hB : magB (conjField V_out) z = -magB V_out z :=
            conjField_magB (hok_out.2.1.differentiable smTop_ne_zero) (hok_out.2.2.differentiable smTop_ne_zero) z
          have ht : ∀ w, trunc (conjField V_out) w = starRingEnd ℂ (trunc V_out w) := fun w => by
            unfold trunc conjField; by_cases h : ‖V_out.1 w‖ ≤ 1
            · simp [ite_eq_left h]
            · simp [ite_eq_right h, map_div₀, Complex.conj_ofReal]
          have hdirT : ∀ d : ℂ,
              (deriv (fun a : ℝ => trunc (conjField V_out) (z + d * (a : ℂ))) 0) =
              starRingEnd ℂ (deriv (fun a : ℝ => trunc V_out (z + d * (a : ℂ))) 0) := fun d => by
            have he_fn : (fun a : ℝ => trunc (conjField V_out) (z + d * (a : ℂ))) =
                fun a : ℝ => starRingEnd ℂ (trunc V_out (z + d * (a : ℂ))) := funext fun a => ht _
            rw [he_fn]
            by_cases hd : DifferentiableAt ℝ (fun a : ℝ => trunc V_out (z + d * (a : ℂ))) 0
            · exact (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hd.hasDerivAt).deriv
            · have hnd : ¬DifferentiableAt ℝ (fun a : ℝ => starRingEnd ℂ (trunc V_out (z + d * (a : ℂ)))) 0 := fun hc => hd (by
                have h1 := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hc.hasDerivAt).differentiableAt
                have hfun : (Complex.conjCLE.toContinuousLinearMap ∘ fun b : ℝ => starRingEnd ℂ (trunc V_out (z + d * (b : ℂ)))) =
                    fun a : ℝ => trunc V_out (z + d * (a : ℂ)) := funext fun a => by
                  simp only [Function.comp_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, Complex.conj_conj]
                rwa [hfun] at h1)
              rw [deriv_zero_of_not_differentiableAt hnd, deriv_zero_of_not_differentiableAt hd, map_zero]
          have hdxT : dxT (conjField V_out) z = starRingEnd ℂ (dxT V_out z) := by
            unfold dxT; rw [ht z]
            have h1 := hdirT 1; simp only [one_mul] at h1; rw [h1]
            dsimp [conjField]; simp [map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal]
          have hdyT : dyT (conjField V_out) z = starRingEnd ℂ (dyT V_out z) := by
            unfold dyT; rw [ht z, hdirT Complex.I]
            dsimp [conjField]; simp [map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal]
          have him : (dxT V_out z * starRingEnd ℂ (dyT V_out z)).im =
              -(starRingEnd ℂ (dxT V_out z) * dyT V_out z).im := by
            have h1 := congr_arg Complex.im (show starRingEnd ℂ (starRingEnd ℂ (dxT V_out z) * dyT V_out z) =
              dxT V_out z * starRingEnd ℂ (dyT V_out z) by rw [map_mul, Complex.conj_conj])
            rw [Complex.conj_im] at h1; exact h1.symm
          rw [hB, ht z, hdxT, hdyT, Complex.norm_conj, Complex.conj_conj, him]; ring
        rw [heq, integral_neg]
        change -deg V_out = ((-m : ℤ) : ℝ)
        rw [hdeg_out]; push_cast; ring
      have hle := csInf_le hbd_below ⟨-m, hpos', conjField V_out, hok_c, hcore_c, hdeg_c, rfl⟩
      have hen_c : en s (conjField V_out) = en s V_out := by
        unfold en; exact integral_congr_ae (ae_of_all _ fun z => conjField_dens s hok_out z)
      rw [hen_c] at hle
      rw [abs_of_neg (Int.cast_lt_zero.mpr hneg)]
      have h1 := (le_div_iff₀ (by positivity : 0 < 2 * Real.pi * ((-m : ℤ) : ℝ))).mp hle
      push_cast at h1
      have h2 : 2 * Real.pi * beta s * -(m : ℝ) = beta s * (2 * Real.pi * -(m : ℝ)) := by ring
      rw [h2]; exact h1
    · have hle := csInf_le hbd_below ⟨m, hpos, V_out, hok_out, hcore_out, hdeg_out, rfl⟩
      rw [abs_of_pos (Int.cast_pos.mpr hpos)]
      have h1 := (le_div_iff₀ (by positivity : 0 < 2 * Real.pi * (m : ℝ))).mp hle
      have h2 : 2 * Real.pi * beta s * (m : ℝ) = beta s * (2 * Real.pi * (m : ℝ)) := by ring
      rw [h2]; exact h1
  have hVext_ok_on : ∀ w : ℂ, ρ / 2 < dist w x → dens s V_out w = dens s V_ext w := fun w hw => by
    have hS : w ∈ S_op := by change ρ / 4 < dist w x; linarith
    have hV2_eq : ∀ z ∈ S_op, V_out.2.1 z = V_ext.2.1 z + (starRingEnd ℂ (ginv z) * deriv (fun a : ℝ => ginv (z + (a : ℂ))) 0).im :=
      fun z hz => by
        rw [(hVout_eq_ext z hz).2.1]; dsimp [gx]
        have h1 := hgd_rel z hz 1; simp only [one_mul] at h1; rw [h1]; ring
    have hV3_eq : ∀ z ∈ S_op, V_out.2.2 z = V_ext.2.2 z + (starRingEnd ℂ (ginv z) * deriv (fun a : ℝ => ginv (z + Complex.I * (a : ℂ))) 0).im :=
      fun z hz => by rw [(hVout_eq_ext z hz).2.2]; dsimp [gy]; rw [hgd_rel z hz Complex.I]; ring
    have hVext_d : DifferentiableAt ℝ V_ext.1 w := (hVext_cd.1.contDiffAt (hSo.mem_nhds hS)).differentiableAt smTop_ne_zero
    have hdir : ∀ d : ℂ, deriv (fun a : ℝ => V_out.1 (w + d * (a : ℂ))) 0 -
        Complex.I * ((V_ext.2.1 w * d.re + V_ext.2.2 w * d.im -
          (starRingEnd ℂ (g w) * deriv (fun a : ℝ => g (w + d * (a : ℂ))) 0).im : ℝ) : ℂ) * V_out.1 w =
        ginv w * (deriv (fun a : ℝ => V_ext.1 (w + d * (a : ℂ))) 0 -
          Complex.I * ((V_ext.2.1 w * d.re + V_ext.2.2 w * d.im : ℝ) : ℂ) * V_ext.1 w) := fun d => by
      have hc : ContinuousAt (fun a : ℝ => w + d * (a : ℂ)) 0 := by fun_prop
      have hev : (fun a : ℝ => V_out.1 (w + d * (a : ℂ))) =ᶠ[nhds 0]
          fun a => ginv (w + d * (a : ℂ)) * V_ext.1 (w + d * (a : ℂ)) :=
        (hc.eventually (by simpa using hSo.mem_nhds hS)).mono fun a ha => (hVout_eq_ext _ ha).1
      have h1 := hasDerivAt_on_open_line hSo hginv_d hS d
      have h2 := hasDerivAt_on_open_line hSo (hVext_cd.1.differentiableOn smTop_ne_zero) hS d
      rw [((h1.mul h2).congr_of_eventuallyEq hev).deriv, (hVout_eq_ext w hS).1, h2.deriv]
      have hgi_im := unit_deriv_eq_I_im hSo hginv_d hginv_u hS d
      rw [h1.deriv] at hgi_im
      rw [hgi_im, ← h1.deriv, hgd_rel w hS d]
      simp only [Complex.ofReal_zero, mul_zero, add_zero]; push_cast; ring
    have hcx : covX V_out w = ginv w * covX V_ext w := by
      unfold covX; rw [(hVout_eq_ext w hS).2.1]
      simpa only [one_mul, Complex.one_re, Complex.one_im, mul_one, mul_zero, add_zero, sub_eq_add_neg, gx] using hdir 1
    have hcy : covY V_out w = ginv w * covY V_ext w := by
      unfold covY; rw [(hVout_eq_ext w hS).2.2]
      simpa only [Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, sub_eq_add_neg, gy] using hdir Complex.I
    have hB := gauge_magB_eq hSo (hginv_cd.of_le two_le_smTop) hginv_u hV2_eq hV3_eq
      (hVext_cd.2.1.differentiableOn smTop_ne_zero)
      (hVext_cd.2.2.differentiableOn smTop_ne_zero) hS
    unfold dens; rw [hcx, hcy, hB, (hVout_eq_ext w hS).1, norm_mul, norm_mul, norm_mul, hginv_u w hS, one_mul, one_mul, one_mul]
  have hen_eq : en s V_out =
      (∫ z in Metric.ball x ρ, dens s U z) +
      (∫ z in Metric.ball x (ρ + η) \ Metric.ball x ρ, dens s V_ext z) +
      (∫ z in Metric.ball x (ρ + 1 / 2) \ Metric.ball x (ρ + η), dens s V_ext z) := by
    have htot : en s V_out = ∫ z in Metric.ball x (ρ + 1 / 2), dens s V_out z := by
      unfold en; rw [← integral_indicator measurableSet_ball]
      refine integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr (MeasureTheory.Measure.addHaar_sphere volume x (ρ + 1 / 2))] with z hns
      by_cases hm : z ∈ Metric.ball x (ρ + 1 / 2)
      · exact (Set.indicator_of_mem hm _).symm
      · rw [Set.indicator_of_notMem hm]
        have hgt : ρ + 1 / 2 < dist z x := lt_of_le_of_ne (by simpa [Metric.mem_ball, not_lt] using hm)
          (Ne.symm (by
            have h1 : z ∉ Metric.sphere x (ρ + 1 / 2) := hns
            rw [Metric.mem_sphere] at h1; exact h1))
        have hpg := pure_gauge_inv_zero hSo (hg_cd.of_le le_top) hg_unit (by change ρ / 4 < dist z x; linarith)
        have hev := hVout_ext_ev z hgt
        unfold dens covX covY magB dx dy
        have hd1 := deriv_line_eq_of_nhds_eq (1 : ℂ) (hev.mono fun _ ha => ha.1)
        have hd2 := deriv_line_eq_of_nhds_eq (1 : ℂ) (hev.mono fun _ ha => ha.2.2)
        simp only [one_mul] at hd1 hd2
        rw [hd1, deriv_line_eq_of_nhds_eq Complex.I (hev.mono fun _ ha => ha.1),
            hd2, deriv_line_eq_of_nhds_eq Complex.I (hev.mono fun _ ha => ha.2.1),
            hev.self_of_nhds.1, hev.self_of_nhds.2.1, hev.self_of_nhds.2.2]
        unfold covX covY magB dx dy at hpg
        rw [hpg.1, hpg.2.1, hpg.2.2.1, hpg.2.2.2]; norm_num
    have hi := int_on_ball (dens_cont (s := s) hok_out) x (ρ + 1 / 2)
    have hs1 : Metric.ball x ρ ⊆ Metric.ball x (ρ + η) := Metric.ball_subset_ball (by linarith)
    have hs2 : Metric.ball x (ρ + η) ⊆ Metric.ball x (ρ + 1 / 2) := Metric.ball_subset_ball (by linarith)
    have hsp1 := setIntegral_union (f := dens s V_out) disjoint_sdiff_self_right (measurableSet_ball.diff measurableSet_ball)
      (hi.mono_set (hs1.trans hs2)) (hi.mono_set (sdiff_subset.trans hs2))
    rw [union_sdiff_cancel hs1] at hsp1
    have hsp2 := setIntegral_union (f := dens s V_out) disjoint_sdiff_self_right (measurableSet_ball.diff measurableSet_ball)
      (hi.mono_set hs2) (hi.mono_set sdiff_subset)
    rw [union_sdiff_cancel hs2] at hsp2
    have he1 : (∫ z in Metric.ball x ρ, dens s V_out z) = ∫ z in Metric.ball x ρ, dens s U z :=
      setIntegral_congr_fun measurableSet_ball fun z hz => by
        have hm : {w : ℂ | dist w x < ρ} ∈ nhds z :=
          (isOpen_lt (continuous_id.dist continuous_const) continuous_const).mem_nhds (Metric.mem_ball.mp hz)
        have hev : ∀ᶠ w : ℂ in nhds z, V_out.1 w = U.1 w ∧ V_out.2.1 w = U.2.1 w ∧ V_out.2.2 w = U.2.2 w :=
          Filter.eventually_of_mem hm fun w hw =>
            ⟨by dsimp [V_out]; rw [ite_eq_left (le_of_lt hw)],
             by dsimp [V_out]; rw [ite_eq_left (le_of_lt hw)],
             by dsimp [V_out]; rw [ite_eq_left (le_of_lt hw)]⟩
        unfold dens covX covY magB dx dy
        have hd1 := deriv_line_eq_of_nhds_eq (1 : ℂ) (hev.mono fun _ ha => ha.1)
        have hd2 := deriv_line_eq_of_nhds_eq (1 : ℂ) (hev.mono fun _ ha => ha.2.2)
        simp only [one_mul] at hd1 hd2
        rw [hd1, deriv_line_eq_of_nhds_eq Complex.I (hev.mono fun _ ha => ha.1),
            hd2, deriv_line_eq_of_nhds_eq Complex.I (hev.mono fun _ ha => ha.2.1),
            hev.self_of_nhds.1, hev.self_of_nhds.2.1, hev.self_of_nhds.2.2]
    have he2 : (∫ z in Metric.ball x (ρ + η) \ Metric.ball x ρ, dens s V_out z) =
        ∫ z in Metric.ball x (ρ + η) \ Metric.ball x ρ, dens s V_ext z :=
      setIntegral_congr_fun (measurableSet_ball.diff measurableSet_ball) fun z ⟨_, hz2⟩ =>
        hVext_ok_on z (by have h1 : ρ ≤ dist z x := (by simpa [Metric.mem_ball, not_lt] using hz2); linarith)
    have he3 : (∫ z in Metric.ball x (ρ + 1 / 2) \ Metric.ball x (ρ + η), dens s V_out z) =
        ∫ z in Metric.ball x (ρ + 1 / 2) \ Metric.ball x (ρ + η), dens s V_ext z :=
      setIntegral_congr_fun (measurableSet_ball.diff measurableSet_ball) fun z ⟨_, hz2⟩ =>
        hVext_ok_on z (by have h1 : ρ + η ≤ dist z x := (by simpa [Metric.mem_ball, not_lt] using hz2); linarith)
    linarith
  have hcm := collar_main_integral_bound hs hMst hMst1 (x := x) (r := ρ) (r₀ := ρ + 1 / 2) (r₁ := ρ + η)
    (c₀ := 1) (W := W) (by linarith) (Or.inr rfl) hW1_cd hW2_cd hW3_cd hW17
    (by rw [abs_of_neg (by linarith)]; linarith) (by rw [abs_of_neg (by linarith)]; linarith)
    (Or.inr ⟨by linarith, by linarith, le_rfl⟩)
  simp only [min_eq_right (by linarith : ρ + η ≤ ρ + 1 / 2), max_eq_left (by linarith : ρ + η ≤ ρ + 1 / 2),
    ite_eq_right one_ne_zero] at hcm
  have hbl := collar_blend_integral_bound hs hMst hMst1 (by positivity : 0 ≤ M_W) (by positivity : 0 ≤ L_W)
    (x := x) (r := ρ) (r₀ := ρ + 1 / 2) (r₁ := ρ + η) (c₀ := 1) (W := W)
    (by linarith) (by linarith) (by rw [abs_of_neg (by linarith)]; exact le_min (by linarith) (by linarith))
    (fun q hq1 hq2 => by
      have hqhi : q < ρ + η := by simpa [max_eq_left (by linarith : ρ ≤ ρ + η)] using hq2
      filter_upwards [(isOpen_lt continuous_id continuous_const).mem_nhds hqhi] with u hu
      exact unitRamp_eq_one (by linarith) (Or.inr ⟨by linarith, hu.le⟩))
    hW1_cd hW2_cd hW3_cd
    (fun w hw1 hw2 => by
      have h1 := hblend_bd w (by
        rw [min_eq_right (by linarith : ρ ≤ ρ + η)] at hw1; rw [max_eq_left (by linarith : ρ ≤ ρ + η)] at hw2
        rw [abs_of_pos (by linarith)]; linarith)
      dsimp only [M_W, L_W]
      rw [abs_of_neg (by linarith : ρ - (ρ + η) < 0), neg_sub, add_sub_cancel_left]
      exact h1)
  simp only [min_eq_right (by linarith : ρ ≤ ρ + η), max_eq_left (by linarith : ρ ≤ ρ + η),
    abs_of_neg (by linarith : ρ - (ρ + η) < 0), neg_sub] at hbl
  have hcoef_nn : 0 ≤ 1024 * Mst ^ 2 + 288 + 9 * s := by positivity
  have hEWm := mul_le_mul_of_nonneg_left hEW hcoef_nn
  have hcm' : (∫ z in Metric.ball x (ρ + 1 / 2) \ Metric.ball x (ρ + η), dens s V_ext z) ≤
      (1024 * Mst ^ 2 + 288 + 9 * s) * (ρ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        tangA x W (x + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ 2 +
        ‖(ρ : ℂ)⁻¹ * deriv (fun τ : ℝ => W.1 (x + (ρ : ℂ) * Complex.exp (Complex.I * (τ : ℂ)))) θ -
          Complex.I * (tangA x W (x + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) : ℂ) *
          W.1 (x + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 +
        ‖W.1 (x + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) - 1‖ ^ 2) :=
    hcm.trans_eq (by ring)
  have hbl' : (∫ z in Metric.ball x (ρ + η) \ Metric.ball x ρ, dens s V_ext z) ≤ K_bl * (4 * Real.pi * ρ) * η :=
    hbl.trans_eq (by dsimp only [K_bl]; ring)
  have hsum_le : (1024 * Mst ^ 2 + 288 + 9 * s) * (4 * C₀ * J_val + 2 * Real.pi * (ρ * 110 + 20) * (M_d + 2) * η) +
      K_bl * (4 * Real.pi * ρ) * η ≤ C_col * J_val + K_tot * η := by
    have : C_col * J_val + K_tot * η =
        (1024 * Mst ^ 2 + 288 + 9 * s) * (4 * C₀ * J_val + 2 * Real.pi * (ρ * 110 + 20) * (M_d + 2) * η) +
        K_bl * (4 * Real.pi * ρ) * η + J_val := by dsimp [C_col, K_tot]; ring
    linarith [hJnn]
  linarith [hβ_en, hen_eq, hcm', hbl', hEWm, hsum_le]

/-- Step 4 of `exists_good_collar_step`: inward collar competitor `V` on `B_ρ(x)`. -/
private lemma collar_step_inward_V {s ρ C₀ Mst J_val M_d t γ : ℝ} {x : ℂ} {U : Field}
    {φ : ℝ → ℝ} {m : ℤ}
    (hs : 1 ≤ s) (hρ_ge4 : 4 ≤ ρ) (hC₀ : 0 < C₀) (hMst1 : 1 ≤ Mst)
    (hMst : ∀ (a b q : ℝ), a ≠ b → |deriv (unitRamp a b) q| ≤ Mst / |b - a|)
    (hok : okS U) (hJnn : 0 ≤ J_val)
    (hU_17 : ∀ z : ℂ, ‖U.1 z‖ ^ 2 ≤ 17)
    (hφ_cd : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) φ)
    (hφ_per : ∀ θ : ℝ, φ (θ + 2 * Real.pi) = φ θ + 2 * Real.pi * (m : ℝ))
    (hEφ_le : ρ * (∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖Complex.exp (-Complex.I * (φ θ : ℂ)) * U.1 (x + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) - 1‖ ^ 2 +
      ‖(ρ : ℂ)⁻¹ * deriv (fun τ : ℝ => U.1 (x + (ρ : ℂ) * Complex.exp (Complex.I * (τ : ℂ)))) θ -
        Complex.I * (tangA x U (x + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) : ℂ) *
        U.1 (x + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 +
      (tangA x U (x + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) - ρ⁻¹ * deriv φ θ) ^ 2) ≤ 4 * C₀ * J_val)
    (hMd1 : 1 ≤ M_d) (hm_le : |(m : ℝ)| ≤ M_d)
    (hMU0 : ∀ z ∈ Metric.closedBall x (ρ + 1), ‖fderiv ℝ U.1 z‖ ≤ M_d)
    (hMA1 : ∀ z ∈ Metric.closedBall x (ρ + 1), |U.2.1 z| ≤ M_d)
    (hMA2 : ∀ z ∈ Metric.closedBall x (ρ + 1), |U.2.2 z| ≤ M_d)
    (hMB0 : ∀ z ∈ Metric.closedBall x (ρ + 1), |magB U z| ≤ M_d)
    (hMdA1 : ∀ z ∈ Metric.closedBall x (ρ + 1), ‖fderiv ℝ U.2.1 z‖ ≤ M_d)
    (hMdA2 : ∀ z ∈ Metric.closedBall x (ρ + 1), ‖fderiv ℝ U.2.2 z‖ ≤ M_d)
    (hψ'_bd : ∀ θ : ℝ, |deriv (fun τ => φ τ - (m : ℝ) * τ) θ| ≤ M_d)
    (hγ0 : 0 < γ) :
    let C_col : ℝ := 4 * C₀ * (1024 * Mst ^ 2 + 288 + 9 * s) + 1
    ∃ (V : Field) (g : ℂ → ℂ),
      okS V ∧
      ContDiffOn ℝ ⊤ g {w | ρ / 2 < dist w x} ∧
      (∀ w : ℂ, ρ / 2 < dist w x → ‖g w‖ = 1) ∧
      (∀ w : ℂ, ρ < dist w x → V.1 w = g w * U.1 w ∧
        V.2.1 w = U.2.1 w + (starRingEnd ℂ (g w) * deriv (fun a : ℝ => g (w + (a : ℂ))) 0).im ∧
        V.2.2 w = U.2.2 w + (starRingEnd ℂ (g w) * deriv (fun a : ℝ => g (w + Complex.I * (a : ℂ))) 0).im) ∧
      (∀ z ∈ Metric.ball x (t + 1), ‖V.1 z‖ ^ 2 ≤ 17) ∧
      (∫ z in Metric.ball x ρ, dens s V z) ≤ C_col * J_val + γ ∧
      (∫ z in Metric.ball x ρ, (magB U z - magB V z)) = 2 * Real.pi * (m : ℝ) := by
  intro C_col
  have hρ_pos : 0 < ρ := by linarith
  let S_op : Set ℂ := {w : ℂ | ρ / 4 < dist w x}
  let γ_c : ℝ → ℂ := fun θ => x + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  have hγ_cd : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) γ_c :=
    contDiff_const.add (contDiff_const.mul ((Complex.contDiff_exp.of_le le_top).comp
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.of_le le_top))))
  let M_W : ℝ := 100 * M_d + 100
  let L_W : ℝ := 60 * M_d + 60
  let K_bl : ℝ := (2 * (2 * M_W + Mst * L_W + M_W ^ 2) ^ 2 + (2 * M_W + 2 * Mst * L_W) ^ 2 + s * (1 + M_W ^ 2) ^ 2 / 4) / 2
  let K_tot : ℝ := K_bl * (4 * Real.pi * ρ) + (1024 * Mst ^ 2 + 288 + 9 * s) * 2 * Real.pi * (ρ * 110 + 20) * (M_d + 2)
  let δ_s : ℝ := min (γ / (2 * (K_tot + 1))) (1 / 32)
  have hδs0 : 0 < δ_s := lt_min (by positivity) (by norm_num)
  have hδs1 : δ_s < 1 / 16 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨_T, g, W, _hT, hg_cd, hg_unit, _hg_dx, _hg_dy, hW_rel, hW1_cd, hW2_cd, hW3_cd, hW17, hEW, hfluxW, hblend_bd⟩ :=
    collar_step_build_W hs hρ_ge4 hC₀ hok hU_17 hφ_cd hφ_per hEφ_le hMd1 hm_le
      hMU0 hMA1 hMA2 hMB0 hMdA1 hMdA2 hψ'_bd hδs0 hδs1 hδs0 hδs1
  let V : Field := collarField x ρ (ρ - 1 / 2) (ρ - δ_s) 1 W
  have hokV : okS V := collarField_okS_inward (by linarith : (1 / 2 : ℝ) ≤ ρ / 4) (by linarith) (by linarith) (by linarith)
    hW1_cd hW2_cd hW3_cd
  have hV_out : ∀ w : ℂ, ρ < dist w x → V.1 w = g w * U.1 w ∧
      V.2.1 w = U.2.1 w + (starRingEnd ℂ (g w) * deriv (fun a : ℝ => g (w + (a : ℂ))) 0).im ∧
      V.2.2 w = U.2.2 w + (starRingEnd ℂ (g w) * deriv (fun a : ℝ => g (w + Complex.I * (a : ℂ))) 0).im := fun w hw => by
    have hS : w ∈ S_op := by change ρ / 4 < dist w x; linarith
    have hη1 : unitRamp (ρ - 1 / 2) (ρ - δ_s) (dist w x) = 1 :=
      unitRamp_eq_one (by linarith) (Or.inl ⟨by linarith, by linarith⟩)
    have hη2 : unitRamp (ρ - δ_s) ρ (dist w x) = 1 :=
      unitRamp_eq_one (by linarith) (Or.inl ⟨by linarith, by linarith⟩)
    have hVe : V.1 w = W.1 w ∧ V.2.1 w = W.2.1 w ∧ V.2.2 w = W.2.2 w := by
      dsimp only [V, collarField]
      have h12 : ¬dist w x ≤ 1 / 2 := by linarith
      exact ⟨by rw [ite_eq_right h12, hη1, hη2]; simp,
             by rw [ite_eq_right h12, hη1, hη2]; simp,
             by rw [ite_eq_right h12, hη1, hη2]; simp⟩
    exact ⟨hVe.1.trans (hW_rel w hS).1, hVe.2.1.trans (hW_rel w hS).2.1, hVe.2.2.trans (hW_rel w hS).2.2⟩
  refine ⟨V, g, hokV, hg_cd.mono fun w hw => by change ρ / 2 < dist w x at hw; change ρ / 4 < dist w x; linarith,
    fun w hw => hg_unit w (by change ρ / 4 < dist w x; linarith), hV_out, ?_, ?_, ?_⟩
  · intro z _
    by_cases h12 : dist z x < ρ - 1 / 2
    · have hV1 : V.1 z = 1 := by
        dsimp [V, collarField]; split_ifs with h
        · rfl
        · rw [unitRamp_eq_zero (by linarith) (Or.inl ⟨by linarith, h12.le⟩)]; simp
      rw [hV1, norm_one]; norm_num
    · have hS : z ∈ S_op := by push Not at h12; change ρ / 4 < dist z x; linarith
      have h12' : ¬ dist z x ≤ 1 / 2 := by change ρ / 4 < dist z x at hS; linarith
      have hη1 := unitRamp_bounds (by linarith : ρ - 1 / 2 ≠ ρ - δ_s) (dist z x)
      have hη2 := unitRamp_bounds (by linarith : ρ - δ_s ≠ ρ) (dist z x)
      have hWz : ‖W.1 z‖ ≤ Real.sqrt 17 := by
        rw [(hW_rel z hS).1, norm_mul, hg_unit z hS, one_mul]; exact Real.le_sqrt_of_sq_le (hU_17 z)
      have hcp_S : circleProj x ρ z ∈ S_op := by
        change ρ / 4 < dist (circleProj x ρ z) x; unfold circleProj
        have hne_zx : z - x ≠ 0 := sub_ne_zero.mpr (dist_pos.mp (by change ρ / 4 < dist z x at hS; linarith))
        rw [dist_eq_norm, add_sub_cancel_left, norm_div, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hρ_pos.le, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hne_zx)]; linarith
      have hWr : ‖(radialExt x ρ W).1 z‖ ≤ Real.sqrt 17 := by
        dsimp [radialExt]; rw [(hW_rel _ hcp_S).1, norm_mul, hg_unit _ hcp_S, one_mul]
        exact Real.le_sqrt_of_sq_le (hU_17 _)
      have h1_le : (1 : ℝ) ≤ Real.sqrt 17 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      have hnorm : ‖V.1 z‖ ≤ Real.sqrt 17 := by
        dsimp [V, collarField]; rw [ite_eq_right h12']
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, norm_one, mul_one,
          Real.norm_of_nonneg (by linarith [hη1.2]), Real.norm_of_nonneg hη1.1]
        have hmid : ‖((1 - unitRamp (ρ - δ_s) ρ (dist z x) : ℝ) : ℂ) * (radialExt x ρ W).1 z +
            (unitRamp (ρ - δ_s) ρ (dist z x) : ℂ) * W.1 z‖ ≤ Real.sqrt 17 :=
          (norm_add_le _ _).trans (by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg (by linarith [hη2.2]), Real.norm_of_nonneg hη2.1]; nlinarith)
        nlinarith
      nlinarith [norm_nonneg (V.1 z), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 17)]
  · have hsp1 := setIntegral_union (f := dens s V) disjoint_sdiff_self_right (measurableSet_ball.diff measurableSet_ball)
      ((int_on_ball (dens_cont hokV) x ρ).mono_set (Metric.ball_subset_ball (by linarith : ρ - 1 / 2 ≤ ρ)))
      ((int_on_ball (dens_cont hokV) x ρ).mono_set (sdiff_subset.trans (Metric.ball_subset_ball (by linarith : ρ - δ_s ≤ ρ))))
    rw [union_sdiff_cancel (Metric.ball_subset_ball (by linarith : ρ - 1 / 2 ≤ ρ - δ_s))] at hsp1
    have hsp2 := setIntegral_union (f := dens s V) disjoint_sdiff_self_right (measurableSet_ball.diff measurableSet_ball)
      ((int_on_ball (dens_cont hokV) x ρ).mono_set (Metric.ball_subset_ball (by linarith : ρ - δ_s ≤ ρ)))
      ((int_on_ball (dens_cont hokV) x ρ).mono_set sdiff_subset)
    rw [union_sdiff_cancel (Metric.ball_subset_ball (by linarith : ρ - δ_s ≤ ρ))] at hsp2
    have hP0 : (∫ z in Metric.ball x (ρ - 1 / 2), dens s V z) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun z hz => by
        have hop : ∀ᶠ w : ℂ in nhds z, dist w x < ρ - 1 / 2 :=
          (isOpen_lt (continuous_id.dist continuous_const) continuous_const).mem_nhds (Metric.mem_ball.mp hz)
        have hev : ∀ᶠ w : ℂ in nhds z, V.1 w = 1 ∧ V.2.1 w = 0 ∧ V.2.2 w = 0 := hop.mono fun w hw => by
          dsimp [V, collarField]; split_ifs with h
          · simp
          · rw [unitRamp_eq_zero (by linarith) (Or.inl ⟨by linarith, hw.le⟩),
                unitRamp_eq_zero (by linarith) (Or.inl ⟨by linarith, by linarith⟩)]; simp
        unfold dens covX covY magB dx dy
        have hd1 := deriv_line_eq_of_nhds_eq (1 : ℂ) (hev.mono fun _ ha => ha.1)
        have hd2 := deriv_line_eq_of_nhds_eq (1 : ℂ) (hev.mono fun _ ha => ha.2.2)
        simp only [one_mul] at hd1 hd2
        rw [hd1, deriv_line_eq_of_nhds_eq Complex.I (hev.mono fun _ ha => ha.1),
            hd2, deriv_line_eq_of_nhds_eq Complex.I (hev.mono fun _ ha => ha.2.1),
            hev.self_of_nhds.1, hev.self_of_nhds.2.1, hev.self_of_nhds.2.2]
        simp only [deriv_const]; norm_num
    have hcm := collar_main_integral_bound hs hMst hMst1 (x := x) (r := ρ) (r₀ := ρ - 1 / 2) (r₁ := ρ - δ_s)
      (c₀ := 1) (W := W) (by linarith) (Or.inr rfl) hW1_cd hW2_cd hW3_cd hW17
      (by rw [abs_of_pos (by linarith)]; linarith) (by rw [abs_of_pos (by linarith)]; linarith)
      (Or.inl ⟨by linarith, by linarith, by linarith⟩)
    simp only [min_eq_left (by linarith : ρ - 1 / 2 ≤ ρ - δ_s), max_eq_right (by linarith : ρ - 1 / 2 ≤ ρ - δ_s),
      ite_eq_right one_ne_zero] at hcm
    have hbl := collar_blend_integral_bound hs hMst hMst1 (by positivity : 0 ≤ M_W) (by positivity : 0 ≤ L_W)
      (x := x) (r := ρ) (r₀ := ρ - 1 / 2) (r₁ := ρ - δ_s) (c₀ := 1) (W := W)
      (by linarith) (by linarith) (by rw [abs_of_pos (by linarith)]; exact le_min (by linarith) (by linarith))
      (fun q hq1 _ => by
        have hqlo : ρ - δ_s < q := by simpa [min_eq_left (by linarith : ρ - δ_s ≤ ρ)] using hq1
        filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds hqlo] with u hu
        change ρ - δ_s < u at hu
        exact unitRamp_eq_one (by linarith) (Or.inl ⟨by linarith, by linarith⟩))
      hW1_cd hW2_cd hW3_cd
      (fun w hw1 hw2 => by
        have h1 := hblend_bd w (by
          rw [min_eq_left (by linarith : ρ - δ_s ≤ ρ)] at hw1; rw [max_eq_right (by linarith : ρ - δ_s ≤ ρ)] at hw2
          rw [abs_of_neg (by linarith)]; linarith)
        dsimp only [M_W, L_W]
        rw [abs_of_pos (by linarith : 0 < ρ - (ρ - δ_s)), sub_sub_cancel]
        exact h1)
    simp only [min_eq_left (by linarith : ρ - δ_s ≤ ρ), max_eq_right (by linarith : ρ - δ_s ≤ ρ),
      abs_of_pos (by linarith : 0 < ρ - (ρ - δ_s))] at hbl
    have hKδ : K_tot * δ_s ≤ γ / 2 := (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans
      ((mul_le_mul_of_nonneg_right (by linarith : K_tot ≤ K_tot + 1) (by positivity)).trans_eq
        (by field_simp [(by positivity : K_tot + 1 ≠ 0)]))
    have hcoef_nn : 0 ≤ 1024 * Mst ^ 2 + 288 + 9 * s := by positivity
    have hEWm := mul_le_mul_of_nonneg_left hEW hcoef_nn
    have hcm' : (∫ z in Metric.ball x (ρ - δ_s) \ Metric.ball x (ρ - 1 / 2), dens s V z) ≤
        (1024 * Mst ^ 2 + 288 + 9 * s) * (ρ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          tangA x W (x + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ 2 +
          ‖(ρ : ℂ)⁻¹ * deriv (fun τ : ℝ => W.1 (x + (ρ : ℂ) * Complex.exp (Complex.I * (τ : ℂ)))) θ -
            Complex.I * (tangA x W (x + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) : ℂ) *
            W.1 (x + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 +
          ‖W.1 (x + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) - 1‖ ^ 2) :=
      hcm.trans_eq (by ring)
    have hbl' : (∫ z in Metric.ball x ρ \ Metric.ball x (ρ - δ_s), dens s V z) ≤ K_bl * (4 * Real.pi * ρ) * δ_s :=
      hbl.trans_eq (by dsimp only [K_bl]; ring)
    have hsum_le : (1024 * Mst ^ 2 + 288 + 9 * s) * (4 * C₀ * J_val + 2 * Real.pi * (ρ * 110 + 20) * (M_d + 2) * δ_s) +
        K_bl * (4 * Real.pi * ρ) * δ_s ≤ C_col * J_val + K_tot * δ_s := by
      have : C_col * J_val + K_tot * δ_s =
          (1024 * Mst ^ 2 + 288 + 9 * s) * (4 * C₀ * J_val + 2 * Real.pi * (ρ * 110 + 20) * (M_d + 2) * δ_s) +
          K_bl * (4 * Real.pi * ρ) * δ_s + J_val := by dsimp [C_col, K_tot]; ring
      linarith [hJnn]
    linarith [hsp1, hsp2, hP0, hcm', hbl', hEWm, hsum_le, hKδ, hγ0]
  · have hsub := integral_sub (int_on_ball (magB_cont hok) x ρ) (int_on_ball (magB_cont hokV) x ρ)
    rw [hsub]
    change (∫ z in Metric.ball x ρ, (dx U.2.2 z - dy U.2.1 z)) - (∫ z in Metric.ball x ρ, (dx V.2.2 z - dy V.2.1 z)) = 2 * Real.pi * (m : ℝ)
    rw [green_disc_center (hok.2.1.of_le two_le_smTop) (hok.2.2.of_le two_le_smTop) x hρ_pos.le,
        green_disc_center (hokV.2.1.of_le two_le_smTop) (hokV.2.2.of_le two_le_smTop) x hρ_pos.le]
    have hcU : Continuous (fun θ : ℝ => ρ * (-U.2.1 (γ_c θ) * Real.sin θ + U.2.2 (γ_c θ) * Real.cos θ)) :=
      continuous_const.mul (((hok.2.1.continuous.comp hγ_cd.continuous).neg.mul Real.continuous_sin).add
        ((hok.2.2.continuous.comp hγ_cd.continuous).mul Real.continuous_cos))
    have hcV : Continuous (fun θ : ℝ => ρ * (-V.2.1 (γ_c θ) * Real.sin θ + V.2.2 (γ_c θ) * Real.cos θ)) :=
      continuous_const.mul (((hokV.2.1.continuous.comp hγ_cd.continuous).neg.mul Real.continuous_sin).add
        ((hokV.2.2.continuous.comp hγ_cd.continuous).mul Real.continuous_cos))
    rw [← intervalIntegral.integral_sub (hcU.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
      (hcV.intervalIntegrable (μ := volume) 0 (2 * Real.pi))]
    have heq : ∀ θ : ℝ,
        ρ * (-U.2.1 (γ_c θ) * Real.sin θ + U.2.2 (γ_c θ) * Real.cos θ) -
        ρ * (-V.2.1 (γ_c θ) * Real.sin θ + V.2.2 (γ_c θ) * Real.cos θ) =
        ρ * (tangA x U (γ_c θ) - tangA x W (γ_c θ)) := fun θ => by
      have hre : (γ_c θ - x).re = ρ * Real.cos θ := by
        dsimp [γ_c]; rw [add_sub_cancel_left, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
      have him : (γ_c θ - x).im = ρ * Real.sin θ := by
        dsimp [γ_c]; rw [add_sub_cancel_left, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
      have hnm : ‖γ_c θ - x‖ = ρ := by
        dsimp [γ_c]; rw [add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hρ_pos.le, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hVW : V.2.1 (γ_c θ) = W.2.1 (γ_c θ) ∧ V.2.2 (γ_c θ) = W.2.2 (γ_c θ) := by
        have hη1 : unitRamp (ρ - 1 / 2) (ρ - δ_s) (dist (γ_c θ) x) = 1 :=
          unitRamp_eq_one (by linarith) (Or.inl ⟨by linarith, by rw [dist_eq_norm, hnm]; linarith⟩)
        have hη2 : unitRamp (ρ - δ_s) ρ (dist (γ_c θ) x) = 1 :=
          unitRamp_eq_one (by linarith) (Or.inl ⟨by linarith, by rw [dist_eq_norm, hnm]⟩)
        dsimp [V, collarField]; rw [ite_eq_right (by rw [dist_eq_norm, hnm]; linarith), hη1, hη2]; simp
      unfold tangA; rw [hre, him, hnm, hVW.1, hVW.2]; field_simp [hρ_pos.ne']
    exact (intervalIntegral.integral_congr fun θ _ => heq θ).trans hfluxW

/-- Complete `DV1 + DV2` collar step witness for `dv3_step_of_collar`. -/
theorem exists_good_collar_step {s : ℝ} (hs : 1 ≤ s) :
    ∃ C_col : ℝ, 0 < C_col ∧
    ∀ {R δ ε : ℝ} {x : ℂ} {h : ℂ → ℝ} {U : Field},
      40 ≤ R → 0 < δ → δ ≤ 1 → 0 ≤ ε → ε ≤ 1 →
      ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) h →
      okS U → localMin s h U →
      ∀ {t : ℝ}, 4 ≤ t → t + 1 ≤ R →
      ∃ ρ : ℝ, t < ρ ∧ ρ < t + 1 / 2 ∧
      ∀ J : ℝ, J = 2 * ((∫ z in Metric.ball x (t + 1), dens s U z) - (∫ z in Metric.ball x t, dens s U z)) →
      ∃ m : ℤ,
        2 * Real.pi * beta s * |(m : ℝ)| ≤ (∫ z in Metric.ball x ρ, dens s U z) + C_col * J ∧
        ∀ γ : ℝ, 0 < γ → γ < 1 / 4 → ∃ (V : Field) (g : ℂ → ℂ),
          okS V ∧
          ContDiffOn ℝ ⊤ g {w | ρ / 2 < dist w x} ∧
          (∀ w : ℂ, ρ / 2 < dist w x → ‖g w‖ = 1) ∧
          (∀ w : ℂ, ρ < dist w x → V.1 w = g w * U.1 w ∧
            V.2.1 w = U.2.1 w + (starRingEnd ℂ (g w) * deriv (fun a : ℝ => g (w + (a : ℂ))) 0).im ∧
            V.2.2 w = U.2.2 w + (starRingEnd ℂ (g w) * deriv (fun a : ℝ => g (w + Complex.I * (a : ℂ))) 0).im) ∧
          (∀ z ∈ Metric.ball x (t + 1), ‖V.1 z‖ ^ 2 ≤ 17) ∧
          (∫ z in Metric.ball x ρ, dens s V z) ≤ C_col * J + γ ∧
          (∫ z in Metric.ball x ρ, (magB U z - magB V z)) = 2 * Real.pi * (m : ℝ) := by
  obtain ⟨C₀, hC₀, hphase⟩ := exists_smooth_circle_phase
  obtain ⟨Mst, hMst1, hMst⟩ := exists_smoothStep_deriv_bound
  let C_col : ℝ := 4 * C₀ * (1024 * Mst ^ 2 + 288 + 9 * s) + 1
  refine ⟨C_col, by positivity, fun {R δ ε x h U} _hR _hδ0 _hδ1 _hε0 _hε1 hh hok hmin {t} ht4 _htR => ?_⟩
  let J_val : ℝ := 2 * ((∫ z in Metric.ball x (t + 1), dens s U z) - (∫ z in Metric.ball x t, dens s U z))
  have hJnn : 0 ≤ J_val := by
    have hsub := setIntegral_mono_set (int_on_ball (dens_cont hok) x (t + 1))
      (ae_of_all _ fun z => dens_nonneg (by linarith : 0 ≤ s) U z)
      (Eventually.of_forall (Metric.ball_subset_ball (by linarith : t ≤ t + 1)))
    dsimp [J_val]; linarith
  obtain ⟨ρ, ⟨hρ_lo, hρ_hi⟩, hρ_en⟩ := collar_step_pick_rho hs ht4 (x := x) hok
  have hρ1 : t < ρ := by linarith
  have hρ2 : ρ < t + 1 / 2 := by linarith
  have hρ_ge4 : 4 ≤ ρ := by linarith
  have hρ_pos : 0 < ρ := by linarith
  have hU_17 : ∀ z : ℂ, ‖U.1 z‖ ^ 2 ≤ 17 := localMin_norm_sq_le_17 hs hh.continuous hok hmin
  let γ_c : ℝ → ℂ := fun θ => x + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  have hγ_cd : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) γ_c :=
    contDiff_const.add (contDiff_const.mul ((Complex.contDiff_exp.of_le le_top).comp
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.of_le le_top))))
  let u : ℝ → ℂ := fun θ => U.1 (γ_c θ)
  let a : ℝ → ℝ := fun θ => tangA x U (γ_c θ)
  have hu_cd : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) u := hok.1.comp hγ_cd
  have ha_eq_sc : ∀ θ : ℝ, a θ = -U.2.1 (γ_c θ) * Real.sin θ + U.2.2 (γ_c θ) * Real.cos θ := fun θ => by
    unfold a tangA
    have hre : (γ_c θ - x).re = ρ * Real.cos θ := by
      dsimp [γ_c]; rw [add_sub_cancel_left, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
    have him : (γ_c θ - x).im = ρ * Real.sin θ := by
      dsimp [γ_c]; rw [add_sub_cancel_left, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
    have hnm : ‖γ_c θ - x‖ = ρ := by
      dsimp [γ_c]; rw [add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hρ_pos.le, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [hre, him, hnm]; field_simp [hρ_pos.ne']
  have ha_cd : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) a := by
    rw [funext ha_eq_sc]
    exact ((hok.2.1.comp hγ_cd).neg.mul (Real.contDiff_sin.of_le le_top)).add
      ((hok.2.2.comp hγ_cd).mul (Real.contDiff_cos.of_le le_top))
  have hγ_per : Function.Periodic γ_c (2 * Real.pi) := fun θ => by
    dsimp [γ_c]; rw [show Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ) = Complex.I * (θ : ℂ) + 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hu_per : Function.Periodic u (2 * Real.pi) := fun θ => by dsimp [u]; rw [hγ_per θ]
  have ha_per : Function.Periodic a (2 * Real.pi) := fun θ => by dsimp [a]; rw [hγ_per θ]
  obtain ⟨φ, m, hφ_cd, hφ_per, hφ_bd⟩ := hphase s ρ hs hρ_ge4 u a hu_cd ha_cd hu_per ha_per (fun θ => hU_17 _)
  have hD_eq : ∀ θ : ℝ,
      let D_y := (ρ : ℂ)⁻¹ * deriv u θ - Complex.I * (a θ : ℂ) * u θ
      ‖D_y‖ ^ 2 + (s / 4) * (1 - ‖u θ‖ ^ 2) ^ 2 ≤ 2 * dens s U (γ_c θ) := fun θ => by
    intro D_y
    have hγ_d : HasDerivAt γ_c ((ρ : ℂ) * (Complex.I * Complex.exp (Complex.I * (θ : ℂ)))) θ :=
      ((((hasDerivAt_id θ).ofReal_comp.const_mul Complex.I).cexp.const_mul (ρ : ℂ)).const_add x).congr_deriv
        (by simp only [id_eq, Complex.ofReal_one, mul_one]; ring)
    have hdu : deriv u θ = ((-ρ * Real.sin θ : ℝ) : ℂ) * fderiv ℝ U.1 (γ_c θ) 1 +
        ((ρ * Real.cos θ : ℝ) : ℂ) * fderiv ℝ U.1 (γ_c θ) Complex.I := by
      have h1 := ((hok.1.differentiable smTop_ne_zero (γ_c θ)).hasFDerivAt.comp_hasDerivAt θ hγ_d).deriv
      change deriv (U.1 ∘ γ_c) θ = _
      rw [h1]
      have hvec : (ρ : ℂ) * (Complex.I * Complex.exp (Complex.I * (θ : ℂ))) =
          (-ρ * Real.sin θ : ℝ) • (1 : ℂ) + (ρ * Real.cos θ : ℝ) • Complex.I := by
        rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring, Complex.exp_mul_I]
        simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_cos,
          Complex.ofReal_sin, mul_one]
        calc (ρ : ℂ) * (Complex.I * (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I))
            = (ρ : ℂ) * (Complex.sin (θ : ℂ) * Complex.I ^ 2) + (ρ : ℂ) * Complex.cos (θ : ℂ) * Complex.I := by ring
          _ = _ := by rw [Complex.I_sq]; ring
      rw [hvec, map_add, map_smul, map_smul]; simp [Complex.real_smul]
    have hD_cart : D_y = ((-Real.sin θ : ℝ) : ℂ) * covX U (γ_c θ) + ((Real.cos θ : ℝ) : ℂ) * covY U (γ_c θ) := by
      dsimp [D_y]; rw [hdu, ha_eq_sc θ]; unfold covX covY
      rw [deriv_x_eq_fderiv (hok.1.differentiable smTop_ne_zero), deriv_y_eq_fderiv (hok.1.differentiable smTop_ne_zero)]
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr hρ_pos.ne']; ring
    have hD_le : ‖D_y‖ ^ 2 ≤ ‖covX U (γ_c θ)‖ ^ 2 + ‖covY U (γ_c θ)‖ ^ 2 := by
      rw [hD_cart]
      have ht := norm_add_le (((-Real.sin θ : ℝ) : ℂ) * covX U (γ_c θ)) (((Real.cos θ : ℝ) : ℂ) * covY U (γ_c θ))
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg] at ht
      have hsq := pow_le_pow_left₀ (norm_nonneg _) ht 2
      have hsc := Real.sin_sq_add_cos_sq θ
      nlinarith [sq_nonneg (|Real.sin θ| * ‖covY U (γ_c θ)‖ - |Real.cos θ| * ‖covX U (γ_c θ)‖),
        sq_abs (Real.sin θ), sq_abs (Real.cos θ)]
    unfold dens; nlinarith [sq_nonneg (magB U (γ_c θ))]
  have hJ_arc_le : ρ * (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (‖(ρ : ℂ)⁻¹ * deriv u θ - Complex.I * (a θ : ℂ) * u θ‖ ^ 2 + (s / 4) * (1 - ‖u θ‖ ^ 2) ^ 2)) ≤ 4 * J_val := by
    have hcL : Continuous (fun θ => ‖(ρ : ℂ)⁻¹ * deriv u θ - Complex.I * (a θ : ℂ) * u θ‖ ^ 2 + (s / 4) * (1 - ‖u θ‖ ^ 2) ^ 2) :=
      (((continuous_const.mul (hu_cd.continuous_deriv one_le_smTop)).sub
        ((continuous_const.mul (Complex.continuous_ofReal.comp ha_cd.continuous)).mul hu_cd.continuous)).norm.pow 2).add
        (continuous_const.mul ((continuous_const.sub (hu_cd.continuous.norm.pow 2)).pow 2))
    have hcR : Continuous (fun θ => 2 * dens s U (γ_c θ)) :=
      continuous_const.mul ((dens_cont hok).comp hγ_cd.continuous)
    have h1 := intervalIntegral.integral_mono_on (a := 0) (b := 2 * Real.pi)
      (f := fun θ => ‖(ρ : ℂ)⁻¹ * deriv u θ - Complex.I * (a θ : ℂ) * u θ‖ ^ 2 + (s / 4) * (1 - ‖u θ‖ ^ 2) ^ 2)
      (g := fun θ => 2 * dens s U (γ_c θ))
      (by linarith [Real.pi_pos])
      (hcL.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
      (hcR.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
      fun θ _ => hD_eq θ
    rw [intervalIntegral.integral_const_mul] at h1
    nlinarith [hρ_en]
  have hEφ_le : ρ * (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (‖Complex.exp (-Complex.I * (φ θ : ℂ)) * u θ - 1‖ ^ 2 +
       ‖(ρ : ℂ)⁻¹ * deriv u θ - Complex.I * (a θ : ℂ) * u θ‖ ^ 2 +
       (a θ - ρ⁻¹ * deriv φ θ) ^ 2)) ≤ 4 * C₀ * J_val := by
    calc _ ≤ C₀ * (ρ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
              (‖(ρ : ℂ)⁻¹ * deriv u θ - Complex.I * (a θ : ℂ) * u θ‖ ^ 2 + (s / 4) * (1 - ‖u θ‖ ^ 2) ^ 2)) := hφ_bd
      _ ≤ C₀ * (4 * J_val) := mul_le_mul_of_nonneg_left hJ_arc_le hC₀.le
      _ = 4 * C₀ * J_val := by ring
  let ψ : ℝ → ℝ := fun θ => φ θ - (m : ℝ) * θ
  have hψ_cd : ContDiff ℝ 1 ψ := (hφ_cd.sub (contDiff_const.mul contDiff_id)).of_le one_le_smTop
  have hψ_per : Function.Periodic ψ (2 * Real.pi) := fun θ => by dsimp [ψ]; rw [hφ_per θ]; ring
  have hU_cpct : IsCompact (Metric.closedBall x (ρ + 1)) := isCompact_closedBall x (ρ + 1)
  obtain ⟨MU0, hMU0⟩ := hU_cpct.exists_bound_of_continuousOn (hok.1.continuous_fderiv smTop_ne_zero).continuousOn
  obtain ⟨MA1, hMA1⟩ := hU_cpct.exists_bound_of_continuousOn hok.2.1.continuous.continuousOn
  obtain ⟨MA2, hMA2⟩ := hU_cpct.exists_bound_of_continuousOn hok.2.2.continuous.continuousOn
  obtain ⟨MB0, hMB0⟩ := hU_cpct.exists_bound_of_continuousOn (magB_cont hok).continuousOn
  obtain ⟨MdA1, hMdA1⟩ := hU_cpct.exists_bound_of_continuousOn (hok.2.1.continuous_fderiv smTop_ne_zero).continuousOn
  obtain ⟨MdA2, hMdA2⟩ := hU_cpct.exists_bound_of_continuousOn (hok.2.2.continuous_fderiv smTop_ne_zero).continuousOn
  obtain ⟨Mψ', hMψ'⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
    (hψ_cd.continuous_deriv le_rfl).continuousOn
  let M_d : ℝ := max (max (max (max (max MU0 Mψ') (max MA1 MA2)) (max MB0 (max MdA1 MdA2))) |(m : ℝ)|) 1
  have hMd1 : 1 ≤ M_d := le_max_right _ _
  have hm_le : |(m : ℝ)| ≤ M_d := le_trans (le_max_right _ _) (le_max_left _ _)
  have hMU0' : ∀ z ∈ Metric.closedBall x (ρ + 1), ‖fderiv ℝ U.1 z‖ ≤ M_d := fun z hz =>
    (hMU0 z hz).trans (le_trans (le_max_left MU0 Mψ') (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))))
  have hMA1' : ∀ z ∈ Metric.closedBall x (ρ + 1), |U.2.1 z| ≤ M_d := fun z hz => by
    rw [← Real.norm_eq_abs]
    exact (hMA1 z hz).trans (le_trans (le_max_left MA1 MA2) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))))
  have hMA2' : ∀ z ∈ Metric.closedBall x (ρ + 1), |U.2.2 z| ≤ M_d := fun z hz => by
    rw [← Real.norm_eq_abs]
    exact (hMA2 z hz).trans (le_trans (le_max_right MA1 MA2) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))))
  have hMB0' : ∀ z ∈ Metric.closedBall x (ρ + 1), |magB U z| ≤ M_d := fun z hz => by
    rw [← Real.norm_eq_abs]
    exact (hMB0 z hz).trans (le_trans (le_max_left MB0 _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))))
  have hMdA1' : ∀ z ∈ Metric.closedBall x (ρ + 1), ‖fderiv ℝ U.2.1 z‖ ≤ M_d := fun z hz =>
    (hMdA1 z hz).trans (le_trans (le_max_left MdA1 MdA2) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))))
  have hMdA2' : ∀ z ∈ Metric.closedBall x (ρ + 1), ‖fderiv ℝ U.2.2 z‖ ≤ M_d := fun z hz =>
    (hMdA2 z hz).trans (le_trans (le_max_right MdA1 MdA2) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))))
  have hψ'_per : Function.Periodic (deriv ψ) (2 * Real.pi) :=
    deriv_periodic_of_periodic (hψ_cd.differentiable one_ne_zero) hψ_per
  have hψ'_bd : ∀ θ : ℝ, |deriv ψ θ| ≤ M_d := fun θ => by
    let mp : ℤ := ⌊θ / (2 * Real.pi)⌋
    let θ' := θ - 2 * Real.pi * (mp : ℝ)
    have hmem : θ' ∈ Icc (0 : ℝ) (2 * Real.pi) :=
      ⟨by have := (le_div_iff₀ (by positivity)).mp (Int.floor_le (θ / (2 * Real.pi))); linarith,
       by have := (div_lt_iff₀ (by positivity)).mp (Int.lt_floor_add_one (θ / (2 * Real.pi))); linarith⟩
    have heq : deriv ψ θ = deriv ψ θ' := by
      have h1 := hψ'_per.int_mul mp θ'
      rwa [show θ' + (mp : ℝ) * (2 * Real.pi) = θ by dsimp [θ']; ring] at h1
    rw [heq]; have hm := hMψ' θ' hmem; rw [Real.norm_eq_abs] at hm
    exact hm.trans (le_trans (le_max_right MU0 Mψ') (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))))
  refine ⟨ρ, hρ1, hρ2, fun J hJ => ?_⟩
  rw [hJ]
  refine ⟨m, collar_step_outward_beta_le hs hρ_ge4 hC₀ hMst1 hMst hok hJnn hU_17 hφ_cd hφ_per hEφ_le
    hMd1 hm_le hMU0' hMA1' hMA2' hMB0' hMdA1' hMdA2' hψ'_bd, fun γ hγ0 _hγ1 =>
    collar_step_inward_V hs hρ_ge4 hC₀ hMst1 hMst hok hJnn hU_17 hφ_cd hφ_per hEφ_le
      hMd1 hm_le hMU0' hMA1' hMA2' hMB0' hMdA1' hMdA2' hψ'_bd hγ0⟩

end GeoSlowDecay

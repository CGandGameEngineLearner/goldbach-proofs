import Conjectures.EdgePublic.GeoSmoothSlowFieldLocalEnergyDecay.RadialGauge
import Conjectures.EdgePublic.GeoSmoothSlowFieldLocalEnergyDecay.ArcPhase
import Conjectures.EdgePublic.GeoSmoothSlowFieldLocalEnergyDecay.Decay

noncomputable section
namespace GeoSlowDecay

open MeasureTheory Set Filter Topology Real Complex
open scoped BigOperators Classical

/-! ### Trigonometric-polynomial gauge helpers and collar-step building blocks -/

/-- For `u : ℂ` with `0 < u.re`, `Complex.arg u = Real.arctan (u.im / u.re)`. -/
private lemma complex_arg_eq_arctan_of_re_pos {u : ℂ} (hu_re : 0 < u.re) :
    Complex.arg u = Real.arctan (u.im / u.re) := by
  have hu0 : u ≠ 0 := by intro h; simp [h] at hu_re
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  have hcos_pos : 0 < Real.cos u.arg := by
    rw [Complex.cos_arg hu0]; exact div_pos hu_re hu_pos
  have harg_lo : -(Real.pi / 2) < u.arg := by
    by_contra hle; push Not at hle
    have h1 : Real.cos (-u.arg) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [Complex.neg_pi_lt_arg u])
    rw [Real.cos_neg] at h1; linarith
  have harg_hi : u.arg < Real.pi / 2 := by
    by_contra hge; push Not at hge
    have h1 : Real.cos u.arg ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [Complex.arg_le_pi u])
    linarith
  have htan : Real.tan u.arg = u.im / u.re := by
    rw [Real.tan_eq_sin_div_cos, Complex.sin_arg, Complex.cos_arg hu0]
    field_simp [hu_pos.ne']
  rw [← htan, Real.arctan_tan harg_lo harg_hi]

/-- Smoothness of the gauge potential `(ḡ · ∂_d g).im` on an open set `S`. -/
lemma gauge_pot_contDiffOn {g : ℂ → ℂ} {S : Set ℂ} (hS : IsOpen S)
    (hg : ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) g S) (d : ℂ) :
    ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ))
      (fun w => (starRingEnd ℂ (g w) * deriv (fun a : ℝ => g (w + d * (a : ℂ))) 0).im) S := by
  have h1 : ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) (fun w => fderiv ℝ g w d) S :=
    ((ContinuousLinearMap.apply ℝ ℂ d).contDiff.of_le le_top).comp_contDiffOn
      (hg.fderiv_of_isOpen hS smTop_add_one_le)
  have hbase : ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ))
      (fun w => (starRingEnd ℂ (g w) * fderiv ℝ g w d).im) S :=
    (Complex.imCLM.contDiff.of_le le_top).comp_contDiffOn
      (((Complex.conjCLE.toContinuousLinearMap.contDiff.of_le le_top).comp_contDiffOn hg).mul h1)
  exact hbase.congr fun w hw => by
    have hd := (hasDerivAt_on_open_line hS (hg.differentiableOn smTop_ne_zero) hw d).deriv
    exact congr_arg (fun c => (starRingEnd ℂ (g w) * c).im) hd

/-- Exact gradient of `trigLift T x` on `w ≠ x`: purely tangential, `(deriv T θ / q) * e_θ`. -/
lemma trigLift_deriv_dir {T : ℝ → ℝ} (hT : IsTrigPoly T) (x : ℂ) {w : ℂ} (hw : w ≠ x) (d : ℂ) :
    let θ := Complex.arg (w - x)
    deriv (fun t : ℝ => trigLift T x (w + d * (t : ℂ))) 0 =
      deriv T θ * (d.im * (w - x).re - d.re * (w - x).im) / ‖w - x‖ ^ 2 := by
  intro θ
  have hsub_ne : w - x ≠ 0 := sub_ne_zero.mpr hw
  have hq_pos : 0 < ‖w - x‖ := norm_pos_iff.mpr hsub_ne
  let c : ℂ := d / (w - x)
  let φ : ℝ → ℝ := fun t => θ + Real.arctan (c.im * t / (1 + c.re * t))
  have hφ_d : HasDerivAt φ c.im 0 := by
    have hnum : HasDerivAt (fun t : ℝ => c.im * t) c.im 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul c.im
    have hden : HasDerivAt (fun t : ℝ => 1 + c.re * t) c.re 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul c.re).const_add 1
    have hq := hnum.div hden (by norm_num : (1 + c.re * (0 : ℝ)) ≠ 0)
    have ha := hq.arctan
    exact (ha.const_add θ).congr_deriv (by simp)
  have hev : (fun t : ℝ => trigLift T x (w + d * (t : ℂ))) =ᶠ[nhds 0] fun t => T (φ t) := by
    have hop : IsOpen {t : ℝ | 0 < 1 + c.re * t} :=
      isOpen_lt continuous_const (continuous_const.add (continuous_const.mul continuous_id))
    filter_upwards [hop.mem_nhds (by norm_num : (0 : ℝ) < 1 + c.re * 0)] with t ht
    change 0 < 1 + c.re * t at ht
    let u : ℂ := 1 + c * (t : ℂ)
    have hu_re : 0 < u.re := by simpa [u, Complex.mul_re] using ht
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr (by intro h; simp [h] at hu_re)
    have hu_arg : Complex.arg u = Real.arctan (c.im * t / (1 + c.re * t)) := by
      rw [complex_arg_eq_arctan_of_re_pos hu_re]; simp [u, Complex.mul_re, Complex.mul_im]
    have hpolar_u : u = (‖u‖ : ℂ) * Complex.exp (Complex.I * ((Real.arctan (c.im * t / (1 + c.re * t)) : ℝ) : ℂ)) := by
      rw [← hu_arg, mul_comm Complex.I]; exact (Complex.norm_mul_exp_arg_mul_I u).symm
    have hpolar_w : w - x = (‖w - x‖ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
      rw [mul_comm Complex.I]; exact (Complex.norm_mul_exp_arg_mul_I (w - x)).symm
    have hpt : w + d * (t : ℂ) = x + ((‖w - x‖ * ‖u‖ : ℝ) : ℂ) * Complex.exp (Complex.I * (φ t : ℂ)) := by
      have hw_eq : w + d * (t : ℂ) - x = (w - x) * u := by
        dsimp [u, c]; field_simp [hsub_ne]; ring
      have hmul : (w - x) * u =
          ((‖w - x‖ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
          ((‖u‖ : ℂ) * Complex.exp (Complex.I * ((Real.arctan (c.im * t / (1 + c.re * t)) : ℝ) : ℂ))) :=
        congr_arg₂ (· * ·) hpolar_w hpolar_u
      calc w + d * (t : ℂ) = x + (w - x) * u := by rw [← hw_eq]; ring
        _ = x + ((‖w - x‖ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
              ((‖u‖ : ℂ) * Complex.exp (Complex.I * ((Real.arctan (c.im * t / (1 + c.re * t)) : ℝ) : ℂ))) := by
              rw [hmul]
        _ = _ := by
              rw [show ((‖w - x‖ * ‖u‖ : ℝ) : ℂ) = (‖w - x‖ : ℂ) * (‖u‖ : ℂ) by push_cast; rfl,
                show Complex.I * (φ t : ℂ) = Complex.I * (θ : ℂ) + Complex.I * ((Real.arctan (c.im * t / (1 + c.re * t)) : ℝ) : ℂ) by dsimp [φ]; push_cast; ring,
                Complex.exp_add]; ring
    rw [hpt, trigLift_eq_on_polar hT x (mul_pos hq_pos hu_pos) (φ t)]
  have hT_d : HasDerivAt (fun t : ℝ => T (φ t)) (deriv T θ * c.im) 0 := by
    have ht0 : φ 0 = θ := by simp [φ]
    have hd := (hT.contDiff.differentiable (by simp) θ).hasDerivAt
    exact (by simpa [ht0] using hd : HasDerivAt T (deriv T θ) (φ 0)).comp 0 hφ_d
  rw [(hT_d.congr_of_eventuallyEq hev).deriv]
  have hcim : c.im = (d.im * (w - x).re - d.re * (w - x).im) / ‖w - x‖ ^ 2 := by
    dsimp [c]; rw [Complex.div_im, Complex.normSq_eq_norm_sq]
    simp only [Complex.sub_re, Complex.sub_im]; ring
  rw [hcim]; ring

/-- Gauge potential of `exp(-I * trigLift T x w)` on `w ≠ x`. -/
lemma exp_neg_trigLift_gauge_deriv {T : ℝ → ℝ} (hT : IsTrigPoly T) (x : ℂ) {w : ℂ} (hw : w ≠ x) :
    let θ := Complex.arg (w - x)
    (starRingEnd ℂ (Complex.exp (-Complex.I * (trigLift T x w : ℂ))) *
      deriv (fun a : ℝ => Complex.exp (-Complex.I * (trigLift T x (w + (a : ℂ)) : ℂ))) 0).im =
      deriv T θ * (w - x).im / ‖w - x‖ ^ 2 ∧
    (starRingEnd ℂ (Complex.exp (-Complex.I * (trigLift T x w : ℂ))) *
      deriv (fun a : ℝ => Complex.exp (-Complex.I * (trigLift T x (w + Complex.I * (a : ℂ)) : ℂ))) 0).im =
      -deriv T θ * (w - x).re / ‖w - x‖ ^ 2 := by
  intro θ
  have hpos : 0 < ‖w - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw)
  have hSo : IsOpen {z : ℂ | ‖w - x‖ / 2 < dist z x} :=
    isOpen_lt continuous_const (continuous_id.dist continuous_const)
  have hmem : w ∈ {z : ℂ | ‖w - x‖ / 2 < dist z x} := by
    change ‖w - x‖ / 2 < dist w x; rw [dist_eq_norm]; linarith
  have hcd := trigLift_contDiffOn hT x (by linarith : 0 < ‖w - x‖ / 2)
  have hdir : ∀ d : ℂ,
      (starRingEnd ℂ (Complex.exp (-Complex.I * (trigLift T x w : ℂ))) *
        deriv (fun a : ℝ => Complex.exp (-Complex.I * (trigLift T x (w + d * (a : ℂ)) : ℂ))) 0).im =
      -deriv T θ * (d.im * (w - x).re - d.re * (w - x).im) / ‖w - x‖ ^ 2 := fun d => by
    have hfd := hasDerivAt_on_open_line hSo (hcd.differentiableOn (by simp)) hmem d
    have he : HasDerivAt (fun a : ℝ => Complex.exp (-Complex.I * (trigLift T x (w + d * (a : ℂ)) : ℂ)))
        (Complex.exp (-Complex.I * (trigLift T x w : ℂ)) * (-Complex.I * (fderiv ℝ (trigLift T x) w d : ℂ))) 0 := by
      simpa only [Complex.ofReal_zero, mul_zero, add_zero] using (hfd.ofReal_comp.const_mul (-Complex.I)).cexp
    rw [he.deriv]
    have hunit : starRingEnd ℂ (Complex.exp (-Complex.I * (trigLift T x w : ℂ))) *
        Complex.exp (-Complex.I * (trigLift T x w : ℂ)) = 1 := by
      rw [mul_comm, Complex.mul_conj', show -Complex.I * (trigLift T x w : ℂ) = ((-trigLift T x w : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]; simp
    rw [← mul_assoc, hunit, one_mul]
    simp only [Complex.mul_im, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, neg_mul]
    have htd := trigLift_deriv_dir hT x hw d
    rw [← hfd.deriv, htd]; ring
  exact ⟨by simpa only [one_mul, Complex.one_re, Complex.one_im, zero_mul, zero_sub, mul_neg, neg_mul, neg_neg] using hdir 1,
         by simpa only [Complex.I_re, Complex.I_im, one_mul, zero_mul, sub_zero, neg_mul] using hdir Complex.I⟩

/-- On any circle `w = x + r * exp(I * θ)` (`r > 0`), `deriv T (arg (w - x)) = deriv T θ` for any `2π`-periodic `T`. -/
lemma deriv_trig_arg_polar {T : ℝ → ℝ} (hT : IsTrigPoly T) (x : ℂ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    deriv T (Complex.arg ((x + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) - x)) = deriv T θ := by
  have hsub : (x + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) - x = (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by ring
  rw [hsub]
  set z : ℂ := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  have h1 : Complex.exp (((Complex.arg z - θ : ℝ) : ℂ) * Complex.I) = 1 := by
    have hnm : ‖z‖ = r := by
      dsimp [z]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hp := Complex.norm_mul_exp_arg_mul_I z
    rw [hnm] at hp
    have he := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne') hp
    rw [show ((Complex.arg z - θ : ℝ) : ℂ) * Complex.I = ((Complex.arg z : ℂ) * Complex.I) - (Complex.I * (θ : ℂ)) by push_cast; ring,
      Complex.exp_sub, he, div_self (Complex.exp_ne_zero _)]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
  have hdiff : Complex.arg z = θ + (k : ℝ) * (2 * Real.pi) := by
    have := congr_arg Complex.im hk; simp [Complex.mul_im] at this; linarith
  rw [hdiff]
  have hd_per : Function.Periodic (deriv T) (2 * Real.pi) :=
    deriv_periodic_of_periodic (hT.contDiff.differentiable (by simp)) hT.periodic
  simpa [mul_comm] using hd_per.int_mul k θ

/-- Pure-gauge transformation of `(1, 0, 0)` by `g⁻¹` gives a field with `‖V.1‖ = 1, covX = 0, covY = 0, magB = 0`. -/
lemma pure_gauge_inv_zero {g : ℂ → ℂ} {S : Set ℂ} (hS : IsOpen S)
    (hg : ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) g S)
    (hunit : ∀ w ∈ S, ‖g w‖ = 1) {w : ℂ} (hw : w ∈ S) :
    let V : Field := (fun z => starRingEnd ℂ (g z),
      fun z => -(starRingEnd ℂ (g z) * deriv (fun a : ℝ => g (z + (a : ℂ))) 0).im,
      fun z => -(starRingEnd ℂ (g z) * deriv (fun a : ℝ => g (z + Complex.I * (a : ℂ))) 0).im)
    ‖V.1 w‖ = 1 ∧ covX V w = 0 ∧ covY V w = 0 ∧ magB V w = 0 := by
  intro V
  let ginv : ℂ → ℂ := fun z => starRingEnd ℂ (g z)
  have hginv_cd : ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) ginv S :=
    (Complex.conjCLE.toContinuousLinearMap.contDiff.of_le le_top).comp_contDiffOn hg
  have hginv_d : DifferentiableOn ℝ ginv S := hginv_cd.differentiableOn smTop_ne_zero
  have hginv_u : ∀ z ∈ S, ‖ginv z‖ = 1 := fun z hz => by dsimp [ginv]; rw [Complex.norm_conj, hunit z hz]
  have hgd_rel : ∀ z ∈ S, ∀ d : ℂ,
      (starRingEnd ℂ (ginv z) * deriv (fun a : ℝ => ginv (z + d * (a : ℂ))) 0).im =
      -(starRingEnd ℂ (g z) * deriv (fun a : ℝ => g (z + d * (a : ℂ))) 0).im := fun z hz d => by
    have hd := hasDerivAt_on_open_line hS (hg.differentiableOn smTop_ne_zero) hz d
    have hcd : HasDerivAt (fun a : ℝ => ginv (z + d * (a : ℂ))) (starRingEnd ℂ (fderiv ℝ g z d)) 0 :=
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hd
    rw [hcd.deriv, hd.deriv]; dsimp [ginv]; rw [Complex.conj_conj]
    have hconj : starRingEnd ℂ (starRingEnd ℂ (g z) * fderiv ℝ g z d) = g z * starRingEnd ℂ (fderiv ℝ g z d) := by
      rw [map_mul, Complex.conj_conj]
    rw [← hconj, Complex.conj_im]
  let Z : Field := (fun _ => 1, fun _ => 0, fun _ => 0)
  have hV1_eq : ∀ z ∈ S, V.1 z = ginv z * Z.1 z := fun z _ => by dsimp [V, Z, ginv]; ring
  have hV2_eq : ∀ z ∈ S, V.2.1 z = Z.2.1 z + (starRingEnd ℂ (ginv z) * deriv (fun a : ℝ => ginv (z + (a : ℂ))) 0).im :=
    fun z hz => by
      dsimp [V, Z]; rw [zero_add]
      have := (hgd_rel z hz 1).symm
      simpa only [one_mul] using this
  have hV3_eq : ∀ z ∈ S, V.2.2 z = Z.2.2 z + (starRingEnd ℂ (ginv z) * deriv (fun a : ℝ => ginv (z + Complex.I * (a : ℂ))) 0).im :=
    fun z hz => by dsimp [V, Z]; rw [zero_add, hgd_rel z hz Complex.I]
  have ⟨hcx, hcy⟩ := gauge_cov_eq hS (differentiableOn_const (1 : ℂ)) hginv_d hginv_u hV1_eq hV2_eq hV3_eq hw
  have hB := gauge_magB_eq hS (hginv_cd.of_le two_le_smTop) hginv_u hV2_eq hV3_eq
    (differentiableOn_const (0 : ℝ)) (differentiableOn_const (0 : ℝ)) hw
  have hZx : covX Z w = 0 := by unfold covX; simp [Z]
  have hZy : covY Z w = 0 := by unfold covY; simp [Z]
  have hZB : magB Z w = 0 := by unfold magB dx dy; simp [Z]
  exact ⟨hginv_u w hw, by rw [hcx, hZx, mul_zero], by rw [hcy, hZy, mul_zero], by rw [hB, hZB]⟩

/-- Step 1 of `exists_good_collar_step`: polar Markov selects `ρ ∈ [t + 1/16, t + 7/16]`. -/
lemma collar_step_pick_rho {s t : ℝ} (hs : 1 ≤ s) (ht4 : 4 ≤ t) {x : ℂ} {U : Field} (hok : okS U) :
    let J_val := 2 * ((∫ z in Metric.ball x (t + 1), dens s U z) - (∫ z in Metric.ball x t, dens s U z))
    ∃ ρ ∈ Icc (t + 1 / 16 : ℝ) (t + 7 / 16),
      ρ * (∫ θ in (0 : ℝ)..(2 * Real.pi), dens s U (x + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) ≤ 2 * J_val := by
  intro J_val
  let F : ℝ → ℝ → ℝ := fun r θ => dens s U (x + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
  let f_r : ℝ → ℝ := fun r => r * ∫ θ in (0 : ℝ)..(2 * Real.pi), F r θ
  have hF_c : Continuous (Function.uncurry F) :=
    (dens_cont hok).comp (continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)))))
  have hf_c : Continuous f_r :=
    continuous_id.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF_c 0 (2 * Real.pi))
  have hnn : ∀ r, 0 ≤ r → 0 ≤ f_r r := fun r hr => mul_nonneg hr
    (intervalIntegral.integral_nonneg (μ := volume) (by linarith [Real.pi_pos]) fun θ _ => dens_nonneg (by linarith) U _)
  have hp1 := ball_integral_polar (f := dens s U) (x := x) (R := t + 1) (by linarith) (dens_cont hok).continuousOn
  have hp0 := ball_integral_polar (f := dens s U) (x := x) (R := t) (by linarith) (dens_cont hok).continuousOn
  have hdiff_eq : (∫ r in t..(t + 1), f_r r) = J_val / 2 := by
    have ha := intervalIntegral.integral_add_adjacent_intervals (hf_c.intervalIntegrable (μ := volume) 0 t)
      (hf_c.intervalIntegrable (μ := volume) t (t + 1))
    dsimp [J_val]; change _ = (2 * ((∫ z in Metric.ball x (t + 1), dens s U z) - (∫ z in Metric.ball x t, dens s U z))) / 2
    linarith [hp1, hp0, ha]
  have hsub_le : (∫ r in (t + 1 / 16 : ℝ)..(t + 7 / 16), f_r r) ≤ J_val / 2 := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals (hf_c.intervalIntegrable (μ := volume) t (t + 1 / 16))
      (hf_c.intervalIntegrable (μ := volume) (t + 1 / 16) (t + 7 / 16))
    have h2 := intervalIntegral.integral_add_adjacent_intervals (hf_c.intervalIntegrable (μ := volume) t (t + 7 / 16))
      (hf_c.intervalIntegrable (μ := volume) (t + 7 / 16) (t + 1))
    have ha : 0 ≤ ∫ r in t..(t + 1 / 16), f_r r :=
      intervalIntegral.integral_nonneg (μ := volume) (by linarith) fun r hr => hnn r (by linarith [hr.1])
    have hb : 0 ≤ ∫ r in (t + 7 / 16)..(t + 1), f_r r :=
      intervalIntegral.integral_nonneg (μ := volume) (by linarith) fun r hr => hnn r (by linarith [hr.1])
    linarith
  by_contra hall; push Not at hall
  have hgt : (3 / 4 : ℝ) * J_val < ∫ r in (t + 1 / 16 : ℝ)..(t + 7 / 16), f_r r := by
    have h1 := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (a := t + 1 / 16) (b := t + 7 / 16) (f := fun _ => 2 * J_val) (g := f_r)
      (by linarith) continuousOn_const hf_c.continuousOn
      (fun r hr => (hall r (Ioc_subset_Icc_self hr)).le)
      ⟨t + 1 / 4, ⟨by linarith, by linarith⟩, hall (t + 1 / 4) ⟨by linarith, by linarith⟩⟩
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    linarith
  have hJnn : 0 ≤ J_val := by
    have hsub := setIntegral_mono_set (int_on_ball (dens_cont hok) x (t + 1))
      (ae_of_all _ fun z => dens_nonneg (by linarith : 0 ≤ s) U z)
      (Eventually.of_forall (Metric.ball_subset_ball (by linarith : t ≤ t + 1)))
    dsimp [J_val]; linarith
  linarith

/-- Energy bound on `∂B_ρ(x)` for a trigonometric-polynomial gauge `W` approximating `φ = m θ + ψ`. -/
private lemma collar_step_W_energy_bd {s ρ C₀ J_val M_d δ_T : ℝ} {x : ℂ} {U : Field}
    {φ T : ℝ → ℝ} {m : ℤ} {g : ℂ → ℂ} {W : Field}
    (_hs : 1 ≤ s) (hρ_ge4 : 4 ≤ ρ) (_hC₀ : 0 < C₀) (hok : okS U)
    (hU_17 : ∀ z : ℂ, ‖U.1 z‖ ^ 2 ≤ 17)
    (hφ_cd : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) φ)
    (hT : IsTrigPoly T)
    (hT0 : ∀ θ : ℝ, |T θ - (φ θ - (m : ℝ) * θ)| ≤ δ_T)
    (hT1 : ∀ θ : ℝ, |deriv T θ - deriv (fun τ => φ τ - (m : ℝ) * τ) θ| ≤ δ_T)
    (hδT0 : 0 < δ_T) (hδT1 : δ_T < 1 / 16)
    (hg_unit : ∀ w ∈ {w : ℂ | ρ / 4 < dist w x}, ‖g w‖ = 1)
    (hg_polar : ∀ θ : ℝ, g (x + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
      Complex.exp (-Complex.I * (((m : ℝ) * θ + T θ : ℝ) : ℂ)))
    (hW1_eq : ∀ w, W.1 w = g w * U.1 w)
    (hW1_cd : ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) W.1 {w : ℂ | ρ / 4 < dist w x})
    (hta_polar : ∀ θ : ℝ, tangA x W (x + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
      tangA x U (x + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) - ρ⁻¹ * ((m : ℝ) + deriv T θ))
    (hEφ_le : ρ * (∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖Complex.exp (-Complex.I * (φ θ : ℂ)) * U.1 (x + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) - 1‖ ^ 2 +
      ‖(ρ : ℂ)⁻¹ * deriv (fun τ : ℝ => U.1 (x + (ρ : ℂ) * Complex.exp (Complex.I * (τ : ℂ)))) θ -
        Complex.I * (tangA x U (x + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) : ℂ) *
        U.1 (x + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 +
      (tangA x U (x + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) - ρ⁻¹ * deriv φ θ) ^ 2) ≤ 4 * C₀ * J_val)
    (hMd1 : 1 ≤ M_d) (hm_le : |(m : ℝ)| ≤ M_d)
    (hMA1 : ∀ z ∈ Metric.closedBall x (ρ + 1), |U.2.1 z| ≤ M_d)
    (hMA2 : ∀ z ∈ Metric.closedBall x (ρ + 1), |U.2.2 z| ≤ M_d)
    (hψ'_bd : ∀ θ : ℝ, |deriv (fun τ => φ τ - (m : ℝ) * τ) θ| ≤ M_d) :
    let γ_c : ℝ → ℂ := fun θ => x + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    ρ * (∫ θ in (0 : ℝ)..(2 * Real.pi),
      tangA x W (γ_c θ) ^ 2 +
      ‖(ρ : ℂ)⁻¹ * deriv (fun τ : ℝ => W.1 (γ_c τ)) θ -
        Complex.I * (tangA x W (γ_c θ) : ℂ) * W.1 (γ_c θ)‖ ^ 2 +
      ‖W.1 (γ_c θ) - 1‖ ^ 2) ≤
      4 * C₀ * J_val + 2 * Real.pi * (ρ * 110 + 20) * (M_d + 2) * δ_T := by
  intro γ_c
  have hρ_pos : 0 < ρ := by linarith
  have hγ_cd : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) γ_c :=
    contDiff_const.add (contDiff_const.mul ((Complex.contDiff_exp.of_le le_top).comp
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.of_le le_top))))
  have hγ_S : ∀ θ : ℝ, γ_c θ ∈ {w : ℂ | ρ / 4 < dist w x} := fun θ => by
    change ρ / 4 < dist (γ_c θ) x; dsimp [γ_c]
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]; linarith
  let ψ : ℝ → ℝ := fun θ => φ θ - (m : ℝ) * θ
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
  have hpt : ∀ θ : ℝ,
      tangA x W (γ_c θ) ^ 2 +
      ‖(ρ : ℂ)⁻¹ * deriv (fun τ : ℝ => W.1 (γ_c τ)) θ - Complex.I * (tangA x W (γ_c θ) : ℂ) * W.1 (γ_c θ)‖ ^ 2 +
      ‖W.1 (γ_c θ) - 1‖ ^ 2 ≤
      (‖Complex.exp (-Complex.I * (φ θ : ℂ)) * u θ - 1‖ ^ 2 +
       ‖(ρ : ℂ)⁻¹ * deriv u θ - Complex.I * (a θ : ℂ) * u θ‖ ^ 2 +
       (a θ - ρ⁻¹ * deriv φ θ) ^ 2) + (110 + 20 / ρ) * (M_d + 2) * δ_T := by
    intro θ
    set zb := γ_c θ
    set aτ := tangA x W zb
    set dθW := deriv (fun τ : ℝ => W.1 (γ_c τ)) θ
    set DτW := (ρ : ℂ)⁻¹ * dθW - Complex.I * (aτ : ℂ) * W.1 zb
    have hφ'_eq : deriv φ θ = (m : ℝ) + deriv ψ θ := by
      have hd1 : HasDerivAt φ (deriv φ θ) θ := (hφ_cd.differentiable smTop_ne_zero θ).hasDerivAt
      have hd2 : HasDerivAt (fun τ : ℝ => (m : ℝ) * τ) (m : ℝ) θ :=
        ((hasDerivAt_id θ).const_mul (m : ℝ)).congr_deriv (mul_one _)
      have h1 : deriv ψ θ = deriv φ θ - (m : ℝ) := (hd1.sub hd2).deriv
      linarith
    have ha_err : aτ = (a θ - ρ⁻¹ * deriv φ θ) + (-ρ⁻¹ * (deriv T θ - deriv ψ θ)) := by
      dsimp [aτ, a]; rw [hta_polar θ, hφ'_eq]; ring
    have ha2_le : aτ ^ 2 ≤ (a θ - ρ⁻¹ * deriv φ θ) ^ 2 + 48 * (M_d + 2) * δ_T := by
      rw [ha_err]
      set p1 := a θ - ρ⁻¹ * deriv φ θ
      set p2 := -ρ⁻¹ * (deriv T θ - deriv ψ θ)
      have hp2 : |p2| ≤ δ_T := by
        dsimp [p2]; rw [abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hρ_pos)]
        have hinv : ρ⁻¹ ≤ 1 := (inv_le_one₀ hρ_pos).mpr (by linarith)
        exact (mul_le_mul hinv (hT1 θ) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      have hp1 : |p1| ≤ 3 * M_d := by
        have ha_bd : |a θ| ≤ 2 * M_d := by
          rw [ha_eq_sc θ]; refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_neg, abs_mul]
          have hzb_cb : zb ∈ Metric.closedBall x (ρ + 1) := Metric.mem_closedBall.mpr (by
            dsimp [zb, γ_c]; rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg hρ_pos.le, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]; linarith)
          have h1 := mul_le_mul (hMA1 zb hzb_cb) (Real.abs_sin_le_one θ) (abs_nonneg _) (by linarith)
          have h2 := mul_le_mul (hMA2 zb hzb_cb) (Real.abs_cos_le_one θ) (abs_nonneg _) (by linarith)
          linarith
        have hφ_bd' : |ρ⁻¹ * deriv φ θ| ≤ M_d / 2 := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hρ_pos), hφ'_eq]
          have h1 : |(m : ℝ) + deriv ψ θ| ≤ 2 * M_d := (abs_add_le _ _).trans (by linarith [hψ'_bd θ])
          exact (inv_mul_le_iff₀ hρ_pos).mpr (by nlinarith)
        dsimp [p1]; exact (abs_sub _ _).trans (by linarith)
      have hsq2 : p2 ^ 2 ≤ δ_T ^ 2 := by rw [← sq_abs p2]; exact pow_le_pow_left₀ (abs_nonneg _) hp2 2
      have hcross : |p1 * p2| ≤ 3 * M_d * δ_T := by
        rw [abs_mul]; exact mul_le_mul hp1 hp2 (abs_nonneg _) (by linarith)
      have hadd_le : (p1 + p2) ^ 2 ≤ p1 ^ 2 + 2 * |p1 * p2| + p2 ^ 2 := by
        nlinarith [le_abs_self (p1 * p2)]
      nlinarith [hδT0, hδT1, hMd1]
    have hDτ_eq : ‖DτW‖ ^ 2 = ‖(ρ : ℂ)⁻¹ * deriv u θ - Complex.I * (a θ : ℂ) * u θ‖ ^ 2 := by
      have hg_t_d : HasDerivAt (fun τ : ℝ => g (γ_c τ))
          (g (γ_c θ) * (-Complex.I * (((m : ℝ) + deriv T θ : ℝ) : ℂ))) θ := by
        have he : (fun τ : ℝ => g (γ_c τ)) = fun τ => Complex.exp (-Complex.I * (((m : ℝ) * τ + T τ : ℝ) : ℂ)) :=
          funext hg_polar
        rw [he, hg_polar θ]
        have hd1 : HasDerivAt (fun τ : ℝ => (m : ℝ) * τ + T τ) ((m : ℝ) + deriv T θ) θ :=
          (((hasDerivAt_id θ).const_mul (m : ℝ)).congr_deriv (mul_one _)).add
            (hT.contDiff.differentiable (by simp) θ).hasDerivAt
        exact (hd1.ofReal_comp.const_mul (-Complex.I)).cexp
      have hu_d : HasDerivAt u (deriv u θ) θ := (hu_cd.differentiable smTop_ne_zero θ).hasDerivAt
      have hW_d : dθW = g (γ_c θ) * (deriv u θ - Complex.I * (((m : ℝ) + deriv T θ : ℝ) : ℂ) * u θ) := by
        have hfn : (fun τ : ℝ => W.1 (γ_c τ)) = (fun τ => g (γ_c τ)) * u := funext fun τ => hW1_eq _
        change deriv (fun τ : ℝ => W.1 (γ_c τ)) θ = _
        rw [hfn, (hg_t_d.mul hu_d).deriv]; ring
      have hD_e : DτW = g (γ_c θ) * ((ρ : ℂ)⁻¹ * deriv u θ - Complex.I * (a θ : ℂ) * u θ) := by
        dsimp [DτW, aτ, a]; rw [hW_d, hta_polar θ, hW1_eq _]; push_cast; ring
      rw [hD_e, norm_mul, hg_unit _ (hγ_S θ), one_mul]
    have hW_sub : ‖W.1 zb - 1‖ ^ 2 ≤ ‖Complex.exp (-Complex.I * (φ θ : ℂ)) * u θ - 1‖ ^ 2 + 62 * δ_T := by
      have hg_e : g (γ_c θ) = Complex.exp (-Complex.I * ((T θ - ψ θ : ℝ) : ℂ)) * Complex.exp (-Complex.I * (φ θ : ℂ)) := by
        rw [hg_polar θ, ← Complex.exp_add]; congr 1; dsimp [ψ]; push_cast; ring
      have hdiff : ‖W.1 zb - Complex.exp (-Complex.I * (φ θ : ℂ)) * u θ‖ ≤ 5 * δ_T := by
        dsimp [u]
        rw [hW1_eq zb, hg_e, mul_assoc,
          show Complex.exp (-Complex.I * ((T θ - ψ θ : ℝ) : ℂ)) * (Complex.exp (-Complex.I * (φ θ : ℂ)) * U.1 (γ_c θ)) -
            Complex.exp (-Complex.I * (φ θ : ℂ)) * U.1 (γ_c θ) =
            (Complex.exp (-Complex.I * ((T θ - ψ θ : ℝ) : ℂ)) - 1) * (Complex.exp (-Complex.I * (φ θ : ℂ)) * U.1 (γ_c θ)) by ring,
          norm_mul, norm_mul, show -Complex.I * (φ θ : ℂ) = (-(φ θ) : ℝ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul]
        have hlip : ‖Complex.exp (-Complex.I * ((T θ - ψ θ : ℝ) : ℂ)) - 1‖ ≤ |T θ - ψ θ| := by
          let Efn : ℝ → ℂ := fun r => Complex.exp (-Complex.I * (r : ℂ))
          have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := univ) (f := Efn)
            (fun r _ => ((((hasDerivAt_id r).ofReal_comp.const_mul (-Complex.I)).cexp).congr_deriv
              (show Complex.exp (-Complex.I * (r : ℂ)) * (-Complex.I * (1 : ℂ)) = -(Complex.exp (-(Complex.I * (r : ℂ))) * Complex.I) by simp [mul_comm])).differentiableAt)
            (fun r _ => by
              have hdrv : HasDerivAt Efn (-(Complex.exp (-(Complex.I * (r : ℂ))) * Complex.I)) r :=
                (((hasDerivAt_id r).ofReal_comp.const_mul (-Complex.I)).cexp).congr_deriv
                  (show Complex.exp (-Complex.I * (r : ℂ)) * (-Complex.I * (1 : ℂ)) = -(Complex.exp (-(Complex.I * (r : ℂ))) * Complex.I) by simp [mul_comm])
              rw [hdrv.hasFDerivAt.fderiv]
              refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
              rw [ContinuousLinearMap.toSpanSingleton_apply, norm_smul, Real.norm_eq_abs, norm_neg, norm_mul,
                show -(Complex.I * (r : ℂ)) = ((-r : ℝ) : ℂ) * Complex.I by push_cast; ring,
                Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one, mul_one, one_mul])
            convex_univ (mem_univ 0) (mem_univ (T θ - ψ θ))
          simpa [Efn, Real.norm_eq_abs] using h
        have hu5 : ‖U.1 (γ_c θ)‖ ≤ 5 := by nlinarith [hU_17 (γ_c θ), norm_nonneg (U.1 (γ_c θ))]
        have hle := mul_le_mul (hlip.trans (hT0 θ)) hu5 (norm_nonneg _) hδT0.le
        linarith
      have h1 : ‖W.1 zb - 1‖ ≤ ‖Complex.exp (-Complex.I * (φ θ : ℂ)) * u θ - 1‖ + 5 * δ_T := by
        have := norm_sub_le (W.1 zb - Complex.exp (-Complex.I * (φ θ : ℂ)) * u θ)
          (1 - Complex.exp (-Complex.I * (φ θ : ℂ)) * u θ)
        rw [sub_sub_sub_cancel_right, norm_sub_rev 1 _] at this; linarith
      have hu5 : ‖u θ‖ ≤ 5 := by nlinarith [hU_17 (γ_c θ), norm_nonneg (u θ)]
      have hu6 : ‖Complex.exp (-Complex.I * (φ θ : ℂ)) * u θ - 1‖ ≤ 6 := by
        have htri := norm_sub_le (Complex.exp (-Complex.I * (φ θ : ℂ)) * u θ) 1
        have hnm_e : ‖Complex.exp (-Complex.I * (φ θ : ℂ))‖ = 1 := by
          rw [show -Complex.I * (φ θ : ℂ) = (-(φ θ) : ℝ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
        rw [norm_mul, hnm_e, one_mul, norm_one] at htri
        exact htri.trans (by linarith [hu5])
      have hsq := pow_le_pow_left₀ (norm_nonneg (W.1 zb - 1)) h1 2
      nlinarith [hδT0, hδT1, hu6, norm_nonneg (Complex.exp (-Complex.I * (φ θ : ℂ)) * u θ - 1)]
    have hpad : 0 ≤ (110 + 20 / ρ) * (M_d + 2) * δ_T - 48 * (M_d + 2) * δ_T - 62 * δ_T := by
      have h1 : 0 ≤ (20 / ρ) * (M_d + 2) * δ_T := by positivity
      have h2 : 0 ≤ 62 * (M_d + 1) * δ_T := by positivity
      linarith
    linarith
  have hW1_g : Continuous (fun θ => W.1 (γ_c θ)) := hW1_cd.continuousOn.comp_continuous hγ_cd.continuous hγ_S
  have hW_g_cd : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (fun θ => W.1 (γ_c θ)) :=
    contDiffOn_univ.mp (hW1_cd.comp hγ_cd.contDiffOn fun θ _ => hγ_S θ)
  have haτ_c : Continuous (fun θ => tangA x W (γ_c θ)) := by
    rw [funext hta_polar]
    exact ha_cd.continuous.sub (continuous_const.mul (continuous_const.add (hT.contDiff.continuous_deriv (by simp))))
  have hLHS_c : Continuous (fun θ : ℝ =>
      tangA x W (γ_c θ) ^ 2 +
      ‖(ρ : ℂ)⁻¹ * deriv (fun τ : ℝ => W.1 (γ_c τ)) θ - Complex.I * (tangA x W (γ_c θ) : ℂ) * W.1 (γ_c θ)‖ ^ 2 +
      ‖W.1 (γ_c θ) - 1‖ ^ 2) :=
    ((haτ_c.pow 2).add (((continuous_const.mul (hW_g_cd.continuous_deriv one_le_smTop)).sub
      ((continuous_const.mul (Complex.continuous_ofReal.comp haτ_c)).mul hW1_g)).norm.pow 2)).add
      ((hW1_g.sub continuous_const).norm.pow 2)
  have hRHS_c : Continuous (fun θ : ℝ =>
      ‖Complex.exp (-Complex.I * (φ θ : ℂ)) * u θ - 1‖ ^ 2 +
      ‖(ρ : ℂ)⁻¹ * deriv u θ - Complex.I * (a θ : ℂ) * u θ‖ ^ 2 +
      (a θ - ρ⁻¹ * deriv φ θ) ^ 2) :=
    (((((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hφ_cd.continuous))).mul
      hu_cd.continuous).sub continuous_const).norm.pow 2).add
      (((continuous_const.mul (hu_cd.continuous_deriv one_le_smTop)).sub
        ((continuous_const.mul (Complex.continuous_ofReal.comp ha_cd.continuous)).mul hu_cd.continuous)).norm.pow 2)).add
      ((ha_cd.continuous.sub (continuous_const.mul (hφ_cd.continuous_deriv one_le_smTop))).pow 2)
  have hmono := intervalIntegral.integral_mono_on (a := 0) (b := 2 * Real.pi)
    (f := fun θ : ℝ =>
      tangA x W (γ_c θ) ^ 2 +
      ‖(ρ : ℂ)⁻¹ * deriv (fun τ : ℝ => W.1 (γ_c τ)) θ - Complex.I * (tangA x W (γ_c θ) : ℂ) * W.1 (γ_c θ)‖ ^ 2 +
      ‖W.1 (γ_c θ) - 1‖ ^ 2)
    (g := fun θ : ℝ =>
      (‖Complex.exp (-Complex.I * (φ θ : ℂ)) * u θ - 1‖ ^ 2 +
       ‖(ρ : ℂ)⁻¹ * deriv u θ - Complex.I * (a θ : ℂ) * u θ‖ ^ 2 +
       (a θ - ρ⁻¹ * deriv φ θ) ^ 2) + (110 + 20 / ρ) * (M_d + 2) * δ_T)
    (by linarith [Real.pi_pos])
    (hLHS_c.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
    ((hRHS_c.add continuous_const).intervalIntegrable (μ := volume) 0 (2 * Real.pi))
    fun θ _ => hpt θ
  rw [intervalIntegral.integral_add
    (f := fun θ : ℝ =>
      ‖Complex.exp (-Complex.I * (φ θ : ℂ)) * u θ - 1‖ ^ 2 +
      ‖(ρ : ℂ)⁻¹ * deriv u θ - Complex.I * (a θ : ℂ) * u θ‖ ^ 2 +
      (a θ - ρ⁻¹ * deriv φ θ) ^ 2)
    (g := fun _ : ℝ => (110 + 20 / ρ) * (M_d + 2) * δ_T)
    (hRHS_c.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
    (intervalIntegrable_const (μ := volume)),
    intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hmul := mul_le_mul_of_nonneg_left hmono hρ_pos.le
  calc _ ≤ ρ * (∫ θ in (0 : ℝ)..(2 * Real.pi),
            (‖Complex.exp (-Complex.I * (φ θ : ℂ)) * u θ - 1‖ ^ 2 +
             ‖(ρ : ℂ)⁻¹ * deriv u θ - Complex.I * (a θ : ℂ) * u θ‖ ^ 2 +
             (a θ - ρ⁻¹ * deriv φ θ) ^ 2)) +
          ρ * (2 * Real.pi * ((110 + 20 / ρ) * (M_d + 2) * δ_T)) := by linarith
    _ ≤ 4 * C₀ * J_val + 2 * Real.pi * (ρ * 110 + 20) * (M_d + 2) * δ_T := by
        have : ρ * (2 * Real.pi * ((110 + 20 / ρ) * (M_d + 2) * δ_T)) =
            2 * Real.pi * (ρ * 110 + 20) * (M_d + 2) * δ_T := by field_simp [hρ_pos.ne']
        linarith [hEφ_le]

/-- Operator/directional bound on `fderiv ℝ (radialExt x ρ W).1 w d` when `ρ / 2 ≤ dist w x`. -/
private lemma radialExt_fderiv_bd {x w d : ℂ} {ρ M_d : ℝ} {W : Field}
    (hρ_pos : 0 < ρ) (hMd1 : 1 ≤ M_d) (hq_lo : ρ / 2 ≤ dist w x) (hd : ‖d‖ = 1)
    (hW1_cd : ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) W.1 {z : ℂ | ρ / 4 < dist z x})
    (hW1dzb : ∀ u : ℂ, ‖u‖ = 1 → ‖fderiv ℝ W.1 (circleProj x ρ w) u‖ ≤ 21 * M_d + 10) :
    ‖fderiv ℝ (radialExt x ρ W).1 w d‖ ≤ 100 * M_d + 100 := by
  have hq_eq : ‖w - x‖ = dist w x := (dist_eq_norm w x).symm
  have hq0 : 0 < ‖w - x‖ := by rw [hq_eq]; linarith
  have hne_wx : w ≠ x := fun h => by rw [h] at hq_lo; simp at hq_lo; linarith
  let zb : ℂ := circleProj x ρ w
  have hzb_d : dist zb x = ρ := by
    unfold zb circleProj; rw [dist_eq_norm, add_sub_cancel_left, norm_div, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hρ_pos.le, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne_wx))]
  have hSo : IsOpen {z : ℂ | ρ / 4 < dist z x} := isOpen_lt continuous_const (continuous_id.dist continuous_const)
  have hzb_S : zb ∈ {z : ℂ | ρ / 4 < dist z x} := by change ρ / 4 < dist zb x; linarith
  have hsub_fd : HasFDerivAt (fun z : ℂ => z - x) (ContinuousLinearMap.id ℝ ℂ) w := (hasFDerivAt_id w).sub_const x
  have hns : (w - x).re ^ 2 + (w - x).im ^ 2 = ‖w - x‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hns_ne : ((w - x).re ^ 2 + (w - x).im ^ 2) ≠ 0 := by rw [hns]; exact (sq_pos_of_pos hq0).ne'
  have hsq_fd : HasFDerivAt (fun z : ℂ => (z - x).re ^ 2 + (z - x).im ^ 2)
      ((2 * (w - x).re) • Complex.reCLM + (2 * (w - x).im) • Complex.imCLM) w := by
    have hre := (Complex.reCLM.hasFDerivAt.comp w hsub_fd).pow 2
    have him := (Complex.imCLM.hasFDerivAt.comp w hsub_fd).pow 2
    refine (hre.add him).congr_fderiv ?_
    ext v; simp [smul_eq_mul]
  have hn_fd : HasFDerivAt (fun z : ℂ => ‖z - x‖)
      ((‖w - x‖⁻¹ : ℝ) • ((w - x).re • Complex.reCLM + (w - x).im • Complex.imCLM)) w := by
    have hn_eq : (fun z : ℂ => ‖z - x‖) = fun z => Real.sqrt ((z - x).re ^ 2 + (z - x).im ^ 2) :=
      funext fun z => by
        rw [← Real.sqrt_sq (norm_nonneg (z - x)), Complex.sq_norm, Complex.normSq_apply]
        congr 1; ring
    have hsqrt : Real.sqrt ((w.re - x.re) ^ 2 + (w.im - x.im) ^ 2) = ‖w - x‖ := by
      rw [← Complex.sub_re, ← Complex.sub_im, hns, Real.sqrt_sq hq0.le]
    rw [hn_eq]
    refine (hsq_fd.sqrt hns_ne).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro v
    simp only [smul_apply, add_apply, Complex.reCLM_apply,
      Complex.imCLM_apply, smul_eq_mul, Complex.sub_re, Complex.sub_im]
    rw [hsqrt]; field_simp [hq0.ne']
  have hsc_fd : HasFDerivAt (fun z : ℂ => ρ / ‖z - x‖)
      (-(ρ / ‖w - x‖ ^ 3 : ℝ) • ((w - x).re • Complex.reCLM + (w - x).im • Complex.imCLM)) w := by
    have hinv_f : HasFDerivAt (fun z : ℂ => (‖z - x‖)⁻¹)
        ((-(‖w - x‖ ^ 2)⁻¹ : ℝ) • ((‖w - x‖⁻¹ : ℝ) • ((w - x).re • Complex.reCLM + (w - x).im • Complex.imCLM))) w := by
      refine ((hasDerivAt_inv hq0.ne').hasFDerivAt.comp w hn_fd).congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        smul_apply, add_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
      ring
    have hmul : HasFDerivAt (fun z : ℂ => ρ * (‖z - x‖)⁻¹)
        (ρ • ((-(‖w - x‖ ^ 2)⁻¹ : ℝ) • ((‖w - x‖⁻¹ : ℝ) • ((w - x).re • Complex.reCLM + (w - x).im • Complex.imCLM)))) w :=
      hinv_f.const_mul ρ
    refine (hmul.congr_of_eventuallyEq (Eventually.of_forall fun z => by dsimp only; exact (div_eq_mul_inv ρ ‖z - x‖))).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro v
    simp only [smul_apply, add_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
    field_simp [hq0.ne']
  have hcp_d : HasFDerivAt (circleProj x ρ)
      ((ρ / ‖w - x‖ : ℝ) • ContinuousLinearMap.id ℝ ℂ -
       (ρ / ‖w - x‖ ^ 3 : ℝ) • ((w - x).re • Complex.reCLM + (w - x).im • Complex.imCLM).smulRight (w - x)) w := by
    refine ((hsc_fd.smul hsub_fd).const_add x).congr_of_eventuallyEq (Eventually.of_forall fun z => by
      unfold circleProj; dsimp only; simp [Complex.real_smul, div_eq_mul_inv]; ring) |>.congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro v
    simp only [sub_apply, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, Complex.reCLM_apply,
      Complex.imCLM_apply, Complex.real_smul, smul_eq_mul]
    push_cast; ring
  have hW1_d := (hW1_cd.contDiffAt (hSo.mem_nhds hzb_S)).differentiableAt smTop_ne_zero
  change ‖fderiv ℝ (W.1 ∘ circleProj x ρ) w d‖ ≤ 100 * M_d + 100
  rw [(hW1_d.hasFDerivAt.comp w hcp_d).fderiv, ContinuousLinearMap.comp_apply]
  set v := ((ρ / ‖w - x‖ : ℝ) • ContinuousLinearMap.id ℝ ℂ -
    (ρ / ‖w - x‖ ^ 3 : ℝ) • ((w - x).re • Complex.reCLM + (w - x).im • Complex.imCLM).smulRight (w - x)) d
  have hv_n : ‖v‖ ≤ 4 := by
    dsimp [v]
    rw [sub_apply]
    refine (norm_sub_le _ _).trans ?_
    have ht1 : ‖((ρ / ‖w - x‖ : ℝ) • ContinuousLinearMap.id ℝ ℂ) d‖ ≤ 2 := by
      rw [smul_apply, norm_smul, Real.norm_of_nonneg (by positivity),
        ContinuousLinearMap.id_apply, hd, mul_one, hq_eq]
      exact (div_le_iff₀ (by linarith : 0 < dist w x)).mpr (by linarith)
    have hdot : |(w - x).re * d.re + (w - x).im * d.im| ≤ ‖w - x‖ := by
      have h1 := abs_add_le ((w - x).re * d.re) ((w - x).im * d.im); rw [abs_mul, abs_mul] at h1
      have hr1 : |(w - x).re| ^ 2 + |(w - x).im| ^ 2 = ‖w - x‖ ^ 2 := by
        rw [sq_abs, sq_abs, Complex.sq_norm, Complex.normSq_apply]; ring
      have hd1 : |d.re| ^ 2 + |d.im| ^ 2 = 1 := by
        rw [sq_abs, sq_abs, show d.re ^ 2 + d.im ^ 2 = Complex.normSq d by rw [Complex.normSq_apply]; ring,
          Complex.normSq_eq_norm_sq, hd]; norm_num
      nlinarith [sq_nonneg (|(w - x).re| * |d.im| - |(w - x).im| * |d.re|),
        abs_nonneg (w - x).re, abs_nonneg (w - x).im, abs_nonneg d.re, abs_nonneg d.im]
    have ht2 : ‖((ρ / ‖w - x‖ ^ 3 : ℝ) • ((w - x).re • Complex.reCLM + (w - x).im • Complex.imCLM).smulRight (w - x)) d‖ ≤ 2 := by
      rw [smul_apply, norm_smul, Real.norm_of_nonneg (by positivity),
        ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs, add_apply,
        smul_apply, smul_apply,
        Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul, smul_eq_mul]
      have hrew : ρ / ‖w - x‖ ^ 3 * (|(w - x).re * d.re + (w - x).im * d.im| * ‖w - x‖) =
          (ρ / ‖w - x‖) * (|(w - x).re * d.re + (w - x).im * d.im| / ‖w - x‖) := by
        field_simp [hq0.ne']
      rw [hrew]
      exact (mul_le_of_le_one_right (by positivity) ((div_le_one hq0).mpr hdot)).trans
        (by rw [hq_eq]; exact (div_le_iff₀ (by linarith : 0 < dist w x)).mpr (by linarith))
    exact (add_le_add ht1 ht2).trans_eq (by norm_num)
  have hfzb_op : ‖fderiv ℝ W.1 zb‖ ≤ 21 * M_d + 10 :=
    ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun u => by
      by_cases hu0 : u = 0
      · simp [hu0]
      · have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu0
        have h1 := hW1dzb ((‖u‖⁻¹ : ℝ) • u)
          (by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnu.le), inv_mul_cancel₀ hnu.ne'])
        rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnu.le)] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 hnu.le
        rw [← mul_assoc, mul_inv_cancel₀ hnu.ne', one_mul] at h2
        exact h2.trans_eq (mul_comm _ _)
  have hop := ContinuousLinearMap.le_opNorm (fderiv ℝ W.1 zb) v
  have h1 := mul_le_mul hfzb_op hv_n (norm_nonneg v) (by linarith)
  linarith [hop, h1]

/-- Tangential potential difference bound `|tangA x W w - tangA x (radialExt x ρ W) w| ≤ (60 M_d + 60) δ_c`. -/
private lemma collar_step_tangA_diff {ρ M_d δ_c : ℝ} {x w : ℂ} {U W : Field} {T : ℝ → ℝ} {m : ℤ}
    (hρ_ge4 : 4 ≤ ρ) (hok : okS U) (hMd1 : 1 ≤ M_d)
    (hMA1 : ∀ z ∈ Metric.closedBall x (ρ + 1), |U.2.1 z| ≤ M_d)
    (hMA2 : ∀ z ∈ Metric.closedBall x (ρ + 1), |U.2.2 z| ≤ M_d)
    (hMdA1 : ∀ z ∈ Metric.closedBall x (ρ + 1), ‖fderiv ℝ U.2.1 z‖ ≤ M_d)
    (hMdA2 : ∀ z ∈ Metric.closedBall x (ρ + 1), ‖fderiv ℝ U.2.2 z‖ ≤ M_d)
    (hδc0 : 0 < δ_c) (hδc1 : δ_c < 1 / 16) (hw_abs : |dist w x - ρ| < δ_c)
    (hta_W : ∀ z ∈ {z : ℂ | ρ / 4 < dist z x},
      tangA x W z = tangA x U z - ((m : ℝ) + deriv T (Complex.arg (z - x))) / ‖z - x‖) :
    |tangA x W w - tangA x (radialExt x ρ W) w| ≤ (60 * M_d + 60) * δ_c := by
  have hρ_pos : 0 < ρ := by linarith
  have hq_lo : ρ - δ_c < dist w x := by linarith [(abs_lt.mp hw_abs).1]
  have hq_hi : dist w x < ρ + δ_c := by linarith [(abs_lt.mp hw_abs).2]
  have hq_eq : ‖w - x‖ = dist w x := (dist_eq_norm w x).symm
  have hnw_pos : 0 < ‖w - x‖ := by rw [hq_eq]; linarith
  have hne_wx : w ≠ x := fun h => by rw [h] at hq_lo; simp at hq_lo; linarith
  have hw_S : w ∈ {z : ℂ | ρ / 4 < dist z x} := by change ρ / 4 < dist w x; linarith
  let zb : ℂ := circleProj x ρ w
  have hzb_d : dist zb x = ρ := by
    unfold zb circleProj; rw [dist_eq_norm, add_sub_cancel_left, norm_div, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hρ_pos.le, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne_wx))]
  have hzb_S : zb ∈ {z : ℂ | ρ / 4 < dist z x} := by change ρ / 4 < dist zb x; linarith
  have hw_zb : ‖w - zb‖ = |dist w x - ρ| := by
    unfold zb circleProj
    rw [show w - (x + (ρ : ℂ) * (w - x) / (‖w - x‖ : ℂ)) = (((‖w - x‖ - ρ) / ‖w - x‖ : ℝ) : ℂ) * (w - x) by
        push_cast; field_simp [Complex.ofReal_ne_zero.mpr hnw_pos.ne']; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hnw_pos,
      div_mul_cancel₀ _ hnw_pos.ne', hq_eq]
  have harg_eq : Complex.arg (zb - x) = Complex.arg (w - x) := by
    unfold zb circleProj
    rw [add_sub_cancel_left, show (ρ : ℂ) * (w - x) / (‖w - x‖ : ℂ) = ((ρ / ‖w - x‖ : ℝ) : ℂ) * (w - x) by push_cast; ring,
      Complex.arg_real_mul _ (div_pos hρ_pos hnw_pos)]
  have hta_Wr : tangA x (radialExt x ρ W) w = (ρ / ‖w - x‖) * tangA x W zb := by
    have hsq : (w.re - x.re) ^ 2 + (w.im - x.im) ^ 2 = ‖w - x‖ ^ 2 := by
      simpa [Complex.sub_re, Complex.sub_im] using (show (w - x).re ^ 2 + (w - x).im ^ 2 = ‖w - x‖ ^ 2 by rw [Complex.sq_norm, Complex.normSq_apply]; ring)
    change (-(radialExt x ρ W).2.1 w * (w - x).im + (radialExt x ρ W).2.2 w * (w - x).re) / ‖w - x‖ = (ρ / ‖w - x‖) * tangA x W zb
    unfold radialExt; dsimp only [zb]
    simp only [Complex.sub_im, Complex.sub_re]
    have h1 : (-(-(tangA x W (circleProj x ρ w) * ρ / ‖w - x‖) * ((w.im - x.im) / ‖w - x‖)) * (w.im - x.im) +
        tangA x W (circleProj x ρ w) * ρ / ‖w - x‖ * ((w.re - x.re) / ‖w - x‖) * (w.re - x.re)) / ‖w - x‖ =
        tangA x W (circleProj x ρ w) * ρ * ((w.re - x.re) ^ 2 + (w.im - x.im) ^ 2) / ‖w - x‖ ^ 3 := by
      field_simp [hnw_pos.ne']; ring
    rw [h1, hsq]; field_simp [hnw_pos.ne']
  have hcancel : tangA x W w - tangA x (radialExt x ρ W) w = tangA x U w - (ρ / ‖w - x‖) * tangA x U zb := by
    rw [hta_Wr, hta_W w hw_S, hta_W zb hzb_S, harg_eq, show ‖zb - x‖ = ρ by rw [← dist_eq_norm, hzb_d]]
    field_simp [hρ_pos.ne', hnw_pos.ne']; ring
  have hsin_eq : (zb.im - x.im) / ρ = (w.im - x.im) / ‖w - x‖ := by
    have hzb_im : zb.im - x.im = (ρ / ‖w - x‖) * (w.im - x.im) := by
      unfold zb circleProj
      rw [Complex.add_im, show (ρ : ℂ) * (w - x) / (‖w - x‖ : ℂ) = ((ρ / ‖w - x‖ : ℝ) : ℂ) * (w - x) by push_cast; ring,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.sub_im]; ring
    rw [hzb_im]; field_simp [hρ_pos.ne', hnw_pos.ne']
  have hcos_eq : (zb.re - x.re) / ρ = (w.re - x.re) / ‖w - x‖ := by
    have hzb_re : zb.re - x.re = (ρ / ‖w - x‖) * (w.re - x.re) := by
      unfold zb circleProj
      rw [Complex.add_re, show (ρ : ℂ) * (w - x) / (‖w - x‖ : ℂ) = ((ρ / ‖w - x‖ : ℝ) : ℂ) * (w - x) by push_cast; ring,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_re]; ring
    rw [hzb_re]; field_simp [hρ_pos.ne', hnw_pos.ne']
  have hsp : tangA x U w - (ρ / ‖w - x‖) * tangA x U zb =
      (-(w.im - x.im) / ‖w - x‖) * (U.2.1 w - U.2.1 zb) + ((w.re - x.re) / ‖w - x‖) * (U.2.2 w - U.2.2 zb) +
      (1 - ρ / ‖w - x‖) * tangA x U zb := by
    unfold tangA; rw [show ‖zb - x‖ = ρ by rw [← dist_eq_norm, hzb_d]]
    simp only [Complex.sub_im, Complex.sub_re]
    have h2 : (-U.2.1 zb * (zb.im - x.im) + U.2.2 zb * (zb.re - x.re)) / ρ =
        (-(w.im - x.im) / ‖w - x‖) * U.2.1 zb + ((w.re - x.re) / ‖w - x‖) * U.2.2 zb := by
      rw [add_div,
          show -U.2.1 zb * (zb.im - x.im) / ρ = -U.2.1 zb * ((zb.im - x.im) / ρ) by ring,
          show U.2.2 zb * (zb.re - x.re) / ρ = U.2.2 zb * ((zb.re - x.re) / ρ) by ring, hsin_eq, hcos_eq]; ring
    have h1 : (-U.2.1 w * (w.im - x.im) + U.2.2 w * (w.re - x.re)) / ‖w - x‖ =
        (-(w.im - x.im) / ‖w - x‖) * U.2.1 w + ((w.re - x.re) / ‖w - x‖) * U.2.2 w := by ring
    rw [h1, h2]; ring
  have hd1 : |U.2.1 w - U.2.1 zb| ≤ M_d * δ_c := by
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := Metric.closedBall x (ρ + 1)) (f := U.2.1)
      (x := zb) (y := w) (fun z _ => hok.2.1.differentiable smTop_ne_zero z) hMdA1
      (convex_closedBall x (ρ + 1)) (Metric.mem_closedBall.mpr (by linarith)) (Metric.mem_closedBall.mpr (by linarith))
    rw [Real.norm_eq_abs, hw_zb] at h; exact h.trans (mul_le_mul_of_nonneg_left hw_abs.le (by linarith))
  have hd2 : |U.2.2 w - U.2.2 zb| ≤ M_d * δ_c := by
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := Metric.closedBall x (ρ + 1)) (f := U.2.2)
      (x := zb) (y := w) (fun z _ => hok.2.2.differentiable smTop_ne_zero z) hMdA2
      (convex_closedBall x (ρ + 1)) (Metric.mem_closedBall.mpr (by linarith)) (Metric.mem_closedBall.mpr (by linarith))
    rw [Real.norm_eq_abs, hw_zb] at h; exact h.trans (mul_le_mul_of_nonneg_left hw_abs.le (by linarith))
  have htaU_bd : |tangA x U zb| ≤ 2 * M_d := by
    unfold tangA; rw [show ‖zb - x‖ = ρ by rw [← dist_eq_norm, hzb_d], abs_div, abs_of_pos hρ_pos, div_le_iff₀ hρ_pos]
    have h1 := hMA1 zb (Metric.mem_closedBall.mpr (by linarith))
    have h2 := hMA2 zb (Metric.mem_closedBall.mpr (by linarith))
    have hi : |zb.im - x.im| ≤ ρ := by simpa [Complex.sub_im] using (Complex.abs_im_le_norm (zb - x)).trans_eq (by rw [← dist_eq_norm, hzb_d])
    have hr : |zb.re - x.re| ≤ ρ := by simpa [Complex.sub_re] using (Complex.abs_re_le_norm (zb - x)).trans_eq (by rw [← dist_eq_norm, hzb_d])
    have hm1 := mul_le_mul h1 hi (abs_nonneg _) (by linarith)
    have hm2 := mul_le_mul h2 hr (abs_nonneg _) (by linarith)
    exact (abs_add_le _ _).trans (by rw [abs_mul, abs_neg, abs_mul]; exact (add_le_add hm1 hm2).trans_eq (by ring))
  have h1r : |1 - ρ / ‖w - x‖| ≤ δ_c := by
    rw [show 1 - ρ / ‖w - x‖ = (‖w - x‖ - ρ) / ‖w - x‖ by field_simp [hnw_pos.ne'],
      abs_div, abs_of_pos hnw_pos, div_le_iff₀ hnw_pos, hq_eq]
    exact hw_abs.le.trans (le_mul_of_one_le_right hδc0.le (by linarith))
  rw [hcancel, hsp]
  have hs1 : |-(w.im - x.im) / ‖w - x‖| ≤ 1 := by
    rw [abs_div, abs_neg, abs_of_pos hnw_pos, div_le_one hnw_pos]
    simpa [Complex.sub_im] using Complex.abs_im_le_norm (w - x)
  have hc1 : |(w.re - x.re) / ‖w - x‖| ≤ 1 := by
    rw [abs_div, abs_of_pos hnw_pos, div_le_one hnw_pos]
    simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - x)
  have ht1 := abs_add_le ((-(w.im - x.im) / ‖w - x‖) * (U.2.1 w - U.2.1 zb) + ((w.re - x.re) / ‖w - x‖) * (U.2.2 w - U.2.2 zb))
    ((1 - ρ / ‖w - x‖) * tangA x U zb)
  have ht2 := abs_add_le ((-(w.im - x.im) / ‖w - x‖) * (U.2.1 w - U.2.1 zb)) (((w.re - x.re) / ‖w - x‖) * (U.2.2 w - U.2.2 zb))
  rw [abs_mul] at ht1
  rw [abs_mul, abs_mul] at ht2
  have hb1 := mul_le_mul hs1 hd1 (abs_nonneg _) zero_le_one
  have hb2 := mul_le_mul hc1 hd2 (abs_nonneg _) zero_le_one
  have hb3 := mul_le_mul h1r htaU_bd (abs_nonneg _) hδc0.le
  have h4 : 4 * M_d * δ_c ≤ (60 * M_d + 60) * δ_c := mul_le_mul_of_nonneg_right (by linarith) hδc0.le
  linarith [ht1, ht2, hb1, hb2, hb3, h4]

/-- Uniform `C^1` and blend-difference bounds for the trigonometric-polynomial gauge `W` on `|dist w x - ρ| < δ_c`. -/
private lemma collar_step_W_blend_bd {ρ M_d δ_c : ℝ} {x : ℂ} {U : Field}
    {T : ℝ → ℝ} {m : ℤ} {g : ℂ → ℂ} {W : Field}
    (hρ_ge4 : 4 ≤ ρ) (hok : okS U)
    (hU_17 : ∀ z : ℂ, ‖U.1 z‖ ^ 2 ≤ 17)
    (hMd1 : 1 ≤ M_d) (hm_le : |(m : ℝ)| ≤ M_d)
    (hT'_bd : ∀ θ : ℝ, |deriv T θ| ≤ M_d + 1)
    (hMU0 : ∀ z ∈ Metric.closedBall x (ρ + 1), ‖fderiv ℝ U.1 z‖ ≤ M_d)
    (hMA1 : ∀ z ∈ Metric.closedBall x (ρ + 1), |U.2.1 z| ≤ M_d)
    (hMA2 : ∀ z ∈ Metric.closedBall x (ρ + 1), |U.2.2 z| ≤ M_d)
    (hMB0 : ∀ z ∈ Metric.closedBall x (ρ + 1), |magB U z| ≤ M_d)
    (hMdA1 : ∀ z ∈ Metric.closedBall x (ρ + 1), ‖fderiv ℝ U.2.1 z‖ ≤ M_d)
    (hMdA2 : ∀ z ∈ Metric.closedBall x (ρ + 1), ‖fderiv ℝ U.2.2 z‖ ≤ M_d)
    (hδc0 : 0 < δ_c) (hδc1 : δ_c < 1 / 16)
    (hg_cd : ContDiffOn ℝ ⊤ g {w : ℂ | ρ / 4 < dist w x})
    (hg_unit : ∀ w ∈ {w : ℂ | ρ / 4 < dist w x}, ‖g w‖ = 1)
    (hg_dx : ∀ w ∈ {w : ℂ | ρ / 4 < dist w x},
      (starRingEnd ℂ (g w) * deriv (fun a : ℝ => g (w + (a : ℂ))) 0).im =
      ((m : ℝ) + deriv T (Complex.arg (w - x))) * (w - x).im / ‖w - x‖ ^ 2)
    (hg_dy : ∀ w ∈ {w : ℂ | ρ / 4 < dist w x},
      (starRingEnd ℂ (g w) * deriv (fun a : ℝ => g (w + Complex.I * (a : ℂ))) 0).im =
      -((m : ℝ) + deriv T (Complex.arg (w - x))) * (w - x).re / ‖w - x‖ ^ 2)
    (hW_rel : ∀ w ∈ {w : ℂ | ρ / 4 < dist w x}, W.1 w = g w * U.1 w ∧
      W.2.1 w = U.2.1 w + (starRingEnd ℂ (g w) * deriv (fun a : ℝ => g (w + (a : ℂ))) 0).im ∧
      W.2.2 w = U.2.2 w + (starRingEnd ℂ (g w) * deriv (fun a : ℝ => g (w + Complex.I * (a : ℂ))) 0).im)
    (hW1_cd : ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) W.1 {w : ℂ | ρ / 4 < dist w x})
    (hW2_cd : ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) W.2.1 {w : ℂ | ρ / 4 < dist w x})
    (hW3_cd : ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) W.2.2 {w : ℂ | ρ / 4 < dist w x})
    (hta_W : ∀ w ∈ {w : ℂ | ρ / 4 < dist w x},
      tangA x W w = tangA x U w - ((m : ℝ) + deriv T (Complex.arg (w - x))) / ‖w - x‖) :
    let M_W : ℝ := 100 * M_d + 100
    let L_W : ℝ := 60 * M_d + 60
    ∀ w : ℂ, |dist w x - ρ| < δ_c →
      let Wr := radialExt x ρ W
      ‖W.1 w‖ ≤ M_W ∧ ‖fderiv ℝ W.1 w 1‖ ≤ M_W ∧ ‖fderiv ℝ W.1 w Complex.I‖ ≤ M_W ∧
      |W.2.1 w| ≤ M_W ∧ |W.2.2 w| ≤ M_W ∧ |magB W w| ≤ M_W ∧
      ‖Wr.1 w‖ ≤ M_W ∧ ‖fderiv ℝ Wr.1 w 1‖ ≤ M_W ∧ ‖fderiv ℝ Wr.1 w Complex.I‖ ≤ M_W ∧
      |Wr.2.1 w| ≤ M_W ∧ |Wr.2.2 w| ≤ M_W ∧ |magB Wr w| ≤ M_W ∧
      ‖W.1 w - Wr.1 w‖ ≤ L_W * δ_c ∧
      |tangA x W w - tangA x Wr w| ≤ L_W * δ_c := by
  intro M_W L_W w hw_abs
  have hρ_pos : 0 < ρ := by linarith
  let S_op : Set ℂ := {w : ℂ | ρ / 4 < dist w x}
  have hSo : IsOpen S_op := isOpen_lt continuous_const (continuous_id.dist continuous_const)
  have hq_lo : ρ - δ_c < dist w x := by linarith [(abs_lt.mp hw_abs).1]
  have hq_hi : dist w x < ρ + δ_c := by linarith [(abs_lt.mp hw_abs).2]
  have hq_ge1 : 1 ≤ dist w x := by linarith
  have hq_eq : ‖w - x‖ = dist w x := (dist_eq_norm w x).symm
  have hne_wx : w ≠ x := fun h => by rw [h] at hq_ge1; simp at hq_ge1; linarith
  have hw_S : w ∈ S_op := by change ρ / 4 < dist w x; linarith
  have hW_bd_z : ∀ z : ℂ, ρ / 2 ≤ dist z x → dist z x ≤ ρ + 1 →
      |W.2.1 z| ≤ 3 * M_d + 1 ∧ |W.2.2 z| ≤ 3 * M_d + 1 ∧
      ∀ d : ℂ, ‖d‖ = 1 → ‖fderiv ℝ W.1 z d‖ ≤ 21 * M_d + 10 := fun z hz1 hz2 => by
    have hz_cb : z ∈ Metric.closedBall x (ρ + 1) := Metric.mem_closedBall.mpr hz2
    have hz_S : z ∈ S_op := by change ρ / 4 < dist z x; linarith
    have hz_nm : ‖z - x‖ = dist z x := (dist_eq_norm z x).symm
    have hgxz : |(starRingEnd ℂ (g z) * deriv (fun a : ℝ => g (z + (a : ℂ))) 0).im| ≤ 2 * M_d + 1 := by
      have hdz_pos : 0 < dist z x := by linarith
      have hdz_ge1 : 1 ≤ dist z x := by linarith
      rw [hg_dx z hz_S, abs_div, abs_mul, abs_of_nonneg (sq_nonneg ‖z - x‖),
        div_le_iff₀ (by rw [hz_nm]; exact sq_pos_of_pos hdz_pos)]
      have h1 : |(m : ℝ) + deriv T (Complex.arg (z - x))| ≤ 2 * M_d + 1 :=
        (abs_add_le _ _).trans (by linarith [hT'_bd (Complex.arg (z - x))])
      have h2 : |(z - x).im| ≤ ‖z - x‖ := Complex.abs_im_le_norm _
      rw [hz_nm] at h2 ⊢
      have h3 := mul_le_mul h1 h2 (abs_nonneg _) (by linarith)
      have h4 : dist z x ≤ dist z x ^ 2 := by nlinarith
      exact h3.trans (mul_le_mul_of_nonneg_left h4 (by linarith))
    have hgyz : |(starRingEnd ℂ (g z) * deriv (fun a : ℝ => g (z + Complex.I * (a : ℂ))) 0).im| ≤ 2 * M_d + 1 := by
      have hdz_pos : 0 < dist z x := by linarith
      have hdz_ge1 : 1 ≤ dist z x := by linarith
      rw [hg_dy z hz_S, abs_div, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg ‖z - x‖),
        div_le_iff₀ (by rw [hz_nm]; exact sq_pos_of_pos hdz_pos)]
      have h1 : |(m : ℝ) + deriv T (Complex.arg (z - x))| ≤ 2 * M_d + 1 :=
        (abs_add_le _ _).trans (by linarith [hT'_bd (Complex.arg (z - x))])
      have h2 : |(z - x).re| ≤ ‖z - x‖ := Complex.abs_re_le_norm _
      rw [hz_nm] at h2 ⊢
      have h3 := mul_le_mul h1 h2 (abs_nonneg _) (by linarith)
      have h4 : dist z x ≤ dist z x ^ 2 := by nlinarith
      exact h3.trans (mul_le_mul_of_nonneg_left h4 (by linarith))
    have hA1z := hMA1 z hz_cb
    have hA2z := hMA2 z hz_cb
    have hUz := hMU0 z hz_cb
    refine ⟨by rw [(hW_rel z hz_S).2.1]; exact (abs_add_le _ _).trans (by linarith),
            by rw [(hW_rel z hz_S).2.2]; exact (abs_add_le _ _).trans (by linarith), fun d hd => ?_⟩
    have hg_do : DifferentiableOn ℝ g S_op := (hg_cd.of_le le_top).differentiableOn smTop_ne_zero
    have hW1_do : DifferentiableOn ℝ W.1 S_op := hW1_cd.differentiableOn smTop_ne_zero
    have hW1_ev : ∀ᶠ y : ℂ in nhds z, W.1 y = g y * U.1 y :=
      Filter.eventually_of_mem (hSo.mem_nhds hz_S) fun y hy => (hW_rel y hy).1
    have hf_eq : fderiv ℝ W.1 z d = fderiv ℝ g z d * U.1 z + g z * fderiv ℝ U.1 z d := by
      have hc : ContinuousAt (fun a : ℝ => z + d * (a : ℂ)) 0 := by fun_prop
      have hev : (fun a : ℝ => W.1 (z + d * (a : ℂ))) =ᶠ[nhds 0] fun a => g (z + d * (a : ℂ)) * U.1 (z + d * (a : ℂ)) :=
        (hc.eventually (by simpa using hW1_ev)).mono fun _ ha => ha
      simpa [Complex.ofReal_zero, mul_zero, add_zero] using
        (hasDerivAt_on_open_line hSo hW1_do hz_S d).unique
          (((hasDerivAt_on_open_line hSo hg_do hz_S d).mul
            (hasDerivAt_line (hok.1.differentiable smTop_ne_zero) z d)).congr_of_eventuallyEq hev)
    have hgx_f : (starRingEnd ℂ (g z) * fderiv ℝ g z 1).im =
        (starRingEnd ℂ (g z) * deriv (fun a : ℝ => g (z + (a : ℂ))) 0).im := by
      simpa [one_mul] using congr_arg (fun c => (starRingEnd ℂ (g z) * c).im)
        (hasDerivAt_on_open_line hSo hg_do hz_S 1).deriv.symm
    have hgy_f : (starRingEnd ℂ (g z) * fderiv ℝ g z Complex.I).im =
        (starRingEnd ℂ (g z) * deriv (fun a : ℝ => g (z + Complex.I * (a : ℂ))) 0).im := by
      simpa using congr_arg (fun c => (starRingEnd ℂ (g z) * c).im)
        (hasDerivAt_on_open_line hSo hg_do hz_S Complex.I).deriv.symm
    have hg_fd : ‖fderiv ℝ g z d‖ ≤ 4 * M_d + 2 := by
      have hg_im := unit_deriv_eq_I_im hSo hg_do hg_unit hz_S d
      have hde : d = d.re • (1 : ℂ) + d.im • Complex.I := by apply Complex.ext <;> simp
      have him_eq : (starRingEnd ℂ (g z) * fderiv ℝ g z d).im =
          d.re * (starRingEnd ℂ (g z) * deriv (fun a : ℝ => g (z + (a : ℂ))) 0).im +
          d.im * (starRingEnd ℂ (g z) * deriv (fun a : ℝ => g (z + Complex.I * (a : ℂ))) 0).im := by
        have hs : ∀ (r : ℝ) (c : ℂ), (r • c).im = r * c.im := fun r c => by
          rw [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        conv_lhs => rw [hde]
        rw [map_add, map_smul, map_smul, mul_add, mul_smul_comm, mul_smul_comm, Complex.add_im, hs, hs, hgx_f, hgy_f]
      have hn_eq : ‖fderiv ℝ g z d‖ = |(starRingEnd ℂ (g z) * fderiv ℝ g z d).im| := by
        have h1 : deriv (fun a : ℝ => g (z + d * (a : ℂ))) 0 = fderiv ℝ g z d :=
          (hasDerivAt_on_open_line hSo hg_do hz_S d).deriv
        calc ‖fderiv ℝ g z d‖
            = ‖deriv (fun a : ℝ => g (z + d * (a : ℂ))) 0‖ := by rw [h1]
          _ = ‖Complex.I * ((starRingEnd ℂ (g z) * deriv (fun a : ℝ => g (z + d * (a : ℂ))) 0).im : ℂ) * g z‖ := by
                exact congr_arg norm hg_im
          _ = |(starRingEnd ℂ (g z) * fderiv ℝ g z d).im| := by
                rw [norm_mul, norm_mul, Complex.norm_I, one_mul, hg_unit z hz_S, mul_one,
                  Complex.norm_real, Real.norm_eq_abs, h1]
      rw [hn_eq, him_eq]
      have hr1 : |d.re| ≤ 1 := (Complex.abs_re_le_norm d).trans_eq hd
      have hi1 : |d.im| ≤ 1 := (Complex.abs_im_le_norm d).trans_eq hd
      exact (abs_add_le _ _).trans (by
        rw [abs_mul, abs_mul]
        have t1 := mul_le_mul hr1 hgxz (abs_nonneg _) zero_le_one
        have t2 := mul_le_mul hi1 hgyz (abs_nonneg _) zero_le_one
        linarith)
    have hUz_n : ‖U.1 z‖ ≤ 5 := by nlinarith [hU_17 z, norm_nonneg (U.1 z)]
    have hUd_n : ‖fderiv ℝ U.1 z d‖ ≤ M_d := by
      have := ContinuousLinearMap.le_opNorm (fderiv ℝ U.1 z) d; rw [hd, mul_one] at this; exact this.trans hUz
    rw [hf_eq]; refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, hg_unit z hz_S, one_mul]
    nlinarith [norm_nonneg (fderiv ℝ g z d), norm_nonneg (U.1 z)]
  let zb : ℂ := circleProj x ρ w
  have hzb_d : dist zb x = ρ := by
    unfold zb circleProj; rw [dist_eq_norm, add_sub_cancel_left, norm_div, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hρ_pos.le, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne_wx))]
  have hzb_S : zb ∈ S_op := by change ρ / 4 < dist zb x; linarith
  have hw_zb : ‖w - zb‖ = |dist w x - ρ| := by
    have hnw_pos : 0 < ‖w - x‖ := by rw [hq_eq]; linarith
    unfold zb circleProj
    rw [show w - (x + (ρ : ℂ) * (w - x) / (‖w - x‖ : ℂ)) = (((‖w - x‖ - ρ) / ‖w - x‖ : ℝ) : ℂ) * (w - x) by
        push_cast; field_simp [Complex.ofReal_ne_zero.mpr hnw_pos.ne']; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hnw_pos,
      div_mul_cancel₀ _ hnw_pos.ne', hq_eq]
  obtain ⟨hW2w, hW3w, hW1dw⟩ := hW_bd_z w (by linarith) (by linarith)
  obtain ⟨hW2zb, hW3zb, hW1dzb⟩ := hW_bd_z zb (by linarith) (by linarith)
  have hta_bd : |tangA x W zb| ≤ 6 * M_d + 2 := by
    unfold tangA; have hnz : ‖zb - x‖ = ρ := by rw [← dist_eq_norm, hzb_d]
    rw [hnz, abs_div, abs_of_pos hρ_pos, div_le_iff₀ hρ_pos]
    refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_neg, abs_mul]
    have h1 : |zb.im - x.im| ≤ ρ := by simpa [Complex.sub_im] using (Complex.abs_im_le_norm (zb - x)).trans_eq hnz
    have h2 : |zb.re - x.re| ≤ ρ := by simpa [Complex.sub_re] using (Complex.abs_re_le_norm (zb - x)).trans_eq hnz
    have ht1 := mul_le_mul hW2zb h1 (abs_nonneg _) (by linarith)
    have ht2 := mul_le_mul hW3zb h2 (abs_nonneg _) (by linarith)
    have hsum : (3 * M_d + 1) * ρ + (3 * M_d + 1) * ρ = (6 * M_d + 2) * ρ := by ring
    exact (add_le_add ht1 ht2).trans_eq hsum
  have hWr2_bd : |(radialExt x ρ W).2.1 w| ≤ M_W := by
    unfold radialExt; dsimp only
    rw [show -(tangA x W (circleProj x ρ w) * ρ / ‖w - x‖) * ((w - x).im / ‖w - x‖) =
      -(tangA x W zb * ρ * (w - x).im) / ‖w - x‖ ^ 2 by dsimp [zb]; ring]
    rw [abs_div, abs_neg, abs_mul, abs_mul, abs_of_pos hρ_pos, abs_of_nonneg (sq_nonneg ‖w - x‖),
      div_le_iff₀ (by rw [hq_eq]; exact sq_pos_of_pos (by linarith : 0 < dist w x))]
    have hi : |(w - x).im| ≤ dist w x := (Complex.abs_im_le_norm _).trans_eq hq_eq
    have hrq : ρ ≤ 2 * dist w x := by linarith
    have hm1 := mul_le_mul hta_bd hrq hρ_pos.le (by linarith)
    have hm2 := mul_le_mul hm1 hi (abs_nonneg _) (mul_nonneg (by linarith) (by linarith))
    have hm3 : (6 * M_d + 2) * (2 * dist w x) * dist w x ≤ M_W * dist w x ^ 2 := by
      dsimp [M_W]; nlinarith [sq_nonneg (dist w x)]
    rw [hq_eq]; exact hm2.trans hm3
  have hWr3_bd : |(radialExt x ρ W).2.2 w| ≤ M_W := by
    unfold radialExt; dsimp only
    rw [show tangA x W (circleProj x ρ w) * ρ / ‖w - x‖ * ((w - x).re / ‖w - x‖) =
      tangA x W zb * ρ * (w - x).re / ‖w - x‖ ^ 2 by dsimp [zb]; ring]
    rw [abs_div, abs_mul, abs_mul, abs_of_pos hρ_pos, abs_of_nonneg (sq_nonneg ‖w - x‖),
      div_le_iff₀ (by rw [hq_eq]; exact sq_pos_of_pos (by linarith : 0 < dist w x))]
    have hr1 : |(w - x).re| ≤ dist w x := (Complex.abs_re_le_norm _).trans_eq hq_eq
    have hrq : ρ ≤ 2 * dist w x := by linarith
    have hm1 := mul_le_mul hta_bd hrq hρ_pos.le (by linarith)
    have hm2 := mul_le_mul hm1 hr1 (abs_nonneg _) (mul_nonneg (by linarith) (by linarith))
    have hm3 : (6 * M_d + 2) * (2 * dist w x) * dist w x ≤ M_W * dist w x ^ 2 := by
      dsimp [M_W]; nlinarith [sq_nonneg (dist w x)]
    rw [hq_eq]; exact hm2.trans hm3
  have hseg_in : ∀ z ∈ segment ℝ w zb, ρ / 2 ≤ dist z x ∧ dist z x ≤ ρ + 1 := fun z hz => by
    rcases hz with ⟨c₁, c₂, ha, hb, hab, rfl⟩
    have hsub_s : (c₁ • w + c₂ • zb) - x = ((c₁ + c₂ * (ρ / ‖w - x‖) : ℝ) : ℂ) * (w - x) := by
      unfold zb circleProj
      calc c₁ • w + c₂ • (x + (ρ : ℂ) * (w - x) / (‖w - x‖ : ℂ)) - x
          = (c₁ + c₂) • x - x + ((c₁ + c₂ * (ρ / ‖w - x‖) : ℝ) : ℂ) * (w - x) := by
            simp only [Complex.real_smul]; push_cast; ring
        _ = _ := by rw [hab, one_smul, sub_self, zero_add]
    rw [dist_eq_norm, hsub_s, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by rw [hq_eq]; positivity),
      show (c₁ + c₂ * (ρ / ‖w - x‖)) * ‖w - x‖ = c₁ * dist w x + c₂ * ρ by
        rw [hq_eq]; field_simp [(by linarith : dist w x ≠ 0)]]
    exact ⟨by nlinarith, by nlinarith⟩
  have hlip_W1 : ‖W.1 w - W.1 zb‖ ≤ (21 * M_d + 10) * δ_c := by
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (C := 21 * M_d + 10) (s := segment ℝ w zb) (f := W.1)
      (fun z hz => (hW1_cd.contDiffAt (hSo.mem_nhds (by change ρ / 4 < dist z x; linarith [(hseg_in z hz).1]))).differentiableAt smTop_ne_zero)
      (fun z hz => ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun v => by
        by_cases hv0 : v = 0
        · simp [hv0]
        · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv0
          have h1 := (hW_bd_z z (hseg_in z hz).1 (hseg_in z hz).2).2.2 ((‖v‖⁻¹ : ℝ) • v)
            (by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnv.le), inv_mul_cancel₀ hnv.ne'])
          rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnv.le)] at h1
          have h2 := mul_le_mul_of_nonneg_left h1 hnv.le
          rw [← mul_assoc, mul_inv_cancel₀ hnv.ne', one_mul] at h2
          exact h2.trans_eq (mul_comm _ _))
      (convex_segment w zb) (right_mem_segment ℝ w zb) (left_mem_segment ℝ w zb)
    rw [hw_zb] at h
    exact h.trans (mul_le_mul_of_nonneg_left hw_abs.le (by linarith))
  have hτ_diff : |tangA x W w - tangA x (radialExt x ρ W) w| ≤ L_W * δ_c :=
    collar_step_tangA_diff hρ_ge4 hok hMd1 hMA1 hMA2 hMdA1 hMdA2 hδc0 hδc1 hw_abs hta_W
  have hWr1_fd : ∀ d : ℂ, ‖d‖ = 1 → ‖fderiv ℝ (radialExt x ρ W).1 w d‖ ≤ M_W := fun d hd =>
    radialExt_fderiv_bd hρ_pos hMd1 (by linarith) hd hW1_cd hW1dzb
  have hW_magB : magB W w = magB U w := gauge_magB_eq hSo ((hg_cd.of_le le_top).of_le two_le_smTop) hg_unit
    (fun z hz => (hW_rel z hz).2.1) (fun z hz => (hW_rel z hz).2.2)
    (hok.2.1.contDiffOn.differentiableOn smTop_ne_zero) (hok.2.2.contDiffOn.differentiableOn smTop_ne_zero) hw_S
  have hWr_magB : magB (radialExt x ρ W) w = 0 := radialExt_magB_zero hρ_pos hW1_cd hW2_cd hW3_cd hw_S
  have hU5 : ∀ z : ℂ, ‖U.1 z‖ ≤ 5 := fun z => by nlinarith only [hU_17 z, norm_nonneg (U.1 z)]
  have hBm := hMB0 w (Metric.mem_closedBall.mpr (by linarith only [hq_hi, hδc1]))
  exact ⟨by rw [(hW_rel w hw_S).1, norm_mul, hg_unit w hw_S, one_mul]; exact (hU5 w).trans (by dsimp [M_W]; linarith only [hMd1]),
    (hW1dw 1 norm_one).trans (by dsimp [M_W]; linarith only [hMd1]),
    (hW1dw Complex.I Complex.norm_I).trans (by dsimp [M_W]; linarith only [hMd1]),
    hW2w.trans (by dsimp [M_W]; linarith only [hMd1]),
    hW3w.trans (by dsimp [M_W]; linarith only [hMd1]),
    by rw [hW_magB]; exact hBm.trans (by dsimp [M_W]; linarith only [hMd1]),
    by change ‖W.1 zb‖ ≤ M_W; rw [(hW_rel zb hzb_S).1, norm_mul, hg_unit zb hzb_S, one_mul]; exact (hU5 zb).trans (by dsimp [M_W]; linarith only [hMd1]),
    hWr1_fd 1 norm_one, hWr1_fd Complex.I Complex.norm_I, hWr2_bd, hWr3_bd,
    by rw [hWr_magB, abs_zero]; dsimp [M_W]; linarith only [hMd1],
    hlip_W1.trans (mul_le_mul_of_nonneg_right (by dsimp [L_W]; linarith only [hMd1]) hδc0.le),
    hτ_diff⟩

/-- Build a trigonometric-polynomial gauge `(T, g, W)` approximating `φ = m θ + ψ` with uniform `C^1` bounds. -/
lemma collar_step_build_W {s ρ C₀ J_val M_d : ℝ} {x : ℂ} {U : Field}
    {φ : ℝ → ℝ} {m : ℤ} {δ_c δ_T : ℝ}
    (hs : 1 ≤ s) (hρ_ge4 : 4 ≤ ρ) (hC₀ : 0 < C₀) (hok : okS U)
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
    (hδc0 : 0 < δ_c) (hδc1 : δ_c < 1 / 16) (hδT0 : 0 < δ_T) (hδT1 : δ_T < 1 / 16) :
    let S_op : Set ℂ := {w : ℂ | ρ / 4 < dist w x}
    let γ_c : ℝ → ℂ := fun θ => x + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    let M_W : ℝ := 100 * M_d + 100
    let L_W : ℝ := 60 * M_d + 60
    ∃ (T : ℝ → ℝ) (g : ℂ → ℂ) (W : Field),
      IsTrigPoly T ∧
      ContDiffOn ℝ ⊤ g S_op ∧
      (∀ w ∈ S_op, ‖g w‖ = 1) ∧
      (∀ w ∈ S_op, (starRingEnd ℂ (g w) * deriv (fun a : ℝ => g (w + (a : ℂ))) 0).im =
        ((m : ℝ) + deriv T (Complex.arg (w - x))) * (w - x).im / ‖w - x‖ ^ 2) ∧
      (∀ w ∈ S_op, (starRingEnd ℂ (g w) * deriv (fun a : ℝ => g (w + Complex.I * (a : ℂ))) 0).im =
        -((m : ℝ) + deriv T (Complex.arg (w - x))) * (w - x).re / ‖w - x‖ ^ 2) ∧
      (∀ w ∈ S_op, W.1 w = g w * U.1 w ∧
        W.2.1 w = U.2.1 w + (starRingEnd ℂ (g w) * deriv (fun a : ℝ => g (w + (a : ℂ))) 0).im ∧
        W.2.2 w = U.2.2 w + (starRingEnd ℂ (g w) * deriv (fun a : ℝ => g (w + Complex.I * (a : ℂ))) 0).im) ∧
      ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) W.1 S_op ∧
      ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) W.2.1 S_op ∧
      ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) W.2.2 S_op ∧
      (∀ θ : ℝ, ‖W.1 (γ_c θ)‖ ^ 2 ≤ 17) ∧
      ρ * (∫ θ in (0 : ℝ)..(2 * Real.pi),
        tangA x W (γ_c θ) ^ 2 +
        ‖(ρ : ℂ)⁻¹ * deriv (fun τ : ℝ => W.1 (γ_c τ)) θ -
          Complex.I * (tangA x W (γ_c θ) : ℂ) * W.1 (γ_c θ)‖ ^ 2 +
        ‖W.1 (γ_c θ) - 1‖ ^ 2) ≤
        4 * C₀ * J_val + 2 * Real.pi * (ρ * 110 + 20) * (M_d + 2) * δ_T ∧
      (∫ θ in (0 : ℝ)..(2 * Real.pi), ρ * (tangA x U (γ_c θ) - tangA x W (γ_c θ))) = 2 * Real.pi * (m : ℝ) ∧
      (∀ w : ℂ, |dist w x - ρ| < δ_c →
        let Wr := radialExt x ρ W
        ‖W.1 w‖ ≤ M_W ∧ ‖fderiv ℝ W.1 w 1‖ ≤ M_W ∧ ‖fderiv ℝ W.1 w Complex.I‖ ≤ M_W ∧
        |W.2.1 w| ≤ M_W ∧ |W.2.2 w| ≤ M_W ∧ |magB W w| ≤ M_W ∧
        ‖Wr.1 w‖ ≤ M_W ∧ ‖fderiv ℝ Wr.1 w 1‖ ≤ M_W ∧ ‖fderiv ℝ Wr.1 w Complex.I‖ ≤ M_W ∧
        |Wr.2.1 w| ≤ M_W ∧ |Wr.2.2 w| ≤ M_W ∧ |magB Wr w| ≤ M_W ∧
        ‖W.1 w - Wr.1 w‖ ≤ L_W * δ_c ∧
        |tangA x W w - tangA x Wr w| ≤ L_W * δ_c) := by
  intro S_op γ_c M_W L_W
  have hρ_pos : 0 < ρ := by linarith
  have hSo : IsOpen S_op := isOpen_lt continuous_const (continuous_id.dist continuous_const)
  let ψ : ℝ → ℝ := fun θ => φ θ - (m : ℝ) * θ
  have hψ_cd : ContDiff ℝ 1 ψ := (hφ_cd.sub (contDiff_const.mul contDiff_id)).of_le one_le_smTop
  have hψ_per : Function.Periodic ψ (2 * Real.pi) := fun θ => by dsimp [ψ]; rw [hφ_per θ]; ring
  obtain ⟨T, hT, hT0, hT1⟩ := trig_poly_c1_approx hψ_per hψ_cd hδT0
  let g_exp : ℂ → ℂ := fun w => Complex.exp (-Complex.I * (trigLift T x w : ℂ))
  let g : ℂ → ℂ := fun w => windFactor x m w * g_exp w
  have hgexp_cd : ContDiffOn ℝ ⊤ g_exp S_op :=
    Complex.contDiff_exp.comp_contDiffOn
      (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn
        (trigLift_contDiffOn hT x (by linarith : 0 < ρ / 4))))
  have hgexp_unit : ∀ z : ℂ, ‖g_exp z‖ = 1 := fun z => by
    dsimp [g_exp]
    rw [show -Complex.I * (trigLift T x z : ℂ) = ((-trigLift T x z : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hne_of_S : ∀ z ∈ S_op, z ≠ x := fun z hz heq => by
    rw [heq] at hz; change ρ / 4 < dist x x at hz; simp at hz; linarith
  have hg_cd : ContDiffOn ℝ ⊤ g S_op :=
    (windFactor_contDiffOn x m (by linarith : 0 < ρ / 4)).mul hgexp_cd
  have hg_unit : ∀ w ∈ S_op, ‖g w‖ = 1 := fun w hw => by
    dsimp [g]; rw [norm_mul, windFactor_norm x m (hne_of_S w hw), hgexp_unit w, mul_one]
  have hg_polar : ∀ θ : ℝ, g (γ_c θ) = Complex.exp (-Complex.I * (((m : ℝ) * θ + T θ : ℝ) : ℂ)) := fun θ => by
    dsimp [g, g_exp, γ_c]; rw [windFactor_polar x m hρ_pos θ, trigLift_eq_on_polar hT x hρ_pos θ, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hg_dx : ∀ w ∈ S_op, (starRingEnd ℂ (g w) * deriv (fun a : ℝ => g (w + (a : ℂ))) 0).im =
      ((m : ℝ) + deriv T (Complex.arg (w - x))) * (w - x).im / ‖w - x‖ ^ 2 := fun w hw => by
    have hne := hne_of_S w hw
    have h1 := unit_mul_gauge_deriv hSo
      ((windFactor_contDiffOn x m (by linarith : 0 < ρ / 4)).of_le le_top |>.differentiableOn smTop_ne_zero)
      ((hgexp_cd.of_le le_top).differentiableOn smTop_ne_zero)
      (fun z hz => windFactor_norm x m (hne_of_S z hz)) (fun z _ => hgexp_unit z) hw 1
    dsimp [g]; simp only [one_mul] at h1
    rw [h1, (windFactor_gauge_deriv x m hne).1, (exp_neg_trigLift_gauge_deriv hT x hne).1]
    simp only [Complex.sub_im]; ring
  have hg_dy : ∀ w ∈ S_op, (starRingEnd ℂ (g w) * deriv (fun a : ℝ => g (w + Complex.I * (a : ℂ))) 0).im =
      -((m : ℝ) + deriv T (Complex.arg (w - x))) * (w - x).re / ‖w - x‖ ^ 2 := fun w hw => by
    have hne := hne_of_S w hw
    have h1 := unit_mul_gauge_deriv hSo
      ((windFactor_contDiffOn x m (by linarith : 0 < ρ / 4)).of_le le_top |>.differentiableOn smTop_ne_zero)
      ((hgexp_cd.of_le le_top).differentiableOn smTop_ne_zero)
      (fun z hz => windFactor_norm x m (hne_of_S z hz)) (fun z _ => hgexp_unit z) hw Complex.I
    dsimp [g]; rw [h1, (windFactor_gauge_deriv x m hne).2, (exp_neg_trigLift_gauge_deriv hT x hne).2]
    simp only [Complex.sub_re]; ring
  let W : Field := (fun w => g w * U.1 w,
    fun w => U.2.1 w + (starRingEnd ℂ (g w) * deriv (fun a : ℝ => g (w + (a : ℂ))) 0).im,
    fun w => U.2.2 w + (starRingEnd ℂ (g w) * deriv (fun a : ℝ => g (w + Complex.I * (a : ℂ))) 0).im)
  have hW1_cd : ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) W.1 S_op := (hg_cd.of_le le_top).mul hok.1.contDiffOn
  have hW2_cd : ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) W.2.1 S_op :=
    hok.2.1.contDiffOn.add (by simpa only [one_mul] using gauge_pot_contDiffOn hSo (hg_cd.of_le le_top) 1)
  have hW3_cd : ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) W.2.2 S_op :=
    hok.2.2.contDiffOn.add (gauge_pot_contDiffOn hSo (hg_cd.of_le le_top) Complex.I)
  have hta_W : ∀ w ∈ S_op, tangA x W w = tangA x U w - ((m : ℝ) + deriv T (Complex.arg (w - x))) / ‖w - x‖ := fun w hw => by
    have hq : 0 < ‖w - x‖ := by change ρ / 4 < dist w x at hw; rw [← dist_eq_norm]; linarith
    have hsq : (w - x).re ^ 2 + (w - x).im ^ 2 = ‖w - x‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    unfold tangA; dsimp [W]; rw [hg_dx w hw, hg_dy w hw]
    simp only [Complex.sub_im, Complex.sub_re] at hsq ⊢
    have h1 : (-(U.2.1 w + ((m : ℝ) + deriv T (Complex.arg (w - x))) * (w.im - x.im) / ‖w - x‖ ^ 2) * (w.im - x.im) +
        (U.2.2 w + -((m : ℝ) + deriv T (Complex.arg (w - x))) * (w.re - x.re) / ‖w - x‖ ^ 2) * (w.re - x.re)) / ‖w - x‖ =
        (-U.2.1 w * (w.im - x.im) + U.2.2 w * (w.re - x.re)) / ‖w - x‖ -
        ((m : ℝ) + deriv T (Complex.arg (w - x))) * ((w.re - x.re) ^ 2 + (w.im - x.im) ^ 2) / ‖w - x‖ ^ 3 := by
      field_simp [hq.ne']; ring
    rw [h1, hsq]; field_simp [hq.ne']
  have hγ_S : ∀ θ : ℝ, γ_c θ ∈ S_op := fun θ => by
    change ρ / 4 < dist (γ_c θ) x; dsimp [γ_c]
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]; linarith
  have hta_polar : ∀ θ : ℝ, tangA x W (γ_c θ) = tangA x U (γ_c θ) - ρ⁻¹ * ((m : ℝ) + deriv T θ) := fun θ => by
    rw [hta_W (γ_c θ) (hγ_S θ), deriv_trig_arg_polar hT x hρ_pos θ]
    have hnm : ‖γ_c θ - x‖ = ρ := by
      dsimp [γ_c]; rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le,
        mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [hnm]; ring
  have hT'_int : ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv T θ = 0 := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ _ => (hT.contDiff.differentiable (by simp) θ).hasDerivAt)
      ((hT.contDiff.continuous_deriv (by simp)).intervalIntegrable (μ := volume) 0 (2 * Real.pi))
    rw [this, show (2 * Real.pi : ℝ) = 0 + 2 * Real.pi by ring, hT.periodic 0, sub_self]
  have hflux_W : (∫ θ in (0 : ℝ)..(2 * Real.pi), ρ * (tangA x U (γ_c θ) - tangA x W (γ_c θ))) = 2 * Real.pi * (m : ℝ) := by
    have heq : (fun θ => ρ * (tangA x U (γ_c θ) - tangA x W (γ_c θ))) = fun θ => (m : ℝ) + deriv T θ :=
      funext fun θ => by rw [hta_polar θ]; field_simp [hρ_pos.ne']; ring
    rw [heq, intervalIntegral.integral_add intervalIntegrable_const
      ((hT.contDiff.continuous_deriv (by simp)).intervalIntegrable (μ := volume) 0 (2 * Real.pi)),
      intervalIntegral.integral_const, smul_eq_mul, hT'_int]; ring
  have hT'_bd : ∀ θ : ℝ, |deriv T θ| ≤ M_d + 1 := fun θ => by
    linarith [hT1 θ, hψ'_bd θ, abs_sub_abs_le_abs_sub (deriv T θ) (deriv ψ θ)]
  exact ⟨T, g, W, hT, hg_cd, hg_unit, hg_dx, hg_dy, fun _ _ => ⟨rfl, rfl, rfl⟩,
    hW1_cd, hW2_cd, hW3_cd,
    fun θ => by dsimp [W]; rw [norm_mul, hg_unit _ (hγ_S θ), one_mul]; exact hU_17 _,
    collar_step_W_energy_bd hs hρ_ge4 hC₀ hok hU_17 hφ_cd hT hT0 hT1 hδT0 hδT1
      hg_unit hg_polar (fun _ => rfl) hW1_cd hta_polar hEφ_le hMd1 hm_le hMA1 hMA2 hψ'_bd,
    hflux_W,
    collar_step_W_blend_bd hρ_ge4 hok hU_17 hMd1 hm_le hT'_bd hMU0 hMA1 hMA2 hMB0 hMdA1 hMdA2
      hδc0 hδc1 hg_cd hg_unit hg_dx hg_dy (fun _ _ => ⟨rfl, rfl, rfl⟩) hW1_cd hW2_cd hW3_cd hta_W⟩

end GeoSlowDecay

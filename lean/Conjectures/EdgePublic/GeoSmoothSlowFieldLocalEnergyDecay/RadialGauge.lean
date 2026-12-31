import Conjectures.EdgePublic.GeoSmoothSlowFieldLocalEnergyDecay.RadialGaugeHelpers

noncomputable section
namespace GeoSlowDecay

open MeasureTheory Set Filter Topology Real Complex
open scoped BigOperators Classical

/-- Gibbs comparison bound `(1/2) ∫_{B_r} dens s U ≤ 2 ∫_{B_r} dens s V + 6π Hmax^2`. -/
private lemma rg_half_le {s Hmax r : ℝ} {y : ℂ} {h : ℂ → ℝ} {U V : Field} {g : ℂ → ℂ}
    (hs : 1 ≤ s) (hr_pos : 0 < r) (hr_hi : r ≤ 2)
    (hh : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) h)
    (hHbd : ∀ z ∈ Metric.ball y r, |h z| ≤ Hmax)
    (hok : okS U) (hokV : okS V)
    (hg_cd : ContDiffOn ℝ (⊤ : WithTop ℕ∞) g {w | r < dist w y})
    (hg_unit : ∀ w : ℂ, r < dist w y → ‖g w‖ = 1)
    (hVeq : ∀ w : ℂ, r < dist w y →
      V.1 w = g w * U.1 w ∧
      V.2.1 w = U.2.1 w + (starRingEnd ℂ (g w) * deriv (fun a : ℝ => g (w + (a : ℂ))) 0).im ∧
      V.2.2 w = U.2.2 w + (starRingEnd ℂ (g w) * deriv (fun a : ℝ => g (w + Complex.I * (a : ℂ))) 0).im)
    (hloc : gibbs s h y 2 U ≤ gibbs s h y 2 V) :
    (1 / 2 : ℝ) * (∫ z in Metric.ball y r, dens s U z) ≤
      2 * (∫ z in Metric.ball y r, dens s V z) + 6 * Real.pi * Hmax ^ 2 := by
  have ham : ∀ z ∈ Metric.ball y r,
      h z * (magB U z - magB V z) ≤ (1 / 2 : ℝ) * dens s U z + dens s V z + (3 / 2 : ℝ) * Hmax ^ 2 := fun z hz => by
    have hhz : |h z| ≤ Hmax := hHbd z hz
    have hdU : magB U z ^ 2 / 2 ≤ dens s U z := by
      unfold dens; have : 0 ≤ ‖covX U z‖ ^ 2 + ‖covY U z‖ ^ 2 + s / 4 * (1 - ‖U.1 z‖ ^ 2) ^ 2 := by positivity
      linarith only [this]
    have hdV : magB V z ^ 2 / 2 ≤ dens s V z := by
      unfold dens; have : 0 ≤ ‖covX V z‖ ^ 2 + ‖covY V z‖ ^ 2 + s / 4 * (1 - ‖V.1 z‖ ^ 2) ^ 2 := by positivity
      linarith only [this]
    have h1 : h z * magB U z ≤ (1 / 4 : ℝ) * magB U z ^ 2 + Hmax ^ 2 := by
      have hle := (le_abs_self (h z * magB U z)).trans_eq (abs_mul _ _)
      nlinarith only [hle, hhz, sq_nonneg (|magB U z| / 2 - Hmax), sq_abs (magB U z), sq_abs (h z), abs_nonneg (magB U z), abs_nonneg (h z)]
    have h2 : -h z * magB V z ≤ (1 / 2 : ℝ) * magB V z ^ 2 + (1 / 2 : ℝ) * Hmax ^ 2 := by
      have hle := (le_abs_self (-h z * magB V z)).trans_eq (by rw [abs_mul, abs_neg])
      nlinarith only [hle, hhz, sq_nonneg (|magB V z| - Hmax), sq_abs (magB V z), sq_abs (h z), abs_nonneg (magB V z), abs_nonneg (h z)]
    linarith only [hdU, hdV, h1, h2]
  have hvol_r : volume.real (Metric.ball y r) = Real.pi * r ^ 2 := by
    rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hr_pos.le, ENNReal.coe_toReal, NNReal.coe_real_pi]; ring
  have hsplit_eq : ∀ (F : Field), okS F →
      (∫ z in Metric.ball y 2, (dens s F z - h z * magB F z)) =
      (∫ z in Metric.ball y r, (dens s F z - h z * magB F z)) +
      (∫ z in Metric.ball y 2 \ Metric.ball y r, (dens s F z - h z * magB F z)) := fun F hokF => by
    have hi := int_on_ball ((dens_cont (s := s) hokF).sub (hh.continuous.mul (magB_cont hokF))) y 2
    have hd := setIntegral_union (f := fun z => dens s F z - h z * magB F z) disjoint_sdiff_self_right
      (measurableSet_ball.diff measurableSet_ball)
      (hi.mono_set (Metric.ball_subset_ball hr_hi)) (hi.mono_set sdiff_subset)
    rw [union_sdiff_cancel (Metric.ball_subset_ball hr_hi)] at hd; exact hd
  have hsame_out : (∫ z in Metric.ball y 2 \ Metric.ball y r, (dens s U z - h z * magB U z)) =
      (∫ z in Metric.ball y 2 \ Metric.ball y r, (dens s V z - h z * magB V z)) := by
    refine setIntegral_congr_ae (measurableSet_ball.diff measurableSet_ball) ?_
    have hsphere : volume (Metric.sphere y r) = 0 := MeasureTheory.Measure.addHaar_sphere volume y r
    filter_upwards [compl_mem_ae_iff.mpr hsphere] with z hz ⟨_, h2⟩
    have hgt : r < dist z y := lt_of_le_of_ne (by simpa [Metric.mem_ball, not_lt] using h2)
      (Ne.symm (fun he => hz (by rw [Metric.mem_sphere]; exact he)))
    have hg_o : IsOpen {w : ℂ | r < dist w y} := isOpen_lt continuous_const (continuous_id.dist continuous_const)
    have hB := gauge_magB_eq hg_o (hg_cd.of_le (by simp)) hg_unit
      (fun w hw => (hVeq w hw).2.1) (fun w hw => (hVeq w hw).2.2)
      (hok.2.1.differentiable smTop_ne_zero).differentiableOn
      (hok.2.2.differentiable smTop_ne_zero).differentiableOn hgt
    have ⟨hcx, hcy⟩ := gauge_cov_eq hg_o (hok.1.differentiable smTop_ne_zero).differentiableOn
      (hg_cd.differentiableOn (by simp)) hg_unit
      (fun w hw => (hVeq w hw).1) (fun w hw => (hVeq w hw).2.1) (fun w hw => (hVeq w hw).2.2) hgt
    have hgz : ‖g z‖ = 1 := hg_unit z hgt
    have hden_eq : dens s V z = dens s U z := by
      unfold dens
      rw [hB, hcx, hcy, (hVeq z hgt).1, norm_mul (g z) (covX U z), norm_mul (g z) (covY U z), norm_mul (g z) (U.1 z),
        hgz, one_mul, one_mul, one_mul]
    rw [hden_eq, hB]
  unfold gibbs at hloc
  rw [hsplit_eq U hok, hsplit_eq V hokV, hsame_out] at hloc
  have hloc_r : (∫ z in Metric.ball y r, (dens s U z - h z * magB U z)) ≤
      ∫ z in Metric.ball y r, (dens s V z - h z * magB V z) := by linarith only [hloc]
  have hsub_u := integral_sub (f := dens s U) (g := fun z => h z * magB U z)
    (int_on_ball (dens_cont (s := s) hok) y r) (int_on_ball (hh.continuous.mul (magB_cont hok)) y r)
  have hsub_v := integral_sub (f := dens s V) (g := fun z => h z * magB V z)
    (int_on_ball (dens_cont (s := s) hokV) y r) (int_on_ball (hh.continuous.mul (magB_cont hokV)) y r)
  have hhi_u : IntegrableOn (fun z => (1 / 2 : ℝ) * dens s U z) (Metric.ball y r) :=
    int_on_ball ((dens_cont (s := s) hok).const_mul (1 / 2)) y r
  have hhi_v : IntegrableOn (dens s V) (Metric.ball y r) :=
    int_on_ball (dens_cont (s := s) hokV) y r
  have hhi_c : IntegrableOn (fun _ : ℂ => (3 / 2 : ℝ) * Hmax ^ 2) (Metric.ball y r) :=
    integrableOn_const (C := (3 / 2 : ℝ) * Hmax ^ 2)
      (by rw [Complex.volume_ball]; exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top)
  have hdiff_le : (∫ z in Metric.ball y r, h z * (magB U z - magB V z)) ≤
      (1 / 2 : ℝ) * (∫ z in Metric.ball y r, dens s U z) + (∫ z in Metric.ball y r, dens s V z) +
        (3 / 2 : ℝ) * Hmax ^ 2 * (Real.pi * r ^ 2) := by
    have h1 := setIntegral_mono_on (f := fun z => h z * (magB U z - magB V z))
      (g := fun z => ((1 / 2 : ℝ) * dens s U z + dens s V z) + (3 / 2 : ℝ) * Hmax ^ 2)
      (int_on_ball (hh.continuous.mul ((magB_cont hok).sub (magB_cont hokV))) y r)
      ((hhi_u.add hhi_v).add hhi_c) measurableSet_ball ham
    rw [integral_add (f := fun z => (1 / 2 : ℝ) * dens s U z + dens s V z) (g := fun _ => (3 / 2 : ℝ) * Hmax ^ 2)
        (hhi_u.add hhi_v) hhi_c,
      integral_add (f := fun z => (1 / 2 : ℝ) * dens s U z) (g := dens s V) hhi_u hhi_v,
      integral_const_mul, setIntegral_const, smul_eq_mul, hvol_r] at h1
    linarith only [h1]
  have hlin : (∫ z in Metric.ball y r, h z * (magB U z - magB V z)) =
      (∫ z in Metric.ball y r, h z * magB U z) - (∫ z in Metric.ball y r, h z * magB V z) := by
    rw [← integral_sub (f := fun z => h z * magB U z) (g := fun z => h z * magB V z)
      (int_on_ball (hh.continuous.mul (magB_cont hok)) y r)
      (int_on_ball (hh.continuous.mul (magB_cont hokV)) y r)]
    congr 1; funext z; ring
  have hr2_le : r ^ 2 ≤ 4 := by nlinarith only [hr_pos, hr_hi]
  have hpi : (3 / 2 : ℝ) * Hmax ^ 2 * (Real.pi * r ^ 2) ≤ 6 * Real.pi * Hmax ^ 2 := by
    calc (3 / 2 : ℝ) * Hmax ^ 2 * (Real.pi * r ^ 2)
        = (3 / 2 * Hmax ^ 2 * Real.pi) * r ^ 2 := by ring
      _ ≤ (3 / 2 * Hmax ^ 2 * Real.pi) * 4 := mul_le_mul_of_nonneg_left hr2_le (by positivity)
      _ = 6 * Real.pi * Hmax ^ 2 := by ring
  linarith only [hloc_r, hsub_u, hsub_v, hdiff_le, hlin, hpi]

/-- Core piece bound: on `B_{r - 1/8}(y)`, the inward collar field equals `(0, 0, 0)` so `dens = s / 8`. -/
private lemma rg_piece1 {s r δ : ℝ} {y : ℂ} {W : Field}
    (hs : 1 ≤ s) (hr_gt1 : 1 < r) (hr_hi : r ≤ 2) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 16) :
    (∫ z in Metric.ball y (r - 1 / 8), dens s (collarField y r (r - 1 / 8) (r - δ) 0 W) z) ≤ Real.pi * s / 2 := by
  let V := collarField y r (r - 1 / 8) (r - δ) 0 W
  have hzero : ∀ z ∈ Metric.ball y (r - 1 / 8), dens s V z = s / 8 := fun z hz => by
    have hd : dist z y < r - 1 / 8 := Metric.mem_ball.mp hz
    have hop : ∀ᶠ w : ℂ in nhds z, V.1 w = 0 ∧ V.2.1 w = 0 ∧ V.2.2 w = 0 := by
      filter_upwards [(isOpen_lt (continuous_id.dist continuous_const) continuous_const).mem_nhds hd] with w hw
      change dist w y < r - 1 / 8 at hw
      dsimp [V, collarField]
      by_cases h12 : dist w y ≤ 1 / 2
      · simp only [ite_eq_left h12]; exact ⟨trivial, by simp, by simp⟩
      · rw [ite_eq_right h12,
          unitRamp_eq_zero (by linarith only [hδ1]) (Or.inl ⟨by linarith only [hδ1], by linarith only [hw]⟩),
          unitRamp_eq_zero (by linarith only [hδ0]) (Or.inl ⟨by linarith only [hδ0], by linarith only [hδ1, hw]⟩)]; simp
    have hx0 : deriv (fun t : ℝ => V.1 (z + (t : ℂ))) 0 = 0 := by
      have hc : ContinuousAt (fun t : ℝ => z + (t : ℂ)) 0 := by fun_prop
      have hev : ∀ᶠ t : ℝ in nhds 0, V.1 (z + (t : ℂ)) = 0 :=
        (hc.eventually (show ∀ᶠ w : ℂ in nhds (z + ((0 : ℝ) : ℂ)), V.1 w = 0 ∧ V.2.1 w = 0 ∧ V.2.2 w = 0 by
          rw [Complex.ofReal_zero, add_zero]; exact hop)).mono fun _ ht => ht.1
      exact ((hasDerivAt_const 0 (0 : ℂ)).congr_of_eventuallyEq hev).deriv
    have hy0 : deriv (fun t : ℝ => V.1 (z + Complex.I * (t : ℂ))) 0 = 0 := by
      have hc : ContinuousAt (fun t : ℝ => z + Complex.I * (t : ℂ)) 0 := by fun_prop
      have hev : ∀ᶠ t : ℝ in nhds 0, V.1 (z + Complex.I * (t : ℂ)) = 0 :=
        (hc.eventually (show ∀ᶠ w : ℂ in nhds (z + Complex.I * ((0 : ℝ) : ℂ)), V.1 w = 0 ∧ V.2.1 w = 0 ∧ V.2.2 w = 0 by
          rw [Complex.ofReal_zero, mul_zero, add_zero]; exact hop)).mono fun _ ht => ht.1
      exact ((hasDerivAt_const 0 (0 : ℂ)).congr_of_eventuallyEq hev).deriv
    have hbx0 : dx V.2.2 z = 0 := by
      unfold dx; have hc : ContinuousAt (fun t : ℝ => z + (t : ℂ)) 0 := by fun_prop
      have hev : ∀ᶠ t : ℝ in nhds 0, V.2.2 (z + (t : ℂ)) = 0 :=
        (hc.eventually (show ∀ᶠ w : ℂ in nhds (z + ((0 : ℝ) : ℂ)), V.1 w = 0 ∧ V.2.1 w = 0 ∧ V.2.2 w = 0 by
          rw [Complex.ofReal_zero, add_zero]; exact hop)).mono fun _ ht => ht.2.2
      exact ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq hev).deriv
    have hby0 : dy V.2.1 z = 0 := by
      unfold dy; have hc : ContinuousAt (fun t : ℝ => z + Complex.I * (t : ℂ)) 0 := by fun_prop
      have hev : ∀ᶠ t : ℝ in nhds 0, V.2.1 (z + Complex.I * (t : ℂ)) = 0 :=
        (hc.eventually (show ∀ᶠ w : ℂ in nhds (z + Complex.I * ((0 : ℝ) : ℂ)), V.1 w = 0 ∧ V.2.1 w = 0 ∧ V.2.2 w = 0 by
          rw [Complex.ofReal_zero, mul_zero, add_zero]; exact hop)).mono fun _ ht => ht.2.1
      exact ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq hev).deriv
    have ⟨h01, h02, h03⟩ := hop.self_of_nhds
    unfold dens covX covY magB; rw [hx0, hy0, hbx0, hby0, h01, h02, h03]; norm_num; ring
  have hvol : volume.real (Metric.ball y (r - 1 / 8)) = Real.pi * (r - 1 / 8) ^ 2 := by
    rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by linarith only [hr_gt1]), ENNReal.coe_toReal, NNReal.coe_real_pi]; ring
  rw [setIntegral_congr_fun measurableSet_ball hzero, setIntegral_const, smul_eq_mul, hvol]
  have hsq4 : (r - 1 / 8) ^ 2 ≤ 4 := by nlinarith only [hr_gt1, hr_hi]
  calc Real.pi * (r - 1 / 8) ^ 2 * (s / 8)
      = (Real.pi * s / 8) * (r - 1 / 8) ^ 2 := by ring
    _ ≤ (Real.pi * s / 8) * 4 := mul_le_mul_of_nonneg_left hsq4 (by positivity)
    _ = Real.pi * s / 2 := by ring

private lemma deriv_x_c_eq_fderiv {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    deriv (fun t : ℝ => f (z + (t : ℂ))) 0 = fderiv ℝ f z 1 := by
  have hl : HasDerivAt (fun t : ℝ => z + (t : ℂ)) 1 0 :=
    ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_add z).congr_deriv (by simp)
  have hf0 : HasFDerivAt f (fderiv ℝ f z) (z + ((0 : ℝ) : ℂ)) := by
    rw [Complex.ofReal_zero, add_zero]; exact hf.hasFDerivAt
  exact (hf0.comp_hasDerivAt 0 hl).deriv

private lemma deriv_y_c_eq_fderiv {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    deriv (fun t : ℝ => f (z + Complex.I * (t : ℂ))) 0 = fderiv ℝ f z Complex.I := by
  have hl : HasDerivAt (fun t : ℝ => z + Complex.I * (t : ℂ)) Complex.I 0 :=
    (((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul Complex.I).const_add z).congr_deriv (by simp)
  have hf0 : HasFDerivAt f (fderiv ℝ f z) (z + Complex.I * ((0 : ℝ) : ℂ)) := by
    rw [Complex.ofReal_zero, mul_zero, add_zero]; exact hf.hasFDerivAt
  exact (hf0.comp_hasDerivAt 0 hl).deriv

/-- Main collar piece bound on `B_{r - δ}(y) \ B_{r - 1/8}(y)`. -/
private lemma rg_piece2 {s r δ C₁ M_B M_d Mst : ℝ} {y : ℂ} {U W : Field} {p φ : ℂ → ℝ} {m : ℤ}
    (hs : 1 ≤ s) (hMst1 : 1 ≤ Mst)
    (hMst : ∀ a b q : ℝ, a ≠ b → |deriv (unitRamp a b) q| ≤ Mst / |b - a|)
    (hr_lo : 29 / 16 ≤ r) (hr_hi : r ≤ 31 / 16) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 16)
    (hC₁ : 0 < C₁) (hMB_nn : 0 ≤ M_B) (hMd_ge1 : 1 ≤ M_d)
    (hok : okS U) (hU_17 : ∀ z : ℂ, ‖U.1 z‖ ^ 2 ≤ 17)
    (hkin_r : r * (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (‖covX U (y + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 +
       ‖covY U (y + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2)) ≤ 8 * C₁ * s)
    (hA'_l2 : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (r * (∫ t in (0 : ℝ)..1, t * magB U (y + ((t * r : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) - (m : ℝ) / r) ^ 2) ≤
      M_B + 2)
    (hφ_grad : ∀ w : ℂ,
      U.2.1 w + fderiv ℝ φ w 1 = -(w - y).im * ∫ t in (0 : ℝ)..1, t * magB U (y + (t : ℂ) * (w - y)) ∧
      U.2.2 w + fderiv ℝ φ w Complex.I = (w - y).re * ∫ t in (0 : ℝ)..1, t * magB U (y + (t : ℂ) * (w - y)))
    (hp_app : ∀ w ∈ Metric.closedBall y 2,
      |p w - φ w| ≤ δ ∧ |fderiv ℝ p w 1 - fderiv ℝ φ w 1| ≤ δ ∧
      |fderiv ℝ p w Complex.I - fderiv ℝ φ w Complex.I| ≤ δ)
    (hW1_cd : ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) W.1 {w | r / 4 < dist w y})
    (hW2_cd : ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) W.2.1 {w | r / 4 < dist w y})
    (hW3_cd : ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) W.2.2 {w | r / 4 < dist w y})
    (hW1_n : ∀ w : ℂ, r / 4 < dist w y → ‖W.1 w‖ = ‖U.1 w‖)
    (hW2_eq : ∀ w : ℂ, r / 4 < dist w y → W.2.1 w = U.2.1 w + ((m : ℝ) * (w - y).im / ‖w - y‖ ^ 2 + fderiv ℝ p w 1))
    (hW3_eq : ∀ w : ℂ, r / 4 < dist w y → W.2.2 w = U.2.2 w + (-(m : ℝ) * (w - y).re / ‖w - y‖ ^ 2 + fderiv ℝ p w Complex.I))
    (hW_cov : ∀ w : ℂ, r / 4 < dist w y → ‖covX W w‖ = ‖covX U w‖ ∧ ‖covY W w‖ = ‖covY U w‖) :
    (∫ z in Metric.ball y (r - δ) \ Metric.ball y (r - 1 / 8),
      dens s (collarField y r (r - 1 / 8) (r - δ) 0 W) z) ≤
    (1024 * Mst ^ 2 + 288) * 2 * ((2 * M_B + 5) + 8 * C₁ * s + 2 * Real.pi * 36) +
      256 * Real.pi * s * 2 + (1024 * Mst ^ 2 + 288) * 2 * (16 * Real.pi * (M_d + 3)) * δ := by
  have hr_pos : 0 < r := by linarith only [hr_lo]
  have hr_ne : r ≠ 0 := hr_pos.ne'
  let S_op : Set ℂ := {w | r / 4 < dist w y}
  have hSo : IsOpen S_op := isOpen_lt continuous_const (continuous_id.dist continuous_const)
  have hcm := collar_main_integral_bound hs hMst hMst1 (x := y) (r := r) (r₀ := r - 1 / 8) (r₁ := r - δ)
    (c₀ := 0) (W := W) (by linarith only [hr_lo]) (Or.inl rfl) hW1_cd hW2_cd hW3_cd
    (fun θ => by
      have hd : r / 4 < dist (y + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) y := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
          mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]; linarith only [hr_lo]
      rw [hW1_n _ hd]; exact hU_17 _)
    (by rw [abs_of_pos (by linarith only [hδ1])]; linarith only [hδ1])
    (by rw [abs_of_pos (by linarith only [hδ1])]; linarith only [hδ0])
    (Or.inl ⟨by linarith only [hr_lo], by linarith only [hδ1], by linarith only [hδ0]⟩)
  simp only [min_eq_left (by linarith only [hδ1] : r - 1 / 8 ≤ r - δ),
    max_eq_right (by linarith only [hδ1] : r - 1 / 8 ≤ r - δ)] at hcm
  have hEb : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      let zb := y + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
      let aτ := tangA y W zb
      let dθW := deriv (fun φ : ℝ => W.1 (y + (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) θ
      let DτW := (r : ℂ)⁻¹ * dθW - Complex.I * (aτ : ℂ) * W.1 zb
      aτ ^ 2 + ‖DτW‖ ^ 2 + ‖W.1 zb - 0‖ ^ 2) ≤
      (2 * M_B + 5) + 8 * C₁ * s + 2 * Real.pi * 36 + 16 * Real.pi * (M_d + 3) * δ := by
    have hpt_e : ∀ θ : ℝ,
        let zb := y + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
        let aτ := tangA y W zb
        let dθW := deriv (fun φ : ℝ => W.1 (y + (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) θ
        let DτW := (r : ℂ)⁻¹ * dθW - Complex.I * (aτ : ℂ) * W.1 zb
        aτ ^ 2 + ‖DτW‖ ^ 2 + ‖W.1 zb - 0‖ ^ 2 ≤
        2 * (r * (∫ t in (0 : ℝ)..1, t * magB U (y + ((t * r : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) - (m : ℝ) / r) ^ 2 +
        8 * δ ^ 2 +
        (‖covX U zb‖ ^ 2 + ‖covY U zb‖ ^ 2) + 36 := by
      intro θ zb aτ dθW DτW
      have hzb_d : dist zb y = r := by
        dsimp [zb]; rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hr_pos.le, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hzb_S : zb ∈ S_op := by change r / 4 < dist zb y; linarith only [hzb_d, hr_lo]
      have hzb_cb : zb ∈ Metric.closedBall y 2 := by rw [Metric.mem_closedBall, hzb_d]; linarith only [hr_hi]
      have hzb_re : (zb - y).re = r * Real.cos θ := by
        dsimp [zb]; rw [add_sub_cancel_left, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
      have hzb_im : (zb - y).im = r * Real.sin θ := by
        dsimp [zb]; rw [add_sub_cancel_left, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
      have hzb_nm : ‖zb - y‖ = r := by rw [← dist_eq_norm, hzb_d]
      have ha_eq : aτ = (r * (∫ t in (0 : ℝ)..1, t * magB U (y + ((t * r : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) - (m : ℝ) / r) +
          (-Real.sin θ * (fderiv ℝ p zb 1 - fderiv ℝ φ zb 1) + Real.cos θ * (fderiv ℝ p zb Complex.I - fderiv ℝ φ zb Complex.I)) := by
        have ⟨hpx, hpy⟩ := hφ_grad zb
        have hB_line : ∀ t : ℝ, y + (t : ℂ) * (zb - y) = y + ((t * r : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := fun t => by
          dsimp [zb]; push_cast; ring
        have hB_int : (∫ t in (0 : ℝ)..1, t * magB U (y + (t : ℂ) * (zb - y))) =
            ∫ t in (0 : ℝ)..1, t * magB U (y + ((t * r : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) :=
          intervalIntegral.integral_congr fun t _ => by rw [hB_line t]
        have h1 : U.2.1 zb = -(zb - y).im * (∫ t in (0 : ℝ)..1, t * magB U (y + (t : ℂ) * (zb - y))) - fderiv ℝ φ zb 1 := by
          linarith only [hpx]
        have h2 : U.2.2 zb = (zb - y).re * (∫ t in (0 : ℝ)..1, t * magB U (y + (t : ℂ) * (zb - y))) - fderiv ℝ φ zb Complex.I := by
          linarith only [hpy]
        unfold aτ tangA
        rw [hW2_eq zb hzb_S, hW3_eq zb hzb_S, h1, h2, hB_int, hzb_re, hzb_im, hzb_nm]
        have hsc := Real.sin_sq_add_cos_sq θ
        set I_B := ∫ t in (0 : ℝ)..1, t * magB U (y + ((t * r : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
        set fxp := fderiv ℝ p zb 1; set fyp := fderiv ℝ p zb Complex.I
        set fxφ := fderiv ℝ φ zb 1; set fyφ := fderiv ℝ φ zb Complex.I
        have hnum :
            -(-(r * Real.sin θ) * I_B - fxφ + ((m : ℝ) * (r * Real.sin θ) / r ^ 2 + fxp)) * (r * Real.sin θ) +
            (r * Real.cos θ * I_B - fyφ + (-(m : ℝ) * (r * Real.cos θ) / r ^ 2 + fyp)) * (r * Real.cos θ) =
            r * ((r * I_B - (m : ℝ) / r) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) +
              (-Real.sin θ * (fxp - fxφ) + Real.cos θ * (fyp - fyφ))) := by
          field_simp [hr_ne]; ring
        rw [hnum, hsc, mul_one, mul_div_cancel_left₀ _ hr_ne]
      have ha_err : |-Real.sin θ * (fderiv ℝ p zb 1 - fderiv ℝ φ zb 1) + Real.cos θ * (fderiv ℝ p zb Complex.I - fderiv ℝ φ zb Complex.I)| ≤ 2 * δ := by
        obtain ⟨_, h1, h2⟩ := hp_app zb hzb_cb
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_neg]
        have hs1 := Real.abs_sin_le_one θ; have hc1 := Real.abs_cos_le_one θ
        nlinarith only [h1, h2, hs1, hc1, abs_nonneg (fderiv ℝ p zb 1 - fderiv ℝ φ zb 1),
          abs_nonneg (fderiv ℝ p zb Complex.I - fderiv ℝ φ zb Complex.I)]
      have ha2 : aτ ^ 2 ≤ 2 * (r * (∫ t in (0 : ℝ)..1, t * magB U (y + ((t * r : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) - (m : ℝ) / r) ^ 2 + 8 * δ ^ 2 := by
        rw [ha_eq]
        set A_t := r * (∫ t in (0 : ℝ)..1, t * magB U (y + ((t * r : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) - (m : ℝ) / r
        set E_t := -Real.sin θ * (fderiv ℝ p zb 1 - fderiv ℝ φ zb 1) + Real.cos θ * (fderiv ℝ p zb Complex.I - fderiv ℝ φ zb Complex.I)
        have hE2 : E_t ^ 2 ≤ 4 * δ ^ 2 := by
          have h := pow_le_pow_left₀ (abs_nonneg E_t) ha_err 2; rw [sq_abs] at h; linarith only [h]
        nlinarith only [hE2, sq_nonneg (A_t - E_t)]
      have hDτ_eq : DτW = ((-Real.sin θ : ℝ) : ℂ) * covX W zb + ((Real.cos θ : ℝ) : ℂ) * covY W zb := by
        have hW1_d := (hW1_cd.contDiffAt (hSo.mem_nhds hzb_S)).differentiableAt smTop_ne_zero
        have hγ_d : HasDerivAt (fun φ : ℝ => y + (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))
            ((r : ℂ) * (Complex.I * Complex.exp (Complex.I * (θ : ℂ)))) θ :=
          (((hasDerivAt_id θ).ofReal_comp.const_mul Complex.I).cexp.const_mul (r : ℂ)).const_add y |>.congr_deriv
            (by simp only [id_eq, Complex.ofReal_one, mul_one]; ring)
        have hdθ_val : dθW = ((-r * Real.sin θ : ℝ) : ℂ) * fderiv ℝ W.1 zb 1 + ((r * Real.cos θ : ℝ) : ℂ) * fderiv ℝ W.1 zb Complex.I := by
          have h : HasDerivAt (fun φ : ℝ => W.1 (y + (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))))
              (fderiv ℝ W.1 zb ((r : ℂ) * (Complex.I * Complex.exp (Complex.I * (θ : ℂ))))) θ :=
            hW1_d.hasFDerivAt.comp_hasDerivAt θ hγ_d
          dsimp [dθW]; rw [h.deriv]
          have hvec : (r : ℂ) * (Complex.I * Complex.exp (Complex.I * (θ : ℂ))) =
              (-r * Real.sin θ : ℝ) • (1 : ℂ) + (r * Real.cos θ : ℝ) • Complex.I := by
            rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
            simp only [Complex.real_smul, mul_one]; push_cast; ring_nf; rw [Complex.I_sq]; ring
          rw [hvec, map_add, map_smul, map_smul]; simp [Complex.real_smul]
        have hdxW : deriv (fun t : ℝ => W.1 (zb + (t : ℂ))) 0 = fderiv ℝ W.1 zb 1 :=
          deriv_x_c_eq_fderiv hW1_d
        have hdyW : deriv (fun t : ℝ => W.1 (zb + Complex.I * (t : ℂ))) 0 = fderiv ℝ W.1 zb Complex.I :=
          deriv_y_c_eq_fderiv hW1_d
        have haτ_val : aτ = -Real.sin θ * W.2.1 zb + Real.cos θ * W.2.2 zb := by
          unfold aτ tangA; rw [hzb_re, hzb_im, hzb_nm]
          field_simp [hr_ne]
        dsimp [DτW]; rw [hdθ_val, haτ_val]; unfold covX covY; rw [hdxW, hdyW]
        have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_ne
        push_cast; field_simp [hrc]; ring
      have hDτ_le : ‖DτW‖ ^ 2 ≤ ‖covX U zb‖ ^ 2 + ‖covY U zb‖ ^ 2 := by
        rw [hDτ_eq]
        have ⟨hn1, hn2⟩ := hW_cov zb hzb_S
        have htri := norm_add_le (((-Real.sin θ : ℝ) : ℂ) * covX W zb) (((Real.cos θ : ℝ) : ℂ) * covY W zb)
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_neg, hn1, hn2] at htri
        have hsc := Real.sin_sq_add_cos_sq θ
        have htri2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith only [htri2, hsc, sq_nonneg (|Real.sin θ| * ‖covY U zb‖ - |Real.cos θ| * ‖covX U zb‖),
          sq_abs (Real.sin θ), sq_abs (Real.cos θ)]
      have hW_sub : ‖W.1 zb - 0‖ ^ 2 ≤ 36 := by
        rw [sub_zero, hW1_n zb hzb_S]; linarith only [hU_17 zb]
      linarith only [ha2, hDτ_le, hW_sub]
    have hEb_c : Continuous (fun θ : ℝ =>
        let zb := y + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
        let aτ := tangA y W zb
        let dθW := deriv (fun φ : ℝ => W.1 (y + (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) θ
        let DτW := (r : ℂ)⁻¹ * dθW - Complex.I * (aτ : ℂ) * W.1 zb
        aτ ^ 2 + ‖DτW‖ ^ 2 + ‖W.1 zb - 0‖ ^ 2) := by
      have hγ : ∀ θ : ℝ, y + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∈ S_op := fun θ => by
        change r / 4 < dist _ y; rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hr_pos.le, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]; linarith only [hr_lo]
      have hγ_c : Continuous (fun θ : ℝ => y + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) :=
        continuous_const.add (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
      have hW1_g : Continuous (fun θ : ℝ => W.1 (y + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) :=
        hW1_cd.continuousOn.comp_continuous hγ_c hγ
      have hW2_g : Continuous (fun θ : ℝ => W.2.1 (y + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) :=
        hW2_cd.continuousOn.comp_continuous hγ_c hγ
      have hW3_g : Continuous (fun θ : ℝ => W.2.2 (y + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) :=
        hW3_cd.continuousOn.comp_continuous hγ_c hγ
      have ha_g : Continuous (fun θ : ℝ => tangA y W (y + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) := by
        have he : (fun θ : ℝ => tangA y W (y + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) =
            fun θ : ℝ => -W.2.1 (y + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) * Real.sin θ +
              W.2.2 (y + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) * Real.cos θ := funext fun θ => by
          unfold tangA
          have hre : ((y + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) - y).re = r * Real.cos θ := by
            rw [add_sub_cancel_left, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
              mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
          have him : ((y + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) - y).im = r * Real.sin θ := by
            rw [add_sub_cancel_left, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
              mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
          have hnm : ‖(y + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) - y‖ = r := by
            rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
              mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
          rw [hre, him, hnm]; field_simp [hr_ne]
        rw [he]; exact (hW2_g.neg.mul Real.continuous_sin).add (hW3_g.mul Real.continuous_cos)
      have hdθ_cd : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ))
          (fun θ : ℝ => W.1 (y + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) :=
        contDiffOn_univ.mp (hW1_cd.comp
          (((contDiff_const (c := y)).add ((contDiff_const (c := (r : ℂ))).mul
            ((Complex.contDiff_exp.of_le le_top).comp ((contDiff_const (c := Complex.I)).mul
              (Complex.ofRealCLM.contDiff.of_le le_top))))).contDiffOn) (fun θ _ => hγ θ))
      have hD_g : Continuous (fun θ : ℝ =>
          (r : ℂ)⁻¹ * deriv (fun φ : ℝ => W.1 (y + (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) θ -
          Complex.I * (tangA y W (y + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) : ℂ) *
          W.1 (y + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) :=
        (continuous_const.mul (hdθ_cd.continuous_deriv one_le_smTop)).sub
          ((continuous_const.mul (Complex.continuous_ofReal.comp ha_g)).mul hW1_g)
      exact ((ha_g.pow 2).add (hD_g.norm.pow 2)).add ((hW1_g.sub continuous_const).norm.pow 2)
    have hrhs1_c : Continuous (fun θ : ℝ => (r * (∫ t in (0 : ℝ)..1, t * magB U (y + ((t * r : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) - (m : ℝ) / r) ^ 2) :=
      ((continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (θ t : ℝ) => t * magB U (y + ((t * r : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))
        (continuous_snd.mul ((magB_cont hok).comp (continuous_const.add ((Complex.continuous_ofReal.comp (continuous_snd.mul continuous_const)).mul
          (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))))))) 0 1)).sub continuous_const).pow 2
    have hrhs2_c : Continuous (fun θ : ℝ => ‖covX U (y + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 +
        ‖covY U (y + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2) := by
      have hcx : Continuous (covX U) := by
        have : covX U = fun w => fderiv ℝ U.1 w 1 - Complex.I * (U.2.1 w : ℂ) * U.1 w :=
          funext fun w => by unfold covX; rw [deriv_x_eq_fderiv (hok.1.differentiable smTop_ne_zero)]
        rw [this]; exact ((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.comp (hok.1.continuous_fderiv smTop_ne_zero)).sub
          ((continuous_const.mul (Complex.continuous_ofReal.comp hok.2.1.continuous)).mul hok.1.continuous)
      have hcy : Continuous (covY U) := by
        have : covY U = fun w => fderiv ℝ U.1 w Complex.I - Complex.I * (U.2.2 w : ℂ) * U.1 w :=
          funext fun w => by unfold covY; rw [deriv_y_eq_fderiv (hok.1.differentiable smTop_ne_zero)]
        rw [this]; exact ((ContinuousLinearMap.apply ℝ ℂ Complex.I).continuous.comp (hok.1.continuous_fderiv smTop_ne_zero)).sub
          ((continuous_const.mul (Complex.continuous_ofReal.comp hok.2.2.continuous)).mul hok.1.continuous)
      have hγ_c : Continuous (fun θ : ℝ => y + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) :=
        continuous_const.add (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
      exact ((hcx.comp hγ_c).norm.pow 2).add ((hcy.comp hγ_c).norm.pow 2)
    let g1 : ℝ → ℝ := fun θ => 2 * (r * (∫ t in (0 : ℝ)..1, t * magB U (y + ((t * r : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) - (m : ℝ) / r) ^ 2
    let g2 : ℝ → ℝ := fun θ => ‖covX U (y + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 + ‖covY U (y + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2
    have hg1_c : Continuous g1 := continuous_const.mul hrhs1_c
    have hmono : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        let zb := y + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
        let aτ := tangA y W zb
        let dθW := deriv (fun φ : ℝ => W.1 (y + (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) θ
        let DτW := (r : ℂ)⁻¹ * dθW - Complex.I * (aτ : ℂ) * W.1 zb
        aτ ^ 2 + ‖DτW‖ ^ 2 + ‖W.1 zb - 0‖ ^ 2) ≤
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ((g1 θ + 8 * δ ^ 2 + g2 θ) + 36) :=
      intervalIntegral.integral_mono_on (μ := volume) (a := (0 : ℝ)) (b := 2 * Real.pi) (by linarith only [Real.pi_pos])
        (hEb_c.intervalIntegrable (μ := volume) _ _)
        ((((hg1_c.add continuous_const).add hrhs2_c).add continuous_const).intervalIntegrable (μ := volume) _ _)
        fun θ _ => hpt_e θ
    rw [intervalIntegral.integral_add (f := fun θ => g1 θ + 8 * δ ^ 2 + g2 θ) (g := fun _ => (36 : ℝ))
        (((hg1_c.add continuous_const).add hrhs2_c).intervalIntegrable (μ := volume) _ _) intervalIntegrable_const,
      intervalIntegral.integral_add (f := fun θ => g1 θ + 8 * δ ^ 2) (g := g2)
        ((hg1_c.add continuous_const).intervalIntegrable (μ := volume) _ _) (hrhs2_c.intervalIntegrable (μ := volume) _ _),
      intervalIntegral.integral_add (f := g1) (g := fun _ => 8 * δ ^ 2)
        (hg1_c.intervalIntegrable (μ := volume) _ _) intervalIntegrable_const,
      show (∫ θ in (0 : ℝ)..(2 * Real.pi), g1 θ) =
        2 * ∫ θ in (0 : ℝ)..(2 * Real.pi), (r * (∫ t in (0 : ℝ)..1, t * magB U (y + ((t * r : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) - (m : ℝ) / r) ^ 2 from
        intervalIntegral.integral_const_mul 2 _,
      intervalIntegral.integral_const, intervalIntegral.integral_const,
      smul_eq_mul, smul_eq_mul] at hmono
    have hkin1 : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (‖covX U (y + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 +
         ‖covY U (y + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2)) ≤ 8 * C₁ * s := by
      have hnn : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (‖covX U (y + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 +
           ‖covY U (y + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2) :=
        intervalIntegral.integral_nonneg (μ := volume) (by linarith only [Real.pi_pos] : (0 : ℝ) ≤ 2 * Real.pi) fun θ _ =>
          by positivity
      nlinarith only [hkin_r, hnn, hr_lo]
    have hδ_le_c : 16 * Real.pi * δ ^ 2 ≤ 16 * Real.pi * (M_d + 3) * δ := by
      have h1 : δ ^ 2 ≤ (M_d + 3) * δ := by nlinarith only [hδ0, hδ1, hMd_ge1]
      nlinarith only [Real.pi_pos, h1]
    linarith only [hmono, hA'_l2, hkin1, hδ_le_c]
  have hEnn : 0 ≤ (2 * M_B + 5) + 8 * C₁ * s + 2 * Real.pi * 36 + 16 * Real.pi * (M_d + 3) * δ := by
    positivity
  calc (∫ z in Metric.ball y (r - δ) \ Metric.ball y (r - 1 / 8),
        dens s (collarField y r (r - 1 / 8) (r - δ) 0 W) z)
      ≤ (1024 * Mst ^ 2 + 288) * r * ((2 * M_B + 5) + 8 * C₁ * s + 2 * Real.pi * 36 + 16 * Real.pi * (M_d + 3) * δ) +
          256 * Real.pi * s * r := hcm.trans (add_le_add (mul_le_mul_of_nonneg_left hEb (by positivity)) le_rfl)
    _ ≤ (1024 * Mst ^ 2 + 288) * 2 * ((2 * M_B + 5) + 8 * C₁ * s + 2 * Real.pi * 36 + 16 * Real.pi * (M_d + 3) * δ) +
          256 * Real.pi * s * 2 :=
        by
          have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [hr_hi] : r ≤ 2) (by positivity : 0 ≤ 1024 * Mst ^ 2 + 288)) hEnn
          have h2 := mul_le_mul_of_nonneg_left (by linarith only [hr_hi] : r ≤ 2) (by positivity : 0 ≤ 256 * Real.pi * s)
          linarith only [h1, h2]
    _ = _ := by ring

private lemma rg_circleProj_fderiv (y : ℂ) (r : ℝ) (w : ℂ) (hq0 : 0 < ‖w - y‖) :
    HasFDerivAt (circleProj y r)
      ((r / ‖w - y‖ : ℝ) • ContinuousLinearMap.id ℝ ℂ -
       (r / ‖w - y‖ ^ 3 : ℝ) • ((w - y).re • Complex.reCLM + (w - y).im • Complex.imCLM).smulRight (w - y)) w := by
  have hsub_fd : HasFDerivAt (fun z : ℂ => z - y) (ContinuousLinearMap.id ℝ ℂ) w := (hasFDerivAt_id w).sub_const y
  have hre_fd := Complex.reCLM.hasFDerivAt.comp w hsub_fd
  have him_fd := Complex.imCLM.hasFDerivAt.comp w hsub_fd
  have hns : (w - y).re ^ 2 + (w - y).im ^ 2 = ‖w - y‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hn_fd := ((hre_fd.pow 2).add (him_fd.pow 2)).sqrt (show ((w - y).re ^ 2 + (w - y).im ^ 2) ≠ 0 by rw [hns]; positivity)
  have hsc_fd : HasFDerivAt (fun z : ℂ => r / ‖z - y‖)
      (-(r / ‖w - y‖ ^ 3 : ℝ) • ((w - y).re • Complex.reCLM + (w - y).im • Complex.imCLM)) w := by
    have hne_s : √((w - y).re ^ 2 + (w - y).im ^ 2) ≠ 0 := by rw [hns, Real.sqrt_sq hq0.le]; exact hq0.ne'
    have hinv_s := (hasDerivAt_inv hne_s).comp_hasFDerivAt w hn_fd
    have hmul_s := (hinv_s.const_mul r).congr_of_eventuallyEq (Eventually.of_forall fun z => by
      have hz : √((z - y).re ^ 2 + (z - y).im ^ 2) = ‖z - y‖ := by
        rw [← Real.sqrt_sq (norm_nonneg (z - y))]; congr 1; rw [Complex.sq_norm, Complex.normSq_apply]; ring
      change r / ‖z - y‖ = r * (√((z - y).re ^ 2 + (z - y).im ^ 2))⁻¹
      rw [hz, div_eq_mul_inv])
    refine hmul_s.congr_fderiv ?_
    ext v
    simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, Complex.reCLM_apply, Complex.imCLM_apply,
      smul_eq_mul, Pi.add_apply, Function.comp_apply, Nat.add_one_sub_one, pow_one, nsmul_eq_mul, Nat.cast_ofNat]
    rw [hns, Real.sqrt_sq hq0.le]
    field_simp [hq0.ne']
  have htot := (hsc_fd.smul hsub_fd).const_add y
  refine (htot.congr_of_eventuallyEq (Eventually.of_forall fun z => by
    unfold circleProj; change y + (r : ℂ) * (z - y) / (‖z - y‖ : ℂ) = y + ((r / ‖z - y‖ : ℝ) : ℂ) * (z - y)
    push_cast; ring)).congr_fderiv ?_
  ext v
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul, Complex.real_smul]
  push_cast; ring

private lemma rg_piece3_W2_diff {r δ M_d : ℝ} {y w zb : ℂ} {U W : Field} {p φ : ℂ → ℝ} {m : ℤ}
    (hr_lo : 29 / 16 ≤ r) (hr_hi : r ≤ 31 / 16) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 16)
    (hMd_ge1 : 1 ≤ M_d) (hm_le : |(m : ℝ)| ≤ M_d)
    (hqw_lo : r - δ < dist w y) (hqw_hi : dist w y < r) (hqw_cb : w ∈ Metric.closedBall y 2)
    (hzb_d : dist zb y = r) (hzb_cb : zb ∈ Metric.closedBall y 2) (hw_zb : ‖w - zb‖ = r - dist w y)
    (_hzb_cp : circleProj y r zb = zb) (hzb_def : zb = circleProj y r w)
    (hφ_grad : ∀ z : ℂ,
      U.2.1 z + fderiv ℝ φ z 1 = -(z - y).im * (∫ t in (0 : ℝ)..1, t * magB U (y + (t : ℂ) * (z - y))) ∧
      U.2.2 z + fderiv ℝ φ z Complex.I = (z - y).re * (∫ t in (0 : ℝ)..1, t * magB U (y + (t : ℂ) * (z - y))))
    (hp_app : ∀ z ∈ Metric.closedBall y 2,
      |p z - φ z| ≤ δ ∧ |fderiv ℝ p z 1 - fderiv ℝ φ z 1| ≤ δ ∧
      |fderiv ℝ p z Complex.I - fderiv ℝ φ z Complex.I| ≤ δ)
    (hW2_eq : ∀ z : ℂ, r / 4 < dist z y → W.2.1 z = U.2.1 z + (m : ℝ) * (z - y).im / ‖z - y‖ ^ 2 + fderiv ℝ p z 1)
    (hW3_eq : ∀ z : ℂ, r / 4 < dist z y → W.2.2 z = U.2.2 z - (m : ℝ) * (z - y).re / ‖z - y‖ ^ 2 + fderiv ℝ p z Complex.I)
    (hta_bd : |tangA y W zb| ≤ 6 * M_d + 2)
    (hB_avg_lip : |(∫ t in (0 : ℝ)..1, t * magB U (y + (t : ℂ) * (w - y))) -
        (∫ t in (0 : ℝ)..1, t * magB U (y + (t : ℂ) * (zb - y)))| ≤ M_d * (r - dist w y))
    (hB_avg_bd : |∫ t in (0 : ℝ)..1, t * magB U (y + (t : ℂ) * (w - y))| ≤ M_d) :
    |W.2.1 w - (radialExt y r W).2.1 w| ≤ (30 * M_d + 30) * δ := by
  have hr_pos : 0 < r := by linarith only [hr_lo]
  have hMd_pos : 0 < M_d := by linarith only [hMd_ge1]
  have hq_eq : ‖w - y‖ = dist w y := (dist_eq_norm w y).symm
  have hqw_pos : 0 < ‖w - y‖ := by rw [hq_eq]; linarith only [hr_lo, hδ1, hqw_lo]
  have hqw_ge1 : 1 ≤ ‖w - y‖ := by rw [hq_eq]; linarith only [hr_lo, hδ1, hqw_lo]
  have hqw_S : r / 4 < dist w y := by linarith only [hr_lo, hδ1, hqw_lo]
  have hzb_S : r / 4 < dist zb y := by linarith only [hr_pos, hzb_d]
  have hnz : ‖zb - y‖ = r := by rw [← dist_eq_norm, hzb_d]
  have hdiff_le : r - dist w y ≤ δ := by linarith only [hqw_lo]
  have hdiff_nn : 0 ≤ r - dist w y := by linarith only [hqw_hi]
  have hzim : (zb - y).im = r / ‖w - y‖ * (w - y).im := by
    rw [hzb_def]; unfold circleProj
    rw [add_sub_cancel_left, show (r : ℂ) * (w - y) / (‖w - y‖ : ℂ) = ((r / ‖w - y‖ : ℝ) : ℂ) * (w - y) by push_cast; ring,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  have hW_x : ∀ z : ℂ, r / 4 < dist z y → W.2.1 z = -(z - y).im * (∫ t in (0 : ℝ)..1, t * magB U (y + (t : ℂ) * (z - y))) +
      (m : ℝ) * (z - y).im / ‖z - y‖ ^ 2 + (fderiv ℝ p z 1 - fderiv ℝ φ z 1) := fun z hz => by
    rw [hW2_eq z hz]; have := (hφ_grad z).1; unfold magB at *; linarith
  have hW_y : ∀ z : ℂ, r / 4 < dist z y → W.2.2 z = (z - y).re * (∫ t in (0 : ℝ)..1, t * magB U (y + (t : ℂ) * (z - y))) -
      (m : ℝ) * (z - y).re / ‖z - y‖ ^ 2 + (fderiv ℝ p z Complex.I - fderiv ℝ φ z Complex.I) := fun z hz => by
    rw [hW3_eq z hz]; have := (hφ_grad z).2; unfold magB at *; linarith
  have hrad_zb : |tangA y W zb * r * (zb - y).im / ‖zb - y‖ ^ 2 + W.2.1 zb| ≤ 2 * δ := by
    have hsq : (zb - y).re ^ 2 + (zb - y).im ^ 2 = r ^ 2 := by rw [← hnz, Complex.sq_norm, Complex.normSq_apply]; ring
    have h1 : tangA y W zb * r * (zb - y).im / ‖zb - y‖ ^ 2 + W.2.1 zb =
        ((zb - y).re / r) * (((zb - y).re / r) * W.2.1 zb + ((zb - y).im / r) * W.2.2 zb) := by
      unfold tangA; rw [hnz]; field_simp [hr_pos.ne']; linear_combination -W.2.1 zb * hsq
    have h2 : ((zb - y).re / r) * W.2.1 zb + ((zb - y).im / r) * W.2.2 zb =
        ((zb - y).re / r) * (fderiv ℝ p zb 1 - fderiv ℝ φ zb 1) + ((zb - y).im / r) * (fderiv ℝ p zb Complex.I - fderiv ℝ φ zb Complex.I) := by
      rw [hW_x zb hzb_S, hW_y zb hzb_S]; ring
    rw [h1, h2, abs_mul]
    have hr1 : |(zb - y).re / r| ≤ 1 := by rw [abs_div, abs_of_pos hr_pos, div_le_one hr_pos]; exact (Complex.abs_re_le_norm _).trans_eq hnz
    have hi1 : |(zb - y).im / r| ≤ 1 := by rw [abs_div, abs_of_pos hr_pos, div_le_one hr_pos]; exact (Complex.abs_im_le_norm _).trans_eq hnz
    obtain ⟨_, hp1, hp2⟩ := hp_app zb hzb_cb
    have hsum : |((zb - y).re / r) * (fderiv ℝ p zb 1 - fderiv ℝ φ zb 1) + ((zb - y).im / r) * (fderiv ℝ p zb Complex.I - fderiv ℝ φ zb Complex.I)| ≤ 2 * δ := by
      refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
      have ha : |(zb - y).re / r| * |fderiv ℝ p zb 1 - fderiv ℝ φ zb 1| ≤ δ := by nlinarith only [hr1, hp1, abs_nonneg (fderiv ℝ p zb 1 - fderiv ℝ φ zb 1)]
      have hb : |(zb - y).im / r| * |fderiv ℝ p zb Complex.I - fderiv ℝ φ zb Complex.I| ≤ δ := by nlinarith only [hi1, hp2, abs_nonneg (fderiv ℝ p zb Complex.I - fderiv ℝ φ zb Complex.I)]
      linarith only [ha, hb]
    nlinarith only [hr1, hsum, abs_nonneg (((zb - y).re / r) * (fderiv ℝ p zb 1 - fderiv ℝ φ zb 1) + ((zb - y).im / r) * (fderiv ℝ p zb Complex.I - fderiv ℝ φ zb Complex.I))]
  have hrad_diff : |-tangA y W zb * r * (zb - y).im / ‖zb - y‖ ^ 2 - (-tangA y W zb * r * (w - y).im / ‖w - y‖ ^ 2)| ≤ (6 * M_d + 2) * δ := by
    have heq : -tangA y W zb * r * (zb - y).im / ‖zb - y‖ ^ 2 - (-tangA y W zb * r * (w - y).im / ‖w - y‖ ^ 2) =
        tangA y W zb * ((w - y).im / ‖w - y‖) * ((r - ‖w - y‖) / ‖w - y‖) := by
      rw [hnz, hzim]; field_simp [hr_pos.ne', hqw_pos.ne']; ring
    rw [heq, abs_mul, abs_mul]
    have hi1 : |(w - y).im / ‖w - y‖| ≤ 1 := by rw [abs_div, abs_of_pos hqw_pos, div_le_one hqw_pos]; exact Complex.abs_im_le_norm _
    have hd1 : |(r - ‖w - y‖) / ‖w - y‖| ≤ δ := by
      rw [abs_div, abs_of_nonneg (by rw [hq_eq]; exact hdiff_nn), abs_of_pos hqw_pos, div_le_iff₀ hqw_pos, hq_eq]
      nlinarith only [hdiff_le, hqw_ge1, hq_eq, hδ0]
    have ht : |tangA y W zb| * |(w - y).im / ‖w - y‖| ≤ 6 * M_d + 2 := by nlinarith only [hta_bd, hi1, abs_nonneg (tangA y W zb)]
    exact mul_le_mul ht hd1 (abs_nonneg _) (by linarith only [hMd_pos])
  have hW_diff : |W.2.1 w - W.2.1 zb| ≤ (7 * M_d + 2) * δ := by
    rw [hW_x w hqw_S, hW_x zb hzb_S]
    have him_d : |(w - y).im - (zb - y).im| ≤ r - dist w y := by
      simpa [Complex.sub_im] using (Complex.abs_im_le_norm (w - zb)).trans_eq hw_zb
    have ht1 : |-(w - y).im * (∫ t in (0 : ℝ)..1, t * magB U (y + (t : ℂ) * (w - y))) -
        (-(zb - y).im * (∫ t in (0 : ℝ)..1, t * magB U (y + (t : ℂ) * (zb - y))))| ≤ 3 * M_d * δ := by
      set Iw := ∫ t in (0 : ℝ)..1, t * magB U (y + (t : ℂ) * (w - y))
      set Iz := ∫ t in (0 : ℝ)..1, t * magB U (y + (t : ℂ) * (zb - y))
      rw [show -(w - y).im * Iw - (-(zb - y).im * Iz) = -((w - y).im - (zb - y).im) * Iw - (zb - y).im * (Iw - Iz) by ring]
      refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_neg, abs_mul]
      have hzi : |(zb - y).im| ≤ 2 := (Complex.abs_im_le_norm _).trans (by rw [hnz]; linarith only [hr_hi])
      have hp1 : |(w - y).im - (zb - y).im| * |Iw| ≤ M_d * δ := by simpa [mul_comm] using mul_le_mul (him_d.trans hdiff_le) hB_avg_bd (abs_nonneg Iw) hδ0.le
      have hp2 : |(zb - y).im| * |Iw - Iz| ≤ 2 * M_d * δ := by nlinarith only [hzi, hB_avg_lip, hdiff_le, hMd_pos, abs_nonneg (Iw - Iz)]
      linarith only [hp1, hp2]
    have ht2 : |(m : ℝ) * (w - y).im / ‖w - y‖ ^ 2 - (m : ℝ) * (zb - y).im / ‖zb - y‖ ^ 2| ≤ M_d * δ := by
      have hsp : (m : ℝ) * (w - y).im / ‖w - y‖ ^ 2 - (m : ℝ) * (zb - y).im / ‖zb - y‖ ^ 2 =
          (m : ℝ) * ((w - y).im / ‖w - y‖) * ((r - ‖w - y‖) / (r * ‖w - y‖)) := by
        rw [hnz, hzim]; field_simp [hr_pos.ne', hqw_pos.ne']
      rw [hsp, abs_mul, abs_mul]
      have hi1 : |(w - y).im / ‖w - y‖| ≤ 1 := by rw [abs_div, abs_of_pos hqw_pos, div_le_one hqw_pos]; exact Complex.abs_im_le_norm _
      have hd1 : |(r - ‖w - y‖) / (r * ‖w - y‖)| ≤ δ := by
        rw [abs_div, abs_of_nonneg (by rw [hq_eq]; exact hdiff_nn), abs_of_pos (mul_pos hr_pos hqw_pos),
          div_le_iff₀ (mul_pos hr_pos hqw_pos), hq_eq]
        have hrw : 1 ≤ r * dist w y := by nlinarith only [hr_lo, hqw_ge1, hq_eq]
        nlinarith only [hdiff_le, hrw, hδ0]
      have hm1 : |(m : ℝ)| * |(w - y).im / ‖w - y‖| ≤ M_d := by nlinarith only [hm_le, hi1, abs_nonneg (m : ℝ)]
      exact mul_le_mul hm1 hd1 (abs_nonneg _) hMd_pos.le
    have ht3 : |(fderiv ℝ p w 1 - fderiv ℝ φ w 1) - (fderiv ℝ p zb 1 - fderiv ℝ φ zb 1)| ≤ 2 * δ :=
      (abs_sub _ _).trans (by linarith only [(hp_app w hqw_cb).2.1, (hp_app zb hzb_cb).2.1])
    set a1 := -(w - y).im * (∫ t in (0 : ℝ)..1, t * magB U (y + (t : ℂ) * (w - y))) - (-(zb - y).im * (∫ t in (0 : ℝ)..1, t * magB U (y + (t : ℂ) * (zb - y))))
    set a2 := (m : ℝ) * (w - y).im / ‖w - y‖ ^ 2 - (m : ℝ) * (zb - y).im / ‖zb - y‖ ^ 2
    set a3 := (fderiv ℝ p w 1 - fderiv ℝ φ w 1) - (fderiv ℝ p zb 1 - fderiv ℝ φ zb 1)
    rw [show (-(w - y).im * (∫ t in (0 : ℝ)..1, t * magB U (y + (t : ℂ) * (w - y))) + (m : ℝ) * (w - y).im / ‖w - y‖ ^ 2 + (fderiv ℝ p w 1 - fderiv ℝ φ w 1)) - (-(zb - y).im * (∫ t in (0 : ℝ)..1, t * magB U (y + (t : ℂ) * (zb - y))) + (m : ℝ) * (zb - y).im / ‖zb - y‖ ^ 2 + (fderiv ℝ p zb 1 - fderiv ℝ φ zb 1)) = (a1 + a2) + a3 by dsimp [a1, a2, a3]; ring]
    have hMdδ : 0 ≤ M_d * δ := mul_nonneg hMd_pos.le hδ0.le; linarith only [abs_add_le (a1 + a2) a3, abs_add_le a1 a2, ht1, ht2, ht3, hMdδ]
  have hsplit : W.2.1 w - (radialExt y r W).2.1 w =
      (W.2.1 w - W.2.1 zb) + (tangA y W zb * r * (zb - y).im / ‖zb - y‖ ^ 2 + W.2.1 zb) +
      (-tangA y W zb * r * (zb - y).im / ‖zb - y‖ ^ 2 - (-tangA y W zb * r * (w - y).im / ‖w - y‖ ^ 2)) := by
    rw [show (radialExt y r W).2.1 w = -tangA y W zb * r * (w - y).im / ‖w - y‖ ^ 2 by
      dsimp [radialExt]; rw [← hzb_def]; ring]; ring
  rw [hsplit]
  have htri1 := abs_add_le (W.2.1 w - W.2.1 zb + (tangA y W zb * r * (zb - y).im / ‖zb - y‖ ^ 2 + W.2.1 zb))
    (-tangA y W zb * r * (zb - y).im / ‖zb - y‖ ^ 2 - (-tangA y W zb * r * (w - y).im / ‖w - y‖ ^ 2))
  have htri2 := abs_add_le (W.2.1 w - W.2.1 zb) (tangA y W zb * r * (zb - y).im / ‖zb - y‖ ^ 2 + W.2.1 zb)
  nlinarith only [htri1, htri2, hW_diff, hrad_zb, hrad_diff, hMd_ge1, hδ0]

private lemma rg_piece3_W3_diff {r δ M_d : ℝ} {y w zb : ℂ} {U W : Field} {p φ : ℂ → ℝ} {m : ℤ}
    (hr_lo : 29 / 16 ≤ r) (hr_hi : r ≤ 31 / 16) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 16)
    (hMd_ge1 : 1 ≤ M_d) (hm_le : |(m : ℝ)| ≤ M_d)
    (hqw_lo : r - δ < dist w y) (hqw_hi : dist w y < r) (hqw_cb : w ∈ Metric.closedBall y 2)
    (hzb_d : dist zb y = r) (hzb_cb : zb ∈ Metric.closedBall y 2) (hw_zb : ‖w - zb‖ = r - dist w y)
    (_hzb_cp : circleProj y r zb = zb) (hzb_def : zb = circleProj y r w)
    (hφ_grad : ∀ z : ℂ,
      U.2.1 z + fderiv ℝ φ z 1 = -(z - y).im * (∫ t in (0 : ℝ)..1, t * magB U (y + (t : ℂ) * (z - y))) ∧
      U.2.2 z + fderiv ℝ φ z Complex.I = (z - y).re * (∫ t in (0 : ℝ)..1, t * magB U (y + (t : ℂ) * (z - y))))
    (hp_app : ∀ z ∈ Metric.closedBall y 2,
      |p z - φ z| ≤ δ ∧ |fderiv ℝ p z 1 - fderiv ℝ φ z 1| ≤ δ ∧
      |fderiv ℝ p z Complex.I - fderiv ℝ φ z Complex.I| ≤ δ)
    (hW2_eq : ∀ z : ℂ, r / 4 < dist z y → W.2.1 z = U.2.1 z + (m : ℝ) * (z - y).im / ‖z - y‖ ^ 2 + fderiv ℝ p z 1)
    (hW3_eq : ∀ z : ℂ, r / 4 < dist z y → W.2.2 z = U.2.2 z - (m : ℝ) * (z - y).re / ‖z - y‖ ^ 2 + fderiv ℝ p z Complex.I)
    (hta_bd : |tangA y W zb| ≤ 6 * M_d + 2)
    (hB_avg_lip : |(∫ t in (0 : ℝ)..1, t * magB U (y + (t : ℂ) * (w - y))) -
        (∫ t in (0 : ℝ)..1, t * magB U (y + (t : ℂ) * (zb - y)))| ≤ M_d * (r - dist w y))
    (hB_avg_bd : |∫ t in (0 : ℝ)..1, t * magB U (y + (t : ℂ) * (w - y))| ≤ M_d) :
    |W.2.2 w - (radialExt y r W).2.2 w| ≤ (30 * M_d + 30) * δ := by
  have hr_pos : 0 < r := by linarith only [hr_lo]
  have hMd_pos : 0 < M_d := by linarith only [hMd_ge1]
  have hq_eq : ‖w - y‖ = dist w y := (dist_eq_norm w y).symm
  have hqw_pos : 0 < ‖w - y‖ := by rw [hq_eq]; linarith only [hr_lo, hδ1, hqw_lo]
  have hqw_ge1 : 1 ≤ ‖w - y‖ := by rw [hq_eq]; linarith only [hr_lo, hδ1, hqw_lo]
  have hqw_S : r / 4 < dist w y := by linarith only [hr_lo, hδ1, hqw_lo]
  have hzb_S : r / 4 < dist zb y := by linarith only [hr_pos, hzb_d]
  have hnz : ‖zb - y‖ = r := by rw [← dist_eq_norm, hzb_d]
  have hdiff_le : r - dist w y ≤ δ := by linarith only [hqw_lo]
  have hdiff_nn : 0 ≤ r - dist w y := by linarith only [hqw_hi]
  have hzre : (zb - y).re = r / ‖w - y‖ * (w - y).re := by
    rw [hzb_def]; unfold circleProj
    rw [add_sub_cancel_left, show (r : ℂ) * (w - y) / (‖w - y‖ : ℂ) = ((r / ‖w - y‖ : ℝ) : ℂ) * (w - y) by push_cast; ring,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hW_x : ∀ z : ℂ, r / 4 < dist z y → W.2.1 z = -(z - y).im * (∫ t in (0 : ℝ)..1, t * magB U (y + (t : ℂ) * (z - y))) +
      (m : ℝ) * (z - y).im / ‖z - y‖ ^ 2 + (fderiv ℝ p z 1 - fderiv ℝ φ z 1) := fun z hz => by
    rw [hW2_eq z hz]; have := (hφ_grad z).1; unfold magB at *; linarith
  have hW_y : ∀ z : ℂ, r / 4 < dist z y → W.2.2 z = (z - y).re * (∫ t in (0 : ℝ)..1, t * magB U (y + (t : ℂ) * (z - y))) -
      (m : ℝ) * (z - y).re / ‖z - y‖ ^ 2 + (fderiv ℝ p z Complex.I - fderiv ℝ φ z Complex.I) := fun z hz => by
    rw [hW3_eq z hz]; have := (hφ_grad z).2; unfold magB at *; linarith
  have hrad_zb : |-tangA y W zb * r * (zb - y).re / ‖zb - y‖ ^ 2 + W.2.2 zb| ≤ 2 * δ := by
    have hsq : (zb - y).re ^ 2 + (zb - y).im ^ 2 = r ^ 2 := by rw [← hnz, Complex.sq_norm, Complex.normSq_apply]; ring
    have h1 : -tangA y W zb * r * (zb - y).re / ‖zb - y‖ ^ 2 + W.2.2 zb =
        ((zb - y).im / r) * (((zb - y).re / r) * W.2.1 zb + ((zb - y).im / r) * W.2.2 zb) := by
      unfold tangA; rw [hnz]; field_simp [hr_pos.ne']; linear_combination -W.2.2 zb * hsq
    have h2 : ((zb - y).re / r) * W.2.1 zb + ((zb - y).im / r) * W.2.2 zb =
        ((zb - y).re / r) * (fderiv ℝ p zb 1 - fderiv ℝ φ zb 1) + ((zb - y).im / r) * (fderiv ℝ p zb Complex.I - fderiv ℝ φ zb Complex.I) := by
      rw [hW_x zb hzb_S, hW_y zb hzb_S]; ring
    rw [h1, h2, abs_mul]
    have hr1 : |(zb - y).re / r| ≤ 1 := by rw [abs_div, abs_of_pos hr_pos, div_le_one hr_pos]; exact (Complex.abs_re_le_norm _).trans_eq hnz
    have hi1 : |(zb - y).im / r| ≤ 1 := by rw [abs_div, abs_of_pos hr_pos, div_le_one hr_pos]; exact (Complex.abs_im_le_norm _).trans_eq hnz
    obtain ⟨_, hp1, hp2⟩ := hp_app zb hzb_cb
    have hsum : |((zb - y).re / r) * (fderiv ℝ p zb 1 - fderiv ℝ φ zb 1) + ((zb - y).im / r) * (fderiv ℝ p zb Complex.I - fderiv ℝ φ zb Complex.I)| ≤ 2 * δ := by
      refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
      have ha : |(zb - y).re / r| * |fderiv ℝ p zb 1 - fderiv ℝ φ zb 1| ≤ δ := by nlinarith only [hr1, hp1, abs_nonneg (fderiv ℝ p zb 1 - fderiv ℝ φ zb 1)]
      have hb : |(zb - y).im / r| * |fderiv ℝ p zb Complex.I - fderiv ℝ φ zb Complex.I| ≤ δ := by nlinarith only [hi1, hp2, abs_nonneg (fderiv ℝ p zb Complex.I - fderiv ℝ φ zb Complex.I)]
      linarith only [ha, hb]
    nlinarith only [hi1, hsum, abs_nonneg (((zb - y).re / r) * (fderiv ℝ p zb 1 - fderiv ℝ φ zb 1) + ((zb - y).im / r) * (fderiv ℝ p zb Complex.I - fderiv ℝ φ zb Complex.I))]
  have hrad_diff : |tangA y W zb * r * (zb - y).re / ‖zb - y‖ ^ 2 - (tangA y W zb * r * (w - y).re / ‖w - y‖ ^ 2)| ≤ (6 * M_d + 2) * δ := by
    have heq : tangA y W zb * r * (zb - y).re / ‖zb - y‖ ^ 2 - (tangA y W zb * r * (w - y).re / ‖w - y‖ ^ 2) =
        -tangA y W zb * ((w - y).re / ‖w - y‖) * ((r - ‖w - y‖) / ‖w - y‖) := by
      rw [hnz, hzre]; field_simp [hr_pos.ne', hqw_pos.ne']; ring
    rw [heq, abs_mul, abs_mul, abs_neg]
    have hr1 : |(w - y).re / ‖w - y‖| ≤ 1 := by rw [abs_div, abs_of_pos hqw_pos, div_le_one hqw_pos]; exact Complex.abs_re_le_norm _
    have hd1 : |(r - ‖w - y‖) / ‖w - y‖| ≤ δ := by
      rw [abs_div, abs_of_nonneg (by rw [hq_eq]; exact hdiff_nn), abs_of_pos hqw_pos, div_le_iff₀ hqw_pos, hq_eq]
      nlinarith only [hdiff_le, hqw_ge1, hq_eq, hδ0]
    have ht : |tangA y W zb| * |(w - y).re / ‖w - y‖| ≤ 6 * M_d + 2 := by nlinarith only [hta_bd, hr1, abs_nonneg (tangA y W zb)]
    exact mul_le_mul ht hd1 (abs_nonneg _) (by linarith only [hMd_pos])
  have hW_diff : |W.2.2 w - W.2.2 zb| ≤ (7 * M_d + 2) * δ := by
    rw [hW_y w hqw_S, hW_y zb hzb_S]
    have hre_d : |(w - y).re - (zb - y).re| ≤ r - dist w y := by
      simpa [Complex.sub_re] using (Complex.abs_re_le_norm (w - zb)).trans_eq hw_zb
    have ht1 : |(w - y).re * (∫ t in (0 : ℝ)..1, t * magB U (y + (t : ℂ) * (w - y))) -
        ((zb - y).re * (∫ t in (0 : ℝ)..1, t * magB U (y + (t : ℂ) * (zb - y))))| ≤ 3 * M_d * δ := by
      set Iw := ∫ t in (0 : ℝ)..1, t * magB U (y + (t : ℂ) * (w - y))
      set Iz := ∫ t in (0 : ℝ)..1, t * magB U (y + (t : ℂ) * (zb - y))
      rw [show (w - y).re * Iw - (zb - y).re * Iz = ((w - y).re - (zb - y).re) * Iw + (zb - y).re * (Iw - Iz) by ring]
      refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
      have hzr : |(zb - y).re| ≤ 2 := (Complex.abs_re_le_norm _).trans (by rw [hnz]; linarith only [hr_hi])
      have hp1 : |(w - y).re - (zb - y).re| * |Iw| ≤ M_d * δ := by simpa [mul_comm] using mul_le_mul (hre_d.trans hdiff_le) hB_avg_bd (abs_nonneg Iw) hδ0.le
      have hp2 : |(zb - y).re| * |Iw - Iz| ≤ 2 * M_d * δ := by nlinarith only [hzr, hB_avg_lip, hdiff_le, hMd_pos, abs_nonneg (Iw - Iz)]
      linarith only [hp1, hp2]
    have ht2 : |-((m : ℝ) * (w - y).re / ‖w - y‖ ^ 2) - (-((m : ℝ) * (zb - y).re / ‖zb - y‖ ^ 2))| ≤ M_d * δ := by
      have hsp : -((m : ℝ) * (w - y).re / ‖w - y‖ ^ 2) - (-((m : ℝ) * (zb - y).re / ‖zb - y‖ ^ 2)) =
          -(m : ℝ) * ((w - y).re / ‖w - y‖) * ((r - ‖w - y‖) / (r * ‖w - y‖)) := by
        rw [hnz, hzre]; field_simp [hr_pos.ne', hqw_pos.ne']; ring
      rw [hsp, abs_mul, abs_mul, abs_neg]
      have hr1 : |(w - y).re / ‖w - y‖| ≤ 1 := by rw [abs_div, abs_of_pos hqw_pos, div_le_one hqw_pos]; exact Complex.abs_re_le_norm _
      have hd1 : |(r - ‖w - y‖) / (r * ‖w - y‖)| ≤ δ := by
        rw [abs_div, abs_of_nonneg (by rw [hq_eq]; exact hdiff_nn), abs_of_pos (mul_pos hr_pos hqw_pos),
          div_le_iff₀ (mul_pos hr_pos hqw_pos), hq_eq]
        have hrw : 1 ≤ r * dist w y := by nlinarith only [hr_lo, hqw_ge1, hq_eq]
        nlinarith only [hdiff_le, hrw, hδ0]
      have hm1 : |(m : ℝ)| * |(w - y).re / ‖w - y‖| ≤ M_d := by nlinarith only [hm_le, hr1, abs_nonneg (m : ℝ)]
      exact mul_le_mul hm1 hd1 (abs_nonneg _) hMd_pos.le
    have ht3 : |(fderiv ℝ p w Complex.I - fderiv ℝ φ w Complex.I) - (fderiv ℝ p zb Complex.I - fderiv ℝ φ zb Complex.I)| ≤ 2 * δ :=
      (abs_sub _ _).trans (by linarith only [(hp_app w hqw_cb).2.2, (hp_app zb hzb_cb).2.2])
    set a1 := (w - y).re * (∫ t in (0 : ℝ)..1, t * magB U (y + (t : ℂ) * (w - y))) - (zb - y).re * (∫ t in (0 : ℝ)..1, t * magB U (y + (t : ℂ) * (zb - y)))
    set a2 := -((m : ℝ) * (w - y).re / ‖w - y‖ ^ 2) - (-((m : ℝ) * (zb - y).re / ‖zb - y‖ ^ 2))
    set a3 := (fderiv ℝ p w Complex.I - fderiv ℝ φ w Complex.I) - (fderiv ℝ p zb Complex.I - fderiv ℝ φ zb Complex.I)
    rw [show ((w - y).re * (∫ t in (0 : ℝ)..1, t * magB U (y + (t : ℂ) * (w - y))) - (m : ℝ) * (w - y).re / ‖w - y‖ ^ 2 + (fderiv ℝ p w Complex.I - fderiv ℝ φ w Complex.I)) - ((zb - y).re * (∫ t in (0 : ℝ)..1, t * magB U (y + (t : ℂ) * (zb - y))) - (m : ℝ) * (zb - y).re / ‖zb - y‖ ^ 2 + (fderiv ℝ p zb Complex.I - fderiv ℝ φ zb Complex.I)) = (a1 + a2) + a3 by dsimp [a1, a2, a3]; ring]
    have hMdδ : 0 ≤ M_d * δ := mul_nonneg hMd_pos.le hδ0.le; linarith only [abs_add_le (a1 + a2) a3, abs_add_le a1 a2, ht1, ht2, ht3, hMdδ]
  have hsplit : W.2.2 w - (radialExt y r W).2.2 w =
      (W.2.2 w - W.2.2 zb) + (-tangA y W zb * r * (zb - y).re / ‖zb - y‖ ^ 2 + W.2.2 zb) +
      (tangA y W zb * r * (zb - y).re / ‖zb - y‖ ^ 2 - (tangA y W zb * r * (w - y).re / ‖w - y‖ ^ 2)) := by
    rw [show (radialExt y r W).2.2 w = tangA y W zb * r * (w - y).re / ‖w - y‖ ^ 2 by
      dsimp [radialExt]; rw [← hzb_def]; ring]; ring
  rw [hsplit]
  have htri1 := abs_add_le (W.2.2 w - W.2.2 zb + (-tangA y W zb * r * (zb - y).re / ‖zb - y‖ ^ 2 + W.2.2 zb))
    (tangA y W zb * r * (zb - y).re / ‖zb - y‖ ^ 2 - (tangA y W zb * r * (w - y).re / ‖w - y‖ ^ 2))
  have htri2 := abs_add_le (W.2.2 w - W.2.2 zb) (-tangA y W zb * r * (zb - y).re / ‖zb - y‖ ^ 2 + W.2.2 zb)
  nlinarith only [htri1, htri2, hW_diff, hrad_zb, hrad_diff, hMd_ge1, hδ0]

private lemma rg_piece3_W_bd {r δ M_d : ℝ} {y z : ℂ} {U W : Field} {g : ℂ → ℂ} {p φ : ℂ → ℝ} {m : ℤ}
    (_hr_lo : 29 / 16 ≤ r) (hr_hi : r ≤ 31 / 16) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 16)
    (hMd_ge1 : 1 ≤ M_d) (hm_le : |(m : ℝ)| ≤ M_d)
    (hok : okS U) (hU_17 : ∀ w : ℂ, ‖U.1 w‖ ^ 2 ≤ 17)
    (hz1 : 1 ≤ dist z y) (hz2 : dist z y ≤ 2)
    (hMd_z : ∀ w ∈ Metric.closedBall y 2,
      ‖fderiv ℝ φ w‖ ≤ M_d ∧ ‖fderiv ℝ U.1 w‖ ≤ M_d ∧ |U.2.1 w| ≤ M_d ∧ |U.2.2 w| ≤ M_d ∧
      |magB U w| ≤ M_d ∧ ‖fderiv ℝ (magB U) w‖ ≤ M_d ∧ ‖fderiv ℝ U.2.1 w‖ ≤ M_d ∧ ‖fderiv ℝ U.2.2 w‖ ≤ M_d)
    (hp_app : ∀ w ∈ Metric.closedBall y 2,
      |p w - φ w| ≤ δ ∧ |fderiv ℝ p w 1 - fderiv ℝ φ w 1| ≤ δ ∧
      |fderiv ℝ p w Complex.I - fderiv ℝ φ w Complex.I| ≤ δ)
    (hg_cd : ContDiffOn ℝ (⊤ : WithTop ℕ∞) g {w : ℂ | r / 4 < dist w y})
    (hg_unit : ∀ w : ℂ, r / 4 < dist w y → ‖g w‖ = 1)
    (hW1_cd : ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) W.1 {w : ℂ | r / 4 < dist w y})
    (hW1_eq : ∀ w : ℂ, W.1 w = g w * U.1 w)
    (hgx_eq : ∀ w : ℂ, r / 4 < dist w y →
      (starRingEnd ℂ (g w) * deriv (fun a : ℝ => g (w + (a : ℂ))) 0).im = (m : ℝ) * (w - y).im / ‖w - y‖ ^ 2 + fderiv ℝ p w 1)
    (hgy_eq : ∀ w : ℂ, r / 4 < dist w y →
      (starRingEnd ℂ (g w) * deriv (fun a : ℝ => g (w + Complex.I * (a : ℂ))) 0).im = -(m : ℝ) * (w - y).re / ‖w - y‖ ^ 2 + fderiv ℝ p w Complex.I)
    (hW2_g : ∀ w : ℂ, W.2.1 w = U.2.1 w + (starRingEnd ℂ (g w) * deriv (fun a : ℝ => g (w + (a : ℂ))) 0).im)
    (hW3_g : ∀ w : ℂ, W.2.2 w = U.2.2 w + (starRingEnd ℂ (g w) * deriv (fun a : ℝ => g (w + Complex.I * (a : ℂ))) 0).im) :
    let gx : ℂ → ℝ := fun w => (starRingEnd ℂ (g w) * deriv (fun a : ℝ => g (w + (a : ℂ))) 0).im
    let gy : ℂ → ℝ := fun w => (starRingEnd ℂ (g w) * deriv (fun a : ℝ => g (w + Complex.I * (a : ℂ))) 0).im
    |gx z| ≤ 2 * M_d + 1 ∧ |gy z| ≤ 2 * M_d + 1 ∧
    |W.2.1 z| ≤ 3 * M_d + 1 ∧ |W.2.2 z| ≤ 3 * M_d + 1 ∧
    ∀ d : ℂ, ‖d‖ = 1 → ‖fderiv ℝ W.1 z d‖ ≤ 21 * M_d + 10 := by
  intro gx gy
  let S_op : Set ℂ := {w : ℂ | r / 4 < dist w y}
  have hSo : IsOpen S_op := isOpen_lt continuous_const (continuous_id.dist continuous_const)
  have hMd_pos : 0 < M_d := by linarith only [hMd_ge1]
  have hz_cb : z ∈ Metric.closedBall y 2 := Metric.mem_closedBall.mpr hz2
  have hz_S : z ∈ S_op := by change r / 4 < dist z y; linarith
  have hz_nm : ‖z - y‖ = dist z y := (dist_eq_norm z y).symm
  obtain ⟨hφz, hUz, hA1z, hA2z, _, _, _, _⟩ := hMd_z z hz_cb
  have hdpx : |fderiv ℝ p z 1| ≤ M_d + 1 := by
    have h1 := (hp_app z hz_cb).2.1
    have h2 : |fderiv ℝ φ z 1| ≤ M_d := by
      have := ContinuousLinearMap.le_opNorm (fderiv ℝ φ z) (1 : ℂ)
      rw [Real.norm_eq_abs, norm_one, mul_one] at this; exact this.trans hφz
    linarith [abs_sub_abs_le_abs_sub (fderiv ℝ p z 1) (fderiv ℝ φ z 1)]
  have hdpy : |fderiv ℝ p z Complex.I| ≤ M_d + 1 := by
    have h1 := (hp_app z hz_cb).2.2
    have h2 : |fderiv ℝ φ z Complex.I| ≤ M_d := by
      have := ContinuousLinearMap.le_opNorm (fderiv ℝ φ z) Complex.I
      rw [Real.norm_eq_abs, Complex.norm_I, mul_one] at this; exact this.trans hφz
    linarith [abs_sub_abs_le_abs_sub (fderiv ℝ p z Complex.I) (fderiv ℝ φ z Complex.I)]
  have hgxz : |gx z| ≤ 2 * M_d + 1 := by
    dsimp only [gx]; rw [hgx_eq z hz_S]
    have h1 : |(m : ℝ) * (z - y).im / ‖z - y‖ ^ 2| ≤ M_d := by
      rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg ‖z - y‖), div_le_iff₀ (by rw [hz_nm]; positivity)]
      have hi : |(z - y).im| ≤ dist z y := by rw [← hz_nm]; exact Complex.abs_im_le_norm _
      have hdsq : dist z y ≤ dist z y ^ 2 := by nlinarith only [hz1]
      rw [hz_nm]; nlinarith only [hm_le, hi, hdsq, abs_nonneg (m : ℝ), abs_nonneg (z - y).im]
    exact (abs_add_le _ _).trans (by linarith)
  have hgyz : |gy z| ≤ 2 * M_d + 1 := by
    dsimp only [gy]; rw [hgy_eq z hz_S]
    have h1 : |-(m : ℝ) * (z - y).re / ‖z - y‖ ^ 2| ≤ M_d := by
      rw [abs_div, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg ‖z - y‖), div_le_iff₀ (by rw [hz_nm]; positivity)]
      have hr1 : |(z - y).re| ≤ dist z y := by rw [← hz_nm]; exact Complex.abs_re_le_norm _
      have hdsq : dist z y ≤ dist z y ^ 2 := by nlinarith only [hz1]
      rw [hz_nm]; nlinarith only [hm_le, hr1, hdsq, abs_nonneg (m : ℝ), abs_nonneg (z - y).re]
    exact (abs_add_le _ _).trans (by linarith)
  have hW1_d_z : ∀ d : ℂ, ‖d‖ = 1 → ‖fderiv ℝ W.1 z d‖ ≤ 21 * M_d + 10 := fun d hd => by
    have hgd_l := fun v : ℂ => hasDerivAt_on_open_line hSo (hg_cd.differentiableOn (by simp)) hz_S v
    have hUd_l := hasDerivAt_line (hok.1.differentiable smTop_ne_zero) z d
    have hl : HasDerivAt (fun t : ℝ => g (z + d * (t : ℂ)) * U.1 (z + d * (t : ℂ)))
        (fderiv ℝ g z d * U.1 (z + d * (0 : ℝ)) + g (z + d * (0 : ℝ)) * fderiv ℝ U.1 z d) 0 :=
      (hgd_l d).mul hUd_l
    have hW1d_l := hasDerivAt_on_open_line hSo (hW1_cd.differentiableOn smTop_ne_zero) hz_S d
    have hf_eq : fderiv ℝ W.1 z d = fderiv ℝ g z d * U.1 z + g z * fderiv ℝ U.1 z d := by
      have h1 := hW1d_l.unique ((show (fun t : ℝ => W.1 (z + d * (t : ℂ))) = fun t : ℝ => g (z + d * (t : ℂ)) * U.1 (z + d * (t : ℂ)) from funext fun t => hW1_eq _) ▸ hl)
      simpa [Complex.ofReal_zero, mul_zero, add_zero] using h1
    have hg_fd : ‖fderiv ℝ g z d‖ ≤ 4 * M_d + 2 := by
      have hg_im := unit_deriv_eq_I_im hSo (hg_cd.differentiableOn (by simp)) hg_unit hz_S d
      have hde : d = d.re • (1 : ℂ) + d.im • Complex.I := by apply Complex.ext <;> simp
      have hgx_f : (starRingEnd ℂ (g z) * fderiv ℝ g z 1).im = gx z := by
        dsimp only [gx]; have := (hgd_l 1).deriv; simpa [one_mul] using congr_arg (fun c => (starRingEnd ℂ (g z) * c).im) this.symm
      have hgy_f : (starRingEnd ℂ (g z) * fderiv ℝ g z Complex.I).im = gy z := by
        dsimp only [gy]; have := (hgd_l Complex.I).deriv; simpa using congr_arg (fun c => (starRingEnd ℂ (g z) * c).im) this.symm
      have him_eq : (starRingEnd ℂ (g z) * fderiv ℝ g z d).im = d.re * gx z + d.im * gy z := by
        have hmul_im : ∀ (a : ℝ) (c : ℂ), ((a : ℂ) * c).im = a * c.im := fun a c => by
          rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        conv_lhs => rw [hde]
        rw [map_add, map_smul, map_smul, mul_add, mul_smul_comm, mul_smul_comm,
          Complex.add_im, Complex.real_smul, Complex.real_smul, hmul_im, hmul_im, hgx_f, hgy_f]
      have hnorm_eq : ‖fderiv ℝ g z d‖ = |(starRingEnd ℂ (g z) * fderiv ℝ g z d).im| := by
        have h1 : fderiv ℝ g z d = deriv (fun t : ℝ => g (z + d * (t : ℂ))) 0 := (hgd_l d).deriv.symm
        conv_lhs => rw [h1, hg_im]
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, hg_unit z hz_S, mul_one,
          Complex.norm_real, Real.norm_eq_abs, ← h1]
      rw [hnorm_eq, him_eq]
      have hre1 : |d.re| ≤ 1 := (Complex.abs_re_le_norm d).trans_eq hd
      have him1 : |d.im| ≤ 1 := (Complex.abs_im_le_norm d).trans_eq hd
      exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul]; nlinarith [abs_nonneg (gx z), abs_nonneg (gy z)])
    have hUz_n : ‖U.1 z‖ ≤ 5 := by nlinarith [hU_17 z, norm_nonneg (U.1 z)]
    have hUd_n : ‖fderiv ℝ U.1 z d‖ ≤ M_d := by
      have := ContinuousLinearMap.le_opNorm (fderiv ℝ U.1 z) d; rw [hd, mul_one] at this; exact this.trans hUz
    rw [hf_eq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, hg_unit z hz_S, one_mul]
    nlinarith [norm_nonneg (fderiv ℝ g z d), norm_nonneg (U.1 z)]
  exact ⟨hgxz, hgyz,
    by rw [hW2_g z]; exact (abs_add_le _ _).trans (by linarith),
    by rw [hW3_g z]; exact (abs_add_le _ _).trans (by linarith), hW1_d_z⟩

private lemma rg_piece3_Wr1_fd {r δ M_d : ℝ} {y w : ℂ} {W : Field}
    (hr_lo : 29 / 16 ≤ r) (hr_hi : r ≤ 31 / 16) (hδ1 : δ < 1 / 16) (hMd_ge1 : 1 ≤ M_d)
    (hqw_lo : r - δ < dist w y)
    (hzb_d : dist (circleProj y r w) y = r)
    (hW1_cd : ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) W.1 {z : ℂ | r / 4 < dist z y})
    (hW1dzb : ∀ d : ℂ, ‖d‖ = 1 → ‖fderiv ℝ W.1 (circleProj y r w) d‖ ≤ 21 * M_d + 10)
    (d : ℂ) (hd : ‖d‖ = 1) :
    ‖fderiv ℝ (radialExt y r W).1 w d‖ ≤ 100 * M_d + 100 := by
  have hr_pos : 0 < r := by linarith only [hr_lo]
  have hq_ge1 : 1 ≤ dist w y := by linarith only [hr_lo, hδ1, hqw_lo]
  have hq_eq : ‖w - y‖ = dist w y := (dist_eq_norm w y).symm
  have hq0 : 0 < ‖w - y‖ := by rw [hq_eq]; linarith only [hq_ge1]
  let zb := circleProj y r w
  have hSo : IsOpen {z : ℂ | r / 4 < dist z y} := isOpen_lt continuous_const (continuous_id.dist continuous_const)
  have hcp_d := rg_circleProj_fderiv y r w hq0
  have hW1_d := (hW1_cd.contDiffAt (hSo.mem_nhds (show r / 4 < dist zb y by linarith only [hr_pos, hzb_d]))).differentiableAt smTop_ne_zero
  have hcomp := (hW1_d.hasFDerivAt.comp w hcp_d).fderiv
  change ‖fderiv ℝ (W.1 ∘ circleProj y r) w d‖ ≤ 100 * M_d + 100
  rw [hcomp, ContinuousLinearMap.comp_apply]
  set v := ((r / ‖w - y‖ : ℝ) • ContinuousLinearMap.id ℝ ℂ -
    (r / ‖w - y‖ ^ 3 : ℝ) • ((w - y).re • Complex.reCLM + (w - y).im • Complex.imCLM).smulRight (w - y)) d
  have hv_n : ‖v‖ ≤ 4 := by
    have hv_eq : v = (r / ‖w - y‖ : ℝ) • d - (r / ‖w - y‖ ^ 3 * ((w - y).re * d.re + (w - y).im * d.im) : ℝ) • (w - y) := by
      dsimp [v]; simp only [sub_apply, smul_apply, add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
        Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul, Complex.real_smul]; push_cast; ring
    rw [hv_eq]; refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, abs_mul,
      abs_of_pos (by positivity : 0 < r / ‖w - y‖ ^ 3), hd, mul_one]
    have hdot : |(w - y).re * d.re + (w - y).im * d.im| ≤ ‖w - y‖ := by
      have htri := abs_add_le ((w - y).re * d.re) ((w - y).im * d.im)
      rw [abs_mul, abs_mul] at htri
      have hr1 : |(w - y).re| ^ 2 + |(w - y).im| ^ 2 = ‖w - y‖ ^ 2 := by
        rw [sq_abs, sq_abs, Complex.sq_norm, Complex.normSq_apply]; ring
      have hd1 : |d.re| ^ 2 + |d.im| ^ 2 = 1 := by
        rw [sq_abs, sq_abs, ← one_pow 2, ← hd, Complex.sq_norm, Complex.normSq_apply]; ring
      nlinarith only [htri, hr1, hd1, sq_nonneg (|(w - y).re| * |d.im| - |(w - y).im| * |d.re|),
        abs_nonneg (w - y).re, abs_nonneg (w - y).im, abs_nonneg d.re, abs_nonneg d.im, norm_nonneg (w - y)]
    have hterm2 : r / ‖w - y‖ ^ 3 * |(w - y).re * d.re + (w - y).im * d.im| * ‖w - y‖ ≤ r / ‖w - y‖ := by
      rw [show r / ‖w - y‖ ^ 3 * |(w - y).re * d.re + (w - y).im * d.im| * ‖w - y‖ =
        (r / ‖w - y‖) * (|(w - y).re * d.re + (w - y).im * d.im| / ‖w - y‖) by field_simp [hq0.ne']]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one hq0).mpr hdot)
    have hrat : r / ‖w - y‖ ≤ 2 := by rw [hq_eq, div_le_iff₀ (by linarith only [hq_ge1])]; linarith only [hr_hi, hq_ge1]
    linarith only [hterm2, hrat]
  have hop := ContinuousLinearMap.le_opNorm (fderiv ℝ W.1 zb) v
  have hfzb_op : ‖fderiv ℝ W.1 zb‖ ≤ 21 * M_d + 10 :=
    ContinuousLinearMap.opNorm_le_bound _ (by linarith only [hMd_ge1]) fun u => by
      by_cases hu0 : u = 0
      · simp [hu0]
      · have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu0
        have h1 := hW1dzb ((‖u‖⁻¹ : ℝ) • u) (by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnu.le), inv_mul_cancel₀ hnu.ne'])
        rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnu.le)] at h1
        have := mul_le_mul_of_nonneg_left h1 hnu.le
        rw [← mul_assoc, mul_inv_cancel₀ hnu.ne', one_mul] at this; linarith only [this]
  nlinarith only [hop, hfzb_op, hv_n, norm_nonneg v, hMd_ge1]

private lemma rg_piece3 {s r δ Mst M_d : ℝ} {y : ℂ} {U W : Field} {g : ℂ → ℂ} {p φ : ℂ → ℝ} {m : ℤ}
    (hs : 1 ≤ s) (hMst1 : 1 ≤ Mst)
    (hMst : ∀ a b q : ℝ, a ≠ b → |deriv (unitRamp a b) q| ≤ Mst / |b - a|)
    (hr_lo : 29 / 16 ≤ r) (hr_hi : r ≤ 31 / 16) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 16)
    (hMd_ge1 : 1 ≤ M_d)
    (hok : okS U) (hU_17 : ∀ z : ℂ, ‖U.1 z‖ ^ 2 ≤ 17)
    (hB_cd : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (magB U))
    (hMd_z : ∀ z ∈ Metric.closedBall y 2,
      ‖fderiv ℝ φ z‖ ≤ M_d ∧ ‖fderiv ℝ U.1 z‖ ≤ M_d ∧ |U.2.1 z| ≤ M_d ∧ |U.2.2 z| ≤ M_d ∧
      |magB U z| ≤ M_d ∧ ‖fderiv ℝ (magB U) z‖ ≤ M_d ∧ ‖fderiv ℝ U.2.1 z‖ ≤ M_d ∧ ‖fderiv ℝ U.2.2 z‖ ≤ M_d)
    (hm_le : |(m : ℝ)| ≤ M_d)
    (hφ_grad : ∀ w : ℂ,
      U.2.1 w + fderiv ℝ φ w 1 = -(w - y).im * (∫ t in (0 : ℝ)..1, t * magB U (y + (t : ℂ) * (w - y))) ∧
      U.2.2 w + fderiv ℝ φ w Complex.I = (w - y).re * (∫ t in (0 : ℝ)..1, t * magB U (y + (t : ℂ) * (w - y))))
    (hp_app : ∀ w ∈ Metric.closedBall y 2,
      |p w - φ w| ≤ δ ∧ |fderiv ℝ p w 1 - fderiv ℝ φ w 1| ≤ δ ∧
      |fderiv ℝ p w Complex.I - fderiv ℝ φ w Complex.I| ≤ δ)
    (hg_cd : ContDiffOn ℝ (⊤ : WithTop ℕ∞) g {w : ℂ | r / 4 < dist w y})
    (hg_unit : ∀ w : ℂ, r / 4 < dist w y → ‖g w‖ = 1)
    (hW1_cd : ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) W.1 {w : ℂ | r / 4 < dist w y})
    (hW2_cd : ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) W.2.1 {w : ℂ | r / 4 < dist w y})
    (hW3_cd : ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) W.2.2 {w : ℂ | r / 4 < dist w y})
    (hW1_eq : ∀ w : ℂ, W.1 w = g w * U.1 w)
    (hW2_eq : ∀ w : ℂ, r / 4 < dist w y → W.2.1 w = U.2.1 w + (m : ℝ) * (w - y).im / ‖w - y‖ ^ 2 + fderiv ℝ p w 1)
    (hW3_eq : ∀ w : ℂ, r / 4 < dist w y → W.2.2 w = U.2.2 w - (m : ℝ) * (w - y).re / ‖w - y‖ ^ 2 + fderiv ℝ p w Complex.I)
    (hgx_eq : ∀ w : ℂ, r / 4 < dist w y →
      (starRingEnd ℂ (g w) * deriv (fun a : ℝ => g (w + (a : ℂ))) 0).im = (m : ℝ) * (w - y).im / ‖w - y‖ ^ 2 + fderiv ℝ p w 1)
    (hgy_eq : ∀ w : ℂ, r / 4 < dist w y →
      (starRingEnd ℂ (g w) * deriv (fun a : ℝ => g (w + Complex.I * (a : ℂ))) 0).im = -(m : ℝ) * (w - y).re / ‖w - y‖ ^ 2 + fderiv ℝ p w Complex.I)
    (hW2_g : ∀ w : ℂ, W.2.1 w = U.2.1 w + (starRingEnd ℂ (g w) * deriv (fun a : ℝ => g (w + (a : ℂ))) 0).im)
    (hW3_g : ∀ w : ℂ, W.2.2 w = U.2.2 w + (starRingEnd ℂ (g w) * deriv (fun a : ℝ => g (w + Complex.I * (a : ℂ))) 0).im) :
    let M_W : ℝ := 100 * M_d + 100
    let L_W : ℝ := 60 * M_d + 60
    let K_bl : ℝ := (2 * (2 * M_W + Mst * L_W + M_W ^ 2) ^ 2 + (2 * M_W + 2 * Mst * L_W) ^ 2 + s * (1 + M_W ^ 2) ^ 2 / 4) / 2
    (∫ z in Metric.ball y r \ Metric.ball y (r - δ), dens s (collarField y r (r - 1 / 8) (r - δ) 0 W) z) ≤
      K_bl * (4 * Real.pi * r * δ) := by
  intro M_W L_W K_bl
  let S_op : Set ℂ := {w : ℂ | r / 4 < dist w y}
  have hSo : IsOpen S_op := isOpen_lt continuous_const (continuous_id.dist continuous_const)
  have hr_pos : 0 < r := by linarith only [hr_lo]
  have hMd_pos : 0 < M_d := by linarith only [hMd_ge1]
  let gx : ℂ → ℝ := fun w => (starRingEnd ℂ (g w) * deriv (fun a : ℝ => g (w + (a : ℂ))) 0).im
  let gy : ℂ → ℝ := fun w => (starRingEnd ℂ (g w) * deriv (fun a : ℝ => g (w + Complex.I * (a : ℂ))) 0).im
  have hbl := collar_blend_integral_bound hs hMst hMst1 (by positivity : 0 ≤ M_W) (by positivity : 0 ≤ L_W)
    (x := y) (r := r) (r₀ := r - 1 / 8) (r₁ := r - δ) (c₀ := 0) (W := W)
    (by linarith) (by linarith)
    (by rw [abs_of_pos (by linarith)]; exact le_min (by linarith) (by linarith))
    (fun q hq1 hq2 => by
      have hqlo : r - δ < q := by simpa [min_eq_left (by linarith : r - δ ≤ r)] using hq1
      filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds hqlo] with u hu
      have hu' : r - δ < u := hu
      exact unitRamp_eq_one (by linarith only [hδ1]) (Or.inl ⟨by linarith only [hδ1], by linarith only [hδ0, hu']⟩))
    hW1_cd hW2_cd hW3_cd
    (fun w hw1 hw2 => by
      have hqw_lo : r - δ < dist w y := by simpa [min_eq_left (by linarith : r - δ ≤ r)] using hw1
      have hqw_hi : dist w y < r := by simpa [max_eq_right (by linarith : r - δ ≤ r)] using hw2
      have hqw_cb : w ∈ Metric.closedBall y 2 := by rw [Metric.mem_closedBall]; linarith
      have hqw_S : w ∈ S_op := by change r / 4 < dist w y; linarith
      have hne_wy : w ≠ y := fun h => by subst h; simp at hqw_lo; linarith
      have hq_ge1 : 1 ≤ dist w y := by linarith
      have hq_eq : ‖w - y‖ = dist w y := (dist_eq_norm w y).symm
      have hW_bd_z : ∀ z : ℂ, 1 ≤ dist z y → dist z y ≤ 2 →
          |gx z| ≤ 2 * M_d + 1 ∧ |gy z| ≤ 2 * M_d + 1 ∧
          |W.2.1 z| ≤ 3 * M_d + 1 ∧ |W.2.2 z| ≤ 3 * M_d + 1 ∧
          ∀ d : ℂ, ‖d‖ = 1 → ‖fderiv ℝ W.1 z d‖ ≤ 21 * M_d + 10 := fun z hz1 hz2 =>
        rg_piece3_W_bd hr_lo hr_hi hδ0 hδ1 hMd_ge1 hm_le hok hU_17 hz1 hz2 hMd_z hp_app hg_cd hg_unit hW1_cd hW1_eq hgx_eq hgy_eq hW2_g hW3_g
      let zb : ℂ := circleProj y r w
      have hzb_d : dist zb y = r := by
        unfold zb circleProj; rw [dist_eq_norm, add_sub_cancel_left, norm_div, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg hr_pos.le, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg _), mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne_wy))]
      have hzb_cb : zb ∈ Metric.closedBall y 2 := Metric.mem_closedBall.mpr (by linarith)
      have hw_zb : ‖w - zb‖ = r - dist w y := by
        have hqpos : 0 < ‖w - y‖ := by rw [hq_eq]; linarith only [hq_ge1]
        have hqneg : ‖w - y‖ - r < 0 := by rw [hq_eq]; linarith only [hqw_hi]
        unfold zb circleProj
        rw [show w - (y + (r : ℂ) * (w - y) / (‖w - y‖ : ℂ)) =
            (((‖w - y‖ - r) / ‖w - y‖ : ℝ) : ℂ) * (w - y) by
          push_cast; field_simp [Complex.ofReal_ne_zero.mpr hqpos.ne']; ring,
          norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_neg hqneg,
          abs_of_pos hqpos, div_mul_cancel₀ _ hqpos.ne', hq_eq]; ring
      have hzb_cp : circleProj y r zb = zb := by
        unfold circleProj
        have hnz : ‖zb - y‖ = r := by rw [← dist_eq_norm, hzb_d]
        rw [hnz, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hr_pos.ne')]; ring
      obtain ⟨_, _, hW2w, hW3w, hW1dw⟩ := hW_bd_z w hq_ge1 (by linarith)
      obtain ⟨_, _, hW2zb, hW3zb, hW1dzb⟩ := hW_bd_z zb (by linarith) (by linarith)
      have hta_bd : |tangA y W zb| ≤ 6 * M_d + 2 := by
        unfold tangA
        have hnz : ‖zb - y‖ = r := by rw [← dist_eq_norm, hzb_d]
        rw [hnz, abs_div, abs_of_pos hr_pos, div_le_iff₀ hr_pos]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_neg, abs_mul]
        have h1 : |(zb - y).im| ≤ r := (Complex.abs_im_le_norm _).trans_eq hnz
        have h2 : |(zb - y).re| ≤ r := (Complex.abs_re_le_norm _).trans_eq hnz
        nlinarith [abs_nonneg (W.2.1 zb), abs_nonneg (W.2.2 zb)]
      have hWr1_w : (radialExt y r W).1 w = W.1 zb := rfl
      have hWr2_bd : |(radialExt y r W).2.1 w| ≤ M_W := by
        have hrew : (radialExt y r W).2.1 w = -tangA y W zb * r * (w - y).im / ‖w - y‖ ^ 2 := by
          dsimp [radialExt, zb]; ring
        rw [hrew, abs_div, abs_mul, abs_mul, abs_neg, abs_of_pos hr_pos, abs_of_nonneg (sq_nonneg ‖w - y‖),
          div_le_iff₀ (by rw [hq_eq]; positivity)]
        have hi : |(w - y).im| ≤ dist w y := by rw [← hq_eq]; exact Complex.abs_im_le_norm _
        rw [hq_eq]
        calc |tangA y W zb| * r * |(w - y).im|
            ≤ (6 * M_d + 2) * 2 * dist w y :=
              mul_le_mul (mul_le_mul hta_bd (by linarith only [hr_hi]) hr_pos.le (by positivity)) hi (abs_nonneg _) (by positivity)
          _ ≤ M_W * dist w y ^ 2 := by
              have hdsq : dist w y ≤ dist w y ^ 2 := by nlinarith only [hq_ge1]
              dsimp [M_W]; nlinarith only [hdsq, hMd_ge1, hq_ge1]
      have hWr3_bd : |(radialExt y r W).2.2 w| ≤ M_W := by
        have hrew : (radialExt y r W).2.2 w = tangA y W zb * r * (w - y).re / ‖w - y‖ ^ 2 := by
          dsimp [radialExt, zb]; ring
        rw [hrew, abs_div, abs_mul, abs_mul, abs_of_pos hr_pos, abs_of_nonneg (sq_nonneg ‖w - y‖),
          div_le_iff₀ (by rw [hq_eq]; positivity)]
        have hr1 : |(w - y).re| ≤ dist w y := by rw [← hq_eq]; exact Complex.abs_re_le_norm _
        rw [hq_eq]
        calc |tangA y W zb| * r * |(w - y).re|
            ≤ (6 * M_d + 2) * 2 * dist w y :=
              mul_le_mul (mul_le_mul hta_bd (by linarith only [hr_hi]) hr_pos.le (by positivity)) hr1 (abs_nonneg _) (by positivity)
          _ ≤ M_W * dist w y ^ 2 := by
              have hdsq : dist w y ≤ dist w y ^ 2 := by nlinarith only [hq_ge1]
              dsimp [M_W]; nlinarith only [hdsq, hMd_ge1, hq_ge1]
      have hWr1_fd : ∀ d : ℂ, ‖d‖ = 1 → ‖fderiv ℝ (radialExt y r W).1 w d‖ ≤ M_W :=
        rg_piece3_Wr1_fd hr_lo hr_hi hδ1 hMd_ge1 hqw_lo hzb_d hW1_cd hW1dzb
      -- Mean Value Theorem along the radial segment `[w, zb]` (all points satisfy `1 ≤ dist z y ≤ 2`)!
      have hseg_in : ∀ z ∈ segment ℝ w zb, 1 ≤ dist z y ∧ dist z y ≤ 2 := fun z hz => by
        rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
        have hsub_s : (a • w + b • zb) - y = ((a + b * (r / ‖w - y‖) : ℝ) : ℂ) * (w - y) := by
          unfold zb circleProj
          calc a • w + b • (y + (r : ℂ) * (w - y) / (‖w - y‖ : ℂ)) - y
              = (a + b) • y - y + ((a + b * (r / ‖w - y‖) : ℝ) : ℂ) * (w - y) := by
                  simp only [Complex.real_smul]; push_cast; ring
            _ = _ := by rw [hab, one_smul, sub_self, zero_add]
        rw [dist_eq_norm, hsub_s, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by rw [hq_eq]; positivity)]
        rw [show (a + b * (r / ‖w - y‖)) * ‖w - y‖ = a * dist w y + b * r by
          rw [hq_eq]; field_simp [(by linarith : dist w y ≠ 0)]]
        exact ⟨by nlinarith, by nlinarith⟩
      have hlip_W1 : ‖W.1 w - W.1 zb‖ ≤ (21 * M_d + 10) * (r - dist w y) := by
        have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := segment ℝ w zb) (f := W.1) (C := 21 * M_d + 10)
          (fun z hz => (hW1_cd.contDiffAt (hSo.mem_nhds (by change r / 4 < dist z y; linarith [(hseg_in z hz).1]))).differentiableAt smTop_ne_zero)
          (fun z hz => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => by
            by_cases hu0 : u = 0
            · simp [hu0]
            · have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu0
              have h1 := (hW_bd_z z (hseg_in z hz).1 (hseg_in z hz).2).2.2.2.2 ((‖u‖⁻¹ : ℝ) • u)
                (by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnu.le), inv_mul_cancel₀ hnu.ne'])
              rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnu.le)] at h1
              have := mul_le_mul_of_nonneg_left h1 hnu.le
              rw [← mul_assoc, mul_inv_cancel₀ hnu.ne', one_mul] at this; linarith)
          (convex_segment w zb) (right_mem_segment ℝ w zb) (left_mem_segment ℝ w zb)
        rwa [hw_zb] at h
      -- Lipschitz bound on `W.2.i w - Wr.2.i w` using `hMd_z` + `hp_app` (NO `∇² p`!)!
      have hB_avg_lip : |(∫ t in (0 : ℝ)..1, t * magB U (y + (t : ℂ) * (w - y))) -
          (∫ t in (0 : ℝ)..1, t * magB U (y + (t : ℂ) * (zb - y)))| ≤ M_d * (r - dist w y) := by
        have hc1 : Continuous (fun t : ℝ => t * magB U (y + (t : ℂ) * (w - y))) :=
          continuous_id.mul ((magB_cont hok).comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))
        have hc2 : Continuous (fun t : ℝ => t * magB U (y + (t : ℂ) * (zb - y))) :=
          continuous_id.mul ((magB_cont hok).comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))
        rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable (μ := volume) 0 1) (hc2.intervalIntegrable (μ := volume) 0 1)]
        rw [← Real.norm_eq_abs]
        refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
        calc (∫ t in (0 : ℝ)..1, ‖t * magB U (y + (t : ℂ) * (w - y)) - t * magB U (y + (t : ℂ) * (zb - y))‖)
            ≤ ∫ _t in (0 : ℝ)..1, M_d * (r - dist w y) := by
              refine intervalIntegral.integral_mono_on zero_le_one ((hc1.sub hc2).norm.intervalIntegrable (μ := volume) 0 1)
                intervalIntegrable_const fun t ht => ?_
              rw [show t * magB U (y + (t : ℂ) * (w - y)) - t * magB U (y + (t : ℂ) * (zb - y)) =
                t * (magB U (y + (t : ℂ) * (w - y)) - magB U (y + (t : ℂ) * (zb - y))) by ring,
                Real.norm_eq_abs, abs_mul, abs_of_nonneg ht.1]
              have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := Metric.closedBall y 2)
                (f := magB U) (C := M_d) (x := y + (t : ℂ) * (zb - y)) (y := y + (t : ℂ) * (w - y))
                (fun z _ => hB_cd.differentiable smTop_ne_zero z)
                (fun z hz => (hMd_z z hz).2.2.2.2.2.1) (convex_closedBall y 2)
                (Metric.mem_closedBall.mpr (by rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1, ← dist_eq_norm, hzb_d]; nlinarith only [ht.1, ht.2, hr_hi]))
                (Metric.mem_closedBall.mpr (by rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1, ← dist_eq_norm]; nlinarith only [ht.1, ht.2, hqw_hi, hr_hi]))
              rw [Real.norm_eq_abs, show (y + (t : ℂ) * (w - y)) - (y + (t : ℂ) * (zb - y)) = (t : ℂ) * (w - zb) by ring,
                norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1, hw_zb] at hmv
              calc t * |magB U (y + (t : ℂ) * (w - y)) - magB U (y + (t : ℂ) * (zb - y))|
                  ≤ t * (M_d * (t * (r - dist w y))) := mul_le_mul_of_nonneg_left hmv ht.1
                _ = (t * t) * (M_d * (r - dist w y)) := by ring
                _ ≤ 1 * (M_d * (r - dist w y)) := mul_le_mul_of_nonneg_right (by nlinarith only [ht.1, ht.2]) (mul_nonneg hMd_pos.le (by linarith only [hqw_hi]))
                _ = M_d * (r - dist w y) := one_mul _
          _ = M_d * (r - dist w y) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      have hB_avg_bd : |∫ t in (0 : ℝ)..1, t * magB U (y + (t : ℂ) * (w - y))| ≤ M_d := by
        have hc1 : Continuous (fun t : ℝ => t * magB U (y + (t : ℂ) * (w - y))) :=
          continuous_id.mul ((magB_cont hok).comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))
        rw [← Real.norm_eq_abs]
        refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
        calc _ ≤ ∫ _t in (0 : ℝ)..1, M_d := intervalIntegral.integral_mono_on zero_le_one (hc1.norm.intervalIntegrable (μ := volume) 0 1)
              intervalIntegrable_const fun t ht => by
                rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ht.1]
                have hm := (hMd_z (y + (t : ℂ) * (w - y)) (Metric.mem_closedBall.mpr (by rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1, ← dist_eq_norm]; nlinarith [ht.2]))).2.2.2.2.1
                nlinarith only [hm, ht.1, ht.2, hMd_pos, abs_nonneg (magB U (y + (t : ℂ) * (w - y)))]
          _ = M_d := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      have hW2_diff_bd : |W.2.1 w - (radialExt y r W).2.1 w| ≤ (30 * M_d + 30) * δ :=
        rg_piece3_W2_diff hr_lo hr_hi hδ0 hδ1 hMd_ge1 hm_le hqw_lo hqw_hi hqw_cb hzb_d hzb_cb hw_zb hzb_cp rfl
          hφ_grad hp_app hW2_eq hW3_eq hta_bd hB_avg_lip hB_avg_bd
      have hW3_diff_bd : |W.2.2 w - (radialExt y r W).2.2 w| ≤ (30 * M_d + 30) * δ :=
        rg_piece3_W3_diff hr_lo hr_hi hδ0 hδ1 hMd_ge1 hm_le hqw_lo hqw_hi hqw_cb hzb_d hzb_cb hw_zb hzb_cp rfl
          hφ_grad hp_app hW2_eq hW3_eq hta_bd hB_avg_lip hB_avg_bd
      have hW_magB : magB W w = magB U w := gauge_magB_eq hSo (hg_cd.of_le le_top) hg_unit
        (fun z _ => hW2_g z) (fun z _ => hW3_g z)
        (hok.2.1.differentiable smTop_ne_zero).differentiableOn
        (hok.2.2.differentiable smTop_ne_zero).differentiableOn hqw_S
      have hWr_magB : magB (radialExt y r W) w = 0 := radialExt_magB_zero hr_pos hW1_cd hW2_cd hW3_cd hqw_S
      have hW1_n : ‖W.1 w‖ ≤ M_W := by
        rw [hW1_eq w, norm_mul, hg_unit w hqw_S, one_mul]
        have h5 : ‖U.1 w‖ ≤ 5 := by nlinarith only [hU_17 w, norm_nonneg (U.1 w)]
        dsimp [M_W]; linarith only [h5, hMd_ge1]
      have hWr1_n : ‖(radialExt y r W).1 w‖ ≤ M_W := by
        rw [hWr1_w, hW1_eq zb, norm_mul, hg_unit zb (show r / 4 < dist zb y by linarith only [hr_pos, hzb_d]), one_mul]
        have h5 : ‖U.1 zb‖ ≤ 5 := by nlinarith only [hU_17 zb, norm_nonneg (U.1 zb)]
        dsimp [M_W]; linarith only [h5, hMd_ge1]
      have hBm := (hMd_z w hqw_cb).2.2.2.2.1
      have habs_r : |r - (r - δ)| = δ := by rw [show r - (r - δ) = δ by ring, abs_of_pos hδ0]
      exact ⟨hW1_n, (hW1dw 1 norm_one).trans (by dsimp [M_W]; linarith only [hMd_ge1]),
        (hW1dw Complex.I Complex.norm_I).trans (by dsimp [M_W]; linarith only [hMd_ge1]),
        hW2w.trans (by dsimp [M_W]; linarith only [hMd_ge1]), hW3w.trans (by dsimp [M_W]; linarith only [hMd_ge1]),
        by rw [hW_magB]; dsimp [M_W]; linarith only [hBm, hMd_ge1],
        hWr1_n, hWr1_fd 1 norm_one, hWr1_fd Complex.I Complex.norm_I,
        hWr2_bd, hWr3_bd, by rw [hWr_magB, abs_zero]; dsimp [M_W]; linarith only [hMd_ge1],
        by rw [hWr1_w, habs_r]; exact hlip_W1.trans (by dsimp [L_W]; nlinarith only [hMd_ge1, hδ0, hqw_lo]),
        by
          rw [habs_r]
          have hτ : tangA y W w - tangA y (radialExt y r W) w =
              ((w - y).re / dist w y) * (W.2.2 w - (radialExt y r W).2.2 w) -
              ((w - y).im / dist w y) * (W.2.1 w - (radialExt y r W).2.1 w) := by
            unfold tangA; rw [← dist_eq_norm]; ring
          rw [hτ]
          have hdw_pos : 0 < dist w y := by linarith only [hq_ge1]
          have hr1 : |(w - y).re / dist w y| ≤ 1 := by
            rw [abs_div, abs_of_pos hdw_pos, div_le_one hdw_pos, ← hq_eq]
            exact Complex.abs_re_le_norm _
          have hi1 : |(w - y).im / dist w y| ≤ 1 := by
            rw [abs_div, abs_of_pos hdw_pos, div_le_one hdw_pos, ← hq_eq]
            exact Complex.abs_im_le_norm _
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_mul]
          have hp1 := mul_le_mul hr1 hW3_diff_bd (abs_nonneg _) zero_le_one
          have hp2 := mul_le_mul hi1 hW2_diff_bd (abs_nonneg _) zero_le_one
          dsimp [L_W]; simp only [Complex.sub_re, Complex.sub_im] at hp1 hp2; linarith only [hp1, hp2]⟩)
  simpa [min_eq_left (by linarith only [hδ0] : r - δ ≤ r), max_eq_right (by linarith only [hδ0] : r - δ ≤ r),
    show |r - (r - δ)| = δ by rw [show r - (r - δ) = δ by ring, abs_of_pos hδ0], abs_of_pos hδ0] using hbl

private lemma rg_unit_ball_bound {s Hmax C₁ Mst : ℝ} (hs : 1 ≤ s) (hH : 0 ≤ Hmax)
    (hC₁ : 0 < C₁) (hMst1 : 1 ≤ Mst)
    (hMst : ∀ a b q : ℝ, a ≠ b → |deriv (unitRamp a b) q| ≤ Mst / |b - a|)
    (hcac : ∀ (s : ℝ), 1 ≤ s → ∀ (h : ℂ → ℝ), ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) h →
      ∀ (U : Field), okS U → localMin s h U → ∀ (y : ℂ),
        (∫ w in Metric.ball y 3, ‖covX U w‖ ^ 2 + ‖covY U w‖ ^ 2) ≤ C₁ * s ∧
        (∫ w in Metric.ball y 2, dx (fun v => magB U v - h v) w ^ 2 + dy (fun v => magB U v - h v) w ^ 2) ≤ 17 * C₁ * s)
    {R : ℝ} (_hR : 40 ≤ R) {x : ℂ} {h : ℂ → ℝ} (hh : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) h)
    (hHbd : ∀ z : ℂ, dist z x ≤ R → |h z| ≤ Hmax)
    {U : Field} (hok : okS U) (hmin : localMin s h U)
    {y : ℂ} (hy : dist y x ≤ R - 2) :
    let M_B : ℝ := 1088 * C₁ * s + 8 * Real.pi * Hmax ^ 2
    let C_main : ℝ := (1024 * Mst ^ 2 + 288) * 2 * ((2 * M_B + 5) + 8 * C₁ * s + 2 * Real.pi * 36) +
      256 * Real.pi * s * 2 + Real.pi * s / 2
    let C_unit : ℝ := 4 * C_main + 12 * Real.pi * Hmax ^ 2 + 1
    (∫ z in Metric.ball y 1, dens s U z) ≤ C_unit := by
  intro M_B C_main C_unit
  have hy_sub : Metric.closedBall y 2 ⊆ Metric.closedBall x R := fun z hz => by
    rw [Metric.mem_closedBall] at hz ⊢; linarith [dist_triangle z y x]
  obtain ⟨hkin_b3, hgradB_b2⟩ := hcac s hs h hh U hok hmin y
  -- Pick `r ∈ [29/16, 31/16]` with `r * ∫_0^{2π} (‖covX U‖^2 + ‖covY U‖^2) ≤ 8 * C₁ * s`!
  have hex_r : ∃ r ∈ Icc (29 / 16 : ℝ) (31 / 16),
      r * (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (‖covX U (y + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 +
         ‖covY U (y + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2)) ≤ 8 * C₁ * s := by
    let kc : ℂ → ℝ := fun z => ‖covX U z‖ ^ 2 + ‖covY U z‖ ^ 2
    have hkc_c : Continuous kc := by
      have hcx : Continuous (covX U) := by
        have : covX U = fun w => fderiv ℝ U.1 w 1 - Complex.I * (U.2.1 w : ℂ) * U.1 w :=
          funext fun w => by unfold covX; rw [deriv_x_eq_fderiv (hok.1.differentiable smTop_ne_zero)]
        rw [this]; exact ((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.comp (hok.1.continuous_fderiv smTop_ne_zero)).sub
          ((continuous_const.mul (Complex.continuous_ofReal.comp hok.2.1.continuous)).mul hok.1.continuous)
      have hcy : Continuous (covY U) := by
        have : covY U = fun w => fderiv ℝ U.1 w Complex.I - Complex.I * (U.2.2 w : ℂ) * U.1 w :=
          funext fun w => by unfold covY; rw [deriv_y_eq_fderiv (hok.1.differentiable smTop_ne_zero)]
        rw [this]; exact ((ContinuousLinearMap.apply ℝ ℂ Complex.I).continuous.comp (hok.1.continuous_fderiv smTop_ne_zero)).sub
          ((continuous_const.mul (Complex.continuous_ofReal.comp hok.2.2.continuous)).mul hok.1.continuous)
      exact (hcx.norm.pow 2).add (hcy.norm.pow 2)
    by_contra hall; push Not at hall
    have hpol := ball_integral_polar (f := kc) (x := y) (R := 3) (by norm_num) hkc_c.continuousOn
    let f_r : ℝ → ℝ := fun r => r * ∫ θ in (0 : ℝ)..(2 * Real.pi), kc (y + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
    have hf_c : Continuous f_r :=
      continuous_id.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (r θ : ℝ) => kc (y + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))
        (hkc_c.comp (continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul
          (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)))))) 0 (2 * Real.pi))
    have hnn : ∀ r, 0 ≤ r → 0 ≤ f_r r := fun r hr => mul_nonneg hr
      (intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun θ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
    have hsub_int : (∫ r in (29 / 16 : ℝ)..(31 / 16), f_r r) ≤ ∫ r in (0 : ℝ)..3, f_r r := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals (hf_c.intervalIntegrable (μ := volume) 0 (29 / 16)) (hf_c.intervalIntegrable (μ := volume) (29 / 16) (31 / 16))
      have h2 := intervalIntegral.integral_add_adjacent_intervals (hf_c.intervalIntegrable (μ := volume) 0 (31 / 16)) (hf_c.intervalIntegrable (μ := volume) (31 / 16) 3)
      have ha : 0 ≤ ∫ r in (0 : ℝ)..(29 / 16), f_r r := intervalIntegral.integral_nonneg (by norm_num) fun r hr => hnn r hr.1
      have hb : 0 ≤ ∫ r in (31 / 16 : ℝ)..3, f_r r := intervalIntegral.integral_nonneg (by norm_num) fun r hr => hnn r (by linarith [hr.1])
      linarith
    have hgt_int : C₁ * s < ∫ r in (29 / 16 : ℝ)..(31 / 16), f_r r := by
      have h1 : (∫ _r in (29 / 16 : ℝ)..(31 / 16), (8 * C₁ * s)) < ∫ r in (29 / 16 : ℝ)..(31 / 16), f_r r :=
        intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by norm_num)
          continuousOn_const hf_c.continuousOn
          (fun r hr => (hall r (Ioc_subset_Icc_self hr)).le)
          ⟨15 / 8, ⟨by norm_num, by norm_num⟩, hall (15 / 8) ⟨by norm_num, by norm_num⟩⟩
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1; linarith
    linarith [hpol, hkin_b3]
  obtain ⟨r, ⟨hr_lo, hr_hi⟩, hkin_r⟩ := hex_r
  have hr_pos : 0 < r := by linarith
  have hr_gt1 : 1 < r := by linarith
  -- Mean `μ` and Poincaré bound on `B_2(y)`!
  let Bh : ℂ → ℝ := fun z => magB U z - h z
  have hBh_cd : ContDiff ℝ 1 Bh := by
    have hBx : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (dx U.2.2) := by
      have : dx U.2.2 = fun w => fderiv ℝ U.2.2 w 1 := funext (deriv_x_eq_fderiv (hok.2.2.differentiable smTop_ne_zero))
      rw [this]; exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.comp (hok.2.2.fderiv_right smTop_add_one_le)
    have hBy : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (dy U.2.1) := by
      have : dy U.2.1 = fun w => fderiv ℝ U.2.1 w Complex.I := funext (deriv_y_eq_fderiv (hok.2.1.differentiable smTop_ne_zero))
      rw [this]; exact (ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.comp (hok.2.1.fderiv_right smTop_add_one_le)
    exact ((hBx.sub hBy).sub hh).of_le one_le_smTop
  let μ : ℝ := (∫ z in Metric.ball y 2, Bh z) / (Real.pi * 2 ^ 2)
  have hpoinc : (∫ z in Metric.ball y 2, (Bh z - μ) ^ 2) ≤ 544 * C₁ * s := by
    have hp := poincare_ball hBh_cd y two_pos
    dsimp [μ]; norm_num at hp ⊢
    linarith only [hp, hgradB_b2]
  have hB_l2 : (∫ z in Metric.ball y 2, (magB U z - μ) ^ 2) ≤ M_B := by
    have hpt : ∀ z ∈ Metric.ball y 2, (magB U z - μ) ^ 2 ≤ 2 * (Bh z - μ) ^ 2 + 2 * Hmax ^ 2 := fun z hz => by
      have hhz : |h z| ≤ Hmax := hHbd z (Metric.mem_closedBall.mp (hy_sub (Metric.ball_subset_closedBall hz)))
      have : magB U z - μ = (Bh z - μ) + h z := by dsimp [Bh]; ring
      rw [this]; nlinarith [sq_nonneg (Bh z - μ - h z), sq_abs (h z), abs_nonneg (h z)]
    have hBh2_i : IntegrableOn (fun z => 2 * (Bh z - μ) ^ 2) (Metric.ball y 2) :=
      int_on_ball (continuous_const.mul ((hBh_cd.continuous.sub continuous_const).pow 2)) y 2
    have h1 := setIntegral_mono_on (f := fun z => (magB U z - μ) ^ 2) (g := fun z => 2 * (Bh z - μ) ^ 2 + 2 * Hmax ^ 2)
      (int_on_ball (((magB_cont hok).sub continuous_const).pow 2) y 2)
      (hBh2_i.add (integrableOn_const (C := 2 * Hmax ^ 2) (by rw [Complex.volume_ball]; exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top)))
      measurableSet_ball hpt
    rw [integral_add (f := fun z => 2 * (Bh z - μ) ^ 2) (g := fun _ => 2 * Hmax ^ 2)
      hBh2_i
      (integrableOn_const (C := 2 * Hmax ^ 2) (by rw [Complex.volume_ball]; exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top)),
      integral_const_mul, setIntegral_const, smul_eq_mul] at h1
    have hvol : volume.real (Metric.ball y 2) = 4 * Real.pi := by
      rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal (by norm_num), ENNReal.coe_toReal, NNReal.coe_real_pi]; ring
    rw [hvol] at h1; dsimp [M_B]; linarith
  -- Radial gauge primitive `φ`, integer `m = round(μ r^2 / 2)`, and bound on `tangA`!
  let φ := radialGaugePhi y U.2.1 U.2.2
  obtain ⟨hφ_cd, hφ_grad⟩ := radialGaugePhi_grad hok.2.1 hok.2.2
  let m : ℤ := round (μ * r ^ 2 / 2)
  have hm_err : |μ * r / 2 - (m : ℝ) / r| ≤ 1 / 3 := by
    have hrnd : |μ * r ^ 2 / 2 - (m : ℝ)| ≤ 1 / 2 := abs_sub_round _
    have heq : μ * r / 2 - (m : ℝ) / r = (μ * r ^ 2 / 2 - (m : ℝ)) / r := by field_simp [hr_pos.ne']
    rw [heq, abs_div, abs_of_pos hr_pos, div_le_iff₀ hr_pos]; linarith
  have hA'_l2 : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (r * (∫ t in (0 : ℝ)..1, t * magB U (y + ((t * r : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) - (m : ℝ) / r) ^ 2) ≤
      M_B + 2 := by
    have hrad := radialGauge_tang_l2_bound (magB_cont hok) y hr_pos μ
    have hsub_b : (∫ z in Metric.ball y r, (magB U z - μ) ^ 2) ≤ M_B :=
      (setIntegral_mono_set (int_on_ball (((magB_cont hok).sub continuous_const).pow 2) y 2)
        (ae_of_all _ fun _ => sq_nonneg _) (Eventually.of_forall (Metric.ball_subset_ball (by linarith)))).trans hB_l2
    have hpt : ∀ θ : ℝ,
        (r * (∫ t in (0 : ℝ)..1, t * magB U (y + ((t * r : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) - (m : ℝ) / r) ^ 2 ≤
        2 * (r * (∫ t in (0 : ℝ)..1, t * magB U (y + ((t * r : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) - μ * r / 2) ^ 2 + 2 / 9 := fun θ => by
      set a := r * (∫ t in (0 : ℝ)..1, t * magB U (y + ((t * r : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) - μ * r / 2
      set b := μ * r / 2 - (m : ℝ) / r
      have : a + b = r * (∫ t in (0 : ℝ)..1, t * magB U (y + ((t * r : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) - (m : ℝ) / r := by ring
      rw [← this]; nlinarith [sq_nonneg (a - b), sq_abs b, abs_nonneg b]
    have hcb1 : Continuous (fun θ : ℝ => r * (∫ t in (0 : ℝ)..1, t * magB U (y + ((t * r : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))) :=
      continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (continuous_snd.mul ((magB_cont hok).comp (continuous_const.add ((Complex.continuous_ofReal.comp (continuous_snd.mul continuous_const)).mul
          (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))))))) 0 1)
    have h1 := intervalIntegral.integral_mono_on (μ := volume) (a := (0 : ℝ)) (b := 2 * Real.pi) (by linarith [Real.pi_pos])
      (f := fun θ : ℝ => (r * (∫ t in (0 : ℝ)..1, t * magB U (y + ((t * r : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) - (m : ℝ) / r) ^ 2)
      (g := fun θ : ℝ => 2 * (r * (∫ t in (0 : ℝ)..1, t * magB U (y + ((t * r : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) - μ * r / 2) ^ 2 + 2 / 9)
      (((hcb1.sub continuous_const).pow 2).intervalIntegrable _ _)
      (((continuous_const.mul ((hcb1.sub continuous_const).pow 2)).add continuous_const).intervalIntegrable _ _)
      fun θ _ => hpt θ
    rw [intervalIntegral.integral_add
      (f := fun θ : ℝ => 2 * (r * (∫ t in (0 : ℝ)..1, t * magB U (y + ((t * r : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) - μ * r / 2) ^ 2)
      (g := fun _ : ℝ => (2 / 9 : ℝ))
      ((continuous_const.mul ((hcb1.sub continuous_const).pow 2)).intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at h1
    have hpi4 : 2 * Real.pi * (2 / 9) ≤ 2 := by linarith [Real.pi_lt_four]
    linarith
  have hfin_err : ∃ K_U : ℝ, 0 ≤ K_U ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 16 →
      (1 / 2 : ℝ) * (∫ z in Metric.ball y r, dens s U z) ≤ 2 * C_main + 6 * Real.pi * Hmax ^ 2 + K_U * δ := by
    -- Uniform `C^1` bounds on `U`, `φ`, and `windFactor y m` on `closedBall y 2` / annulus `[r/2, 3r/2]`!
    have hU_17 : ∀ z : ℂ, ‖U.1 z‖ ^ 2 ≤ 17 := fun z => localMin_norm_sq_le_17 hs hh.continuous hok hmin z
    have hφ_cd_sh : ContDiff ℝ 1 (fun z : ℂ => φ (y + z)) := hφ_cd.comp (contDiff_const.add contDiff_id)
    obtain ⟨Mφ1, hMφ1⟩ := (isCompact_closedBall y 2).exists_bound_of_continuousOn
      (hφ_cd.continuous_fderiv one_ne_zero).continuousOn
    obtain ⟨MU1, hMU1⟩ := (isCompact_closedBall y 2).exists_bound_of_continuousOn
      (hok.1.continuous_fderiv smTop_ne_zero).continuousOn
    obtain ⟨MA1, hMA1⟩ := (isCompact_closedBall y 2).exists_bound_of_continuousOn hok.2.1.continuous.continuousOn
    obtain ⟨MA2, hMA2⟩ := (isCompact_closedBall y 2).exists_bound_of_continuousOn hok.2.2.continuous.continuousOn
    obtain ⟨MB0, hMB0⟩ := (isCompact_closedBall y 2).exists_bound_of_continuousOn (magB_cont hok).continuousOn
    have hB_cd : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (magB U) := by
      have h1 : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (dx U.2.2) := by
        have : dx U.2.2 = fun w => fderiv ℝ U.2.2 w 1 := funext (deriv_x_eq_fderiv (hok.2.2.differentiable smTop_ne_zero))
        rw [this]; exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.of_le le_top |>.comp (hok.2.2.fderiv_right smTop_add_one_le)
      have h2 : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (dy U.2.1) := by
        have : dy U.2.1 = fun w => fderiv ℝ U.2.1 w Complex.I := funext (deriv_y_eq_fderiv (hok.2.1.differentiable smTop_ne_zero))
        rw [this]; exact (ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.of_le le_top |>.comp (hok.2.1.fderiv_right smTop_add_one_le)
      exact h1.sub h2
    obtain ⟨MB1, hMB1⟩ := (isCompact_closedBall y 2).exists_bound_of_continuousOn
      (hB_cd.continuous_fderiv smTop_ne_zero).continuousOn
    obtain ⟨MdA1, hMdA1⟩ := (isCompact_closedBall y 2).exists_bound_of_continuousOn
      (hok.2.1.continuous_fderiv smTop_ne_zero).continuousOn
    obtain ⟨MdA2, hMdA2⟩ := (isCompact_closedBall y 2).exists_bound_of_continuousOn
      (hok.2.2.continuous_fderiv smTop_ne_zero).continuousOn
    -- Collect uniform constants `M_W` and `L_W` (independent of `δ`)!
    let M_d : ℝ := max (max (max (max (max Mφ1 MU1) (max MA1 MA2)) (max (max MB0 MB1) (max MdA1 MdA2))) |(m : ℝ)|) 1
    have hMd_ge1 : 1 ≤ M_d := le_max_right _ _
    have hMd_pos : 0 < M_d := by linarith
    let M_W : ℝ := 100 * M_d + 100
    let L_W : ℝ := 60 * M_d + 60
    let K_bl : ℝ := (2 * (2 * M_W + Mst * L_W + M_W ^ 2) ^ 2 + (2 * M_W + 2 * Mst * L_W) ^ 2 + s * (1 + M_W ^ 2) ^ 2 / 4) / 2
    let C_tail_e : ℝ := (1024 * Mst ^ 2 + 288) * 2 * (16 * Real.pi * (M_d + 3))
    let K_U : ℝ := 2 * (C_tail_e + K_bl * (4 * Real.pi * r))
    refine ⟨K_U, by positivity, fun δ hδ0 hδ1 => ?_⟩
    -- Approximate `z ↦ φ (y + z)` in `C^1` on `closedBall 0 2` to accuracy `δ` by a real 2D polynomial `p₀`!
    obtain ⟨p₀, ⟨S, c, hp₀_eq⟩, hp₀_app⟩ := poly2d_c1_approx hφ_cd_sh hδ0
    let p : ℂ → ℝ := fun w => p₀ (w - y)
    have hp_cd : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) p :=
      ((contDiff_top_of_real_poly p₀ ⟨S, c, hp₀_eq⟩).of_le le_top).comp (contDiff_id.sub contDiff_const)
    have hp_d : Differentiable ℝ p := hp_cd.differentiable smTop_ne_zero
    have hp_app : ∀ w ∈ Metric.closedBall y 2,
        |p w - φ w| ≤ δ ∧ |fderiv ℝ p w 1 - fderiv ℝ φ w 1| ≤ δ ∧
        |fderiv ℝ p w Complex.I - fderiv ℝ φ w Complex.I| ≤ δ := fun w hw => by
      have hw0 : w - y ∈ Metric.closedBall (0 : ℂ) 2 := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using Metric.mem_closedBall.mp hw
      obtain ⟨h0, h1, h2⟩ := hp₀_app (w - y) hw0
      have hf_p : ∀ d : ℂ, fderiv ℝ p w d = fderiv ℝ p₀ (w - y) d := fun d => by
        have hd0 : DifferentiableAt ℝ p₀ (w - y) := (contDiff_top_of_real_poly p₀ ⟨S, c, hp₀_eq⟩).differentiable (by simp) (w - y)
        have hf := hd0.hasFDerivAt.comp w ((hasFDerivAt_id w).sub_const y)
        have heq : fderiv ℝ p w = (fderiv ℝ p₀ (w - y)).comp (ContinuousLinearMap.id ℝ ℂ) := hf.fderiv
        rw [heq]; rfl
      have hf_φ : ∀ d : ℂ, fderiv ℝ (fun z => φ (y + z)) (w - y) d = fderiv ℝ φ w d := fun d => by
        have hdφ : DifferentiableAt ℝ φ (y + (w - y)) := by rw [add_sub_cancel]; exact hφ_cd.differentiable one_ne_zero w
        have hf := hdφ.hasFDerivAt.comp (w - y) ((hasFDerivAt_id (w - y)).const_add y)
        have heq : fderiv ℝ (fun z => φ (y + z)) (w - y) = (fderiv ℝ φ (y + (w - y))).comp (ContinuousLinearMap.id ℝ ℂ) := hf.fderiv
        rw [heq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, add_sub_cancel]
      exact ⟨by simpa [p] using h0,
             by rw [hf_p 1, ← hf_φ 1]; exact h1,
             by rw [hf_p Complex.I, ← hf_φ Complex.I]; exact h2⟩
    -- Define gauge factor `g(w) = windFactor y m w * exp(I * p w)` and `W = g · U`!
    let g : ℂ → ℂ := fun w => windFactor y m w * Complex.exp (Complex.I * (p w : ℂ))
    let S_op : Set ℂ := {w : ℂ | r / 4 < dist w y}
    have hSo : IsOpen S_op := isOpen_lt continuous_const (continuous_id.dist continuous_const)
    have hexp_cd : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun w : ℂ => Complex.exp (Complex.I * (p w : ℂ))) :=
      Complex.contDiff_exp.comp
        ((contDiff_const (c := Complex.I)).mul
          (Complex.ofRealCLM.contDiff.comp ((contDiff_top_of_real_poly p₀ ⟨S, c, hp₀_eq⟩).comp (contDiff_id.sub contDiff_const))))
    have hg_cd : ContDiffOn ℝ (⊤ : WithTop ℕ∞) g S_op :=
      (windFactor_contDiffOn y m (by linarith only [hr_pos] : 0 < r / 4)).mul hexp_cd.contDiffOn
    have hg_unit : ∀ w ∈ S_op, ‖g w‖ = 1 := fun w hw => by
      dsimp [g]; rw [norm_mul, windFactor_norm y m (by
        intro h; change r / 4 < dist w y at hw; rw [h, dist_self] at hw; linarith only [hr_pos, hw]),
        mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
    let gx : ℂ → ℝ := fun w => (starRingEnd ℂ (g w) * deriv (fun a : ℝ => g (w + (a : ℂ))) 0).im
    let gy : ℂ → ℝ := fun w => (starRingEnd ℂ (g w) * deriv (fun a : ℝ => g (w + Complex.I * (a : ℂ))) 0).im
    let W : Field := (fun w => g w * U.1 w, fun w => U.2.1 w + gx w, fun w => U.2.2 w + gy w)
    have hgx_eq : ∀ w ∈ S_op, gx w = (m : ℝ) * (w - y).im / ‖w - y‖ ^ 2 + fderiv ℝ p w 1 := fun w hw => by
      have hne : w ≠ y := fun h => by change r / 4 < dist w y at hw; rw [h, dist_self] at hw; linarith only [hr_pos, hw]
      have h1 := unit_mul_gauge_deriv hSo
        ((windFactor_contDiffOn y m (by linarith only [hr_pos] : 0 < r / 4)).differentiableOn (by simp))
        ((hexp_cd.differentiable (by simp)).differentiableOn)
        (fun z hz => windFactor_norm y m (fun h => by change r / 4 < dist z y at hz; rw [h, dist_self] at hz; linarith only [hr_pos, hz]))
        (fun z _ => by change ‖Complex.exp (Complex.I * (p z : ℂ))‖ = 1; rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]) hw 1
      dsimp only [gx, g]; simp only [one_mul] at h1
      rw [h1, (windFactor_gauge_deriv y m hne).1]
      simpa only [one_mul] using congr_arg ((m : ℝ) * (w - y).im / ‖w - y‖ ^ 2 + ·) (exp_I_gauge_deriv hp_d w 1)
    have hgy_eq : ∀ w ∈ S_op, gy w = -(m : ℝ) * (w - y).re / ‖w - y‖ ^ 2 + fderiv ℝ p w Complex.I := fun w hw => by
      have hne : w ≠ y := fun h => by change r / 4 < dist w y at hw; rw [h, dist_self] at hw; linarith only [hr_pos, hw]
      have h1 := unit_mul_gauge_deriv hSo
        ((windFactor_contDiffOn y m (by linarith only [hr_pos] : 0 < r / 4)).differentiableOn (by simp))
        ((hexp_cd.differentiable (by simp)).differentiableOn)
        (fun z hz => windFactor_norm y m (fun h => by change r / 4 < dist z y at hz; rw [h, dist_self] at hz; linarith only [hr_pos, hz]))
        (fun z _ => by change ‖Complex.exp (Complex.I * (p z : ℂ))‖ = 1; rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]) hw Complex.I
      dsimp only [gy, g]; rw [h1, (windFactor_gauge_deriv y m hne).2, exp_I_gauge_deriv hp_d w Complex.I]
    have hW1_cd : ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) W.1 S_op := (hg_cd.of_le le_top).mul hok.1.contDiffOn
    have hW2_cd : ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) W.2.1 S_op := by
      have hn := norm_sub_contDiffOn y (by linarith only [hr_pos] : 0 < r / 4)
      have hfx : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (fun w => fderiv ℝ p w 1) :=
        (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.of_le le_top |>.comp (hp_cd.fderiv_right smTop_add_one_le)
      refine (hok.2.1.contDiffOn.add ((((contDiffOn_const (c := (m : ℝ))).mul ((Complex.imCLM.contDiff.of_le le_top).comp_contDiffOn (contDiff_id.sub (contDiff_const (c := y))).contDiffOn)).div (hn.pow 2)
        fun w hw => by change r / 4 < dist w y at hw; have := lt_trans (div_pos hr_pos (by norm_num : (0 : ℝ) < 4)) hw; exact pow_ne_zero 2 this.ne').add hfx.contDiffOn)).congr
        fun w hw => by dsimp [W]; rw [hgx_eq w hw]; simp only [dist_eq_norm, Complex.sub_im]
    have hW3_cd : ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) W.2.2 S_op := by
      have hn := norm_sub_contDiffOn y (by linarith only [hr_pos] : 0 < r / 4)
      have hfy : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (fun w => fderiv ℝ p w Complex.I) :=
        (ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.of_le le_top |>.comp (hp_cd.fderiv_right smTop_add_one_le)
      refine (hok.2.2.contDiffOn.add ((((contDiffOn_const (c := -(m : ℝ))).mul ((Complex.reCLM.contDiff.of_le le_top).comp_contDiffOn (contDiff_id.sub (contDiff_const (c := y))).contDiffOn)).div (hn.pow 2)
        fun w hw => by change r / 4 < dist w y at hw; have := lt_trans (div_pos hr_pos (by norm_num : (0 : ℝ) < 4)) hw; exact pow_ne_zero 2 this.ne').add hfy.contDiffOn)).congr
        fun w hw => by dsimp [W]; rw [hgy_eq w hw]; simp only [dist_eq_norm, Complex.sub_re]
    -- Inward collar `V = collarField y r (r - 1/8) (r - δ) 0 W`!
    let V : Field := collarField y r (r - 1 / 8) (r - δ) 0 W
    have hsub_half : {w : ℂ | r / 2 < dist w y} ⊆ S_op := fun w hw => by
      change r / 2 < dist w y at hw; change r / 4 < dist w y; linarith only [hr_pos, hw]
    have hokV : okS V := collarField_okS_inward (t := r / 2)
      (by linarith only [hr_lo]) (by linarith only [hr_lo]) (by linarith only [hδ1]) (by linarith only [hδ0])
      (hW1_cd.mono hsub_half) (hW2_cd.mono hsub_half) (hW3_cd.mono hsub_half)
    have hout : outside y 2 U V := by
      refine ⟨r, g, hr_pos, by linarith only [hr_hi],
        hg_cd.mono (fun w hw => by change r < dist w y at hw; change r / 4 < dist w y; linarith only [hr_pos, hw]),
        fun w hw => ?_⟩
      have hdist : r < dist w y := hw
      have hη1 : unitRamp (r - 1 / 8) (r - δ) (dist w y) = 1 :=
        unitRamp_eq_one (by linarith only [hδ1]) (Or.inl ⟨by linarith only [hδ1], by linarith only [hδ0, hdist]⟩)
      have hη2 : unitRamp (r - δ) r (dist w y) = 1 :=
        unitRamp_eq_one (by linarith only [hδ0]) (Or.inl ⟨by linarith only [hδ0], hdist.le⟩)
      have hVeq : V.1 w = W.1 w ∧ V.2.1 w = W.2.1 w ∧ V.2.2 w = W.2.2 w := by
        dsimp [V, collarField]
        have hnot : ¬dist w y ≤ 1 / 2 := by linarith only [hr_gt1, hdist]
        simp only [ite_eq_right hnot, hη1, hη2]; norm_num
      exact ⟨hg_unit w (by change r / 4 < dist w y; linarith only [hr_pos, hdist]), hVeq.1, hVeq.2.1, hVeq.2.2⟩
    have hloc := hmin y 2 V two_pos hokV hout
    -- Bound `∫_{B_r} dens s U` via `hloc` + AM-GM on `∫_{B_r} h (magB U - magB V)`!
    have hhalf_le : (1 / 2 : ℝ) * (∫ z in Metric.ball y r, dens s U z) ≤
        2 * (∫ z in Metric.ball y r, dens s V z) + 6 * Real.pi * Hmax ^ 2 :=
      rg_half_le hs hr_pos (by linarith only [hr_hi]) hh
        (fun z hz => hHbd z (Metric.mem_closedBall.mp (hy_sub (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith only [hr_hi]) hz)))))
        hok hokV (hg_cd.mono fun w hw => by change r < dist w y at hw; change r / 4 < dist w y; linarith only [hr_pos, hw])
        (fun w hw => hg_unit w (by change r / 4 < dist w y; linarith only [hr_pos, hw]))
        (fun w hw => by
          have hdist : r < dist w y := hw
          have hη1 : unitRamp (r - 1 / 8) (r - δ) (dist w y) = 1 :=
            unitRamp_eq_one (by linarith only [hδ1]) (Or.inl ⟨by linarith only [hδ1], by linarith only [hδ0, hdist]⟩)
          have hη2 : unitRamp (r - δ) r (dist w y) = 1 :=
            unitRamp_eq_one (by linarith only [hδ0]) (Or.inl ⟨by linarith only [hδ0], hdist.le⟩)
          have hnot : ¬dist w y ≤ 1 / 2 := by linarith only [hr_gt1, hdist]
          dsimp [V, collarField]; simp only [ite_eq_right hnot, hη1, hη2]
          exact ⟨by simp [W], by simp [W, gx], by simp [W, gy]⟩)
        hloc
    -- Split `∫_{B_r} dens s V = ∫_{B_{r-1/8}} + ∫_{main} + ∫_{blend}`!
    have hV_split : (∫ z in Metric.ball y r, dens s V z) =
        (∫ z in Metric.ball y (r - 1 / 8), dens s V z) +
        (∫ z in Metric.ball y (r - δ) \ Metric.ball y (r - 1 / 8), dens s V z) +
        (∫ z in Metric.ball y r \ Metric.ball y (r - δ), dens s V z) := by
      have hi := int_on_ball (dens_cont (s := s) hokV) y r
      have hs1 : Metric.ball y (r - 1 / 8) ⊆ Metric.ball y (r - δ) := Metric.ball_subset_ball (by linarith only [hδ1])
      have hs2 : Metric.ball y (r - δ) ⊆ Metric.ball y r := Metric.ball_subset_ball (by linarith only [hδ0])
      have h1 := setIntegral_union (f := dens s V) disjoint_sdiff_self_right (measurableSet_ball.diff measurableSet_ball)
        (hi.mono_set (hs1.trans hs2)) (hi.mono_set (sdiff_subset.trans hs2))
      rw [union_sdiff_cancel hs1] at h1
      have h2 := setIntegral_union (f := dens s V) disjoint_sdiff_self_right (measurableSet_ball.diff measurableSet_ball)
        (hi.mono_set hs2) (hi.mono_set sdiff_subset)
      rw [union_sdiff_cancel hs2] at h2; linarith only [h1, h2]
    -- Piece 1: `B_{r - 1/8}` where `V = (0, 0, 0)`, so `dens = s / 8`, integral `≤ π * s / 2`!
    have hP1 : (∫ z in Metric.ball y (r - 1 / 8), dens s V z) ≤ Real.pi * s / 2 :=
      rg_piece1 hs hr_gt1 (by linarith only [hr_hi]) hδ0 hδ1
    -- Piece 2: main collar `B_{r - δ} \ B_{r - 1/8}` via `rg_piece2`!
    have hP2 : (∫ z in Metric.ball y (r - δ) \ Metric.ball y (r - 1 / 8), dens s V z) ≤
        (1024 * Mst ^ 2 + 288) * 2 * ((2 * M_B + 5) + 8 * C₁ * s + 2 * Real.pi * 36) +
          256 * Real.pi * s * 2 + C_tail_e * δ :=
      rg_piece2 hs hMst1 hMst hr_lo hr_hi hδ0 hδ1 hC₁ (by dsimp [M_B]; positivity) hMd_ge1
        hok hU_17 hkin_r hA'_l2 hφ_grad hp_app hW1_cd hW2_cd hW3_cd
        (fun w hw => by dsimp [W]; rw [norm_mul, hg_unit w hw, one_mul])
        (fun w hw => by dsimp [W]; rw [hgx_eq w hw, Complex.sub_im])
        (fun w hw => by dsimp [W]; rw [hgy_eq w hw, Complex.sub_re])
        (fun w hw => by
          have ⟨hcx, hcy⟩ := gauge_cov_eq (V := W) hSo (hok.1.differentiable smTop_ne_zero).differentiableOn
            (hg_cd.differentiableOn (by simp)) hg_unit (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hw
          exact ⟨by rw [hcx, norm_mul, hg_unit w hw, one_mul], by rw [hcy, norm_mul, hg_unit w hw, one_mul]⟩)
    have hP3 : (∫ z in Metric.ball y r \ Metric.ball y (r - δ), dens s V z) ≤ K_bl * (4 * Real.pi * r * δ) :=
      rg_piece3 hs hMst1 hMst hr_lo hr_hi hδ0 hδ1 hMd_ge1 hok hU_17 hB_cd
        (fun z hz =>
          ⟨(hMφ1 z hz).trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))))),
           (hMU1 z hz).trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))))),
           (le_trans (show |U.2.1 z| ≤ MA1 by have h := hMA1 z hz; rwa [Real.norm_eq_abs] at h) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))))),
           (le_trans (show |U.2.2 z| ≤ MA2 by have h := hMA2 z hz; rwa [Real.norm_eq_abs] at h) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))))),
           (le_trans (show |magB U z| ≤ MB0 by have h := hMB0 z hz; rwa [Real.norm_eq_abs] at h) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))))),
           (hMB1 z hz).trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))))),
           (hMdA1 z hz).trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))))),
           (hMdA2 z hz).trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))))⟩)
        (le_trans (le_max_right _ _) (le_max_left _ _))
        hφ_grad hp_app hg_cd hg_unit hW1_cd hW2_cd hW3_cd
        (fun _ => rfl)
        (fun w hw => by dsimp [W]; rw [hgx_eq w hw]; simp only [Complex.sub_im]; ring)
        (fun w hw => by dsimp [W]; rw [hgy_eq w hw]; simp only [Complex.sub_re]; ring)
        hgx_eq hgy_eq (fun _ => rfl) (fun _ => rfl)
    have htotV : (∫ z in Metric.ball y r, dens s V z) ≤ C_main + (C_tail_e + K_bl * (4 * Real.pi * r)) * δ := by
      dsimp [C_main]; linarith
    dsimp [K_U]; linarith
  obtain ⟨K_U, hKU_nn, hKU⟩ := hfin_err
  have hFr_le : (1 / 2 : ℝ) * (∫ z in Metric.ball y r, dens s U z) ≤ 2 * C_main + 6 * Real.pi * Hmax ^ 2 := by
    by_contra hlt; push Not at hlt
    let d := (1 / 2 : ℝ) * (∫ z in Metric.ball y r, dens s U z) - (2 * C_main + 6 * Real.pi * Hmax ^ 2)
    let δ := min (d / (2 * (K_U + 1))) (1 / 32)
    have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
    have hδ1 : δ < 1 / 16 := (min_le_right _ _).trans_lt (by norm_num)
    have hKUδ : K_U * δ ≤ d / 2 := by
      calc K_U * δ ≤ (K_U + 1) * δ := by nlinarith
        _ ≤ (K_U + 1) * (d / (2 * (K_U + 1))) := mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)
        _ = d / 2 := by field_simp [(by linarith : K_U + 1 ≠ 0)]
    have hstep := hKU δ hδ0 hδ1
    dsimp [d] at hKUδ
    linarith only [hstep, hKUδ, hlt]
  have hB1_le : (∫ z in Metric.ball y 1, dens s U z) ≤ ∫ z in Metric.ball y r, dens s U z :=
    setIntegral_mono_set (int_on_ball (dens_cont hok) y r)
      (ae_of_all _ fun z => dens_nonneg (by linarith) U z) (Eventually.of_forall (Metric.ball_subset_ball hr_gt1.le))
  dsimp [C_unit]; linarith

/-- Uniform local energy bound: for any `s ≥ 1` and `Hmax ≥ 0`, there exists `C_loc > 0`
    such that for every `R ≥ 40`, `x`, `h` with `|h| ≤ Hmax` on `closedBall x R`, and
    every smooth local minimizer `U`, `∫_{B_{R - 10}(x)} dens s U ≤ C_loc * R ^ 2`! -/
theorem local_energy_quadratic_bound {s Hmax : ℝ} (hs : 1 ≤ s) (hH : 0 ≤ Hmax) :
    ∃ C_loc : ℝ, 0 < C_loc ∧
      ∀ (R : ℝ), 40 ≤ R → ∀ (x : ℂ) (h : ℂ → ℝ),
      ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) h →
      (∀ z : ℂ, dist z x ≤ R → |h z| ≤ Hmax) →
      ∀ (U : Field), okS U → localMin s h U →
      (∫ z in Metric.ball x (R - 10), dens s U z) ≤ C_loc * R ^ 2 := by
  obtain ⟨C₁, hC₁, hcac⟩ := localMin_caccioppoli_grad_B
  obtain ⟨Mst, hMst1, hMst⟩ := exists_smoothStep_deriv_bound
  let M_B : ℝ := 1088 * C₁ * s + 8 * Real.pi * Hmax ^ 2
  let C_main : ℝ := (1024 * Mst ^ 2 + 288) * 2 * ((2 * M_B + 5) + 8 * C₁ * s + 2 * Real.pi * 36) +
    256 * Real.pi * s * 2 + Real.pi * s / 2
  let C_unit : ℝ := 4 * C_main + 12 * Real.pi * Hmax ^ 2 + 1
  have hCu_pos : 0 < C_unit := by dsimp [C_unit, C_main, M_B]; positivity
  refine ⟨9 * C_unit, by positivity, fun R hR x h hh hHbd U hok hmin => ?_⟩
  have hunit_bd : ∀ y : ℂ, dist y x ≤ R - 2 → (∫ z in Metric.ball y 1, dens s U z) ≤ C_unit :=
    fun y hy => rg_unit_ball_bound hs hH hC₁ hMst1 hMst hcac hR hh hHbd hok hmin hy
  -- Step 3: Cover `B_{R - 10}(x)` by `(2 * ⌈R⌉ + 1)^2 ≤ 9 * R^2` unit-ball grid squares!
  let N : ℕ := ⌈R⌉₊
  have hNR : R ≤ (N : ℝ) := Nat.le_ceil R
  have hN_lt : (N : ℝ) < R + 1 := Nat.ceil_lt_add_one (by linarith)
  let G : Finset (ℤ × ℤ) := (Finset.Icc (-(N : ℤ)) N).product (Finset.Icc (-(N : ℤ)) N)
  let G_act : Finset (ℤ × ℤ) := G.filter fun p => dist (x + ⟨(p.1 : ℝ) + 1 / 2, (p.2 : ℝ) + 1 / 2⟩) x ≤ R - 2
  have hcover : Metric.ball x (R - 10) ⊆ ⋃ p ∈ G_act, Metric.ball (x + ⟨(p.1 : ℝ) + 1 / 2, (p.2 : ℝ) + 1 / 2⟩) 1 := by
    intro z hz
    have hd : dist z x < R - 10 := Metric.mem_ball.mp hz
    let i : ℤ := ⌊z.re - x.re⌋
    let j : ℤ := ⌊z.im - x.im⌋
    have hi_le : (i : ℝ) ≤ z.re - x.re ∧ z.re - x.re < (i : ℝ) + 1 := ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
    have hj_le : (j : ℝ) ≤ z.im - x.im ∧ z.im - x.im < (j : ℝ) + 1 := ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
    have hz_re : |z.re - x.re| < R - 10 := (Complex.abs_re_le_norm (z - x)).trans_lt (by simpa [dist_eq_norm] using hd)
    have hz_im : |z.im - x.im| < R - 10 := (Complex.abs_im_le_norm (z - x)).trans_lt (by simpa [dist_eq_norm] using hd)
    have hp_G : (i, j) ∈ G := by
      refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
      · exact_mod_cast (by linarith [(abs_lt.mp hz_re).1] : -(N : ℝ) ≤ (i : ℝ))
      · exact_mod_cast (by linarith [(abs_lt.mp hz_re).2] : (i : ℝ) ≤ (N : ℝ))
      · exact_mod_cast (by linarith [(abs_lt.mp hz_im).1] : -(N : ℝ) ≤ (j : ℝ))
      · exact_mod_cast (by linarith [(abs_lt.mp hz_im).2] : (j : ℝ) ≤ (N : ℝ))
    have hdz : dist z (x + ⟨(i : ℝ) + 1 / 2, (j : ℝ) + 1 / 2⟩) < 1 := by
      rw [dist_eq_norm]
      have hsq : ‖z - (x + ⟨(i : ℝ) + 1 / 2, (j : ℝ) + 1 / 2⟩)‖ ^ 2 < 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.add_re, Complex.sub_im, Complex.add_im]
        nlinarith [hi_le.1, hi_le.2, hj_le.1, hj_le.2]
      nlinarith [norm_nonneg (z - (x + ⟨(i : ℝ) + 1 / 2, (j : ℝ) + 1 / 2⟩))]
    have hp_act : (i, j) ∈ G_act := Finset.mem_filter.mpr ⟨hp_G, by
      have := dist_triangle (x + ⟨(i : ℝ) + 1 / 2, (j : ℝ) + 1 / 2⟩) z x
      rw [dist_comm z _] at hdz; linarith⟩
    exact Set.mem_biUnion hp_act (Metric.mem_ball.mpr hdz)
  have hcard : (G_act.card : ℝ) ≤ 9 * R ^ 2 := by
    have h1 : G_act.card ≤ G.card := Finset.card_filter_le _ _
    have h2 : G.card = (2 * N + 1) ^ 2 := by
      dsimp [G]; rw [Finset.card_product, Int.card_Icc]
      have : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
      rw [this, sq]
    have h3 : (2 * (N : ℝ) + 1) ≤ 3 * R := by linarith
    have h4 : (G_act.card : ℝ) ≤ (2 * (N : ℝ) + 1) ^ 2 := by exact_mod_cast (h1.trans_eq h2)
    nlinarith only [h4, h3, hNR, hR, Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) G_act.card]
  have hsum_le : (∫ z in Metric.ball x (R - 10), dens s U z) ≤
      ∑ p ∈ G_act, ∫ z in Metric.ball (x + ⟨(p.1 : ℝ) + 1 / 2, (p.2 : ℝ) + 1 / 2⟩) 1, dens s U z := by
    have h_union : ∀ S : Finset (ℤ × ℤ), S ⊆ G_act →
        (∫ z in ⋃ p ∈ S, Metric.ball (x + ⟨(p.1 : ℝ) + 1 / 2, (p.2 : ℝ) + 1 / 2⟩) 1, dens s U z) ≤
        ∑ p ∈ S, ∫ z in Metric.ball (x + ⟨(p.1 : ℝ) + 1 / 2, (p.2 : ℝ) + 1 / 2⟩) 1, dens s U z := by
      intro S hS_sub
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a T ha ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
        have hT_sub : T ⊆ G_act := (Finset.subset_insert a T).trans hS_sub
        have hi1 := int_on_ball (dens_cont (s := s) hok) (x + ⟨(a.1 : ℝ) + 1 / 2, (a.2 : ℝ) + 1 / 2⟩) 1
        have hi2 : IntegrableOn (dens s U) (⋃ p ∈ T, Metric.ball (x + ⟨(p.1 : ℝ) + 1 / 2, (p.2 : ℝ) + 1 / 2⟩) 1) := by
          have hsub : (⋃ p ∈ T, Metric.ball (x + ⟨(p.1 : ℝ) + 1 / 2, (p.2 : ℝ) + 1 / 2⟩) 1) ⊆ Metric.ball x R := by
            intro z hz; rcases Set.mem_iUnion₂.mp hz with ⟨p, hp, hzp⟩
            have h1 : dist z (x + ⟨(p.1 : ℝ) + 1 / 2, (p.2 : ℝ) + 1 / 2⟩) < 1 := Metric.mem_ball.mp hzp
            have h2 : dist (x + ⟨(p.1 : ℝ) + 1 / 2, (p.2 : ℝ) + 1 / 2⟩) x ≤ R - 2 := (Finset.mem_filter.mp (hT_sub hp)).2
            rw [Metric.mem_ball]; linarith only [h1, h2, dist_triangle z (x + ⟨(p.1 : ℝ) + 1 / 2, (p.2 : ℝ) + 1 / 2⟩) x]
          exact (int_on_ball (dens_cont (s := s) hok) x R).mono_set hsub
        have hnn : ∀ z, 0 ≤ dens s U z := dens_nonneg (by linarith only [hs]) U
        have hun : (∫ z in Metric.ball (x + ⟨(a.1 : ℝ) + 1 / 2, (a.2 : ℝ) + 1 / 2⟩) 1 ∪
              ⋃ p ∈ T, Metric.ball (x + ⟨(p.1 : ℝ) + 1 / 2, (p.2 : ℝ) + 1 / 2⟩) 1, dens s U z) ≤
            (∫ z in Metric.ball (x + ⟨(a.1 : ℝ) + 1 / 2, (a.2 : ℝ) + 1 / 2⟩) 1, dens s U z) +
            (∫ z in ⋃ p ∈ T, Metric.ball (x + ⟨(p.1 : ℝ) + 1 / 2, (p.2 : ℝ) + 1 / 2⟩) 1, dens s U z) := by
          have hd := setIntegral_union (f := dens s U)
            disjoint_sdiff_self_right
            ((Finset.measurableSet_biUnion T fun p _ => measurableSet_ball).diff measurableSet_ball)
            hi1 (hi2.mono_set sdiff_subset)
          rw [Set.union_sdiff_self] at hd; rw [hd]
          exact add_le_add le_rfl (setIntegral_mono_set hi2 (ae_of_all _ hnn) (Eventually.of_forall sdiff_subset))
        linarith only [hun, ih hT_sub]
    have hi_u : IntegrableOn (dens s U) (⋃ p ∈ G_act, Metric.ball (x + ⟨(p.1 : ℝ) + 1 / 2, (p.2 : ℝ) + 1 / 2⟩) 1) := by
      have hsub : (⋃ p ∈ G_act, Metric.ball (x + ⟨(p.1 : ℝ) + 1 / 2, (p.2 : ℝ) + 1 / 2⟩) 1) ⊆ Metric.ball x R := by
        intro z hz; rcases Set.mem_iUnion₂.mp hz with ⟨p, hp, hzp⟩
        have h1 : dist z (x + ⟨(p.1 : ℝ) + 1 / 2, (p.2 : ℝ) + 1 / 2⟩) < 1 := Metric.mem_ball.mp hzp
        have h2 : dist (x + ⟨(p.1 : ℝ) + 1 / 2, (p.2 : ℝ) + 1 / 2⟩) x ≤ R - 2 := (Finset.mem_filter.mp hp).2
        rw [Metric.mem_ball]; linarith only [h1, h2, dist_triangle z (x + ⟨(p.1 : ℝ) + 1 / 2, (p.2 : ℝ) + 1 / 2⟩) x]
      exact (int_on_ball (dens_cont (s := s) hok) x R).mono_set hsub
    exact (setIntegral_mono_set hi_u (ae_of_all _ fun z => dens_nonneg (by linarith only [hs]) U z) (Eventually.of_forall hcover)).trans (h_union G_act Subset.rfl)
  calc (∫ z in Metric.ball x (R - 10), dens s U z)
      ≤ ∑ p ∈ G_act, ∫ z in Metric.ball (x + ⟨(p.1 : ℝ) + 1 / 2, (p.2 : ℝ) + 1 / 2⟩) 1, dens s U z := hsum_le
    _ ≤ ∑ _p ∈ G_act, C_unit := Finset.sum_le_sum fun p hp => hunit_bd _ (Finset.mem_filter.mp hp).2
    _ = (G_act.card : ℝ) * C_unit := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (9 * R ^ 2) * C_unit := mul_le_mul_of_nonneg_right hcard hCu_pos.le
    _ = 9 * C_unit * R ^ 2 := by ring

end GeoSlowDecay

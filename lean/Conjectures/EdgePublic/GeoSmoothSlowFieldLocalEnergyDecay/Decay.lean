import Conjectures.EdgePublic.GeoSmoothSlowFieldLocalEnergyDecay.Collar

noncomputable section
namespace GeoSlowDecay

open MeasureTheory Set Filter Topology Real Complex
open scoped BigOperators Classical

/-! ### `DV3` step inequality and discrete exponential induction -/

/-- Exact pointwise bound `|Ω(U)| ≤ 2 * dens s U` where `Ω(U) = B(1 - |P|^2) + 2 Im(conj X Y)`. -/
lemma omega_abs_le_two_dens {s : ℝ} (hs : 1 ≤ s) {U : Field} (hok : okS U) (z : ℂ) :
    |magB U z * (1 - ‖U.1 z‖ ^ 2) + 2 * (starRingEnd ℂ (covX U z) * covY U z).im| ≤ 2 * dens s U z := by
  have h1 := bogomolny_pointwise hs U z
  have h2 := bogomolny_pointwise hs (conjField U) z
  rw [conjField_dens s hok z] at h2
  obtain ⟨cx, cy⟩ := conjField_cov (hok.1.differentiable smTop_ne_zero) z
  have hB := conjField_magB (hok.2.1.differentiable smTop_ne_zero) (hok.2.2.differentiable smTop_ne_zero) z
  rw [cx, cy, hB] at h2
  have him : (starRingEnd ℂ (starRingEnd ℂ (covX U z)) * starRingEnd ℂ (covY U z)).im =
      -(starRingEnd ℂ (covX U z) * covY U z).im := by
    simp only [RingHomCompTriple.comp_apply, RingHom.id_apply, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  rw [him] at h2; dsimp [conjField] at h2; rw [Complex.norm_conj] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Pointwise current bound `|j_x|^2 + |j_y|^2 ≤ 34 * dens s U` whenever `‖U.1 z‖^2 ≤ 17`. -/
lemma current_sq_le_dens {s : ℝ} (hs : 1 ≤ s) {U : Field} {z : ℂ} (hbd : ‖U.1 z‖ ^ 2 ≤ 17) :
    (starRingEnd ℂ (U.1 z) * covX U z).im ^ 2 + (starRingEnd ℂ (U.1 z) * covY U z).im ^ 2 ≤
      34 * dens s U z := by
  have h1 : (starRingEnd ℂ (U.1 z) * covX U z).im ^ 2 ≤ ‖U.1 z‖ ^ 2 * ‖covX U z‖ ^ 2 := by
    have hcs := (Complex.abs_im_le_norm (starRingEnd ℂ (U.1 z) * covX U z)).trans (by rw [norm_mul, Complex.norm_conj])
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hcs 2
    rwa [sq_abs, mul_pow] at hsq
  have h2 : (starRingEnd ℂ (U.1 z) * covY U z).im ^ 2 ≤ ‖U.1 z‖ ^ 2 * ‖covY U z‖ ^ 2 := by
    have hcs := (Complex.abs_im_le_norm (starRingEnd ℂ (U.1 z) * covY U z)).trans (by rw [norm_mul, Complex.norm_conj])
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hcs 2
    rwa [sq_abs, mul_pow] at hsq
  unfold dens
  nlinarith only [h1, h2, hbd, sq_nonneg (magB U z), sq_nonneg (1 - ‖U.1 z‖ ^ 2), sq_nonneg ‖covX U z‖, sq_nonneg ‖covY U z‖, hs]

/-- Gauge invariance of the superconducting current `j = Im(conj P * D P)`. -/
lemma gauge_current_eq {U V : Field} {g : ℂ → ℂ} {S : Set ℂ} (hS : IsOpen S)
    (hU1 : DifferentiableOn ℝ U.1 S) (hg : DifferentiableOn ℝ g S)
    (hunit : ∀ w ∈ S, ‖g w‖ = 1)
    (hV1 : ∀ w ∈ S, V.1 w = g w * U.1 w)
    (hVA1 : ∀ w ∈ S, V.2.1 w = U.2.1 w + (starRingEnd ℂ (g w) * deriv (fun a : ℝ => g (w + (a : ℂ))) 0).im)
    (hVA2 : ∀ w ∈ S, V.2.2 w = U.2.2 w + (starRingEnd ℂ (g w) * deriv (fun a : ℝ => g (w + Complex.I * (a : ℂ))) 0).im)
    {w : ℂ} (hw : w ∈ S) :
    (starRingEnd ℂ (V.1 w) * covX V w).im = (starRingEnd ℂ (U.1 w) * covX U w).im ∧
    (starRingEnd ℂ (V.1 w) * covY V w).im = (starRingEnd ℂ (U.1 w) * covY U w).im := by
  obtain ⟨cx, cy⟩ := gauge_cov_eq hS hU1 hg hunit hV1 hVA1 hVA2 hw
  have hgg : starRingEnd ℂ (g w) * g w = 1 := by rw [mul_comm, Complex.mul_conj', hunit w hw]; simp
  rw [hV1 w hw, cx, cy, map_mul]
  exact ⟨by rw [show starRingEnd ℂ (g w) * starRingEnd ℂ (U.1 w) * (g w * covX U w) =
                (starRingEnd ℂ (g w) * g w) * (starRingEnd ℂ (U.1 w) * covX U w) by ring, hgg, one_mul],
         by rw [show starRingEnd ℂ (g w) * starRingEnd ℂ (U.1 w) * (g w * covY U w) =
                (starRingEnd ℂ (g w) * g w) * (starRingEnd ℂ (U.1 w) * covY U w) by ring, hgg, one_mul]⟩

/-- Elementary finite-sum bound: `∑_{j=0}^{K-1} (1 - a)^j (3 + j)^2 ≤ 68 / a^3` for `a ∈ (0, 1)`. -/
lemma geom_quad_sum_le {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (K : ℕ) :
    (∑ j ∈ Finset.range K, (1 - a) ^ j * (3 + (j : ℝ)) ^ 2) ≤ 68 / a ^ 3 := by
  have hterm : ∀ j : ℕ, (1 - a) ^ j * (3 + (j : ℝ)) ^ 2 ≤ (34 / a ^ 2) * (1 - a / 2) ^ j := fun j => by
    have h1 : 1 - a ≤ (1 - a / 2) * Real.exp (-a / 2) := by
      have hexp : 1 - a / 2 ≤ Real.exp (-a / 2) := by linarith only [Real.add_one_le_exp (-a / 2)]
      nlinarith only [hexp, ha0, ha1, sq_nonneg a]
    have hpow : (1 - a) ^ j ≤ (1 - a / 2) ^ j * Real.exp (-(a * (j : ℝ) / 2)) := by
      calc (1 - a) ^ j ≤ ((1 - a / 2) * Real.exp (-a / 2)) ^ j :=
              pow_le_pow_left₀ (by linarith) h1 j
        _ = (1 - a / 2) ^ j * (Real.exp (-a / 2)) ^ j := mul_pow _ _ j
        _ = (1 - a / 2) ^ j * Real.exp (-(a * (j : ℝ) / 2)) := by
              rw [← Real.exp_nat_mul]; congr 2; ring
    have hquad_exp : (a * (j : ℝ) / 2) ^ 2 ≤ 2 * Real.exp (a * (j : ℝ) / 2) := by
      have h := Real.sum_le_exp_of_nonneg (show 0 ≤ a * (j : ℝ) / 2 by positivity) 3
      simp [Finset.sum_range_succ, Nat.factorial] at h
      have hnn : 0 ≤ a * (j : ℝ) / 2 := by positivity
      linarith only [h, hnn]
    have hj_bd : (j : ℝ) ^ 2 * Real.exp (-(a * (j : ℝ) / 2)) ≤ 8 / a ^ 2 := by
      rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos ha0)]
      nlinarith only [hquad_exp]
    have h3j : (3 + (j : ℝ)) ^ 2 ≤ 18 + 2 * (j : ℝ) ^ 2 := by nlinarith only [sq_nonneg ((j : ℝ) - 3)]
    have hexp_le1 : Real.exp (-(a * (j : ℝ) / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [ha0, Nat.cast_nonneg (α := ℝ) j])
    have hsq_bd : (3 + (j : ℝ)) ^ 2 * Real.exp (-(a * (j : ℝ) / 2)) ≤ 34 / a ^ 2 := by
      have h18 : 18 ≤ 18 / a ^ 2 := (le_div_iff₀ (sq_pos_of_pos ha0)).mpr (by nlinarith only [ha0, ha1])
      calc (3 + (j : ℝ)) ^ 2 * Real.exp (-(a * (j : ℝ) / 2))
          ≤ (18 + 2 * (j : ℝ) ^ 2) * Real.exp (-(a * (j : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_right h3j (Real.exp_pos _).le
        _ = 18 * Real.exp (-(a * (j : ℝ) / 2)) + 2 * ((j : ℝ) ^ 2 * Real.exp (-(a * (j : ℝ) / 2))) := by ring
        _ ≤ 18 * 1 + 2 * (8 / a ^ 2) := add_le_add (mul_le_mul_of_nonneg_left hexp_le1 (by norm_num))
              (mul_le_mul_of_nonneg_left hj_bd (by norm_num))
        _ = 18 + 16 / a ^ 2 := by ring
        _ ≤ 18 / a ^ 2 + 16 / a ^ 2 := by linarith only [h18]
        _ = 34 / a ^ 2 := by ring
    calc (1 - a) ^ j * (3 + (j : ℝ)) ^ 2
        ≤ (1 - a / 2) ^ j * Real.exp (-(a * (j : ℝ) / 2)) * (3 + (j : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
      _ = (1 - a / 2) ^ j * ((3 + (j : ℝ)) ^ 2 * Real.exp (-(a * (j : ℝ) / 2))) := by ring
      _ ≤ (1 - a / 2) ^ j * (34 / a ^ 2) :=
            mul_le_mul_of_nonneg_left hsq_bd (pow_nonneg (by linarith) j)
      _ = (34 / a ^ 2) * (1 - a / 2) ^ j := by ring
  have hgeom : (∑ j ∈ Finset.range K, (1 - a / 2) ^ j) ≤ 2 / a := by
    have hsum := geom_sum_eq (show (1 - a / 2 : ℝ) ≠ 1 by linarith only [ha0]) K
    rw [hsum, show (1 - a / 2) - 1 = -(a / 2) by ring, div_neg,
      show -(((1 - a / 2) ^ K - 1) / (a / 2)) = (1 - (1 - a / 2) ^ K) / (a / 2) by ring]
    have hnum : 1 - (1 - a / 2) ^ K ≤ 1 := by
      linarith only [pow_nonneg (show 0 ≤ 1 - a / 2 by linarith only [ha1]) K]
    exact (div_le_div_of_nonneg_right hnum (by linarith only [ha0])).trans_eq (by field_simp [ha0.ne'])
  calc (∑ j ∈ Finset.range K, (1 - a) ^ j * (3 + (j : ℝ)) ^ 2)
      ≤ ∑ j ∈ Finset.range K, (34 / a ^ 2) * (1 - a / 2) ^ j := Finset.sum_le_sum fun j _ => hterm j
    _ = (34 / a ^ 2) * ∑ j ∈ Finset.range K, (1 - a / 2) ^ j := (Finset.mul_sum _ _ _).symm
    _ ≤ (34 / a ^ 2) * (2 / a) := mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = 68 / a ^ 3 := by ring

/-- Discrete induction from `F (2 + K)` down to `F 2`. -/
lemma decay_induction {F : ℕ → ℝ} {a B : ℝ} {K : ℕ} (ha0 : 0 < a) (ha1 : a < 1) (hB : 0 ≤ B)
    (hstep : ∀ j : ℕ, j < K → F (2 + j) ≤ (1 - a) * F (2 + j + 1) + B * (3 + (j : ℝ)) ^ 2) :
    F 2 ≤ (1 - a) ^ K * F (2 + K) + B * (68 / a ^ 3) := by
  have hind : ∀ k : ℕ, k ≤ K →
      F 2 ≤ (1 - a) ^ k * F (2 + k) + B * ∑ j ∈ Finset.range k, (1 - a) ^ j * (3 + (j : ℝ)) ^ 2 := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_le : k ≤ K := Nat.le_of_succ_le hk
      have h1 := ih hk_le
      have h2 := hstep k (Nat.lt_of_succ_le hk)
      rw [Finset.sum_range_succ, mul_add]
      have hmul : (1 - a) ^ k * F (2 + k) ≤ (1 - a) ^ k * ((1 - a) * F (2 + k + 1) + B * (3 + (k : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (pow_nonneg (by linarith) k)
      have heq : (1 - a) ^ k * ((1 - a) * F (2 + k + 1)) = (1 - a) ^ (k + 1) * F (2 + (k + 1)) := by
        rw [pow_succ, show 2 + k + 1 = 2 + (k + 1) by omega]; ring
      linarith only [h1, hmul, heq]
  have hK := hind K le_rfl
  exact hK.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (geom_quad_sum_le ha0 ha1 K) hB))

/-- Green/Stokes identity for the magnetic-energy difference term `∫_{B_ρ} (h - h₀) (B_U - B_V)`. -/
private lemma dv3_stokes_identity {x : ℂ} {h : ℂ → ℝ} {h₀ ρ ρ1 : ℝ} {U V : Field}
    (hh : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) h)
    (hok : okS U) (hokV : okS V) (hρ_pos : 0 < ρ) (hρ_lt : ρ < ρ1)
    (hinv_B : ∀ w : ℂ, ρ < dist w x → magB V w = magB U w)
    (hinv_j : ∀ w : ℂ, ρ < dist w x →
        (starRingEnd ℂ (V.1 w) * covX V w).im = (starRingEnd ℂ (U.1 w) * covX U w).im ∧
        (starRingEnd ℂ (V.1 w) * covY V w).im = (starRingEnd ℂ (U.1 w) * covY U w).im) :
    let w : ℂ → ℝ := fun z => h z - h₀
    (∫ z in Metric.ball x ρ, w z * (magB U z - magB V z)) =
      (∫ z in Metric.ball x ρ1, w z * ((magB U z * (1 - ‖U.1 z‖ ^ 2) + 2 * (starRingEnd ℂ (covX U z) * covY U z).im) -
        (magB V z * (1 - ‖V.1 z‖ ^ 2) + 2 * (starRingEnd ℂ (covX V z) * covY V z).im))) +
      (∫ z in Metric.ball x ρ1,
        (dx w z * ((starRingEnd ℂ (U.1 z) * covY U z).im - (starRingEnd ℂ (V.1 z) * covY V z).im) -
         dy w z * ((starRingEnd ℂ (U.1 z) * covX U z).im - (starRingEnd ℂ (V.1 z) * covX V z).im))) := by
  intro w
  have hw_cd : ContDiff ℝ 2 w := (hh.sub contDiff_const).of_le two_le_smTop
  have heq_ρ1 : (∫ z in Metric.ball x ρ, w z * (magB U z - magB V z)) =
      ∫ z in Metric.ball x ρ1, w z * (magB U z - magB V z) := by
    have h1 := setIntegral_union (f := fun z => w z * (magB U z - magB V z))
      disjoint_sdiff_self_right (measurableSet_ball.diff measurableSet_ball)
      (int_on_ball ((hh.continuous.sub continuous_const).mul ((magB_cont hok).sub (magB_cont hokV))) x ρ)
      ((int_on_ball ((hh.continuous.sub continuous_const).mul ((magB_cont hok).sub (magB_cont hokV))) x ρ1).mono_set sdiff_subset)
    rw [union_sdiff_cancel (Metric.ball_subset_ball hρ_lt.le)] at h1
    rw [h1]
    have h0 : (∫ z in Metric.ball x ρ1 \ Metric.ball x ρ, w z * (magB U z - magB V z)) = 0 := by
      have hs0 : volume (Metric.sphere x ρ) = 0 := MeasureTheory.Measure.addHaar_sphere volume x ρ
      have hcongr : (∫ z in Metric.ball x ρ1 \ Metric.ball x ρ, w z * (magB U z - magB V z)) =
          ∫ _z in Metric.ball x ρ1 \ Metric.ball x ρ, (0 : ℝ) :=
        setIntegral_congr_ae (measurableSet_ball.diff measurableSet_ball) (by
          filter_upwards [compl_mem_ae_iff.mpr hs0] with z hz ⟨_, hnot⟩
          have hgt : ρ < dist z x := lt_of_le_of_ne (by simpa [Metric.mem_ball, not_lt] using hnot)
            (fun he => hz (by rw [Metric.mem_sphere]; exact he.symm))
          rw [hinv_B z hgt, sub_self, mul_zero])
      rw [hcongr, integral_zero]
    linarith only [h0]
  rw [heq_ρ1]
  let djx : ℂ → ℝ := fun z => (starRingEnd ℂ (U.1 z) * covX U z).im - (starRingEnd ℂ (V.1 z) * covX V z).im
  let djy : ℂ → ℝ := fun z => (starRingEnd ℂ (U.1 z) * covY U z).im - (starRingEnd ℂ (V.1 z) * covY V z).im
  have hj_cd : ContDiff ℝ 2 djx ∧ ContDiff ℝ 2 djy :=
    ⟨(((Complex.imCLM.contDiff.of_le le_top).comp (((Complex.conjCLE.toContinuousLinearMap.contDiff.of_le le_top).comp hok.1).mul (covX_cd hok))).sub
      ((Complex.imCLM.contDiff.of_le le_top).comp (((Complex.conjCLE.toContinuousLinearMap.contDiff.of_le le_top).comp hokV.1).mul (covX_cd hokV)))).of_le two_le_smTop,
      (((Complex.imCLM.contDiff.of_le le_top).comp (((Complex.conjCLE.toContinuousLinearMap.contDiff.of_le le_top).comp hok.1).mul (covY_cd hok))).sub
      ((Complex.imCLM.contDiff.of_le le_top).comp (((Complex.conjCLE.toContinuousLinearMap.contDiff.of_le le_top).comp hokV.1).mul (covY_cd hokV)))).of_le two_le_smTop⟩
  have hgreen : (∫ z in Metric.ball x ρ1, (dx (fun v => w v * djy v) z - dy (fun v => w v * djx v) z)) = 0 := by
    rw [green_disc_center (hw_cd.mul hj_cd.1) (hw_cd.mul hj_cd.2) x (by linarith only [hρ_pos, hρ_lt])]
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun θ _ => by
      have hgt : ρ < dist (x + (ρ1 : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) x := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by linarith only [hρ_pos, hρ_lt]), mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hρ_lt
      obtain ⟨hx, hy⟩ := hinv_j _ hgt
      dsimp only [djx, djy]; rw [hx, hy]; ring, intervalIntegral.integral_zero]
  have hprod : ∀ z : ℂ, dx (fun v => w v * djy v) z - dy (fun v => w v * djx v) z =
      w z * (dx djy z - dy djx z) + (dx w z * djy z - dy w z * djx z) := fun z => by
    have hwd := hw_cd.differentiable (by norm_num)
    have hxd := hj_cd.1.differentiable (by norm_num)
    have hyd := hj_cd.2.differentiable (by norm_num)
    have h1 : HasDerivAt (fun a : ℝ => w (z + (a : ℂ)) * djy (z + (a : ℂ)))
        (dx w z * djy z + w z * dx djy z) 0 := by
      have ha : HasDerivAt (fun a : ℝ => w (z + (a : ℂ))) (dx w z) 0 := by
        have h := hasDerivAt_line hwd z (1 : ℂ); simp only [one_mul] at h
        unfold dx; rwa [h.deriv]
      have hb : HasDerivAt (fun a : ℝ => djy (z + (a : ℂ))) (dx djy z) 0 := by
        have h := hasDerivAt_line hyd z (1 : ℂ); simp only [one_mul] at h
        unfold dx; rwa [h.deriv]
      have hm := ha.mul hb
      rw [show (fun a : ℝ => w (z + (a : ℂ)) * djy (z + (a : ℂ))) =
        (fun a : ℝ => w (z + (a : ℂ))) * (fun a : ℝ => djy (z + (a : ℂ))) from rfl]
      simpa only [Complex.ofReal_zero, add_zero] using hm
    have h2 : HasDerivAt (fun a : ℝ => w (z + Complex.I * (a : ℂ)) * djx (z + Complex.I * (a : ℂ)))
        (dy w z * djx z + w z * dy djx z) 0 := by
      have ha : HasDerivAt (fun a : ℝ => w (z + Complex.I * (a : ℂ))) (dy w z) 0 := by
        have h := hasDerivAt_line hwd z Complex.I
        unfold dy; rwa [h.deriv]
      have hb : HasDerivAt (fun a : ℝ => djx (z + Complex.I * (a : ℂ))) (dy djx z) 0 := by
        have h := hasDerivAt_line hxd z Complex.I
        unfold dy; rwa [h.deriv]
      have hm := ha.mul hb
      rw [show (fun a : ℝ => w (z + Complex.I * (a : ℂ)) * djx (z + Complex.I * (a : ℂ))) =
        (fun a : ℝ => w (z + Complex.I * (a : ℂ))) * (fun a : ℝ => djx (z + Complex.I * (a : ℂ))) from rfl]
      simpa only [Complex.ofReal_zero, mul_zero, add_zero] using hm
    change deriv (fun a : ℝ => w (z + (a : ℂ)) * djy (z + (a : ℂ))) 0 -
      deriv (fun a : ℝ => w (z + Complex.I * (a : ℂ)) * djx (z + Complex.I * (a : ℂ))) 0 = _
    rw [h1.deriv, h2.deriv]; ring
  have hcurl_diff : ∀ z : ℂ, (magB U z - magB V z) =
      ((magB U z * (1 - ‖U.1 z‖ ^ 2) + 2 * (starRingEnd ℂ (covX U z) * covY U z).im) -
       (magB V z * (1 - ‖V.1 z‖ ^ 2) + 2 * (starRingEnd ℂ (covX V z) * covY V z).im)) -
      (dx djy z - dy djx z) := fun z => by
    have hU := curl_smooth_U hok z
    have hV := curl_smooth_U hokV z
    dsimp only at hU hV
    have hadd_dx : ∀ (f1 f2 : ℂ → ℝ), Differentiable ℝ f1 → Differentiable ℝ f2 →
        dx (fun v => f1 v + f2 v) z = dx f1 z + dx f2 z := fun f1 f2 hf1 hf2 => by
      unfold dx
      have h1 := hasDerivAt_line hf1 z (1 : ℂ); have h2 := hasDerivAt_line hf2 z (1 : ℂ)
      simp only [one_mul] at h1 h2
      rw [show (fun t : ℝ => f1 (z + (t : ℂ)) + f2 (z + (t : ℂ))) =
        (fun t : ℝ => f1 (z + (t : ℂ))) + (fun t : ℝ => f2 (z + (t : ℂ))) from rfl,
        (h1.add h2).deriv, h1.deriv, h2.deriv]
    have hsub_dx : ∀ (f1 f2 : ℂ → ℝ), Differentiable ℝ f1 → Differentiable ℝ f2 →
        dx (fun v => f1 v - f2 v) z = dx f1 z - dx f2 z := fun f1 f2 hf1 hf2 => by
      unfold dx
      have h1 := hasDerivAt_line hf1 z (1 : ℂ); have h2 := hasDerivAt_line hf2 z (1 : ℂ)
      simp only [one_mul] at h1 h2
      rw [show (fun t : ℝ => f1 (z + (t : ℂ)) - f2 (z + (t : ℂ))) =
        (fun t : ℝ => f1 (z + (t : ℂ))) - (fun t : ℝ => f2 (z + (t : ℂ))) from rfl,
        (h1.sub h2).deriv, h1.deriv, h2.deriv]
    have hadd_dy : ∀ (f1 f2 : ℂ → ℝ), Differentiable ℝ f1 → Differentiable ℝ f2 →
        dy (fun v => f1 v + f2 v) z = dy f1 z + dy f2 z := fun f1 f2 hf1 hf2 => by
      unfold dy
      have h1 := hasDerivAt_line hf1 z Complex.I; have h2 := hasDerivAt_line hf2 z Complex.I
      rw [show (fun t : ℝ => f1 (z + Complex.I * (t : ℂ)) + f2 (z + Complex.I * (t : ℂ))) =
        (fun t : ℝ => f1 (z + Complex.I * (t : ℂ))) + (fun t : ℝ => f2 (z + Complex.I * (t : ℂ))) from rfl,
        (h1.add h2).deriv, h1.deriv, h2.deriv]
    have hsub_dy : ∀ (f1 f2 : ℂ → ℝ), Differentiable ℝ f1 → Differentiable ℝ f2 →
        dy (fun v => f1 v - f2 v) z = dy f1 z - dy f2 z := fun f1 f2 hf1 hf2 => by
      unfold dy
      have h1 := hasDerivAt_line hf1 z Complex.I; have h2 := hasDerivAt_line hf2 z Complex.I
      rw [show (fun t : ℝ => f1 (z + Complex.I * (t : ℂ)) - f2 (z + Complex.I * (t : ℂ))) =
        (fun t : ℝ => f1 (z + Complex.I * (t : ℂ))) - (fun t : ℝ => f2 (z + Complex.I * (t : ℂ))) from rfl,
        (h1.sub h2).deriv, h1.deriv, h2.deriv]
    have hju_x : Differentiable ℝ (fun v => (starRingEnd ℂ (U.1 v) * covX U v).im) :=
      Complex.imCLM.differentiable.comp ((Complex.conjCLE.toContinuousLinearMap.differentiable.comp (hok.1.differentiable smTop_ne_zero)).mul ((covX_cd hok).differentiable smTop_ne_zero))
    have hju_y : Differentiable ℝ (fun v => (starRingEnd ℂ (U.1 v) * covY U v).im) :=
      Complex.imCLM.differentiable.comp ((Complex.conjCLE.toContinuousLinearMap.differentiable.comp (hok.1.differentiable smTop_ne_zero)).mul ((covY_cd hok).differentiable smTop_ne_zero))
    have hjv_x : Differentiable ℝ (fun v => (starRingEnd ℂ (V.1 v) * covX V v).im) :=
      Complex.imCLM.differentiable.comp ((Complex.conjCLE.toContinuousLinearMap.differentiable.comp (hokV.1.differentiable smTop_ne_zero)).mul ((covX_cd hokV).differentiable smTop_ne_zero))
    have hjv_y : Differentiable ℝ (fun v => (starRingEnd ℂ (V.1 v) * covY V v).im) :=
      Complex.imCLM.differentiable.comp ((Complex.conjCLE.toContinuousLinearMap.differentiable.comp (hokV.1.differentiable smTop_ne_zero)).mul ((covY_cd hokV).differentiable smTop_ne_zero))
    rw [hadd_dx _ _ (hok.2.2.differentiable smTop_ne_zero) hju_y, hadd_dy _ _ (hok.2.1.differentiable smTop_ne_zero) hju_x] at hU
    rw [hadd_dx _ _ (hokV.2.2.differentiable smTop_ne_zero) hjv_y, hadd_dy _ _ (hokV.2.1.differentiable smTop_ne_zero) hjv_x] at hV
    dsimp [djx, djy]; rw [hsub_dx _ _ hju_y hjv_y, hsub_dy _ _ hju_x hjv_x]
    have hBU : dx U.2.2 z - dy U.2.1 z = magB U z := rfl
    have hBV : dx V.2.2 z - dy V.2.1 z = magB V z := rfl
    linarith only [hU, hV, hBU, hBV]
  simp_rw [hprod] at hgreen
  have hcd_Ω : Continuous (fun z => (magB U z * (1 - ‖U.1 z‖ ^ 2) + 2 * (starRingEnd ℂ (covX U z) * covY U z).im) -
      (magB V z * (1 - ‖V.1 z‖ ^ 2) + 2 * (starRingEnd ℂ (covX V z) * covY V z).im)) :=
    (((magB_cont hok).mul (continuous_const.sub (hok.1.continuous.norm.pow 2))).add
      (continuous_const.mul (Complex.continuous_im.comp ((Complex.continuous_conj.comp (covX_cont hok)).mul (covY_cont hok))))).sub
    (((magB_cont hokV).mul (continuous_const.sub (hokV.1.continuous.norm.pow 2))).add
      (continuous_const.mul (Complex.continuous_im.comp ((Complex.continuous_conj.comp (covX_cont hokV)).mul (covY_cont hokV)))))
  have hi_Ω : IntegrableOn (fun z => w z * ((magB U z * (1 - ‖U.1 z‖ ^ 2) + 2 * (starRingEnd ℂ (covX U z) * covY U z).im) -
      (magB V z * (1 - ‖V.1 z‖ ^ 2) + 2 * (starRingEnd ℂ (covX V z) * covY V z).im))) (Metric.ball x ρ1) volume :=
    int_on_ball (hw_cd.continuous.mul hcd_Ω) x ρ1
  have hi_curl : IntegrableOn (fun z => w z * (dx djy z - dy djx z)) (Metric.ball x ρ1) volume :=
    int_on_ball (hw_cd.continuous.mul ((continuous_dx2 hj_cd.2).sub (continuous_dy2 hj_cd.1))) x ρ1
  have hi_grad : IntegrableOn (fun z => dx w z * djy z - dy w z * djx z) (Metric.ball x ρ1) volume :=
    int_on_ball (((continuous_dx2 hw_cd).mul hj_cd.2.continuous).sub ((continuous_dy2 hw_cd).mul hj_cd.1.continuous)) x ρ1
  rw [integral_add (f := fun z => w z * (dx djy z - dy djx z))
    (g := fun z => dx w z * djy z - dy w z * djx z) hi_curl hi_grad] at hgreen
  have heq_sub : (∫ z in Metric.ball x ρ1, w z * (magB U z - magB V z)) =
      (∫ z in Metric.ball x ρ1, w z * ((magB U z * (1 - ‖U.1 z‖ ^ 2) + 2 * (starRingEnd ℂ (covX U z) * covY U z).im) -
        (magB V z * (1 - ‖V.1 z‖ ^ 2) + 2 * (starRingEnd ℂ (covX V z) * covY V z).im))) -
      (∫ z in Metric.ball x ρ1, w z * (dx djy z - dy djx z)) := by
    rw [← integral_sub
      (f := fun z => w z * ((magB U z * (1 - ‖U.1 z‖ ^ 2) + 2 * (starRingEnd ℂ (covX U z) * covY U z).im) -
        (magB V z * (1 - ‖V.1 z‖ ^ 2) + 2 * (starRingEnd ℂ (covX V z) * covY V z).im)))
      (g := fun z => w z * (dx djy z - dy djx z)) hi_Ω hi_curl]
    exact setIntegral_congr_fun measurableSet_ball fun z _ => by rw [hcurl_diff z]; ring
  linarith only [hgreen, heq_sub]

/-- Exact `DV3` step inequality: given a `ρ`-collar comparison witness family (for every `δ_c > 0`),
    conclude `F(t) ≤ (1 - c_s δ) F(t + 1) + C_s δ⁻¹ ε² (t + 1)²`! -/
lemma dv3_step_of_collar {s R δ ε h₀ : ℝ} {x : ℂ} {h : ℂ → ℝ} {U : Field}
    (hs : 1 ≤ s) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε0 : 0 ≤ ε)
    (hh : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) h)
    (hh₀ : |h₀| ≤ (1 - δ) * beta s)
    (hh_osc : ∀ z : ℂ, dist z x ≤ R → |h z - h₀| ≤ δ / 8)
    (hh_grad : ∀ z : ℂ, dist z x ≤ R → Real.sqrt (dx h z ^ 2 + dy h z ^ 2) ≤ ε)
    (hok : okS U) (hmin : localMin s h U)
    {t ρ C_col : ℝ} (ht4 : 4 ≤ t) (htR : t + 1 ≤ R) (hρ1 : t < ρ) (hρ2 : ρ < t + 1 / 2)
    (hC_col : 0 < C_col)
    (hJ_le : ∀ J : ℝ, J = 2 * ((∫ z in Metric.ball x (t + 1), dens s U z) - (∫ z in Metric.ball x t, dens s U z)) →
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
          (∫ z in Metric.ball x ρ, (magB U z - magB V z)) = 2 * Real.pi * (m : ℝ)) :
    (∫ z in Metric.ball x t, dens s U z) ≤
      (1 - (1 / (12 * C_col + 1)) * δ) * (∫ z in Metric.ball x (t + 1), dens s U z) +
      ((68 * Real.pi) / (6 * C_col)) * δ⁻¹ * ε ^ 2 * (t + 1) ^ 2 := by
  let F : ℝ → ℝ := fun r => ∫ z in Metric.ball x r, dens s U z
  let J : ℝ := 2 * (F (t + 1) - F t)
  obtain ⟨m, hβm, hcol⟩ := hJ_le J rfl
  -- Prove `(δ / 2) * F ρ ≤ 3 * C_col * J + (68 * Real.pi / δ) * ε^2 * (t + 1)^2` by letting `γ → 0+`!
  obtain ⟨MU, hMU⟩ := (isCompact_closedBall x (t + 1)).exists_bound_of_continuousOn (dens_cont (s := s) hok).continuousOn
  have hMU_nn : 0 ≤ max MU 0 := le_max_right _ _
  have hmain_ρ : (δ / 2) * F ρ ≤ 3 * C_col * J + (68 * Real.pi / δ) * ε ^ 2 * (t + 1) ^ 2 := by
    suffices h : ∀ γ : ℝ, 0 < γ → γ < 1 / 4 →
        (δ / 2) * F ρ ≤ 3 * C_col * J + (68 * Real.pi / δ) * ε ^ 2 * (t + 1) ^ 2 +
          (4 + 4 * max MU 0 * (2 * Real.pi * (t + 1))) * γ by
      by_contra hlt; push Not at hlt
      let d := (δ / 2) * F ρ - (3 * C_col * J + (68 * Real.pi / δ) * ε ^ 2 * (t + 1) ^ 2)
      let K : ℝ := 4 + 4 * max MU 0 * (2 * Real.pi * (t + 1))
      have hd_pos : 0 < d := by dsimp [d]; linarith
      have hK_pos : 0 < K := by positivity
      let γ := min (d / (2 * K)) (1 / 8)
      have hγ_pos : 0 < γ := lt_min (by positivity) (by norm_num)
      have hγ_lt : γ < 1 / 4 := (min_le_right _ _).trans_lt (by norm_num)
      have hγK : K * γ ≤ d / 2 := (mul_le_mul_of_nonneg_left (min_le_left _ _) hK_pos.le).trans_eq (by field_simp [hK_pos.ne'])
      have hγ_le := h γ hγ_pos hγ_lt
      dsimp [d, K] at hγK hd_pos
      linarith
    intro γ hγ0 hγ1
    obtain ⟨V, g, hokV, hg_cd, hg_unit, hVg, hV17, hV_en, hflux_diff⟩ := hcol γ hγ0 hγ1
    let ρ1 : ℝ := ρ + γ
    have hρ1_lt : ρ1 < t + 1 := by dsimp [ρ1]; linarith
    have hS_open : IsOpen {w : ℂ | ρ / 2 < dist w x} := isOpen_lt continuous_const (continuous_id.dist continuous_const)
    have hS_sub : ∀ w : ℂ, ρ < dist w x → ρ / 2 < dist w x := fun w hw => by linarith
    have hg_d : DifferentiableOn ℝ g {w | ρ / 2 < dist w x} := hg_cd.differentiableOn (by simp)
    have hg_c2 : ContDiffOn ℝ 2 g {w | ρ / 2 < dist w x} := hg_cd.of_le (by simp)
    -- Gauge invariance of `dens s`, `magB`, and current `j` for `ρ < dist w x`!
    have hinv_B : ∀ w : ℂ, ρ < dist w x → magB V w = magB U w := fun w hw => by
      have hSo : IsOpen {z : ℂ | ρ < dist z x} := isOpen_lt continuous_const (continuous_id.dist continuous_const)
      exact gauge_magB_eq hSo (hg_c2.mono hS_sub) (fun z hz => hg_unit z (hS_sub z hz))
        (fun z hz => (hVg z hz).2.1) (fun z hz => (hVg z hz).2.2)
        (hok.2.1.differentiable smTop_ne_zero).differentiableOn
        (hok.2.2.differentiable smTop_ne_zero).differentiableOn hw
    have hinv_j : ∀ w : ℂ, ρ < dist w x →
        (starRingEnd ℂ (V.1 w) * covX V w).im = (starRingEnd ℂ (U.1 w) * covX U w).im ∧
        (starRingEnd ℂ (V.1 w) * covY V w).im = (starRingEnd ℂ (U.1 w) * covY U w).im := fun w hw => by
      have hSo : IsOpen {z : ℂ | ρ < dist z x} := isOpen_lt continuous_const (continuous_id.dist continuous_const)
      exact gauge_current_eq hSo (hok.1.differentiable smTop_ne_zero).differentiableOn (hg_d.mono hS_sub)
        (fun z hz => hg_unit z (hS_sub z hz)) (fun z hz => (hVg z hz).1)
        (fun z hz => (hVg z hz).2.1) (fun z hz => (hVg z hz).2.2) hw
    have hinv_dens' : ∀ w : ℂ, ρ < dist w x → dens s V w = dens s U w := fun w hw => by
      have hSo : IsOpen {z : ℂ | ρ < dist z x} := isOpen_lt continuous_const (continuous_id.dist continuous_const)
      obtain ⟨cx, cy⟩ := gauge_cov_eq hSo (hok.1.differentiable smTop_ne_zero).differentiableOn (hg_d.mono hS_sub)
        (fun z hz => hg_unit z (hS_sub z hz)) (fun z hz => (hVg z hz).1)
        (fun z hz => (hVg z hz).2.1) (fun z hz => (hVg z hz).2.2) hw
      have hB := hinv_B w hw
      unfold dens; rw [cx, cy, hB, (hVg w hw).1, norm_mul, norm_mul, norm_mul,
        hg_unit w (hS_sub w hw), one_mul, one_mul, one_mul]
    have hout : outside x (t + 1) U V :=
      ⟨ρ, g, by linarith, by linarith, hg_cd.mono hS_sub, fun w hw => ⟨hg_unit w (hS_sub w hw), hVg w hw⟩⟩
    have hgib := hmin x (t + 1) V (by linarith) hokV hout
    -- Cancel `B_{t+1} \ B_ρ` from `gibbs`:
    have hgib_ρ : (∫ z in Metric.ball x ρ, (dens s U z - h z * magB U z)) ≤
        ∫ z in Metric.ball x ρ, (dens s V z - h z * magB V z) := by
      unfold gibbs at hgib
      have hsplit : ∀ (W : Field), okS W →
          (∫ z in Metric.ball x (t + 1), (dens s W z - h z * magB W z)) =
          (∫ z in Metric.ball x ρ, (dens s W z - h z * magB W z)) +
          (∫ z in Metric.ball x (t + 1) \ Metric.closedBall x ρ, (dens s W z - h z * magB W z)) := fun W hokW => by
        have h1 := setIntegral_union (f := fun z => dens s W z - h z * magB W z)
          (disjoint_sdiff_self_right.mono_left Metric.ball_subset_closedBall)
          (measurableSet_ball.diff measurableSet_closedBall)
          (int_on_ball ((dens_cont (s := s) hokW).sub (hh.continuous.mul (magB_cont hokW))) x ρ)
          ((int_on_ball ((dens_cont (s := s) hokW).sub (hh.continuous.mul (magB_cont hokW))) x (t + 1)).mono_set sdiff_subset)
        have heq_set : Metric.ball x ρ ∪ (Metric.ball x (t + 1) \ Metric.closedBall x ρ) =ᵐ[volume] Metric.ball x (t + 1) := by
          have hsub : Metric.ball x ρ ∪ (Metric.ball x (t + 1) \ Metric.closedBall x ρ) ⊆ Metric.ball x (t + 1) :=
            union_subset (Metric.ball_subset_ball (by linarith)) sdiff_subset
          have hdiff : Metric.ball x (t + 1) \ (Metric.ball x ρ ∪ (Metric.ball x (t + 1) \ Metric.closedBall x ρ)) ⊆ Metric.sphere x ρ := by
            intro z ⟨hz1, hz2⟩
            simp only [mem_union, Set.mem_sdiff, not_or, not_and, not_not] at hz2
            rw [Metric.mem_sphere]
            have hle := Metric.mem_closedBall.mp (hz2.2 hz1)
            have hge := not_lt.mp (show ¬dist z x < ρ from hz2.1)
            linarith
          exact ae_eq_set.mpr ⟨by simp [sdiff_eq_empty.mpr hsub],
            measure_mono_null hdiff (MeasureTheory.Measure.addHaar_sphere volume x ρ)⟩
        rw [← setIntegral_congr_set heq_set, h1]
      rw [hsplit U hok, hsplit V hokV] at hgib
      have hsame : (∫ z in Metric.ball x (t + 1) \ Metric.closedBall x ρ, (dens s U z - h z * magB U z)) =
          ∫ z in Metric.ball x (t + 1) \ Metric.closedBall x ρ, (dens s V z - h z * magB V z) :=
        setIntegral_congr_fun (measurableSet_ball.diff measurableSet_closedBall) fun z ⟨_, hz⟩ => by
          have hgt : ρ < dist z x := by simpa [Metric.mem_closedBall, not_le] using hz
          rw [hinv_dens' z hgt, hinv_B z hgt]
      linarith
    -- Rewrite `∫_{B_ρ} h (B U - B V) = h₀ * (2π m) + ∫_{B_{ρ1}} (h - h₀) (B U - B V)`!
    let w : ℂ → ℝ := fun z => h z - h₀
    have hw_cd : ContDiff ℝ 2 w := (hh.sub contDiff_const).of_le two_le_smTop
    have hstokes := dv3_stokes_identity (h₀ := h₀) (ρ1 := ρ1) hh hok hokV (by linarith only [ht4, hρ1]) (lt_add_of_pos_right ρ hγ0) hinv_B hinv_j
    -- Now bound both terms of `hstokes`!
    have hU17_ρ1 : ∀ z ∈ Metric.ball x ρ1, ‖U.1 z‖ ^ 2 ≤ 17 := fun z _ => localMin_norm_sq_le_17 hs hh.continuous hok hmin z
    have hstokes_bd : |∫ z in Metric.ball x ρ, w z * (magB U z - magB V z)| ≤
        (δ / 2) * (∫ z in Metric.ball x ρ1, dens s U z) +
        (δ / 2) * (∫ z in Metric.ball x ρ1, dens s V z) +
        (68 * Real.pi / δ) * ε ^ 2 * (t + 1) ^ 2 := by
      rw [hstokes]
      have hterm1 : ∀ z ∈ Metric.ball x ρ1,
          |w z * ((magB U z * (1 - ‖U.1 z‖ ^ 2) + 2 * (starRingEnd ℂ (covX U z) * covY U z).im) -
            (magB V z * (1 - ‖V.1 z‖ ^ 2) + 2 * (starRingEnd ℂ (covX V z) * covY V z).im))| ≤
          (δ / 4) * (dens s U z + dens s V z) := fun z hz => by
        have hdist : dist z x ≤ R := (Metric.mem_ball.mp hz).le.trans (by linarith)
        have hw_b : |w z| ≤ δ / 8 := hh_osc z hdist
        have hΩU := omega_abs_le_two_dens hs hok z
        have hΩV := omega_abs_le_two_dens hs hokV z
        rw [abs_mul]
        calc |w z| * |_ - _| ≤ (δ / 8) * (2 * dens s U z + 2 * dens s V z) :=
              mul_le_mul hw_b ((abs_sub _ _).trans (add_le_add hΩU hΩV)) (abs_nonneg _) (by linarith)
          _ = (δ / 4) * (dens s U z + dens s V z) := by ring
      have hterm2 : ∀ z ∈ Metric.ball x ρ1,
          |dx w z * ((starRingEnd ℂ (U.1 z) * covY U z).im - (starRingEnd ℂ (V.1 z) * covY V z).im) -
           dy w z * ((starRingEnd ℂ (U.1 z) * covX U z).im - (starRingEnd ℂ (V.1 z) * covX V z).im)| ≤
          (δ / 4) * (dens s U z + dens s V z) + (68 / δ) * ε ^ 2 := fun z hz => by
        have hdist : dist z x ≤ R := (Metric.mem_ball.mp hz).le.trans (by linarith)
        have hdw_eq : dx w z = dx h z ∧ dy w z = dy h z := by
          constructor <;> [unfold dx; unfold dy] <;> simp [w, deriv_sub_const]
        have hgrad : dx w z ^ 2 + dy w z ^ 2 ≤ ε ^ 2 := by
          rw [hdw_eq.1, hdw_eq.2]
          have := hh_grad z hdist
          nlinarith only [this, Real.sq_sqrt (add_nonneg (sq_nonneg (dx h z)) (sq_nonneg (dy h z))), Real.sqrt_nonneg (dx h z ^ 2 + dy h z ^ 2), hε0]
        have hcs_field : ∀ (W : Field), ‖W.1 z‖ ^ 2 ≤ 17 →
            |dx w z * (starRingEnd ℂ (W.1 z) * covY W z).im - dy w z * (starRingEnd ℂ (W.1 z) * covX W z).im| ≤
            (δ / 4) * dens s W z + (34 / δ) * ε ^ 2 := fun W hW17 => by
          have hcs_sq : (dx w z * (starRingEnd ℂ (W.1 z) * covY W z).im - dy w z * (starRingEnd ℂ (W.1 z) * covX W z).im) ^ 2 ≤
              (dx w z ^ 2 + dy w z ^ 2) * ((starRingEnd ℂ (W.1 z) * covX W z).im ^ 2 + (starRingEnd ℂ (W.1 z) * covY W z).im ^ 2) := by
            nlinarith only [sq_nonneg (dx w z * (starRingEnd ℂ (W.1 z) * covX W z).im + dy w z * (starRingEnd ℂ (W.1 z) * covY W z).im)]
          have hj := current_sq_le_dens hs hW17
          have hprod : (dx w z * (starRingEnd ℂ (W.1 z) * covY W z).im - dy w z * (starRingEnd ℂ (W.1 z) * covX W z).im) ^ 2 ≤
              ε ^ 2 * (34 * dens s W z) :=
            hcs_sq.trans (mul_le_mul hgrad hj (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg ε))
          have hsum_nn : 0 ≤ (δ / 4) * dens s W z + (34 / δ) * ε ^ 2 := by
            have := dens_nonneg (by linarith only [hs]) W z; positivity
          have hrhs_sq : ε ^ 2 * (34 * dens s W z) ≤ ((δ / 4) * dens s W z + (34 / δ) * ε ^ 2) ^ 2 := by
            have hcross : 4 * ((δ / 4) * dens s W z) * ((34 / δ) * ε ^ 2) = ε ^ 2 * (34 * dens s W z) := by
              field_simp [hδ0.ne']
            nlinarith only [hcross, sq_nonneg ((δ / 4) * dens s W z - (34 / δ) * ε ^ 2)]
          have hsq_le := hprod.trans hrhs_sq
          rw [← sq_abs] at hsq_le
          nlinarith only [hsq_le, hsum_nn, abs_nonneg (dx w z * (starRingEnd ℂ (W.1 z) * covY W z).im - dy w z * (starRingEnd ℂ (W.1 z) * covX W z).im)]
        have hU_b := hcs_field U (hU17_ρ1 z hz)
        have hV_b := hcs_field V (hV17 z (Metric.ball_subset_ball hρ1_lt.le hz))
        have htri : dx w z * ((starRingEnd ℂ (U.1 z) * covY U z).im - (starRingEnd ℂ (V.1 z) * covY V z).im) -
            dy w z * ((starRingEnd ℂ (U.1 z) * covX U z).im - (starRingEnd ℂ (V.1 z) * covX V z).im) =
            (dx w z * (starRingEnd ℂ (U.1 z) * covY U z).im - dy w z * (starRingEnd ℂ (U.1 z) * covX U z).im) -
            (dx w z * (starRingEnd ℂ (V.1 z) * covY V z).im - dy w z * (starRingEnd ℂ (V.1 z) * covX V z).im) := by ring
        rw [htri]; exact (abs_sub _ _).trans ((add_le_add hU_b hV_b).trans_eq (by ring))
      have hvol_ρ1 : volume.real (Metric.ball x ρ1) ≤ Real.pi * (t + 1) ^ 2 := by
        have hρ1_nn : 0 ≤ ρ1 := by dsimp [ρ1]; linarith only [ht4, hρ1, hγ0]
        rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
          ENNReal.toReal_ofReal hρ1_nn, ENNReal.coe_toReal, NNReal.coe_real_pi]
        nlinarith only [Real.pi_pos, mul_le_mul hρ1_lt.le hρ1_lt.le hρ1_nn (by linarith only [ht4])]
      have hb1 : |∫ z in Metric.ball x ρ1, w z * ((magB U z * (1 - ‖U.1 z‖ ^ 2) + 2 * (starRingEnd ℂ (covX U z) * covY U z).im) -
            (magB V z * (1 - ‖V.1 z‖ ^ 2) + 2 * (starRingEnd ℂ (covX V z) * covY V z).im))| ≤
          (δ / 4) * ((∫ z in Metric.ball x ρ1, dens s U z) + (∫ z in Metric.ball x ρ1, dens s V z)) := by
        calc _ ≤ ∫ z in Metric.ball x ρ1, ‖w z * _‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ z in Metric.ball x ρ1, (δ / 4) * (dens s U z + dens s V z) :=
                setIntegral_mono_on (by
                  exact (int_on_ball (hw_cd.continuous.mul
                    ((((magB_cont hok).mul (continuous_const.sub (hok.1.continuous.norm.pow 2))).add
                      (continuous_const.mul (Complex.continuous_im.comp ((Complex.continuous_conj.comp (covX_cont hok)).mul (covY_cont hok))))).sub
                    (((magB_cont hokV).mul (continuous_const.sub (hokV.1.continuous.norm.pow 2))).add
                      (continuous_const.mul (Complex.continuous_im.comp ((Complex.continuous_conj.comp (covX_cont hokV)).mul (covY_cont hokV))))))).norm x ρ1))
                  (int_on_ball (((dens_cont hok).add (dens_cont hokV)).const_mul (δ / 4)) x ρ1)
                  measurableSet_ball (fun z hz => by rw [Real.norm_eq_abs]; exact hterm1 z hz)
          _ = _ := by rw [integral_const_mul, integral_add (int_on_ball (dens_cont hok) x ρ1) (int_on_ball (dens_cont hokV) x ρ1)]
      have hb2 : |∫ z in Metric.ball x ρ1, (dx w z * ((starRingEnd ℂ (U.1 z) * covY U z).im - (starRingEnd ℂ (V.1 z) * covY V z).im) -
           dy w z * ((starRingEnd ℂ (U.1 z) * covX U z).im - (starRingEnd ℂ (V.1 z) * covX V z).im))| ≤
          (δ / 4) * ((∫ z in Metric.ball x ρ1, dens s U z) + (∫ z in Metric.ball x ρ1, dens s V z)) +
          (68 * Real.pi / δ) * ε ^ 2 * (t + 1) ^ 2 := by
        calc _ ≤ ∫ z in Metric.ball x ρ1, ‖dx w z * _ - dy w z * _‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ z in Metric.ball x ρ1, ((δ / 4) * (dens s U z + dens s V z) + (68 / δ) * ε ^ 2) :=
                setIntegral_mono_on (int_on_ball (((continuous_dx2 hw_cd).mul
                    ((Complex.continuous_im.comp ((Complex.continuous_conj.comp hok.1.continuous).mul (covY_cont hok))).sub
                     (Complex.continuous_im.comp ((Complex.continuous_conj.comp hokV.1.continuous).mul (covY_cont hokV))))).sub
                  ((continuous_dy2 hw_cd).mul
                    ((Complex.continuous_im.comp ((Complex.continuous_conj.comp hok.1.continuous).mul (covX_cont hok))).sub
                     (Complex.continuous_im.comp ((Complex.continuous_conj.comp hokV.1.continuous).mul (covX_cont hokV)))))).norm x ρ1)
                  ((int_on_ball (((dens_cont hok).add (dens_cont hokV)).const_mul (δ / 4)) x ρ1).add
                    (integrableOn_const (C := (68 / δ) * ε ^ 2) (by rw [Complex.volume_ball]; exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top)))
                  measurableSet_ball (fun z hz => by rw [Real.norm_eq_abs]; exact hterm2 z hz)
          _ = (δ / 4) * ((∫ z in Metric.ball x ρ1, dens s U z) + (∫ z in Metric.ball x ρ1, dens s V z)) +
              (68 / δ) * ε ^ 2 * volume.real (Metric.ball x ρ1) := by
                rw [integral_add (f := fun z => (δ / 4) * (dens s U z + dens s V z)) (g := fun _ => (68 / δ) * ε ^ 2)
                  (int_on_ball (((dens_cont (s := s) hok).add (dens_cont (s := s) hokV)).const_mul (δ / 4)) x ρ1)
                  (integrableOn_const (C := (68 / δ) * ε ^ 2) (by rw [Complex.volume_ball]; exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top)),
                  integral_const_mul, integral_add (f := fun z => dens s U z) (g := fun z => dens s V z)
                  (int_on_ball (dens_cont (s := s) hok) x ρ1) (int_on_ball (dens_cont (s := s) hokV) x ρ1),
                  setIntegral_const, smul_eq_mul]; ring
          _ ≤ _ := by
                have hnn : 0 ≤ (68 / δ) * ε ^ 2 := by positivity
                have h := mul_le_mul_of_nonneg_left hvol_ρ1 hnn
                have heq : (68 / δ) * ε ^ 2 * (Real.pi * (t + 1) ^ 2) = (68 * Real.pi / δ) * ε ^ 2 * (t + 1) ^ 2 := by ring
                linarith only [h, heq]
      exact (abs_add_le _ _).trans ((add_le_add hb1 hb2).trans_eq (by ring))
    -- Wait: we also need `∫_{B_{ρ1} \ B_ρ} dens s U → 0` as `γ → 0+`! (Replace `γ` by `γ' ≤ γ`!)
    have hann_bd : (∫ z in Metric.ball x ρ1, dens s U z) - F ρ ≤ max MU 0 * (2 * Real.pi * (t + 1) * γ) := by
      have h1 := setIntegral_union (f := fun z => dens s U z) disjoint_sdiff_self_right (measurableSet_ball.diff measurableSet_ball)
        (int_on_ball (dens_cont (s := s) hok) x ρ)
        ((int_on_ball (dens_cont (s := s) hok) x ρ1).mono_set sdiff_subset)
      rw [union_sdiff_cancel (Metric.ball_subset_ball (by dsimp [ρ1]; linarith only [hγ0]))] at h1
      rw [h1, show F ρ = ∫ z in Metric.ball x ρ, dens s U z from rfl, add_sub_cancel_left]
      calc (∫ z in Metric.ball x ρ1 \ Metric.ball x ρ, dens s U z)
          ≤ ∫ _z in Metric.ball x ρ1 \ Metric.ball x ρ, max MU 0 :=
              setIntegral_mono_on ((int_on_ball (dens_cont (s := s) hok) x ρ1).mono_set sdiff_subset)
                (integrableOn_const (C := max MU 0) (by
                  exact lt_of_le_of_lt (measure_mono sdiff_subset) (by rw [Complex.volume_ball]; exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.coe_lt_top) |>.ne))
                (measurableSet_ball.diff measurableSet_ball) fun z hz => by
                  have h := hMU z (Metric.ball_subset_closedBall (Metric.ball_subset_ball hρ1_lt.le hz.1))
                  rw [Real.norm_of_nonneg (dens_nonneg (by linarith only [hs]) U z)] at h; exact h.trans (le_max_left _ _)
        _ = max MU 0 * volume.real (Metric.ball x ρ1 \ Metric.ball x ρ) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ max MU 0 * (2 * Real.pi * (t + 1) * γ) := by
              refine mul_le_mul_of_nonneg_left ?_ hMU_nn
              rw [Measure.real, measure_sdiff (Metric.ball_subset_ball (by dsimp [ρ1]; linarith only [hγ0])) measurableSet_ball.nullMeasurableSet
                (by rw [Complex.volume_ball]; exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top),
                ENNReal.toReal_sub_of_le (measure_mono (Metric.ball_subset_ball (by dsimp [ρ1]; linarith only [hγ0])))
                  (by rw [Complex.volume_ball]; exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top),
                Complex.volume_ball, Complex.volume_ball]
              simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by dsimp [ρ1]; linarith only [ht4, hρ1, hγ0] : 0 ≤ ρ1),
                ENNReal.toReal_ofReal (by linarith only [ht4, hρ1] : 0 ≤ ρ), ENNReal.coe_toReal, NNReal.coe_real_pi]
              dsimp [ρ1]
              have h2ργ : 2 * ρ + γ ≤ 2 * (t + 1) := by linarith only [hρ2, hγ1]
              have hstep : (2 * ρ + γ) * γ * Real.pi ≤ 2 * (t + 1) * γ * Real.pi :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2ργ hγ0.le) Real.pi_pos.le
              linarith only [hstep]
    have hV_ρ1 : (∫ z in Metric.ball x ρ1, dens s V z) ≤
        (∫ z in Metric.ball x ρ, dens s V z) + ((∫ z in Metric.ball x ρ1, dens s U z) - F ρ) := by
      have h1 := setIntegral_union (f := fun z => dens s V z) disjoint_sdiff_self_right (measurableSet_ball.diff measurableSet_ball)
        (int_on_ball (dens_cont (s := s) hokV) x ρ)
        ((int_on_ball (dens_cont (s := s) hokV) x ρ1).mono_set sdiff_subset)
      rw [union_sdiff_cancel (Metric.ball_subset_ball (by dsimp [ρ1]; linarith only [hγ0]))] at h1
      have h2 := setIntegral_union (f := fun z => dens s U z) disjoint_sdiff_self_right (measurableSet_ball.diff measurableSet_ball)
        (int_on_ball (dens_cont (s := s) hok) x ρ)
        ((int_on_ball (dens_cont (s := s) hok) x ρ1).mono_set sdiff_subset)
      rw [union_sdiff_cancel (Metric.ball_subset_ball (by dsimp [ρ1]; linarith only [hγ0]))] at h2
      have hsame : (∫ z in Metric.ball x ρ1 \ Metric.ball x ρ, dens s V z) =
          ∫ z in Metric.ball x ρ1 \ Metric.ball x ρ, dens s U z :=
        setIntegral_congr_ae (measurableSet_ball.diff measurableSet_ball) (by
          have hs0 : volume (Metric.sphere x ρ) = 0 := MeasureTheory.Measure.addHaar_sphere volume x ρ
          filter_upwards [compl_mem_ae_iff.mpr hs0] with z hz ⟨_, hnot⟩
          have hgt : ρ < dist z x := lt_of_le_of_ne (by simpa [Metric.mem_ball, not_lt] using hnot)
            (fun he => hz (by rw [Metric.mem_sphere]; exact he.symm))
          exact hinv_dens' z hgt)
      rw [h1, h2, hsame]; dsimp [F]; linarith only []
    -- Rewrite `hgib_ρ` into `F ρ ≤ ∫ dens V + h₀ * 2π m + ∫ w (B U - B V)`!
    have hgib_rw : F ρ ≤ (∫ z in Metric.ball x ρ, dens s V z) + h₀ * (2 * Real.pi * (m : ℝ)) +
        (∫ z in Metric.ball x ρ, w z * (magB U z - magB V z)) := by
      have h1 : (∫ z in Metric.ball x ρ, (dens s U z - h z * magB U z)) =
          F ρ - ∫ z in Metric.ball x ρ, h z * magB U z :=
        integral_sub (int_on_ball (dens_cont (s := s) hok) x ρ) (int_on_ball (hh.continuous.mul (magB_cont hok)) x ρ)
      have h2 : (∫ z in Metric.ball x ρ, (dens s V z - h z * magB V z)) =
          (∫ z in Metric.ball x ρ, dens s V z) - ∫ z in Metric.ball x ρ, h z * magB V z :=
        integral_sub (int_on_ball (dens_cont (s := s) hokV) x ρ) (int_on_ball (hh.continuous.mul (magB_cont hokV)) x ρ)
      have hdiff_h : (∫ z in Metric.ball x ρ, h z * magB U z) - (∫ z in Metric.ball x ρ, h z * magB V z) =
          h₀ * (2 * Real.pi * (m : ℝ)) + ∫ z in Metric.ball x ρ, w z * (magB U z - magB V z) := by
        rw [← integral_sub (f := fun z => h z * magB U z) (g := fun z => h z * magB V z)
              (int_on_ball (hh.continuous.mul (magB_cont hok)) x ρ)
              (int_on_ball (hh.continuous.mul (magB_cont hokV)) x ρ),
          ← hflux_diff, ← integral_const_mul,
          ← integral_add (f := fun z => h₀ * (magB U z - magB V z)) (g := fun z => w z * (magB U z - magB V z))
            ((int_on_ball ((magB_cont hok).sub (magB_cont hokV)) x ρ).const_mul h₀)
            (int_on_ball ((hh.continuous.sub continuous_const).mul ((magB_cont hok).sub (magB_cont hokV))) x ρ)]
        exact setIntegral_congr_fun measurableSet_ball fun z _ => by dsimp [w]; ring
      linarith only [hgib_ρ, h1, h2, hdiff_h]
    have hm_bd : h₀ * (2 * Real.pi * (m : ℝ)) ≤ (1 - δ) * (F ρ + C_col * J) := by
      calc h₀ * (2 * Real.pi * (m : ℝ)) ≤ |h₀ * (2 * Real.pi * (m : ℝ))| := le_abs_self _
        _ = |h₀| * (2 * Real.pi * |(m : ℝ)|) := by rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
        _ ≤ ((1 - δ) * beta s) * (2 * Real.pi * |(m : ℝ)|) := mul_le_mul_of_nonneg_right hh₀ (by positivity)
        _ = (1 - δ) * (2 * Real.pi * beta s * |(m : ℝ)|) := by ring
        _ ≤ (1 - δ) * (F ρ + C_col * J) := mul_le_mul_of_nonneg_left hβm (by linarith only [hδ1])
    have hV_en_nn : 0 ≤ ∫ z in Metric.ball x ρ, dens s V z := integral_nonneg fun z => dens_nonneg (by linarith only [hs]) V z
    have hJ_nn : 0 ≤ J := by
      dsimp [J, F]
      have h := setIntegral_mono_set (int_on_ball (dens_cont (s := s) hok) x (t + 1))
        (ae_of_all _ fun z => dens_nonneg (by linarith only [hs]) U z) (Eventually.of_forall (Metric.ball_subset_ball (by linarith only [hρ1, hρ2])))
      linarith only [h]
    -- Combine all bounds (note `hγ_err` has `max MU 0 * 2π (t+1) * γ`, and `hV_en` has `+ γ`, `δ ≤ 1`)!
    have hF_ρ1 : (∫ z in Metric.ball x ρ1, dens s U z) ≤ F ρ + max MU 0 * (2 * Real.pi * (t + 1)) * γ := by linarith only [hann_bd]
    have hV_ρ1' : (∫ z in Metric.ball x ρ1, dens s V z) ≤ C_col * J + γ + max MU 0 * (2 * Real.pi * (t + 1)) * γ := by linarith only [hV_ρ1, hV_en, hann_bd]
    have h1 := (le_abs_self _).trans hstokes_bd
    have hMγ_nn : 0 ≤ max MU 0 * (2 * Real.pi * (t + 1)) * γ := by positivity
    have h2 : (δ / 2) * (∫ z in Metric.ball x ρ1, dens s U z) ≤
        (δ / 2) * F ρ + (1 / 2) * (max MU 0 * (2 * Real.pi * (t + 1)) * γ) := by
      nlinarith only [hF_ρ1, hδ0, hδ1, hMγ_nn]
    have h3 : (δ / 2) * (∫ z in Metric.ball x ρ1, dens s V z) ≤
        (1 / 2) * (C_col * J) + (1 / 2) * γ + (1 / 2) * (max MU 0 * (2 * Real.pi * (t + 1)) * γ) := by
      nlinarith only [hV_ρ1', hδ0, hδ1, hγ0, hMγ_nn, mul_nonneg hC_col.le hJ_nn]
    have hδCJ : 0 ≤ δ * (C_col * J) := mul_nonneg hδ0.le (mul_nonneg hC_col.le hJ_nn)
    have hCJ_nn : 0 ≤ C_col * J := mul_nonneg hC_col.le hJ_nn
    linarith only [hgib_rw, hV_en, hm_bd, h1, h2, h3, hδCJ, hCJ_nn, hγ0, hMγ_nn]
  have hFt_le_Fρ : F t ≤ F ρ :=
    setIntegral_mono_set (int_on_ball (dens_cont (s := s) hok) x ρ) (ae_of_all _ fun z => dens_nonneg (by linarith only [hs]) U z)
      (Eventually.of_forall (Metric.ball_subset_ball hρ1.le))
  have h1 : (δ / 2) * F t ≤ 6 * C_col * (F (t + 1) - F t) + (68 * Real.pi / δ) * ε ^ 2 * (t + 1) ^ 2 := by
    dsimp [J] at hmain_ρ; nlinarith only [hmain_ρ, hFt_le_Fρ, hδ0]
  have hden_pos : 0 < 6 * C_col + δ / 2 := by linarith
  have h2 : F t ≤ (6 * C_col / (6 * C_col + δ / 2)) * F (t + 1) +
      ((68 * Real.pi / δ) * ε ^ 2 * (t + 1) ^ 2) / (6 * C_col + δ / 2) := by
    rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀ hden_pos]; linarith only [h1]
  have hrat1 : 6 * C_col / (6 * C_col + δ / 2) ≤ 1 - (1 / (12 * C_col + 1)) * δ := by
    rw [div_le_iff₀ hden_pos]
    have hc_eq : (1 - 1 / (12 * C_col + 1) * δ) * (6 * C_col + δ / 2) - 6 * C_col =
        δ * (1 - δ) / (2 * (12 * C_col + 1)) := by
      field_simp [(by linarith : 12 * C_col + 1 ≠ 0)]; ring
    have : 0 ≤ δ * (1 - δ) / (2 * (12 * C_col + 1)) := div_nonneg (mul_nonneg hδ0.le (by linarith)) (by linarith)
    linarith
  have hrat2 : ((68 * Real.pi / δ) * ε ^ 2 * (t + 1) ^ 2) / (6 * C_col + δ / 2) ≤
      ((68 * Real.pi) / (6 * C_col)) * δ⁻¹ * ε ^ 2 * (t + 1) ^ 2 := by
    calc _ ≤ ((68 * Real.pi / δ) * ε ^ 2 * (t + 1) ^ 2) / (6 * C_col) :=
          div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
      _ = _ := by field_simp [hδ0.ne', hC_col.ne']
  have hF_nn : 0 ≤ F (t + 1) := integral_nonneg fun z => dens_nonneg (by linarith) U z
  exact h2.trans (add_le_add (mul_le_mul_of_nonneg_right hrat1 hF_nn) hrat2)

end GeoSlowDecay

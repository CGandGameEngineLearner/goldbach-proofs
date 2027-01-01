import Mathlib
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.MQ3Energy

open MeasureTheory Filter Topology

namespace GeoMovingDisc

open GeoFreeBdy GeoFreeBdy.IntReg

/-- Gauge-covariant derivative identity for `Pg w = Ps w * exp(-i φ w)`. -/
private lemma cov_gauge_eq {Ps : ℂ → ℂ} {A1 A2 a1 a2 φ : ℂ → ℝ}
    (hPs : ContDiff ℝ smTop Ps) (hφ : ContDiff ℝ smTop φ) {w : ℂ}
    (hdxφ : dx φ w = A1 w - a1 w) (hdyφ : dy φ w = A2 w - a2 w) :
    let Pg : ℂ → ℂ := fun z => Ps z * Complex.exp (-Complex.I * (φ z : ℂ))
    covX (Pg, a1, a2) w = covX (Ps, A1, A2) w * Complex.exp (-Complex.I * (φ w : ℂ)) ∧
    covY (Pg, a1, a2) w = covY (Ps, A1, A2) w * Complex.exp (-Complex.I * (φ w : ℂ)) := by
  intro Pg
  have h1 : HasDerivAt (fun s : ℝ => Ps (w + (s : ℂ))) (cdx Ps w) 0 :=
    (HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using (hPs.differentiable smTop_ne_zero w).hasFDerivAt)
      (by simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add w)).congr_deriv
      (deriv_x_eq_fderiv (hPs.differentiable smTop_ne_zero w)).symm
  have h2 : HasDerivAt (fun s : ℝ => -Complex.I * (φ (w + (s : ℂ)) : ℂ)) (-Complex.I * (dx φ w : ℂ)) 0 :=
    (((hasDerivAt_x_comp (hφ.differentiable smTop_ne_zero w)).congr_deriv
      (dx_eq_fderiv (hφ.differentiable smTop_ne_zero w)).symm).ofReal_comp).const_mul (-Complex.I)
  have hx : cdx Pg w = (cdx Ps w - Complex.I * (dx φ w : ℂ) * Ps w) * Complex.exp (-Complex.I * (φ w : ℂ)) := by
    have hd := (h1.mul h2.cexp).deriv
    change cdx Pg w = _ at hd
    rw [hd]; simp only [Complex.ofReal_zero, add_zero]; ring
  have h3 : HasDerivAt (fun s : ℝ => Ps (w + Complex.I * (s : ℂ))) (cdy Ps w) 0 :=
    (HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using (hPs.differentiable smTop_ne_zero w).hasFDerivAt)
      (by simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul Complex.I).const_add w)).congr_deriv
      (deriv_y_eq_fderiv (hPs.differentiable smTop_ne_zero w)).symm
  have h4 : HasDerivAt (fun s : ℝ => -Complex.I * (φ (w + Complex.I * (s : ℂ)) : ℂ)) (-Complex.I * (dy φ w : ℂ)) 0 :=
    (((hasDerivAt_y_comp (hφ.differentiable smTop_ne_zero w)).congr_deriv
      (dy_eq_fderiv (hφ.differentiable smTop_ne_zero w)).symm).ofReal_comp).const_mul (-Complex.I)
  have hy : cdy Pg w = (cdy Ps w - Complex.I * (dy φ w : ℂ) * Ps w) * Complex.exp (-Complex.I * (φ w : ℂ)) := by
    have hd := (h3.mul h4.cexp).deriv
    change cdy Pg w = _ at hd
    rw [hd]; simp only [Complex.ofReal_zero, mul_zero, add_zero]; ring
  constructor
  · change cdx Pg w - Complex.I * (a1 w : ℂ) * Pg w = (cdx Ps w - Complex.I * (A1 w : ℂ) * Ps w) * Complex.exp (-Complex.I * (φ w : ℂ))
    rw [hx, hdxφ]; dsimp [Pg]; push_cast; ring
  · change cdy Pg w - Complex.I * (a2 w : ℂ) * Pg w = (cdy Ps w - Complex.I * (A2 w : ℂ) * Ps w) * Complex.exp (-Complex.I * (φ w : ℂ))
    rw [hy, hdyφ]; dsimp [Pg]; push_cast; ring

/-- Elementary bound `log Q ≤ 4 * √(√Q)` for all `Q ≥ 1`. -/
private lemma log_le_four_fourth_root {Q : ℝ} (hQ : 1 ≤ Q) : Real.log Q ≤ 4 * Real.sqrt (Real.sqrt Q) := by
  have hQ_pos : 0 < Q := lt_of_lt_of_le one_pos hQ
  have h1 : Real.log (Real.sqrt (Real.sqrt Q)) ≤ Real.sqrt (Real.sqrt Q) - 1 :=
    Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hQ_pos))
  rw [Real.log_sqrt (Real.sqrt_nonneg Q), Real.log_sqrt hQ_pos.le] at h1
  linarith only [h1]

/-- Change of variables `z = z₀ + r * w` for integrals on `ball z₀ (t * r)`. -/
private lemma integral_ball_rescale {z₀ : ℂ} {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) (f : ℂ → ℝ) :
    ∫ z in Metric.ball z₀ (t * r), f z = r ^ 2 * ∫ w in Metric.ball (0 : ℂ) t, f (z₀ + (r : ℂ) * w) := by
  have h1 : ∫ z in Metric.ball z₀ (t * r), f z =
      ∫ w in Metric.ball (0 : ℂ) (t * r), f (z₀ + w) := by
    rw [← integral_indicator Metric.isOpen_ball.measurableSet, ← integral_indicator Metric.isOpen_ball.measurableSet,
        ← MeasureTheory.integral_add_left_eq_self (fun z => (Metric.ball z₀ (t * r)).indicator f z) z₀]
    congr 1; ext w
    have hm : z₀ + w ∈ Metric.ball z₀ (t * r) ↔ w ∈ Metric.ball (0 : ℂ) (t * r) := by
      simp [Metric.mem_ball, dist_eq_norm]
    by_cases h : w ∈ Metric.ball (0 : ℂ) (t * r)
    · rw [Set.indicator_of_mem (hm.mpr h), Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem (mt hm.mp h), Set.indicator_of_notMem h]
  rw [h1, ← integral_indicator Metric.isOpen_ball.measurableSet, ← integral_indicator Metric.isOpen_ball.measurableSet]
  have hsm := MeasureTheory.Measure.integral_comp_smul volume
    (fun w : ℂ => (Metric.ball (0 : ℂ) (t * r)).indicator (fun y => f (z₀ + y)) w) r
  rw [Complex.finrank_real_complex, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hr))] at hsm
  have hmul : ∫ y : ℂ, (Metric.ball (0 : ℂ) (t * r)).indicator (fun y => f (z₀ + y)) y =
      r ^ 2 * ∫ w : ℂ, (Metric.ball (0 : ℂ) (t * r)).indicator (fun y => f (z₀ + y)) (r • w) := by
    have := congrArg (fun x => r ^ 2 * x) hsm
    rw [smul_eq_mul, ← mul_assoc, show r ^ 2 * (r ^ 2)⁻¹ = 1 by field_simp [hr.ne'], one_mul] at this
    exact this.symm
  rw [hmul]; congr 2; ext w
  have hm : r • w ∈ Metric.ball (0 : ℂ) (t * r) ↔ w ∈ Metric.ball (0 : ℂ) t := by
    simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.le]
    constructor <;> intro h <;> nlinarith only [h, hr]
  by_cases h : w ∈ Metric.ball (0 : ℂ) t
  · rw [Set.indicator_of_mem (hm.mpr h), Set.indicator_of_mem h, Complex.real_smul]
  · rw [Set.indicator_of_notMem (mt hm.mp h), Set.indicator_of_notMem h]

private lemma mq3_geom_bound {C₁ C_add' C_init C_tail Q : ℝ} {E : ℝ → ℝ}
    (hC1_pos : 0 < C₁) (hCadd'_pos : 0 < C_add') (hCinit_pos : 0 < C_init)
    (hCtail_eq : C_tail = 2 ^ 16 * C₁ ^ 8 * C_init * 4 ^ 8)
    (hQ : 4 ≤ Q) (hlog_gt1 : 1 < Real.log Q)
    (hE_mono : ∀ {s₁ s₂ : ℝ}, s₁ ≤ s₂ → E s₁ ≤ E s₂)
    (hE_nn : ∀ ρ : ℝ, 0 ≤ E ρ)
    (hE_init : E 1 ≤ C_init * Q ^ 2)
    (hstep_E : ∀ {a b : ℝ}, 1 / 2 ≤ a → a < b → b < 1 → C₁ * Real.log Q / Q ≤ b - a →
      E a ≤ (2 : ℝ)⁻¹ ^ 8 * E b + C_add' * Real.log Q ^ 2 / (b - a)) :
    E (1 / 2) ≤ (C_tail + 8 * C_add') * Real.log Q ^ 2 := by
  have hQ_pos : 0 < Q := by linarith only [hQ]
  have hlog_pos : 0 < Real.log Q := by linarith only [hlog_gt1]
  let a_seq : ℕ → ℝ := fun j => 1 - (2 : ℝ)⁻¹ ^ (j + 1)
  have hgeom : ∀ n : ℕ, (∀ j < n, C₁ * Real.log Q / Q ≤ (2 : ℝ)⁻¹ ^ (j + 2)) →
      E (1 / 2) ≤ (2 : ℝ)⁻¹ ^ (8 * n) * E (a_seq n) +
        (8 - 8 * (2 : ℝ)⁻¹ ^ (7 * n)) * C_add' * Real.log Q ^ 2 := by
    intro n; induction n with
    | zero => intro _; dsimp [a_seq]; norm_num
    | succ k ih =>
      intro hall
      have h1 := ih fun j hj => hall j (Nat.lt_succ_of_lt hj)
      have ha_k : 1 / 2 ≤ a_seq k := by
        dsimp [a_seq]
        have : (2 : ℝ)⁻¹ ^ (k + 1) ≤ (2 : ℝ)⁻¹ ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        norm_num at this; linarith only [this]
      have hd_eq : a_seq (k + 1) - a_seq k = (2 : ℝ)⁻¹ ^ (k + 2) := by dsimp [a_seq]; ring
      have hlt_k : a_seq k < a_seq (k + 1) := by linarith only [hd_eq, show (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 2) by positivity]
      have hb_k : a_seq (k + 1) < 1 := by dsimp [a_seq]; linarith only [show (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 2) by positivity]
      have hst := hstep_E ha_k hlt_k hb_k (by rw [hd_eq]; exact hall k (Nat.lt_succ_self k))
      rw [hd_eq] at hst
      have hinv : C_add' * Real.log Q ^ 2 / (2 : ℝ)⁻¹ ^ (k + 2) = C_add' * (4 * (2 : ℝ) ^ k * Real.log Q ^ 2) := by
        rw [inv_pow, div_inv_eq_mul, pow_add]; ring
      rw [hinv] at hst
      have hmul := mul_le_mul_of_nonneg_left hst (by positivity : 0 ≤ (2 : ℝ)⁻¹ ^ (8 * k))
      have hpow1 : (2 : ℝ)⁻¹ ^ (8 * k) * (2 : ℝ)⁻¹ ^ 8 = (2 : ℝ)⁻¹ ^ (8 * (k + 1)) := by rw [← pow_add]; congr 1
      have hpow2 : (2 : ℝ)⁻¹ ^ (8 * k) * (4 * (2 : ℝ) ^ k) = 4 * (2 : ℝ)⁻¹ ^ (7 * k) := by
        have hkk : (2 : ℝ)⁻¹ ^ k * (2 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
        calc (2 : ℝ)⁻¹ ^ (8 * k) * (4 * (2 : ℝ) ^ k)
            = 4 * (2 : ℝ)⁻¹ ^ (7 * k) * ((2 : ℝ)⁻¹ ^ k * (2 : ℝ) ^ k) := by
                rw [show (8 * k : ℕ) = 7 * k + k by omega, pow_add]; ring
          _ = 4 * (2 : ℝ)⁻¹ ^ (7 * k) := by rw [hkk, mul_one]
      have hpow3 : (2 : ℝ)⁻¹ ^ (7 * (k + 1)) = (2 : ℝ)⁻¹ ^ 7 * (2 : ℝ)⁻¹ ^ (7 * k) := by rw [← pow_add]; congr 1; omega
      have halg : 8 - 8 * (2 : ℝ)⁻¹ ^ (7 * k) + 4 * (2 : ℝ)⁻¹ ^ (7 * k) ≤ 8 - 8 * (2 : ℝ)⁻¹ ^ (7 * (k + 1)) := by
        rw [hpow3]; linarith only [show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (7 * k) by positivity]
      have hL_nn : 0 ≤ C_add' * Real.log Q ^ 2 := by positivity
      calc E (1 / 2) ≤ (2 : ℝ)⁻¹ ^ (8 * k) * E (a_seq k) + (8 - 8 * (2 : ℝ)⁻¹ ^ (7 * k)) * C_add' * Real.log Q ^ 2 := h1
        _ ≤ (2 : ℝ)⁻¹ ^ (8 * k) * ((2 : ℝ)⁻¹ ^ 8 * E (a_seq (k + 1)) + C_add' * (4 * (2 : ℝ) ^ k * Real.log Q ^ 2)) +
              (8 - 8 * (2 : ℝ)⁻¹ ^ (7 * k)) * C_add' * Real.log Q ^ 2 := by linarith only [hmul]
        _ = (2 : ℝ)⁻¹ ^ (8 * (k + 1)) * E (a_seq (k + 1)) +
              (8 - 8 * (2 : ℝ)⁻¹ ^ (7 * k) + 4 * (2 : ℝ)⁻¹ ^ (7 * k)) * (C_add' * Real.log Q ^ 2) := by
              have hr1 : (2 : ℝ)⁻¹ ^ (8 * k) * (C_add' * (4 * (2 : ℝ) ^ k * Real.log Q ^ 2)) =
                  4 * (2 : ℝ)⁻¹ ^ (7 * k) * (C_add' * Real.log Q ^ 2) := by
                calc _ = ((2 : ℝ)⁻¹ ^ (8 * k) * (4 * (2 : ℝ) ^ k)) * (C_add' * Real.log Q ^ 2) := by ring
                  _ = _ := by rw [hpow2]
              rw [mul_add, ← mul_assoc, hpow1, hr1]; ring
        _ ≤ (2 : ℝ)⁻¹ ^ (8 * (k + 1)) * E (a_seq (k + 1)) + (8 - 8 * (2 : ℝ)⁻¹ ^ (7 * (k + 1))) * C_add' * Real.log Q ^ 2 := by
              have := mul_le_mul_of_nonneg_right halg hL_nn; linarith only [this]
  have hex : ∃ J : ℕ, (2 : ℝ)⁻¹ ^ (J + 2) < C₁ * Real.log Q / Q := by
    have hpos : 0 < C₁ * Real.log Q / Q := by positivity
    obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (2 : ℝ)⁻¹ < 1)
    exact ⟨J, (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : J ≤ J + 2)).trans_lt hJ⟩
  let J := Nat.find hex
  have hJ_lt : (2 : ℝ)⁻¹ ^ (J + 2) < C₁ * Real.log Q / Q := Nat.find_spec hex
  have hJ_min : ∀ j < J, C₁ * Real.log Q / Q ≤ (2 : ℝ)⁻¹ ^ (j + 2) := fun j hj => not_lt.mp (Nat.find_min hex hj)
  have hbound := hgeom J hJ_min
  have htail_pow : (2 : ℝ)⁻¹ ^ (8 * J) ≤ 2 ^ 16 * (C₁ * Real.log Q / Q) ^ 8 := by
    have h1 : ((2 : ℝ)⁻¹ ^ (J + 2)) ^ 8 ≤ (C₁ * Real.log Q / Q) ^ 8 := pow_le_pow_left₀ (by positivity) hJ_lt.le 8
    calc (2 : ℝ)⁻¹ ^ (8 * J) = 2 ^ 16 * ((2 : ℝ)⁻¹ ^ (J + 2)) ^ 8 := by
          rw [← pow_mul, show (J + 2) * 8 = 8 * J + 16 by omega, pow_add]
          have : (2 : ℝ) ^ 16 * (2 : ℝ)⁻¹ ^ 16 = 1 := by rw [← mul_pow]; norm_num
          nlinarith only [this]
      _ ≤ 2 ^ 16 * (C₁ * Real.log Q / Q) ^ 8 := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hlog8 : Real.log Q ^ 8 ≤ 4 ^ 8 * Q ^ 2 := by
    have h1 := pow_le_pow_left₀ hlog_pos.le (log_le_four_fourth_root (by linarith only [hQ])) 8
    have h2 : Real.sqrt (Real.sqrt Q) ^ 8 = Q ^ 2 := by
      rw [show (8 : ℕ) = 2 * 4 by norm_num, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg Q),
          show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt hQ_pos.le]
    exact h1.trans_eq (by rw [mul_pow, h2])
  have htail : (2 : ℝ)⁻¹ ^ (8 * J) * E (a_seq J) ≤ C_tail := by
    have hEa : E (a_seq J) ≤ C_init * Q ^ 2 := (hE_mono (by dsimp [a_seq]; linarith only [show (0 : ℝ) < (2 : ℝ)⁻¹ ^ (J + 1) by positivity])).trans hE_init
    calc (2 : ℝ)⁻¹ ^ (8 * J) * E (a_seq J)
        ≤ (2 ^ 16 * (C₁ * Real.log Q / Q) ^ 8) * (C_init * Q ^ 2) :=
          mul_le_mul htail_pow hEa (hE_nn _) (by positivity)
      _ = 2 ^ 16 * C₁ ^ 8 * C_init * (Real.log Q ^ 8 / Q ^ 6) := by field_simp [hQ_pos.ne']
      _ ≤ 2 ^ 16 * C₁ ^ 8 * C_init * (4 ^ 8 * Q ^ 2 / Q ^ 6) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog8 (by positivity)) (by positivity)
      _ ≤ C_tail := by
          have hq4 : Q ^ 2 / Q ^ 6 ≤ 1 := by
            rw [div_le_one (pow_pos hQ_pos 6)]
            exact pow_le_pow_right₀ (by linarith only [hQ] : 1 ≤ Q) (by norm_num : 2 ≤ 6)
          rw [mul_div_assoc, hCtail_eq]
          have h1 := mul_le_mul_of_nonneg_left hq4 (by positivity : 0 ≤ 2 ^ 16 * C₁ ^ 8 * C_init * 4 ^ 8)
          linarith only [h1]
  have hdrop : (8 - 8 * (2 : ℝ)⁻¹ ^ (7 * J)) * C_add' * Real.log Q ^ 2 ≤ 8 * C_add' * Real.log Q ^ 2 := by
    nlinarith only [show 0 ≤ (2 : ℝ)⁻¹ ^ (7 * J) by positivity, show 0 ≤ C_add' * Real.log Q ^ 2 by positivity]
  have hC1_l : C_tail ≤ C_tail * Real.log Q ^ 2 := by
    have hCt_nn : 0 ≤ C_tail := by rw [hCtail_eq]; positivity
    exact le_mul_of_one_le_right hCt_nn (by nlinarith only [hlog_gt1])
  linarith only [hbound, htail, hdrop, hC1_l]

private lemma mq3_conv_back {Q : ℝ} {Pg : ℂ → ℂ} {a1 a2 : ℂ → ℝ}
    (hPg_cd : ContDiff ℝ smTop Pg) (ha1_cd : ContDiff ℝ smTop a1) (ha2_cd : ContDiff ℝ smTop a2)
    (hPg1 : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, ‖Pg w‖ ≤ 1)
    (ha_bd : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, |a1 w| ≤ 1 ∧ |a2 w| ≤ 1) :
    ∫ w in Metric.closedBall (0 : ℂ) (1 / 2),
      (‖covX (Pg, a1, a2) w‖ ^ 2 + ‖covY (Pg, a1, a2) w‖ ^ 2 + Q ^ 2 * (1 - ‖Pg w‖ ^ 2) ^ 2) ≤
      4 * (∫ w in Metric.closedBall (0 : ℂ) (1 / 2), pgDens Q Pg w) + 16 * Real.pi := by
  have hvol_h : (volume (Metric.closedBall (0 : ℂ) (1 / 2))).toReal ≤ Real.pi := by
    rw [Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num), ENNReal.coe_toReal]
    change (1 / 2 : ℝ) ^ 2 * Real.pi ≤ Real.pi; linarith only [Real.pi_pos]
  have hi_c : IntegrableOn (fun w : ℂ => ‖covX (Pg, a1, a2) w‖ ^ 2 + ‖covY (Pg, a1, a2) w‖ ^ 2 + Q ^ 2 * (1 - ‖Pg w‖ ^ 2) ^ 2) (Metric.closedBall (0 : ℂ) (1 / 2)) volume :=
    (((((contDiff_covX (U := (Pg, a1, a2)) ⟨hPg_cd, ha1_cd, ha2_cd⟩).continuous.norm.pow 2).add ((contDiff_covY (U := (Pg, a1, a2)) ⟨hPg_cd, ha1_cd, ha2_cd⟩).continuous.norm.pow 2)).add
      (continuous_const.mul ((continuous_const.sub (hPg_cd.continuous.norm.pow 2)).pow 2))).continuousOn.integrableOn_compact (μ := volume) (isCompact_closedBall 0 (1 / 2)))
  have hi_pg : IntegrableOn (pgDens Q Pg) (Metric.closedBall (0 : ℂ) (1 / 2)) volume :=
    (cont_pgDens (Q := Q) hPg_cd).continuousOn.integrableOn_compact (μ := volume) (isCompact_closedBall 0 (1 / 2))
  have hm := setIntegral_mono_on hi_c
    ((hi_pg.const_mul 4).add (integrableOn_const (C := 4) measure_closedBall_lt_top.ne)) measurableSet_closedBall fun w hw => by
      have hw1 : w ∈ Metric.closedBall (0 : ℂ) 1 := Metric.closedBall_subset_closedBall (by norm_num) hw
      obtain ⟨ha1b, ha2b⟩ := ha_bd w hw1
      have hc1 : ‖covX (Pg, a1, a2) w‖ ^ 2 ≤ 2 * ‖cdx Pg w‖ ^ 2 + 2 := by
        have ht' : ‖covX (Pg, a1, a2) w‖ ≤ ‖cdx Pg w‖ + 1 := by
          dsimp [covX, cdx]; refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
          rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_one₀ ha1b (norm_nonneg _) (hPg1 w hw1)
        nlinarith only [pow_le_pow_left₀ (norm_nonneg _) ht' 2, sq_nonneg (‖cdx Pg w‖ - 1)]
      have hc2 : ‖covY (Pg, a1, a2) w‖ ^ 2 ≤ 2 * ‖cdy Pg w‖ ^ 2 + 2 := by
        have ht' : ‖covY (Pg, a1, a2) w‖ ≤ ‖cdy Pg w‖ + 1 := by
          dsimp [covY, cdy]; refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
          rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_one₀ ha2b (norm_nonneg _) (hPg1 w hw1)
        nlinarith only [pow_le_pow_left₀ (norm_nonneg _) ht' 2, sq_nonneg (‖cdy Pg w‖ - 1)]
      dsimp [pgDens, Pi.add_apply]; linarith only [hc1, hc2, sq_nonneg ‖cdx Pg w‖, sq_nonneg ‖cdy Pg w‖, mul_nonneg (sq_nonneg Q) (sq_nonneg (1 - ‖Pg w‖ ^ 2))]
  dsimp only [Pi.add_apply] at hm
  rw [integral_add (hi_pg.const_mul 4) (integrableOn_const measure_closedBall_lt_top.ne),
      integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real] at hm
  linarith only [hm, hvol_h, Real.pi_pos]

/-- Main `MQ3` disc energy estimate: `∫_{B(z₀, r/2)} (|D_A P|² + K² (1 - |P|²)²) ≤ C₃ (log Q)²`. -/
lemma mq3_disc_energy {Ω : Set ℂ} (hΩ : SmoothDom Ω) {C_g : ℝ} (hCg : 0 < C_g) :
    ∃ C₃ : ℝ, 1 ≤ C₃ ∧
      ∀ {K h r Q : ℝ} {U : Field} {z₀ : ℂ},
        1 ≤ K → 0 < h → 0 < r → r ≤ 1 → 4 ≤ Q → K * r = Q →
        hMin Ω K h U → Metric.closedBall z₀ r ⊆ Ω →
        (∀ z ∈ closure Ω, ‖covX U z‖ ^ 2 + ‖covY U z‖ ^ 2 ≤ (C_g * K) ^ 2) →
        (∀ z ∈ Metric.closedBall z₀ r, 0 ≤ B U z ∧ B U z ≤ 2 / r ^ 2) →
        ∫ z in Metric.ball z₀ (r / 2),
          (‖covX U z‖ ^ 2 + ‖covY U z‖ ^ 2 + K ^ 2 * (1 - ‖U.1 z‖ ^ 2) ^ 2) ≤ C₃ * Real.log Q ^ 2 := by
  obtain ⟨C_r, hCr_pos, hCr⟩ := exists_ramp_deriv_bound
  obtain ⟨C₁, c₁, C_add, hC1_16, hc₁_pos, hc₁_le, hCadd_pos, hstep⟩ := mq3_energy_step hCr_pos hCr
  let C_add' : ℝ := C_add + 20 * Real.pi
  let C_init : ℝ := Real.pi * (2 * C_g ^ 2 + 3)
  let C_tail : ℝ := 2 ^ 16 * C₁ ^ 8 * C_init * 4 ^ 8
  let C₃ : ℝ := max 1 (4 * (C_tail + 8 * C_add') + 16 * Real.pi)
  refine ⟨C₃, le_max_left _ _, ?_⟩
  intro K h r Q U z₀ hK hh hr hr1 hQ hKQ hm hball hgrad hBbd
  have hK_pos : 0 < K := lt_of_lt_of_le one_pos hK
  have hQ_pos : 0 < Q := by linarith only [hQ]
  have hlog4 : 1 < Real.log 4 := by
    have h2 : Real.exp 1 < 4 := by linarith only [Real.exp_one_lt_d9]
    exact (Real.log_exp 1) ▸ Real.log_lt_log (Real.exp_pos 1) h2
  have hlog_gt1 : 1 < Real.log Q := lt_of_lt_of_le hlog4 (Real.log_le_log (by norm_num) hQ)
  have hlog_pos : 0 < Real.log Q := by linarith only [hlog_gt1]
  -- Step 1: rescale `U` to `closedBall 0 1` and fix radial gauge `a1, a2` with `|a1|, |a2| ≤ 1`.
  let Ps : ℂ → ℂ := fun w => U.1 (z₀ + (r : ℂ) * w)
  let A1 : ℂ → ℝ := fun w => r * U.2.1 (z₀ + (r : ℂ) * w)
  let A2 : ℂ → ℝ := fun w => r * U.2.2 (z₀ + (r : ℂ) * w)
  let Bs : ℂ → ℝ := fun w => r ^ 2 * B U (z₀ + (r : ℂ) * w)
  have hlin_cd : ContDiff ℝ smTop (fun w : ℂ => z₀ + (r : ℂ) * w) :=
    contDiff_const.add (contDiff_const.mul contDiff_id)
  have hPs_cd : ContDiff ℝ smTop Ps := hm.1.1.comp hlin_cd
  have hA1_cd : ContDiff ℝ smTop A1 := contDiff_const.mul (hm.1.2.1.comp hlin_cd)
  have hA2_cd : ContDiff ℝ smTop A2 := contDiff_const.mul (hm.1.2.2.comp hlin_cd)
  have hBs_cd : ContDiff ℝ smTop Bs := contDiff_const.mul ((contDiff_B hm.1).comp hlin_cd)
  have hB_sc : ∀ w, dx A2 w - dy A1 w = Bs w := fun w => by
    have hd1 : dx A2 w = r ^ 2 * dx U.2.2 (z₀ + (r : ℂ) * w) := by
      have hl : HasDerivAt (fun s : ℝ => z₀ + (r : ℂ) * (w + (s : ℂ))) (r • (1 : ℂ)) 0 :=
        (((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add w).const_mul (r : ℂ)).const_add z₀
          |>.congr_deriv (by rw [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one, Complex.real_smul, mul_one])
      have hfu : HasFDerivAt U.2.2 (fderiv ℝ U.2.2 (z₀ + (r : ℂ) * w)) (z₀ + (r : ℂ) * (w + ((0 : ℝ) : ℂ))) := by
        simpa only [Complex.ofReal_zero, add_zero] using (hm.1.2.2.differentiable smTop_ne_zero _).hasFDerivAt
      have hd := ((hfu.comp_hasDerivAt (0 : ℝ) hl).const_mul r).deriv
      change dx A2 w = _ at hd
      rw [hd, map_smul, ← dx_eq_fderiv (hm.1.2.2.differentiable smTop_ne_zero _), smul_eq_mul]; ring
    have hd2 : dy A1 w = r ^ 2 * dy U.2.1 (z₀ + (r : ℂ) * w) := by
      have hl : HasDerivAt (fun s : ℝ => z₀ + (r : ℂ) * (w + Complex.I * (s : ℂ))) (r • Complex.I) 0 :=
        ((((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul Complex.I).const_add w).const_mul (r : ℂ)).const_add z₀
          |>.congr_deriv (by rw [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one, Complex.real_smul])
      have hfu : HasFDerivAt U.2.1 (fderiv ℝ U.2.1 (z₀ + (r : ℂ) * w)) (z₀ + (r : ℂ) * (w + Complex.I * ((0 : ℝ) : ℂ))) := by
        simpa only [Complex.ofReal_zero, mul_zero, add_zero] using (hm.1.2.1.differentiable smTop_ne_zero _).hasFDerivAt
      have hd := ((hfu.comp_hasDerivAt (0 : ℝ) hl).const_mul r).deriv
      change dy A1 w = _ at hd
      rw [hd, map_smul, ← dy_eq_fderiv (hm.1.2.1.differentiable smTop_ne_zero _), smul_eq_mul]; ring
    rw [hd1, hd2]; dsimp [Bs, B]; ring
  have hcov_sc : ∀ w, covX (Ps, A1, A2) w = (r : ℂ) * covX U (z₀ + (r : ℂ) * w) ∧
      covY (Ps, A1, A2) w = (r : ℂ) * covY U (z₀ + (r : ℂ) * w) := fun w => by
    have hd1 : cdx Ps w = (r : ℂ) * cdx U.1 (z₀ + (r : ℂ) * w) := by
      have hl : HasDerivAt (fun s : ℝ => z₀ + (r : ℂ) * (w + (s : ℂ))) (r • (1 : ℂ)) 0 :=
        (((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add w).const_mul (r : ℂ)).const_add z₀
          |>.congr_deriv (by rw [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one, Complex.real_smul, mul_one])
      have hfu : HasFDerivAt U.1 (fderiv ℝ U.1 (z₀ + (r : ℂ) * w)) (z₀ + (r : ℂ) * (w + ((0 : ℝ) : ℂ))) := by
        simpa only [Complex.ofReal_zero, add_zero] using (hm.1.1.differentiable smTop_ne_zero _).hasFDerivAt
      have hd := (hfu.comp_hasDerivAt (0 : ℝ) hl).deriv
      change cdx Ps w = _ at hd
      rw [hd, map_smul, ← deriv_x_eq_fderiv (hm.1.1.differentiable smTop_ne_zero _), Complex.real_smul]; rfl
    have hd2 : cdy Ps w = (r : ℂ) * cdy U.1 (z₀ + (r : ℂ) * w) := by
      have hl : HasDerivAt (fun s : ℝ => z₀ + (r : ℂ) * (w + Complex.I * (s : ℂ))) (r • Complex.I) 0 :=
        ((((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul Complex.I).const_add w).const_mul (r : ℂ)).const_add z₀
          |>.congr_deriv (by rw [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one, Complex.real_smul])
      have hfu : HasFDerivAt U.1 (fderiv ℝ U.1 (z₀ + (r : ℂ) * w)) (z₀ + (r : ℂ) * (w + Complex.I * ((0 : ℝ) : ℂ))) := by
        simpa only [Complex.ofReal_zero, mul_zero, add_zero] using (hm.1.1.differentiable smTop_ne_zero _).hasFDerivAt
      have hd := (hfu.comp_hasDerivAt (0 : ℝ) hl).deriv
      change cdy Ps w = _ at hd
      rw [hd, map_smul, ← deriv_y_eq_fderiv (hm.1.1.differentiable smTop_ne_zero _), Complex.real_smul]; rfl
    constructor
    · change cdx Ps w - Complex.I * (A1 w : ℂ) * Ps w = (r : ℂ) * (cdx U.1 _ - Complex.I * (U.2.1 _ : ℂ) * U.1 _)
      rw [hd1]; dsimp [A1, Ps]; push_cast; ring
    · change cdy Ps w - Complex.I * (A2 w : ℂ) * Ps w = (r : ℂ) * (cdy U.1 _ - Complex.I * (U.2.2 _ : ℂ) * U.1 _)
      rw [hd2]; dsimp [A2, Ps]; push_cast; ring
  have hmem_Ω : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, z₀ + (r : ℂ) * w ∈ Metric.closedBall z₀ r := fun w hw => by
    simp only [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, sub_zero, norm_mul, Complex.norm_of_nonneg hr.le] at hw ⊢
    exact mul_le_of_le_one_right hr.le hw
  let a1 : ℂ → ℝ := radA1 Bs
  let a2 : ℂ → ℝ := radA2 Bs
  have ha1_cd : ContDiff ℝ smTop a1 := contDiff_radA1 hBs_cd
  have ha2_cd : ContDiff ℝ smTop a2 := contDiff_radA2 hBs_cd
  have ha_bd : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, |a1 w| ≤ 1 ∧ |a2 w| ≤ 1 := fun w hw => by
    have hBs_b : ∀ y ∈ Metric.closedBall (0 : ℂ) 1, |Bs y| ≤ 2 := fun y hy => by
      obtain ⟨h0, h2⟩ := hBbd _ (hmem_Ω y hy)
      dsimp [Bs]; rw [abs_of_nonneg (mul_nonneg (sq_nonneg r) h0)]
      exact (mul_le_mul_of_nonneg_left h2 (sq_nonneg r)).trans_eq (by field_simp [hr.ne'])
    simpa using radA_bound hBs_cd.continuous (by norm_num : (0 : ℝ) ≤ 2) hBs_b hw
  have hcurl_0 : ∀ w ∈ Metric.ball (0 : ℂ) 2, dx (fun y => A2 y - a2 y) w = dy (fun y => A1 y - a1 y) w := fun w _ => by
    have hx : dx (fun y => A2 y - a2 y) w = dx A2 w - dx a2 w :=
      (((hasDerivAt_x_comp (hA2_cd.differentiable smTop_ne_zero w)).congr_deriv (dx_eq_fderiv (hA2_cd.differentiable smTop_ne_zero w)).symm).sub
       ((hasDerivAt_x_comp (ha2_cd.differentiable smTop_ne_zero w)).congr_deriv (dx_eq_fderiv (ha2_cd.differentiable smTop_ne_zero w)).symm)).deriv
    have hy : dy (fun y => A1 y - a1 y) w = dy A1 w - dy a1 w :=
      (((hasDerivAt_y_comp (hA1_cd.differentiable smTop_ne_zero w)).congr_deriv (dy_eq_fderiv (hA1_cd.differentiable smTop_ne_zero w)).symm).sub
       ((hasDerivAt_y_comp (ha1_cd.differentiable smTop_ne_zero w)).congr_deriv (dy_eq_fderiv (ha1_cd.differentiable smTop_ne_zero w)).symm)).deriv
    have hcr : dx a2 w - dy a1 w = Bs w := radA_curl_eq hBs_cd w
    have hcb : dx A2 w - dy A1 w = Bs w := hB_sc w
    have hx' : dx (fun y => A2 y - a2 y) w = dx A2 w - dx a2 w := hx
    have hy' : dy (fun y => A1 y - a1 y) w = dy A1 w - dy a1 w := hy
    linarith only [hx', hy', hcr, hcb]
  obtain ⟨φ, hφ_cd, hφ_eq⟩ := poincare_ball (hA1_cd.sub ha1_cd) (hA2_cd.sub ha2_cd) (by norm_num : (0 : ℝ) < 2) hcurl_0
  let Pg : ℂ → ℂ := fun w => Ps w * Complex.exp (-Complex.I * (φ w : ℂ))
  have hPg_cd : ContDiff ℝ smTop Pg := hPs_cd.mul (Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hφ_cd)))
  have hPg_norm : ∀ w, ‖Pg w‖ = ‖Ps w‖ := fun w => by
    dsimp [Pg]; rw [norm_mul, show ‖Complex.exp (-Complex.I * (φ w : ℂ))‖ = 1 by
      rw [Complex.norm_exp]; simp, mul_one]
  have hPg1 : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, ‖Pg w‖ ≤ 1 := fun w hw => by
    rw [hPg_norm]; exact hP_norm_le_one hΩ hK_pos hm _ (subset_closure (hball (hmem_Ω w hw)))
  have hcov_pg : ∀ w ∈ Metric.closedBall (0 : ℂ) 1,
      ‖covX (Pg, a1, a2) w‖ ^ 2 + ‖covY (Pg, a1, a2) w‖ ^ 2 =
        r ^ 2 * (‖covX U (z₀ + (r : ℂ) * w)‖ ^ 2 + ‖covY U (z₀ + (r : ℂ) * w)‖ ^ 2) := fun w hw => by
    have hmem2 : w ∈ Metric.ball (0 : ℂ) 2 := by
      simp only [Metric.mem_ball, Metric.mem_closedBall, dist_zero_right] at hw ⊢; linarith only [hw]
    obtain ⟨hcx, hcy⟩ := cov_gauge_eq hPs_cd hφ_cd (hφ_eq w hmem2).1 (hφ_eq w hmem2).2
    have hne : ‖Complex.exp (-Complex.I * (φ w : ℂ))‖ = 1 := by rw [Complex.norm_exp]; simp
    rw [hcx, hcy, norm_mul, norm_mul, hne, mul_one, mul_one, (hcov_sc w).1, (hcov_sc w).2,
        norm_mul, norm_mul, Complex.norm_of_nonneg hr.le]; ring
  -- Step 2: energy monotonicity & single-step minimality comparison!
  let E : ℝ → ℝ := fun ρ => ∫ w in Metric.closedBall (0 : ℂ) ρ, pgDens Q Pg w
  have hE_mono : ∀ {s₁ s₂ : ℝ}, s₁ ≤ s₂ → E s₁ ≤ E s₂ := fun hs =>
    setIntegral_mono_set ((cont_pgDens hPg_cd).continuousOn.integrableOn_compact (isCompact_closedBall 0 _))
      (Eventually.of_forall fun _ => pgDens_nonneg _ _ _) (Eventually.of_forall (Metric.closedBall_subset_closedBall hs))
  have hE_nn : ∀ ρ, 0 ≤ E ρ := fun ρ => setIntegral_nonneg measurableSet_closedBall fun _ _ => pgDens_nonneg _ _ _
  have hE_init : E 1 ≤ C_init * Q ^ 2 := by
    have hvol1 : (volume (Metric.closedBall (0 : ℂ) 1)).toReal = Real.pi := by
      rw [Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal zero_le_one, ENNReal.coe_toReal]; simp
    calc E 1 ≤ ∫ _w in Metric.closedBall (0 : ℂ) 1, (2 * C_g ^ 2 + 3) * Q ^ 2 :=
          setIntegral_mono_on ((cont_pgDens hPg_cd).continuousOn.integrableOn_compact (isCompact_closedBall 0 1))
            (integrableOn_const measure_closedBall_lt_top.ne) measurableSet_closedBall fun w hw => by
              obtain ⟨ha1b, ha2b⟩ := ha_bd w hw
              have hP1 := hPg1 w hw
              have hc1 : ‖cdx Pg w‖ ^ 2 ≤ 2 * ‖covX (Pg, a1, a2) w‖ ^ 2 + 2 := by
                have heq : cdx Pg w = covX (Pg, a1, a2) w + Complex.I * (a1 w : ℂ) * Pg w := by dsimp [covX, cdx]; ring
                have ht : ‖cdx Pg w‖ ≤ ‖covX (Pg, a1, a2) w‖ + 1 := by
                  rw [heq]; refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
                  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
                  exact mul_le_one₀ ha1b (norm_nonneg _) hP1
                nlinarith only [pow_le_pow_left₀ (norm_nonneg _) ht 2, sq_nonneg (‖covX (Pg, a1, a2) w‖ - 1)]
              have hc2 : ‖cdy Pg w‖ ^ 2 ≤ 2 * ‖covY (Pg, a1, a2) w‖ ^ 2 + 2 := by
                have heq : cdy Pg w = covY (Pg, a1, a2) w + Complex.I * (a2 w : ℂ) * Pg w := by dsimp [covY, cdy]; ring
                have ht : ‖cdy Pg w‖ ≤ ‖covY (Pg, a1, a2) w‖ + 1 := by
                  rw [heq]; refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
                  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
                  exact mul_le_one₀ ha2b (norm_nonneg _) hP1
                nlinarith only [pow_le_pow_left₀ (norm_nonneg _) ht 2, sq_nonneg (‖covY (Pg, a1, a2) w‖ - 1)]
              have hgr := hgrad _ (subset_closure (hball (hmem_Ω w hw)))
              have hcg : ‖covX (Pg, a1, a2) w‖ ^ 2 + ‖covY (Pg, a1, a2) w‖ ^ 2 ≤ C_g ^ 2 * Q ^ 2 := by
                rw [hcov_pg w hw]
                calc r ^ 2 * _ ≤ r ^ 2 * (C_g * K) ^ 2 := mul_le_mul_of_nonneg_left hgr (sq_nonneg r)
                  _ = C_g ^ 2 * Q ^ 2 := by rw [← hKQ]; ring
              have hpot : (1 - ‖Pg w‖ ^ 2) ^ 2 ≤ 1 := by
                have : 0 ≤ 1 - ‖Pg w‖ ^ 2 := by nlinarith only [hP1, norm_nonneg (Pg w)]
                have : 1 - ‖Pg w‖ ^ 2 ≤ 1 := by linarith only [sq_nonneg ‖Pg w‖]
                nlinarith only [‹0 ≤ 1 - ‖Pg w‖ ^ 2›, ‹1 - ‖Pg w‖ ^ 2 ≤ 1›]
              dsimp [pgDens]; nlinarith only [hc1, hc2, hcg, hpot, sq_nonneg Q, hQ]
      _ = C_init * Q ^ 2 := by rw [setIntegral_const, smul_eq_mul, Measure.real, hvol1]; dsimp [C_init]; ring
  have hstep_E : ∀ {a b : ℝ}, 1 / 2 ≤ a → a < b → b < 1 → C₁ * Real.log Q / Q ≤ b - a →
      E a ≤ (2 : ℝ)⁻¹ ^ 8 * E b + C_add' * Real.log Q ^ 2 / (b - a) := fun {a b} ha hab hb hd => by
    classical
    obtain ⟨t, P_t, ht, hPt_cd, hPt1, hPt_eq, hPt_bd⟩ := hstep hQ ha hab hb hd hPg_cd hPg1
    have ht_lt1 : t < 1 := lt_of_le_of_lt ht.2 hb
    have ht_pos : 0 < t := by linarith only [ha, hab, ht.1]
    -- Glue `P_t` back into a global `okS` competitor `W` on `ℂ`!
    let W : Field :=
      (fun z => if z ∈ Metric.ball z₀ r then
        P_t ((z - z₀) / (r : ℂ)) * Complex.exp (Complex.I * (φ ((z - z₀) / (r : ℂ)) : ℂ)) else U.1 z,
       U.2.1, U.2.2)
    have hW_eq_out : ∀ z, t * r < ‖z - z₀‖ → W.1 z = U.1 z := fun z hz => by
      by_cases hm1 : z ∈ Metric.ball z₀ r
      · change (if z ∈ Metric.ball z₀ r then
          P_t ((z - z₀) / (r : ℂ)) * Complex.exp (Complex.I * (φ ((z - z₀) / (r : ℂ)) : ℂ)) else U.1 z) = U.1 z
        rw [ite_eq_left hm1]
        have hnorm_gt : t ≤ ‖(z - z₀) / (r : ℂ)‖ := by
          rw [norm_div, Complex.norm_of_nonneg hr.le, le_div_iff₀ hr]; exact hz.le
        rw [hPt_eq _ hnorm_gt]; dsimp [Pg, Ps]
        rw [show z₀ + (r : ℂ) * ((z - z₀) / (r : ℂ)) = z by field_simp [Complex.ofReal_ne_zero.mpr hr.ne']; ring,
            mul_assoc, ← Complex.exp_add]
        simp
      · change (if z ∈ Metric.ball z₀ r then _ else U.1 z) = U.1 z
        exact ite_eq_right hm1
    have hW_cd : okS W := ⟨contDiff_iff_contDiffAt.mpr fun z => by
      by_cases hm1 : z ∈ Metric.ball z₀ r
      · have hev : W.1 =ᶠ[𝓝 z] fun y => P_t ((y - z₀) / (r : ℂ)) * Complex.exp (Complex.I * (φ ((y - z₀) / (r : ℂ)) : ℂ)) :=
          Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hm1) fun y hy => by dsimp [W]; exact ite_eq_left hy
        have hs : ContDiff ℝ smTop (fun y : ℂ => P_t ((y - z₀) / (r : ℂ)) * Complex.exp (Complex.I * (φ ((y - z₀) / (r : ℂ)) : ℂ))) :=
          (hPt_cd.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
            (Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hφ_cd.comp ((contDiff_id.sub contDiff_const).div_const _)))))
        exact hs.contDiffAt.congr_of_eventuallyEq hev
      · have hgt : t * r < ‖z - z₀‖ := by
          have hge : r ≤ ‖z - z₀‖ := not_lt.mp (by simpa [Metric.mem_ball, dist_eq_norm] using hm1)
          nlinarith only [hge, ht_lt1, hr]
        have hev : W.1 =ᶠ[𝓝 z] U.1 :=
          Filter.eventually_of_mem ((isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds hgt)
            fun y hy => hW_eq_out y hy
        exact hm.1.1.contDiffAt.congr_of_eventuallyEq hev, hm.1.2.1, hm.1.2.2⟩
    have hmin_le := hm.2 W hW_cd
    have hsub_tr : Metric.ball z₀ (t * r) ⊆ Ω :=
      Metric.ball_subset_closedBall.trans ((Metric.closedBall_subset_closedBall (by nlinarith only [ht_lt1, hr])).trans hball)
    have hdiff_zero : ∫ z in Ω \ Metric.ball z₀ (t * r), hDens K h U z = ∫ z in Ω \ Metric.ball z₀ (t * r), hDens K h W z := by
      have hsp : volume (Metric.sphere z₀ (t * r)) = 0 := MeasureTheory.Measure.addHaar_sphere volume z₀ (t * r)
      refine setIntegral_congr_ae (hΩ.1.measurableSet.diff Metric.isOpen_ball.measurableSet) ?_
      refine (show ∀ᵐ z ∂volume, z ∉ Metric.sphere z₀ (t * r) by
        rw [ae_iff]; exact measure_mono_null (fun z hz => by simpa [Classical.not_not] using hz) hsp).mono fun z hns hz => ?_
      have hgt : t * r < ‖z - z₀‖ := lt_of_le_of_ne (not_lt.mp (by simpa [Metric.mem_ball, dist_eq_norm] using hz.2))
        (fun heq => hns (by simpa [Metric.mem_sphere, dist_eq_norm] using heq.symm))
      have hev : W.1 =ᶠ[𝓝 z] U.1 :=
        Filter.eventually_of_mem ((isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds hgt)
          fun y hy => hW_eq_out y hy
      have htx : Tendsto (fun s : ℝ => z + (s : ℂ)) (𝓝 0) (𝓝 z) := by
        have hc : ContinuousAt (fun s : ℝ => z + (s : ℂ)) 0 := (continuous_const.add Complex.continuous_ofReal).continuousAt
        simpa only [Complex.ofReal_zero, add_zero] using hc.tendsto
      have hty : Tendsto (fun s : ℝ => z + Complex.I * (s : ℂ)) (𝓝 0) (𝓝 z) := by
        have hc : ContinuousAt (fun s : ℝ => z + Complex.I * (s : ℂ)) 0 :=
          (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousAt
        simpa only [Complex.ofReal_zero, mul_zero, add_zero] using hc.tendsto
      have hcx : covX W z = covX U z := by
        dsimp [covX, cdx]
        rw [show (fun s : ℝ => W.1 (z + (s : ℂ))) = W.1 ∘ fun s : ℝ => z + (s : ℂ) from rfl,
            (hev.comp_tendsto htx).deriv_eq, hev.eq_of_nhds]; rfl
      have hcy : covY W z = covY U z := by
        dsimp [covY, cdy]
        rw [show (fun s : ℝ => W.1 (z + Complex.I * (s : ℂ))) = W.1 ∘ fun s : ℝ => z + Complex.I * (s : ℂ) from rfl,
            (hev.comp_tendsto hty).deriv_eq, hev.eq_of_nhds]; rfl
      have hBw : B W z = B U z := rfl
      simp only [hDens_eq, hcx, hcy, hBw, hev.eq_of_nhds]
    have hball_le : ∫ z in Metric.ball z₀ (t * r), hDens K h U z ≤ ∫ z in Metric.ball z₀ (t * r), hDens K h W z := by
      have hsplit_U := setIntegral_union (s := Metric.ball z₀ (t * r)) (t := Ω \ Metric.ball z₀ (t * r))
        disjoint_sdiff_self_right (hΩ.1.measurableSet.diff Metric.isOpen_ball.measurableSet)
        ((intOn_of_contOn_compact hΩ.2.2.1 (contOn_dens (hCoeffsOk Ω hK_pos h) hm.1)).mono_set hsub_tr)
        ((intOn_of_contOn_compact hΩ.2.2.1 (contOn_dens (hCoeffsOk Ω hK_pos h) hm.1)).mono_set Set.sdiff_subset)
      have hsplit_W := setIntegral_union (s := Metric.ball z₀ (t * r)) (t := Ω \ Metric.ball z₀ (t * r))
        disjoint_sdiff_self_right (hΩ.1.measurableSet.diff Metric.isOpen_ball.measurableSet)
        ((intOn_of_contOn_compact hΩ.2.2.1 (contOn_dens (hCoeffsOk Ω hK_pos h) hW_cd)).mono_set hsub_tr)
        ((intOn_of_contOn_compact hΩ.2.2.1 (contOn_dens (hCoeffsOk Ω hK_pos h) hW_cd)).mono_set Set.sdiff_subset)
      rw [Set.union_sdiff_cancel hsub_tr] at hsplit_U hsplit_W
      have hmin' : ∫ z in Ω, dens (fun _ => 1) (fun _ => 1) (fun _ => K ^ 2) (fun _ => 1) (fun _ => h) U z ≤
          ∫ z in Ω, dens (fun _ => 1) (fun _ => 1) (fun _ => K ^ 2) (fun _ => 1) (fun _ => h) W z := hmin_le
      have hdz : ∫ z in Ω \ Metric.ball z₀ (t * r), dens (fun _ => 1) (fun _ => 1) (fun _ => K ^ 2) (fun _ => 1) (fun _ => h) U z =
          ∫ z in Ω \ Metric.ball z₀ (t * r), dens (fun _ => 1) (fun _ => 1) (fun _ => K ^ 2) (fun _ => 1) (fun _ => h) W z := hdiff_zero
      rw [hsplit_U, hsplit_W, hdz] at hmin'
      exact le_of_add_le_add_right hmin'
    -- Rescale `ball z₀ (t * r)` to `ball 0 t` and cancel `(B - h)²`.
    rw [integral_ball_rescale hr ht_pos.le, integral_ball_rescale hr ht_pos.le] at hball_le
    have hball_res : ∫ w in Metric.ball (0 : ℂ) t,
        (‖covX (Pg, a1, a2) w‖ ^ 2 + ‖covY (Pg, a1, a2) w‖ ^ 2 + Q ^ 2 * (1 - ‖Pg w‖ ^ 2) ^ 2 / 4) ≤
      ∫ w in Metric.ball (0 : ℂ) t,
        (‖covX (P_t, a1, a2) w‖ ^ 2 + ‖covY (P_t, a1, a2) w‖ ^ 2 + Q ^ 2 * (1 - ‖P_t w‖ ^ 2) ^ 2 / 4) := by
      have hmul_le : ∫ w in Metric.ball (0 : ℂ) t, hDens K h U (z₀ + (r : ℂ) * w) ≤
          ∫ w in Metric.ball (0 : ℂ) t, hDens K h W (z₀ + (r : ℂ) * w) := by
        nlinarith only [hball_le, pow_pos hr 2]
      have hsc_U : ∀ w ∈ Metric.ball (0 : ℂ) t,
          2 * r ^ 2 * hDens K h U (z₀ + (r : ℂ) * w) =
            (‖covX (Pg, a1, a2) w‖ ^ 2 + ‖covY (Pg, a1, a2) w‖ ^ 2 + Q ^ 2 * (1 - ‖Pg w‖ ^ 2) ^ 2 / 4) +
            r ^ 2 * (B U (z₀ + (r : ℂ) * w) - h) ^ 2 := fun w hw => by
        have hw1 : w ∈ Metric.closedBall (0 : ℂ) 1 := by
          simp only [Metric.mem_ball, Metric.mem_closedBall, dist_zero_right] at hw ⊢; linarith only [hw, ht_lt1]
        rw [hDens_eq, hcov_pg w hw1, ← hPg_norm w]
        have : r ^ 2 * K ^ 2 = Q ^ 2 := by rw [← hKQ]; ring
        rw [← this]; ring
      have hsc_W : ∀ w ∈ Metric.ball (0 : ℂ) t,
          2 * r ^ 2 * hDens K h W (z₀ + (r : ℂ) * w) =
            (‖covX (P_t, a1, a2) w‖ ^ 2 + ‖covY (P_t, a1, a2) w‖ ^ 2 + Q ^ 2 * (1 - ‖P_t w‖ ^ 2) ^ 2 / 4) +
            r ^ 2 * (B U (z₀ + (r : ℂ) * w) - h) ^ 2 := fun w hw => by
        have hmem_r : z₀ + (r : ℂ) * w ∈ Metric.ball z₀ r := by
          simp only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero, norm_mul, Complex.norm_of_nonneg hr.le] at hw ⊢
          exact mul_lt_of_lt_one_right hr (hw.trans ht_lt1)
        have hmem2 : w ∈ Metric.ball (0 : ℂ) 2 := by
          simp only [Metric.mem_ball, dist_zero_right] at hw ⊢; linarith only [hw, ht_lt1]
        let Ws : ℂ → ℂ := fun y => W.1 (z₀ + (r : ℂ) * y)
        have hWs_ev : Ws =ᶠ[𝓝 w] fun y => P_t y * Complex.exp (Complex.I * (φ y : ℂ)) :=
          Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball ht_lt1.le hw))
            fun y hy => by
              have hmy : z₀ + (r : ℂ) * y ∈ Metric.ball z₀ r := by
                simp only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero, norm_mul, Complex.norm_of_nonneg hr.le] at hy ⊢
                exact mul_lt_of_lt_one_right hr hy
              dsimp [Ws, W]; rw [ite_eq_left hmy]
              have hdiv : (z₀ + (r : ℂ) * y - z₀) / (r : ℂ) = y := by field_simp [Complex.ofReal_ne_zero.mpr hr.ne']; ring
              rw [hdiv]
        have hne_exp : ‖Complex.exp (Complex.I * (φ w : ℂ))‖ = 1 := by rw [Complex.norm_exp]; simp
        have hcov_w := cov_gauge_eq (Ps := fun y => P_t y * Complex.exp (Complex.I * (φ y : ℂ)))
          (A1 := A1) (A2 := A2) (a1 := a1) (a2 := a2) (φ := φ)
          (hPt_cd.mul (Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hφ_cd)))) hφ_cd
          (hφ_eq w hmem2).1 (hφ_eq w hmem2).2
        have hPg_w : (fun y => (P_t y * Complex.exp (Complex.I * (φ y : ℂ))) * Complex.exp (-Complex.I * (φ y : ℂ))) = P_t :=
          funext fun y => by rw [mul_assoc, ← Complex.exp_add]; simp
        rw [hPg_w] at hcov_w
        have htx : Tendsto (fun s : ℝ => w + (s : ℂ)) (𝓝 0) (𝓝 w) := by
          have hc : ContinuousAt (fun s : ℝ => w + (s : ℂ)) 0 := (continuous_const.add Complex.continuous_ofReal).continuousAt
          simpa only [Complex.ofReal_zero, add_zero] using hc.tendsto
        have hty : Tendsto (fun s : ℝ => w + Complex.I * (s : ℂ)) (𝓝 0) (𝓝 w) := by
          have hc : ContinuousAt (fun s : ℝ => w + Complex.I * (s : ℂ)) 0 :=
            (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousAt
          simpa only [Complex.ofReal_zero, mul_zero, add_zero] using hc.tendsto
        have hcW_x : r ^ 2 * ‖covX W (z₀ + (r : ℂ) * w)‖ ^ 2 = ‖covX (P_t, a1, a2) w‖ ^ 2 := by
          have hl : HasDerivAt (fun s : ℝ => z₀ + (r : ℂ) * (w + (s : ℂ))) (r • (1 : ℂ)) 0 :=
            (((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add w).const_mul (r : ℂ)).const_add z₀
              |>.congr_deriv (by rw [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one, Complex.real_smul, mul_one])
          have hfu : HasFDerivAt W.1 (fderiv ℝ W.1 (z₀ + (r : ℂ) * w)) (z₀ + (r : ℂ) * (w + ((0 : ℝ) : ℂ))) := by
            simpa only [Complex.ofReal_zero, add_zero] using (hW_cd.1.differentiable smTop_ne_zero _).hasFDerivAt
          have hd := (hfu.comp_hasDerivAt (0 : ℝ) hl).deriv
          change cdx Ws w = _ at hd
          rw [map_smul, ← deriv_x_eq_fderiv (hW_cd.1.differentiable smTop_ne_zero _), Complex.real_smul] at hd
          have hsc : covX (Ws, A1, A2) w = (r : ℂ) * covX W (z₀ + (r : ℂ) * w) := by
            change cdx Ws w - Complex.I * (A1 w : ℂ) * Ws w = (r : ℂ) * (cdx W.1 _ - Complex.I * (W.2.1 _ : ℂ) * W.1 _)
            rw [hd]; dsimp [A1, Ws]; change _ = (r : ℂ) * (cdx W.1 _ - Complex.I * (U.2.1 _ : ℂ) * W.1 _); dsimp [cdx]; push_cast; ring
          have heq_ws : covX (Ws, A1, A2) w = covX (fun y => P_t y * Complex.exp (Complex.I * (φ y : ℂ)), A1, A2) w := by
            dsimp [covX, cdx]
            rw [show (fun s : ℝ => Ws (w + (s : ℂ))) = Ws ∘ fun s : ℝ => w + (s : ℂ) from rfl,
                (hWs_ev.comp_tendsto htx).deriv_eq, hWs_ev.eq_of_nhds]; rfl
          rw [hcov_w.1, ← heq_ws, hsc, norm_mul, norm_mul, Complex.norm_of_nonneg hr.le,
              show ‖Complex.exp (-Complex.I * (φ w : ℂ))‖ = 1 by rw [Complex.norm_exp]; simp, mul_one]; ring
        have hcW_y : r ^ 2 * ‖covY W (z₀ + (r : ℂ) * w)‖ ^ 2 = ‖covY (P_t, a1, a2) w‖ ^ 2 := by
          have hl : HasDerivAt (fun s : ℝ => z₀ + (r : ℂ) * (w + Complex.I * (s : ℂ))) (r • Complex.I) 0 :=
            ((((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul Complex.I).const_add w).const_mul (r : ℂ)).const_add z₀
              |>.congr_deriv (by rw [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one, Complex.real_smul])
          have hfu : HasFDerivAt W.1 (fderiv ℝ W.1 (z₀ + (r : ℂ) * w)) (z₀ + (r : ℂ) * (w + Complex.I * ((0 : ℝ) : ℂ))) := by
            simpa only [Complex.ofReal_zero, mul_zero, add_zero] using (hW_cd.1.differentiable smTop_ne_zero _).hasFDerivAt
          have hd := (hfu.comp_hasDerivAt (0 : ℝ) hl).deriv
          change cdy Ws w = _ at hd
          rw [map_smul, ← deriv_y_eq_fderiv (hW_cd.1.differentiable smTop_ne_zero _), Complex.real_smul] at hd
          have hsc : covY (Ws, A1, A2) w = (r : ℂ) * covY W (z₀ + (r : ℂ) * w) := by
            change cdy Ws w - Complex.I * (A2 w : ℂ) * Ws w = (r : ℂ) * (cdy W.1 _ - Complex.I * (W.2.2 _ : ℂ) * W.1 _)
            rw [hd]; dsimp [A2, Ws]; change _ = (r : ℂ) * (cdy W.1 _ - Complex.I * (U.2.2 _ : ℂ) * W.1 _); dsimp [cdy]; push_cast; ring
          have heq_ws : covY (Ws, A1, A2) w = covY (fun y => P_t y * Complex.exp (Complex.I * (φ y : ℂ)), A1, A2) w := by
            dsimp [covY, cdy]
            rw [show (fun s : ℝ => Ws (w + Complex.I * (s : ℂ))) = Ws ∘ fun s : ℝ => w + Complex.I * (s : ℂ) from rfl,
                (hWs_ev.comp_tendsto hty).deriv_eq, hWs_ev.eq_of_nhds]; rfl
          rw [hcov_w.2, ← heq_ws, hsc, norm_mul, norm_mul, Complex.norm_of_nonneg hr.le,
              show ‖Complex.exp (-Complex.I * (φ w : ℂ))‖ = 1 by rw [Complex.norm_exp]; simp, mul_one]; ring
        have hWn : ‖W.1 (z₀ + (r : ℂ) * w)‖ = ‖P_t w‖ := by
          have := congrArg (‖·‖) hWs_ev.eq_of_nhds; dsimp [Ws] at this; rwa [norm_mul, hne_exp, mul_one] at this
        have hBw : B W (z₀ + (r : ℂ) * w) = B U (z₀ + (r : ℂ) * w) := rfl
        rw [hDens_eq, hWn, hBw]
        have : r ^ 2 * K ^ 2 = Q ^ 2 := by rw [← hKQ]; ring
        rw [← this]
        linarith only [hcW_x, hcW_y, show 2 * r ^ 2 * ((‖covX W (z₀ + (r : ℂ) * w)‖ ^ 2 + ‖covY W (z₀ + (r : ℂ) * w)‖ ^ 2 + (B U (z₀ + (r : ℂ) * w) - h) ^ 2 + K ^ 2 * (1 - ‖P_t w‖ ^ 2) ^ 2 / 4) / 2) =
          r ^ 2 * ‖covX W (z₀ + (r : ℂ) * w)‖ ^ 2 + r ^ 2 * ‖covY W (z₀ + (r : ℂ) * w)‖ ^ 2 + r ^ 2 * K ^ 2 * (1 - ‖P_t w‖ ^ 2) ^ 2 / 4 + r ^ 2 * (B U (z₀ + (r : ℂ) * w) - h) ^ 2 by ring]
      have hB_i : IntegrableOn (fun w : ℂ => r ^ 2 * (B U (z₀ + (r : ℂ) * w) - h) ^ 2) (Metric.ball (0 : ℂ) t) :=
        ((continuous_const.mul (((contDiff_B hm.1).continuous.comp hlin_cd.continuous).sub continuous_const |>.pow 2)).continuousOn.integrableOn_compact
          (isCompact_closedBall 0 t)).mono_set Metric.ball_subset_closedBall
      have hiU : IntegrableOn (fun w : ℂ => ‖covX (Pg, a1, a2) w‖ ^ 2 + ‖covY (Pg, a1, a2) w‖ ^ 2 + Q ^ 2 * (1 - ‖Pg w‖ ^ 2) ^ 2 / 4) (Metric.ball (0 : ℂ) t) :=
        (((((contDiff_covX (U := (Pg, a1, a2)) ⟨hPg_cd, ha1_cd, ha2_cd⟩).continuous.norm.pow 2).add ((contDiff_covY (U := (Pg, a1, a2)) ⟨hPg_cd, ha1_cd, ha2_cd⟩).continuous.norm.pow 2)).add
          ((continuous_const.mul ((continuous_const.sub (hPg_cd.continuous.norm.pow 2)).pow 2)).div_const 4)).continuousOn.integrableOn_compact
          (isCompact_closedBall 0 t)).mono_set Metric.ball_subset_closedBall
      have hiW : IntegrableOn (fun w : ℂ => ‖covX (P_t, a1, a2) w‖ ^ 2 + ‖covY (P_t, a1, a2) w‖ ^ 2 + Q ^ 2 * (1 - ‖P_t w‖ ^ 2) ^ 2 / 4) (Metric.ball (0 : ℂ) t) :=
        (((((contDiff_covX (U := (P_t, a1, a2)) ⟨hPt_cd, ha1_cd, ha2_cd⟩).continuous.norm.pow 2).add ((contDiff_covY (U := (P_t, a1, a2)) ⟨hPt_cd, ha1_cd, ha2_cd⟩).continuous.norm.pow 2)).add
          ((continuous_const.mul ((continuous_const.sub (hPt_cd.continuous.norm.pow 2)).pow 2)).div_const 4)).continuousOn.integrableOn_compact
          (isCompact_closedBall 0 t)).mono_set Metric.ball_subset_closedBall
      have h1 : 2 * r ^ 2 * ∫ w in Metric.ball (0 : ℂ) t, hDens K h U (z₀ + (r : ℂ) * w) =
          (∫ w in Metric.ball (0 : ℂ) t, (‖covX (Pg, a1, a2) w‖ ^ 2 + ‖covY (Pg, a1, a2) w‖ ^ 2 + Q ^ 2 * (1 - ‖Pg w‖ ^ 2) ^ 2 / 4)) +
          ∫ w in Metric.ball (0 : ℂ) t, r ^ 2 * (B U (z₀ + (r : ℂ) * w) - h) ^ 2 := by
        rw [← integral_const_mul, setIntegral_congr_fun Metric.isOpen_ball.measurableSet hsc_U, integral_add hiU hB_i]
      have h2 : 2 * r ^ 2 * ∫ w in Metric.ball (0 : ℂ) t, hDens K h W (z₀ + (r : ℂ) * w) =
          (∫ w in Metric.ball (0 : ℂ) t, (‖covX (P_t, a1, a2) w‖ ^ 2 + ‖covY (P_t, a1, a2) w‖ ^ 2 + Q ^ 2 * (1 - ‖P_t w‖ ^ 2) ^ 2 / 4)) +
          ∫ w in Metric.ball (0 : ℂ) t, r ^ 2 * (B U (z₀ + (r : ℂ) * w) - h) ^ 2 := by
        rw [← integral_const_mul, setIntegral_congr_fun Metric.isOpen_ball.measurableSet hsc_W, integral_add hiW hB_i]
      nlinarith only [hmul_le, h1, h2, pow_pos hr 2]
    -- Convert `cov` back to `cdx/cdy` using `|a1|, |a2| ≤ 1` and `‖Pg‖, ‖P_t‖ ≤ 1`!
    have hae_t : (Metric.ball (0 : ℂ) t : Set ℂ) =ᵐ[volume] Metric.closedBall (0 : ℂ) t :=
      MeasureTheory.ae_eq_set.mpr
        ⟨by rw [Set.sdiff_eq_empty.mpr Metric.ball_subset_closedBall, measure_empty],
         measure_mono_null (fun w hw => by simpa [Metric.mem_sphere] using le_antisymm (by simpa [Metric.mem_closedBall] using hw.1) (not_lt.mp (by simpa [Metric.mem_ball] using hw.2)))
           (MeasureTheory.Measure.addHaar_sphere volume 0 t)⟩
    have hvol_t : (volume (Metric.closedBall (0 : ℂ) t)).toReal ≤ Real.pi := by
      rw [Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal ht_pos.le, ENNReal.coe_toReal]
      change t ^ 2 * Real.pi ≤ Real.pi
      exact mul_le_of_le_one_left Real.pi_pos.le (by nlinarith only [ht_lt1, ht_pos])
    rw [setIntegral_congr_set hae_t, setIntegral_congr_set hae_t] at hball_res
    have hlhs : E t ≤ 4 * (∫ w in Metric.closedBall (0 : ℂ) t,
        (‖covX (Pg, a1, a2) w‖ ^ 2 + ‖covY (Pg, a1, a2) w‖ ^ 2 + Q ^ 2 * (1 - ‖Pg w‖ ^ 2) ^ 2 / 4)) + 4 * Real.pi := by
      have hi_c : IntegrableOn (fun w : ℂ => ‖covX (Pg, a1, a2) w‖ ^ 2 + ‖covY (Pg, a1, a2) w‖ ^ 2 + Q ^ 2 * (1 - ‖Pg w‖ ^ 2) ^ 2 / 4) (Metric.closedBall (0 : ℂ) t) volume :=
        (((((contDiff_covX (U := (Pg, a1, a2)) ⟨hPg_cd, ha1_cd, ha2_cd⟩).continuous.norm.pow 2).add ((contDiff_covY (U := (Pg, a1, a2)) ⟨hPg_cd, ha1_cd, ha2_cd⟩).continuous.norm.pow 2)).add
          ((continuous_const.mul ((continuous_const.sub (hPg_cd.continuous.norm.pow 2)).pow 2)).div_const 4)).continuousOn.integrableOn_compact (μ := volume) (isCompact_closedBall 0 t))
      have hm := setIntegral_mono_on ((cont_pgDens (Q := Q) hPg_cd).continuousOn.integrableOn_compact (isCompact_closedBall 0 t))
        ((hi_c.const_mul 4).add (integrableOn_const (C := 4) measure_closedBall_lt_top.ne)) measurableSet_closedBall fun w hw => by
          have hw1 : w ∈ Metric.closedBall (0 : ℂ) 1 := Metric.closedBall_subset_closedBall ht_lt1.le hw
          obtain ⟨ha1b, ha2b⟩ := ha_bd w hw1
          have hc1 : ‖cdx Pg w‖ ^ 2 ≤ 2 * ‖covX (Pg, a1, a2) w‖ ^ 2 + 2 := by
            have heq : cdx Pg w = covX (Pg, a1, a2) w + Complex.I * (a1 w : ℂ) * Pg w := by dsimp [covX, cdx]; ring
            have ht' : ‖cdx Pg w‖ ≤ ‖covX (Pg, a1, a2) w‖ + 1 := by
              rw [heq]; refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
              rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_one₀ ha1b (norm_nonneg _) (hPg1 w hw1)
            nlinarith only [pow_le_pow_left₀ (norm_nonneg _) ht' 2, sq_nonneg (‖covX (Pg, a1, a2) w‖ - 1)]
          have hc2 : ‖cdy Pg w‖ ^ 2 ≤ 2 * ‖covY (Pg, a1, a2) w‖ ^ 2 + 2 := by
            have heq : cdy Pg w = covY (Pg, a1, a2) w + Complex.I * (a2 w : ℂ) * Pg w := by dsimp [covY, cdy]; ring
            have ht' : ‖cdy Pg w‖ ≤ ‖covY (Pg, a1, a2) w‖ + 1 := by
              rw [heq]; refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
              rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_one₀ ha2b (norm_nonneg _) (hPg1 w hw1)
            nlinarith only [pow_le_pow_left₀ (norm_nonneg _) ht' 2, sq_nonneg (‖covY (Pg, a1, a2) w‖ - 1)]
          dsimp [pgDens, Pi.add_apply]; linarith only [hc1, hc2, sq_nonneg ‖covX (Pg, a1, a2) w‖, sq_nonneg ‖covY (Pg, a1, a2) w‖]
      dsimp only [Pi.add_apply] at hm
      rw [integral_add (hi_c.const_mul 4) (integrableOn_const measure_closedBall_lt_top.ne),
          integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real] at hm
      linarith only [hm, hvol_t]
    have hrhs : ∫ w in Metric.closedBall (0 : ℂ) t,
        (‖covX (P_t, a1, a2) w‖ ^ 2 + ‖covY (P_t, a1, a2) w‖ ^ 2 + Q ^ 2 * (1 - ‖P_t w‖ ^ 2) ^ 2 / 4) ≤
      2 * (∫ w in Metric.closedBall (0 : ℂ) t, pgDens Q P_t w) + 4 * Real.pi := by
      have hi_c : IntegrableOn (fun w : ℂ => ‖covX (P_t, a1, a2) w‖ ^ 2 + ‖covY (P_t, a1, a2) w‖ ^ 2 + Q ^ 2 * (1 - ‖P_t w‖ ^ 2) ^ 2 / 4) (Metric.closedBall (0 : ℂ) t) volume :=
        (((((contDiff_covX (U := (P_t, a1, a2)) ⟨hPt_cd, ha1_cd, ha2_cd⟩).continuous.norm.pow 2).add ((contDiff_covY (U := (P_t, a1, a2)) ⟨hPt_cd, ha1_cd, ha2_cd⟩).continuous.norm.pow 2)).add
          ((continuous_const.mul ((continuous_const.sub (hPt_cd.continuous.norm.pow 2)).pow 2)).div_const 4)).continuousOn.integrableOn_compact (μ := volume) (isCompact_closedBall 0 t))
      have hm := setIntegral_mono_on hi_c
        (((cont_pgDens (Q := Q) hPt_cd).continuousOn.integrableOn_compact (isCompact_closedBall 0 t)).const_mul 2 |>.add
          (integrableOn_const (C := 4) measure_closedBall_lt_top.ne)) measurableSet_closedBall fun w hw => by
          have hw1 : w ∈ Metric.closedBall (0 : ℂ) 1 := Metric.closedBall_subset_closedBall ht_lt1.le hw
          obtain ⟨ha1b, ha2b⟩ := ha_bd w hw1
          have hc1 : ‖covX (P_t, a1, a2) w‖ ^ 2 ≤ 2 * ‖cdx P_t w‖ ^ 2 + 2 := by
            have ht' : ‖covX (P_t, a1, a2) w‖ ≤ ‖cdx P_t w‖ + 1 := by
              dsimp [covX, cdx]; refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
              rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_one₀ ha1b (norm_nonneg _) (hPt1 w hw1)
            nlinarith only [pow_le_pow_left₀ (norm_nonneg _) ht' 2, sq_nonneg (‖cdx P_t w‖ - 1)]
          have hc2 : ‖covY (P_t, a1, a2) w‖ ^ 2 ≤ 2 * ‖cdy P_t w‖ ^ 2 + 2 := by
            have ht' : ‖covY (P_t, a1, a2) w‖ ≤ ‖cdy P_t w‖ + 1 := by
              dsimp [covY, cdy]; refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
              rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_one₀ ha2b (norm_nonneg _) (hPt1 w hw1)
            nlinarith only [pow_le_pow_left₀ (norm_nonneg _) ht' 2, sq_nonneg (‖cdy P_t w‖ - 1)]
          dsimp [pgDens, Pi.add_apply]; linarith only [hc1, hc2, mul_nonneg (sq_nonneg Q) (sq_nonneg (1 - ‖P_t w‖ ^ 2))]
      dsimp only [Pi.add_apply] at hm
      rw [integral_add (((cont_pgDens (Q := Q) hPt_cd).continuousOn.integrableOn_compact (isCompact_closedBall 0 t)).const_mul 2)
          (integrableOn_const measure_closedBall_lt_top.ne),
          integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real] at hm
      linarith only [hm, hvol_t]
    have h1_le : 1 ≤ Real.log Q ^ 2 / (b - a) := by
      rw [le_div_iff₀ (sub_pos.mpr hab)]; nlinarith only [ha, hb, hlog_gt1]
    have hE_at : E a ≤ E t := hE_mono (by linarith only [ht.1, sub_pos.mpr hab])
    have h20 : 20 * Real.pi ≤ 20 * Real.pi * Real.log Q ^ 2 / (b - a) := by
      have := mul_le_mul_of_nonneg_left h1_le (by positivity : 0 ≤ 20 * Real.pi)
      rwa [mul_one, ← mul_div_assoc] at this
    have hsplit_c : (C_add + 20 * Real.pi) * Real.log Q ^ 2 / (b - a) =
        C_add * Real.log Q ^ 2 / (b - a) + 20 * Real.pi * Real.log Q ^ 2 / (b - a) := by ring
    dsimp [C_add']
    linarith only [hE_at, hlhs, hball_res, hrhs, hPt_bd, h20, hsplit_c]
  -- Step 3: geometric iteration `a_seq j = 1 - 2^(-j-1)`!
  have hE_half : E (1 / 2) ≤ (C_tail + 8 * C_add') * Real.log Q ^ 2 :=
    mq3_geom_bound (by positivity) (by positivity) (by positivity) rfl hQ hlog_gt1 hE_mono hE_nn hE_init hstep_E
  -- Step 4: convert `E (1 / 2)` back to the covariant energy on `ball z₀ (r / 2)`!
  rw [show r / 2 = (1 / 2) * r by ring, integral_ball_rescale hr (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hae_half : (Metric.ball (0 : ℂ) (1 / 2) : Set ℂ) =ᵐ[volume] Metric.closedBall (0 : ℂ) (1 / 2) :=
    MeasureTheory.ae_eq_set.mpr
      ⟨by rw [Set.sdiff_eq_empty.mpr Metric.ball_subset_closedBall, measure_empty],
       measure_mono_null (fun w hw => by simpa [Metric.mem_sphere] using le_antisymm (by simpa [Metric.mem_closedBall] using hw.1) (not_lt.mp (by simpa [Metric.mem_ball] using hw.2)))
         (MeasureTheory.Measure.addHaar_sphere volume 0 (1 / 2))⟩
  have hconv : r ^ 2 * ∫ w in Metric.ball (0 : ℂ) (1 / 2),
      (‖covX U (z₀ + (r : ℂ) * w)‖ ^ 2 + ‖covY U (z₀ + (r : ℂ) * w)‖ ^ 2 + K ^ 2 * (1 - ‖U.1 (z₀ + (r : ℂ) * w)‖ ^ 2) ^ 2) ≤
      4 * E (1 / 2) + 16 * Real.pi := by
    have hrew : r ^ 2 * ∫ w in Metric.ball (0 : ℂ) (1 / 2),
        (‖covX U (z₀ + (r : ℂ) * w)‖ ^ 2 + ‖covY U (z₀ + (r : ℂ) * w)‖ ^ 2 + K ^ 2 * (1 - ‖U.1 (z₀ + (r : ℂ) * w)‖ ^ 2) ^ 2) =
        ∫ w in Metric.closedBall (0 : ℂ) (1 / 2),
          (‖covX (Pg, a1, a2) w‖ ^ 2 + ‖covY (Pg, a1, a2) w‖ ^ 2 + Q ^ 2 * (1 - ‖Pg w‖ ^ 2) ^ 2) := by
      rw [← integral_const_mul, setIntegral_congr_set hae_half]
      refine setIntegral_congr_fun measurableSet_closedBall fun w hw => ?_
      have hw1 : w ∈ Metric.closedBall (0 : ℂ) 1 := Metric.closedBall_subset_closedBall (by norm_num) hw
      rw [hcov_pg w hw1, ← hPg_norm w]
      have : r ^ 2 * K ^ 2 = Q ^ 2 := by rw [← hKQ]; ring
      rw [← this]; ring
    rw [hrew]
    exact mq3_conv_back hPg_cd ha1_cd ha2_cd hPg1 ha_bd
  have hC3_ge : 4 * (C_tail + 8 * C_add') + 16 * Real.pi ≤ C₃ := le_max_right _ _
  have h1l : 1 ≤ Real.log Q ^ 2 := by nlinarith only [hlog_gt1]
  have h16 : 16 * Real.pi ≤ 16 * Real.pi * Real.log Q ^ 2 := le_mul_of_one_le_right (by positivity) h1l
  have hcm : (4 * (C_tail + 8 * C_add') + 16 * Real.pi) * Real.log Q ^ 2 ≤ C₃ * Real.log Q ^ 2 :=
    mul_le_mul_of_nonneg_right hC3_ge (sq_nonneg _)
  linarith only [hconv, hE_half, h16, hcm]

end GeoMovingDisc

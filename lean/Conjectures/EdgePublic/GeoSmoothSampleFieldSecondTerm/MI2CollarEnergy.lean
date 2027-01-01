import Mathlib
import Conjectures.EdgePublic.GeoMovingDiscOscillation.MQ2Theo
import Conjectures.EdgePublic.GeoSmoothSampleFieldSecondTerm.MI2CollarStep

open MeasureTheory Filter Topology

namespace GeoSampleMI1

open GeoFreeBdy GeoFreeBdy.IntReg GeoMovingDisc

/-!
# Module 3c-2: Large-Disc Energy Bound `(MI2)` via Geometric Iteration

Exports:
1. `mi2_large_disc_energy`: for `256 ≤ Q = K / √h`, `log Q ≤ h`, `1 ≤ t₀ ≤ C_t √(log Q)`,
   `∫ z in ball z₀ (t₀ / √h), (‖covX U z‖² + ‖covY U z‖² + K² (1 - ‖U.1 z‖²)²) ≤ C * (log Q * t₀² + (log Q)²)`.
2. `mi2_energy_all_Q`: unified bound valid for ALL `Q > 0`, `L = max 2 (log Q) ≤ h`,
   `√L ≤ √h * R ≤ C_t √L`:
   `∫ z in ball z₀ R, (‖covX U z‖² + ‖covY U z‖² + K² (1 - ‖U.1 z‖²)²) ≤ C * L * (h * R²)`.
-/

/-- Geometric iteration from `[t₀, 2 t₀]` down to `t₀`! -/
private lemma mi2_geom_iter {C₁ C_add C_init Q t₀ : ℝ} {E : ℝ → ℝ}
    (hC1_pos : 0 < C₁) (hCadd_pos : 0 < C_add) (hCinit_pos : 0 < C_init)
    (hQ : 256 ≤ Q) (ht₀ : 1 ≤ t₀) (hlog_gt1 : 1 < Real.log Q)
    (hE_mono : ∀ {s₁ s₂ : ℝ}, s₁ ≤ s₂ → E s₁ ≤ E s₂)
    (hE_nn : ∀ r : ℝ, 0 ≤ E r)
    (hE_init : E (2 * t₀) ≤ C_init * Q ^ 2 * t₀ ^ 2)
    (hstep : ∀ {a b : ℝ}, t₀ ≤ a → a < b → b ≤ 2 * t₀ → C₁ * Real.log Q / Q ≤ b - a →
      E a ≤ (2 : ℝ)⁻¹ ^ 8 * E b + C_add * (Real.log Q * t₀ ^ 2 + (t₀ / (b - a)) * Real.log Q ^ 2)) :
    E t₀ ≤ (2 ^ 8 * C₁ ^ 8 * C_init * 4 ^ 8 + 4 * C_add) * (Real.log Q * t₀ ^ 2 + Real.log Q ^ 2) := by
  have hQ_pos : 0 < Q := by linarith only [hQ]
  have ht₀_pos : 0 < t₀ := by linarith only [ht₀]
  have hlog_pos : 0 < Real.log Q := by linarith only [hlog_gt1]
  let a_seq : ℕ → ℝ := fun j => t₀ * (2 - (2 : ℝ)⁻¹ ^ j)
  have hgeom : ∀ n : ℕ, (∀ j < n, C₁ * Real.log Q / Q ≤ t₀ * (2 : ℝ)⁻¹ ^ (j + 1)) →
      E t₀ ≤ (2 : ℝ)⁻¹ ^ (8 * n) * E (a_seq n) +
        (2 - 2 * (2 : ℝ)⁻¹ ^ (8 * n)) * C_add * (Real.log Q * t₀ ^ 2) +
        (4 - 4 * (2 : ℝ)⁻¹ ^ (7 * n)) * C_add * Real.log Q ^ 2 := by
    intro n; induction n with
    | zero => intro _; dsimp [a_seq]; norm_num
    | succ k ih =>
      intro hall
      have h1 := ih fun j hj => hall j (Nat.lt_succ_of_lt hj)
      have ha_k : t₀ ≤ a_seq k := by
        dsimp [a_seq]
        have : (2 : ℝ)⁻¹ ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith only [this, ht₀_pos]
      have hd_eq : a_seq (k + 1) - a_seq k = t₀ * (2 : ℝ)⁻¹ ^ (k + 1) := by dsimp [a_seq]; rw [pow_succ]; ring
      have hlt_k : a_seq k < a_seq (k + 1) := by
        linarith only [hd_eq, show (0 : ℝ) < t₀ * (2 : ℝ)⁻¹ ^ (k + 1) by positivity]
      have hb_k : a_seq (k + 1) ≤ 2 * t₀ := by
        dsimp [a_seq]; nlinarith only [ht₀_pos, show (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 1) by positivity]
      have hst := hstep ha_k hlt_k hb_k (by rw [hd_eq]; exact hall k (Nat.lt_succ_self k))
      rw [hd_eq] at hst
      have hdiv_eq : t₀ / (t₀ * (2 : ℝ)⁻¹ ^ (k + 1)) = 2 * (2 : ℝ) ^ k := by
        rw [inv_pow, show t₀ / (t₀ * ((2 : ℝ) ^ (k + 1))⁻¹) = (2 : ℝ) ^ (k + 1) by
          field_simp [ht₀_pos.ne'], pow_succ]; ring
      rw [hdiv_eq] at hst
      have hmul := mul_le_mul_of_nonneg_left hst (by positivity : 0 ≤ (2 : ℝ)⁻¹ ^ (8 * k))
      have hpow1 : (2 : ℝ)⁻¹ ^ (8 * k) * (2 : ℝ)⁻¹ ^ 8 = (2 : ℝ)⁻¹ ^ (8 * (k + 1)) := by rw [← pow_add]; congr 1
      have hpow2 : (2 : ℝ)⁻¹ ^ (8 * k) * (2 * (2 : ℝ) ^ k) = 2 * (2 : ℝ)⁻¹ ^ (7 * k) := by
        have hkk : (2 : ℝ)⁻¹ ^ k * (2 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
        calc (2 : ℝ)⁻¹ ^ (8 * k) * (2 * (2 : ℝ) ^ k)
            = 2 * (2 : ℝ)⁻¹ ^ (7 * k) * ((2 : ℝ)⁻¹ ^ k * (2 : ℝ) ^ k) := by
                rw [show (8 * k : ℕ) = 7 * k + k by omega, pow_add]; ring
          _ = 2 * (2 : ℝ)⁻¹ ^ (7 * k) := by rw [hkk, mul_one]
      have halg1 : (2 - 2 * (2 : ℝ)⁻¹ ^ (8 * k)) + (2 : ℝ)⁻¹ ^ (8 * k) ≤ 2 - 2 * (2 : ℝ)⁻¹ ^ (8 * (k + 1)) := by
        rw [show (8 * (k + 1) : ℕ) = 8 * k + 8 by omega, pow_add]
        have : 0 ≤ (2 : ℝ)⁻¹ ^ (8 * k) := by positivity
        nlinarith only [this]
      have halg2 : (4 - 4 * (2 : ℝ)⁻¹ ^ (7 * k)) + 2 * (2 : ℝ)⁻¹ ^ (7 * k) ≤ 4 - 4 * (2 : ℝ)⁻¹ ^ (7 * (k + 1)) := by
        rw [show (7 * (k + 1) : ℕ) = 7 * k + 7 by omega, pow_add]
        have : 0 ≤ (2 : ℝ)⁻¹ ^ (7 * k) := by positivity
        nlinarith only [this]
      have hm1 := mul_le_mul_of_nonneg_right halg1 (by positivity : 0 ≤ C_add * (Real.log Q * t₀ ^ 2))
      have hm2 := mul_le_mul_of_nonneg_right halg2 (by positivity : 0 ≤ C_add * Real.log Q ^ 2)
      have hrew : (2 : ℝ)⁻¹ ^ (8 * k) * ((2 : ℝ)⁻¹ ^ 8 * E (a_seq (k + 1)) +
          C_add * (Real.log Q * t₀ ^ 2 + 2 * (2 : ℝ) ^ k * Real.log Q ^ 2)) =
          (2 : ℝ)⁻¹ ^ (8 * (k + 1)) * E (a_seq (k + 1)) +
          (2 : ℝ)⁻¹ ^ (8 * k) * (C_add * (Real.log Q * t₀ ^ 2)) +
          2 * (2 : ℝ)⁻¹ ^ (7 * k) * (C_add * Real.log Q ^ 2) := by
        calc _ = ((2 : ℝ)⁻¹ ^ (8 * k) * (2 : ℝ)⁻¹ ^ 8) * E (a_seq (k + 1)) +
                 (2 : ℝ)⁻¹ ^ (8 * k) * (C_add * (Real.log Q * t₀ ^ 2)) +
                 ((2 : ℝ)⁻¹ ^ (8 * k) * (2 * (2 : ℝ) ^ k)) * (C_add * Real.log Q ^ 2) := by ring
          _ = _ := by rw [hpow1, hpow2]
      rw [hrew] at hmul; linarith only [h1, hmul, hm1, hm2]
  have hex : ∃ J : ℕ, t₀ * (2 : ℝ)⁻¹ ^ (J + 1) < C₁ * Real.log Q / Q := by
    have hpos : 0 < (C₁ * Real.log Q / Q) / t₀ := by positivity
    obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (2 : ℝ)⁻¹ < 1)
    refine ⟨J, ?_⟩
    have h1 : (2 : ℝ)⁻¹ ^ (J + 1) < (C₁ * Real.log Q / Q) / t₀ :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : J ≤ J + 1)).trans_lt hJ
    rwa [lt_div_iff₀ ht₀_pos, mul_comm] at h1
  let J := Nat.find hex
  have hJ_lt : t₀ * (2 : ℝ)⁻¹ ^ (J + 1) < C₁ * Real.log Q / Q := Nat.find_spec hex
  have hJ_min : ∀ j < J, C₁ * Real.log Q / Q ≤ t₀ * (2 : ℝ)⁻¹ ^ (j + 1) := fun j hj => not_lt.mp (Nat.find_min hex hj)
  have hbound := hgeom J hJ_min
  have htail_pow : (2 : ℝ)⁻¹ ^ (8 * J) ≤ 2 ^ 8 * (C₁ * Real.log Q / (Q * t₀)) ^ 8 := by
    have hdiv : (2 : ℝ)⁻¹ ^ (J + 1) < C₁ * Real.log Q / (Q * t₀) := by
      rw [lt_div_iff₀ (mul_pos hQ_pos ht₀_pos)]
      have h := (lt_div_iff₀ hQ_pos).mp hJ_lt; linarith only [h]
    have h1 := pow_le_pow_left₀ (by positivity) hdiv.le 8
    calc (2 : ℝ)⁻¹ ^ (8 * J) = 2 ^ 8 * ((2 : ℝ)⁻¹ ^ (J + 1)) ^ 8 := by
          rw [← pow_mul, show (J + 1) * 8 = 8 * J + 8 by omega, pow_add]
          have : (2 : ℝ) ^ 8 * (2 : ℝ)⁻¹ ^ 8 = 1 := by rw [← mul_pow]; norm_num
          nlinarith only [this]
      _ ≤ 2 ^ 8 * (C₁ * Real.log Q / (Q * t₀)) ^ 8 := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hlog8 : Real.log Q ^ 8 ≤ 4 ^ 8 * Q ^ 2 := by
    have h1 := pow_le_pow_left₀ hlog_pos.le (log_le_four_fourth_root_mi2 (by linarith only [hQ])) 8
    have h2 : Real.sqrt (Real.sqrt Q) ^ 8 = Q ^ 2 := by
      rw [show (8 : ℕ) = 2 * 4 by norm_num, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg Q),
          show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt hQ_pos.le]
    exact h1.trans_eq (by rw [mul_pow, h2])
  have htail : (2 : ℝ)⁻¹ ^ (8 * J) * E (a_seq J) ≤ 2 ^ 8 * C₁ ^ 8 * C_init * 4 ^ 8 := by
    have hEa : E (a_seq J) ≤ C_init * Q ^ 2 * t₀ ^ 2 :=
      (hE_mono (by dsimp [a_seq]; nlinarith only [ht₀_pos, show (0 : ℝ) < (2 : ℝ)⁻¹ ^ J by positivity])).trans hE_init
    calc (2 : ℝ)⁻¹ ^ (8 * J) * E (a_seq J)
        ≤ (2 ^ 8 * (C₁ * Real.log Q / (Q * t₀)) ^ 8) * (C_init * Q ^ 2 * t₀ ^ 2) :=
          mul_le_mul htail_pow hEa (hE_nn _) (by positivity)
      _ = 2 ^ 8 * C₁ ^ 8 * C_init * (Real.log Q ^ 8 / (Q ^ 6 * t₀ ^ 6)) := by field_simp [hQ_pos.ne', ht₀_pos.ne']
      _ ≤ 2 ^ 8 * C₁ ^ 8 * C_init * (4 ^ 8 * Q ^ 2 / (Q ^ 6 * t₀ ^ 6)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog8 (by positivity)) (by positivity)
      _ ≤ 2 ^ 8 * C₁ ^ 8 * C_init * 4 ^ 8 := by
          have hq4 : Q ^ 2 / (Q ^ 6 * t₀ ^ 6) ≤ 1 := by
            rw [div_le_one (by positivity)]
            have hq26 : Q ^ 2 ≤ Q ^ 6 := pow_le_pow_right₀ (by linarith only [hQ]) (by norm_num)
            have ht6 : 1 ≤ t₀ ^ 6 := one_le_pow₀ ht₀
            nlinarith only [hq26, ht6, pow_pos hQ_pos 6]
          have h1 := mul_le_mul_of_nonneg_left hq4 (by positivity : 0 ≤ 2 ^ 8 * C₁ ^ 8 * C_init * 4 ^ 8)
          linarith only [h1, show 2 ^ 8 * C₁ ^ 8 * C_init * (4 ^ 8 * Q ^ 2 / (Q ^ 6 * t₀ ^ 6)) =
            2 ^ 8 * C₁ ^ 8 * C_init * 4 ^ 8 * (Q ^ 2 / (Q ^ 6 * t₀ ^ 6)) by ring]
  have hdrop1 : (2 - 2 * (2 : ℝ)⁻¹ ^ (8 * J)) * C_add * (Real.log Q * t₀ ^ 2) ≤ 4 * C_add * (Real.log Q * t₀ ^ 2) := by
    nlinarith only [show 0 ≤ (2 : ℝ)⁻¹ ^ (8 * J) by positivity, show 0 ≤ C_add * (Real.log Q * t₀ ^ 2) by positivity]
  have hdrop2 : (4 - 4 * (2 : ℝ)⁻¹ ^ (7 * J)) * C_add * Real.log Q ^ 2 ≤ 4 * C_add * Real.log Q ^ 2 := by
    nlinarith only [show 0 ≤ (2 : ℝ)⁻¹ ^ (7 * J) by positivity, show 0 ≤ C_add * Real.log Q ^ 2 by positivity]
  have htail_sc : 2 ^ 8 * C₁ ^ 8 * C_init * 4 ^ 8 ≤
      (2 ^ 8 * C₁ ^ 8 * C_init * 4 ^ 8) * (Real.log Q * t₀ ^ 2 + Real.log Q ^ 2) :=
    le_mul_of_one_le_right (by positivity) (by nlinarith only [hlog_gt1, ht₀])
  linarith only [hbound, htail, hdrop1, hdrop2, htail_sc]

/-- Large-disc energy bound `(MI2)` for `Q ≥ 256`, `log Q ≤ h`, and `1 ≤ t₀ ≤ C_t √(log Q)`. -/
lemma mi2_large_disc_energy {Ω : Set ℂ} (hΩ : SmoothDom Ω) {C_g C_t : ℝ} (hCg : 0 < C_g) (hCt : 1 ≤ C_t) :
    ∃ C_mi2 : ℝ, 1 ≤ C_mi2 ∧
      ∀ {K h t₀ : ℝ} {U : Field} {z₀ : ℂ},
        1 ≤ K → 0 < h → 256 ≤ K / Real.sqrt h → Real.log (K / Real.sqrt h) ≤ h →
        1 ≤ t₀ → t₀ ≤ C_t * Real.sqrt (Real.log (K / Real.sqrt h)) →
        hMin Ω K h U →
        Metric.closedBall z₀ (2 * t₀ / Real.sqrt h) ⊆ Ω →
        (∀ z ∈ closure Ω, ‖covX U z‖ ^ 2 + ‖covY U z‖ ^ 2 ≤ (C_g * K) ^ 2) →
        (∀ z ∈ Metric.closedBall z₀ (2 * t₀ / Real.sqrt h), h / 2 ≤ B U z ∧ B U z ≤ 2 * h) →
        ∫ z in Metric.ball z₀ (t₀ / Real.sqrt h),
          (‖covX U z‖ ^ 2 + ‖covY U z‖ ^ 2 + K ^ 2 * (1 - ‖U.1 z‖ ^ 2) ^ 2) ≤
          C_mi2 * (Real.log (K / Real.sqrt h) * t₀ ^ 2 + Real.log (K / Real.sqrt h) ^ 2) := by
  obtain ⟨C_r, hCr_pos, hCr⟩ := exists_ramp_deriv_bound
  let C_mq2 : ℝ := 16 * C_r ^ 2 + 14 * C_r * C_g + 4 * C_g + 22
  let C_osc : ℝ := 4 * C_t + 2 + C_mq2
  let C_a : ℝ := C_t * C_osc
  have hCa : 1 ≤ C_a := by
    have h1 : 1 ≤ C_osc := by dsimp [C_osc, C_mq2]; nlinarith only [hCt, hCr_pos, hCg]
    nlinarith only [hCt, h1]
  obtain ⟨C₁, C_add, hC1_16, hCadd_pos, hstep_core⟩ := mi2_single_step hCr_pos hCr hCt hCa
  let C_init : ℝ := 4 * Real.pi * (C_g ^ 2 + 1)
  let C_mi2 : ℝ := max 1 (2 ^ 8 * C₁ ^ 8 * C_init * 4 ^ 8 + 4 * C_add)
  refine ⟨C_mi2, le_max_left _ _, ?_⟩
  intro K h t₀ U z₀ hK hh hQ hlog_h ht₀ ht₀_hi hm hball hgrad hBbd
  have hK_pos : 0 < K := lt_of_lt_of_le one_pos hK
  have hsh_pos : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  set r : ℝ := 1 / Real.sqrt h
  set Q : ℝ := K / Real.sqrt h
  have hr_pos : 0 < r := by positivity
  have hKQ : K * r = Q := by dsimp [r, Q]; ring
  have hr2h : r ^ 2 * h = 1 := by dsimp [r]; rw [div_pow, one_pow, Real.sq_sqrt hh.le, one_div, inv_mul_cancel₀ hh.ne']
  have hQ_pos : 0 < Q := by linarith only [hQ]
  have hlog4 : 1 < Real.log 4 := by
    have h2 : Real.exp 1 < 4 := by linarith only [Real.exp_one_lt_d9]
    exact (Real.log_exp 1) ▸ Real.log_lt_log (Real.exp_pos 1) h2
  have hlog_gt1 : 1 < Real.log Q := lt_of_lt_of_le hlog4 (Real.log_le_log (by norm_num) (by linarith only [hQ]))
  -- Rescale `U` by `r = 1 / √h` centered at `z₀` and switch to radial gauge `radA Bs`!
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
  have hmem_Ω : ∀ w ∈ Metric.closedBall (0 : ℂ) (2 * t₀), z₀ + (r : ℂ) * w ∈ Metric.closedBall z₀ (2 * t₀ / Real.sqrt h) := fun w hw => by
    simp only [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, sub_zero, norm_mul, Complex.norm_of_nonneg hr_pos.le] at hw ⊢
    rw [show 2 * t₀ / Real.sqrt h = r * (2 * t₀) by dsimp [r]; ring]
    exact mul_le_mul_of_nonneg_left hw hr_pos.le
  let b_avg : ℝ := Bs 0
  have hb_bd : 1 / 2 ≤ b_avg ∧ b_avg ≤ 2 := by
    obtain ⟨h1, h2⟩ := hBbd z₀ (Metric.mem_closedBall_self (by positivity))
    rw [show b_avg = r ^ 2 * B U z₀ by dsimp [b_avg, Bs]; simp]
    constructor
    · have := mul_le_mul_of_nonneg_left h1 (sq_nonneg r); linarith only [this, hr2h]
    · have := mul_le_mul_of_nonneg_left h2 (sq_nonneg r); linarith only [this, hr2h]
  have hBs_osc : ∀ u ∈ Metric.closedBall (0 : ℂ) (2 * t₀), |Bs u - b_avg| ≤ C_osc := fun u hu => by
    have hmq2 := mq2_pair_diff hΩ hCg hCr_pos hCr hK hm hgrad
      (z₀ + (r : ℂ) * u) (subset_closure (hball (hmem_Ω u hu)))
      z₀ (subset_closure (hball (Metric.mem_closedBall_self (by positivity))))
    have hdist : ‖z₀ + (r : ℂ) * u - z₀‖ ≤ 2 * t₀ * r := by
      rw [add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg hr_pos.le]
      have hun : ‖u‖ ≤ 2 * t₀ := by simpa [Metric.mem_closedBall] using hu
      nlinarith only [hun, hr_pos]
    have ht0_Q : t₀ ≤ C_t * Q := by
      have hsq : Real.sqrt (Real.log Q) ≤ Q := by
        have := sixteen_sqrt_log_le_self hQ; linarith only [this, Real.sqrt_nonneg (Real.log Q)]
      exact ht₀_hi.trans (mul_le_mul_of_nonneg_left hsq (by linarith only [hCt]))
    have harg : 2 + K * ‖z₀ + (r : ℂ) * u - z₀‖ ≤ 4 * C_t * Q ^ 2 := by
      have h1 : K * ‖z₀ + (r : ℂ) * u - z₀‖ ≤ 2 * Q * t₀ := by
        calc K * ‖z₀ + (r : ℂ) * u - z₀‖ ≤ K * (2 * t₀ * r) := mul_le_mul_of_nonneg_left hdist hK_pos.le
          _ = 2 * (K * r) * t₀ := by ring
          _ = 2 * Q * t₀ := by rw [hKQ]
      have h2 : 2 * Q * t₀ ≤ 2 * C_t * Q ^ 2 := by
        have := mul_le_mul_of_nonneg_left ht0_Q (by positivity : 0 ≤ 2 * Q); linarith only [this]
      have h3 : (2 : ℝ) ≤ 2 * C_t * Q ^ 2 := by nlinarith only [hCt, hQ]
      linarith only [h1, h2, h3]
    have hlog_bd : Real.log (2 + K * ‖z₀ + (r : ℂ) * u - z₀‖) ≤ (4 * C_t + 2) * Real.log Q := by
      have h1 := Real.log_le_log (by positivity) harg
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h1
      push_cast at h1
      have h2 : Real.log (4 * C_t) ≤ 4 * C_t := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith only)
      nlinarith only [h1, h2, hlog_gt1, hCt]
    have hBdiff : |B U (z₀ + (r : ℂ) * u) - B U z₀| ≤ C_osc * Real.log Q := by
      dsimp only [C_osc, C_mq2] at hmq2 ⊢
      nlinarith only [hmq2, hlog_bd, hlog_gt1, show 0 ≤ C_mq2 by dsimp [C_mq2]; positivity]
    have heq : Bs u - b_avg = r ^ 2 * (B U (z₀ + (r : ℂ) * u) - B U z₀) := by
      dsimp [Bs, b_avg]; simp only [mul_zero, add_zero]; ring
    rw [heq, abs_mul, abs_of_nonneg (sq_nonneg r)]
    have h1 := mul_le_mul_of_nonneg_left hBdiff (sq_nonneg r)
    have h2 : r ^ 2 * Real.log Q ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hlog_h (sq_nonneg r); linarith only [this, hr2h]
    exact h1.trans (by rw [show r ^ 2 * (C_osc * Real.log Q) = C_osc * (r ^ 2 * Real.log Q) by ring]
                       exact mul_le_of_le_one_right (by dsimp [C_osc, C_mq2]; positivity) h2)
  let ra1 := radA1 Bs; let ra2 := radA2 Bs
  have hra1_cd : ContDiff ℝ smTop ra1 := contDiff_radA1 hBs_cd
  have hra2_cd : ContDiff ℝ smTop ra2 := contDiff_radA2 hBs_cd
  have hA_diff : ∀ w ∈ Metric.closedBall (0 : ℂ) (2 * t₀),
      |ra1 w - aLatSym1 b_avg w| ≤ C_a * Real.sqrt (Real.log Q) ∧
      |ra2 w - aLatSym2 b_avg w| ≤ C_a * Real.sqrt (Real.log Q) := fun w hw => by
    obtain ⟨h1, h2⟩ := radA_sub_aLatSym_bound hBs_cd.continuous (by positivity) (by dsimp [C_osc, C_mq2]; positivity) hBs_osc hw
    have hwn : ‖w‖ ≤ 2 * C_t * Real.sqrt (Real.log Q) :=
      (by simpa [Metric.mem_closedBall] using hw : ‖w‖ ≤ 2 * t₀).trans (by linarith only [ht₀_hi])
    have hbound : ‖w‖ * C_osc / 2 ≤ C_a * Real.sqrt (Real.log Q) := by
      dsimp only [C_a]
      have h := mul_le_mul_of_nonneg_right hwn (by dsimp [C_osc, C_mq2]; positivity : 0 ≤ C_osc)
      linarith only [h]
    exact ⟨h1.trans hbound, h2.trans hbound⟩
  have hcurl_0 : ∀ w ∈ Metric.ball (0 : ℂ) (2 * t₀ + 1), dx (fun y => A2 y - ra2 y) w = dy (fun y => A1 y - ra1 y) w := fun w _ => by
    have hx : dx (fun y => A2 y - ra2 y) w = dx A2 w - dx ra2 w :=
      (((hasDerivAt_x_comp (hA2_cd.differentiable smTop_ne_zero w)).congr_deriv (dx_eq_fderiv (hA2_cd.differentiable smTop_ne_zero w)).symm).sub
       ((hasDerivAt_x_comp (hra2_cd.differentiable smTop_ne_zero w)).congr_deriv (dx_eq_fderiv (hra2_cd.differentiable smTop_ne_zero w)).symm)).deriv
    have hy : dy (fun y => A1 y - ra1 y) w = dy A1 w - dy ra1 w :=
      (((hasDerivAt_y_comp (hA1_cd.differentiable smTop_ne_zero w)).congr_deriv (dy_eq_fderiv (hA1_cd.differentiable smTop_ne_zero w)).symm).sub
       ((hasDerivAt_y_comp (hra1_cd.differentiable smTop_ne_zero w)).congr_deriv (dy_eq_fderiv (hra1_cd.differentiable smTop_ne_zero w)).symm)).deriv
    linarith only [hx, hy, radA_curl_eq hBs_cd w, hB_sc w]
  obtain ⟨φ, hφ_cd, hφ_eq⟩ := poincare_ball (hA1_cd.sub hra1_cd) (hA2_cd.sub hra2_cd) (by linarith only [ht₀] : 0 < 2 * t₀ + 1) hcurl_0
  let Pg : ℂ → ℂ := fun w => Ps w * Complex.exp (-Complex.I * (φ w : ℂ))
  have hPg_cd : ContDiff ℝ smTop Pg := hPs_cd.mul (Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hφ_cd)))
  have hPg_norm : ∀ w, ‖Pg w‖ = ‖Ps w‖ := fun w => by
    dsimp [Pg]; rw [norm_mul, show ‖Complex.exp (-Complex.I * (φ w : ℂ))‖ = 1 by rw [Complex.norm_exp]; simp, mul_one]
  have hPg1 : ∀ w ∈ Metric.closedBall (0 : ℂ) (2 * t₀), ‖Pg w‖ ≤ 1 := fun w hw => by
    rw [hPg_norm]; exact hP_norm_le_one hΩ hK_pos hm _ (subset_closure (hball (hmem_Ω w hw)))
  have hcov_pg : ∀ w ∈ Metric.closedBall (0 : ℂ) (2 * t₀),
      ‖covX (Pg, ra1, ra2) w‖ ^ 2 + ‖covY (Pg, ra1, ra2) w‖ ^ 2 =
        r ^ 2 * (‖covX U (z₀ + (r : ℂ) * w)‖ ^ 2 + ‖covY U (z₀ + (r : ℂ) * w)‖ ^ 2) := fun w hw => by
    have hmem2 : w ∈ Metric.ball (0 : ℂ) (2 * t₀ + 1) := by
      simp only [Metric.mem_ball, Metric.mem_closedBall, dist_zero_right] at hw ⊢; linarith only [hw]
    obtain ⟨hcx, hcy⟩ := cov_phase_neg hPs_cd hφ_cd (hφ_eq w hmem2).1 (hφ_eq w hmem2).2
    have hne : ‖Complex.exp (-Complex.I * (φ w : ℂ))‖ = 1 := by rw [Complex.norm_exp]; simp
    rw [hcx, hcy, norm_mul, norm_mul, hne, mul_one, mul_one, (hcov_sc w).1, (hcov_sc w).2,
        norm_mul, norm_mul, Complex.norm_of_nonneg hr_pos.le]; ring
  -- Glue any rescaled competitor `P_c` matching `Pg` on `‖w‖ ≥ ρ` into `hMin` with `W.2 = U.2` UNCHANGED!
  have hmin_res : ∀ (ρ : ℝ) (P_c : ℂ → ℂ),
      t₀ ≤ ρ → ρ ≤ 2 * t₀ → ContDiff ℝ smTop P_c →
      (∀ w, ρ ≤ ‖w‖ → P_c w = Pg w) →
      ∫ w in Metric.ball (0 : ℂ) ρ, covDensH Q Pg ra1 ra2 w ≤
        ∫ w in Metric.ball (0 : ℂ) ρ, covDensH Q P_c ra1 ra2 w := by
    intro ρ P_c hρ_lo hρ_hi hPc_cd hmatch
    classical
    have hρ_pos : 0 < ρ := by linarith only [ht₀, hρ_lo]
    let W : Field :=
      (fun z => if z ∈ Metric.ball z₀ ((2 * t₀ + 1 / 2) * r) then
        P_c ((z - z₀) / (r : ℂ)) * Complex.exp (Complex.I * (φ ((z - z₀) / (r : ℂ)) : ℂ)) else U.1 z,
       U.2.1, U.2.2)
    have hW_eq_out : ∀ z, ρ * r < ‖z - z₀‖ → W.1 z = U.1 z := fun z hz => by
      by_cases hm1 : z ∈ Metric.ball z₀ ((2 * t₀ + 1 / 2) * r)
      · have hnorm_gt : ρ ≤ ‖(z - z₀) / (r : ℂ)‖ := by
          rw [norm_div, Complex.norm_of_nonneg hr_pos.le, le_div_iff₀ hr_pos]; exact hz.le
        have hlin_z : z₀ + (r : ℂ) * ((z - z₀) / (r : ℂ)) = z := by
          field_simp [Complex.ofReal_ne_zero.mpr hr_pos.ne']; ring
        dsimp [W]; rw [ite_eq_left hm1, hmatch _ hnorm_gt]; dsimp [Pg, Ps]
        rw [hlin_z, mul_assoc, ← Complex.exp_add]; simp
      · dsimp [W]; exact ite_eq_right hm1
    have hW_cd : okS W := by
      have hdiv_cd : ContDiff ℝ smTop (fun y : ℂ => (y - z₀) / (r : ℂ)) := (contDiff_id.sub contDiff_const).div_const _
      refine ⟨contDiff_iff_contDiffAt.mpr fun z => ?_, hm.1.2.1, hm.1.2.2⟩
      by_cases hm1 : z ∈ Metric.ball z₀ ((2 * t₀ + 1 / 2) * r)
      · exact ((hPc_cd.comp hdiv_cd).mul (Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hφ_cd.comp hdiv_cd))))).contDiffAt.congr_of_eventuallyEq
          (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hm1) fun y hy => by dsimp [W]; exact ite_eq_left hy)
      · have hgt : ρ * r < ‖z - z₀‖ := by
          have hge : (2 * t₀ + 1 / 2) * r ≤ ‖z - z₀‖ := not_lt.mp (by simpa [Metric.mem_ball, dist_eq_norm] using hm1)
          nlinarith only [hge, hρ_hi, hr_pos]
        exact hm.1.1.contDiffAt.congr_of_eventuallyEq
          (Filter.eventually_of_mem ((isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds hgt) fun y hy => hW_eq_out y hy)
    have hmin_le := hm.2 W hW_cd
    have hsub_ρ : Metric.ball z₀ (ρ * r) ⊆ Ω :=
      Metric.ball_subset_closedBall.trans ((Metric.closedBall_subset_closedBall
        (by rw [show 2 * t₀ / Real.sqrt h = 2 * t₀ * r by dsimp [r]; ring]; nlinarith only [hρ_hi, hr_pos])).trans hball)
    have hdiff_zero : ∫ z in Ω \ Metric.ball z₀ (ρ * r), hDens K h U z = ∫ z in Ω \ Metric.ball z₀ (ρ * r), hDens K h W z := by
      have hsp : volume (Metric.sphere z₀ (ρ * r)) = 0 := MeasureTheory.Measure.addHaar_sphere volume z₀ (ρ * r)
      refine setIntegral_congr_ae (hΩ.1.measurableSet.diff Metric.isOpen_ball.measurableSet) ?_
      refine (show ∀ᵐ z ∂volume, z ∉ Metric.sphere z₀ (ρ * r) by
        rw [ae_iff]; exact measure_mono_null (fun z hz => by simpa [Classical.not_not] using hz) hsp).mono fun z hns hz => ?_
      have hgt : ρ * r < ‖z - z₀‖ := lt_of_le_of_ne (not_lt.mp (by simpa [Metric.mem_ball, dist_eq_norm] using hz.2))
        (fun heq => hns (by simpa [Metric.mem_sphere, dist_eq_norm] using heq.symm))
      have hev1 : W.1 =ᶠ[𝓝 z] U.1 := Filter.eventually_of_mem ((isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds hgt) hW_eq_out
      have htx : Tendsto (fun s : ℝ => z + (s : ℂ)) (𝓝 0) (𝓝 z) := by
        have hc : ContinuousAt (fun s : ℝ => z + (s : ℂ)) 0 := (continuous_const.add Complex.continuous_ofReal).continuousAt
        simpa only [Complex.ofReal_zero, add_zero] using hc.tendsto
      have hty : Tendsto (fun s : ℝ => z + Complex.I * (s : ℂ)) (𝓝 0) (𝓝 z) := by
        have hc : ContinuousAt (fun s : ℝ => z + Complex.I * (s : ℂ)) 0 :=
          (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousAt
        simpa only [Complex.ofReal_zero, mul_zero, add_zero] using hc.tendsto
      have hcx : covX W z = covX U z := by
        dsimp [covX]; rw [(show (fun s : ℝ => W.1 (z + (s : ℂ))) =ᶠ[𝓝 (0 : ℝ)] fun s => U.1 (z + (s : ℂ)) from htx.eventually hev1).deriv_eq, hev1.self_of_nhds]
      have hcy : covY W z = covY U z := by
        dsimp [covY]; rw [(show (fun s : ℝ => W.1 (z + Complex.I * (s : ℂ))) =ᶠ[𝓝 (0 : ℝ)] fun s => U.1 (z + Complex.I * (s : ℂ)) from hty.eventually hev1).deriv_eq, hev1.self_of_nhds]
      have hBw : B W z = B U z := rfl
      simp only [hDens_eq, hcx, hcy, hBw, hev1.self_of_nhds]
    have hball_le : ∫ z in Metric.ball z₀ (ρ * r), hDens K h U z ≤ ∫ z in Metric.ball z₀ (ρ * r), hDens K h W z := by
      have hsplit_U := setIntegral_union (s := Metric.ball z₀ (ρ * r)) (t := Ω \ Metric.ball z₀ (ρ * r))
        disjoint_sdiff_self_right (hΩ.1.measurableSet.diff Metric.isOpen_ball.measurableSet)
        ((intOn_of_contOn_compact hΩ.2.2.1 (contOn_dens (hCoeffsOk Ω hK_pos h) hm.1)).mono_set hsub_ρ)
        ((intOn_of_contOn_compact hΩ.2.2.1 (contOn_dens (hCoeffsOk Ω hK_pos h) hm.1)).mono_set Set.sdiff_subset)
      have hsplit_W := setIntegral_union (s := Metric.ball z₀ (ρ * r)) (t := Ω \ Metric.ball z₀ (ρ * r))
        disjoint_sdiff_self_right (hΩ.1.measurableSet.diff Metric.isOpen_ball.measurableSet)
        ((intOn_of_contOn_compact hΩ.2.2.1 (contOn_dens (hCoeffsOk Ω hK_pos h) hW_cd)).mono_set hsub_ρ)
        ((intOn_of_contOn_compact hΩ.2.2.1 (contOn_dens (hCoeffsOk Ω hK_pos h) hW_cd)).mono_set Set.sdiff_subset)
      rw [Set.union_sdiff_cancel hsub_ρ] at hsplit_U hsplit_W
      have hmin' : ∫ z in Ω, hDens K h U z ≤ ∫ z in Ω, hDens K h W z := hmin_le
      change ∫ z in Ω, hDens K h U z = (∫ z in Metric.ball z₀ (ρ * r), hDens K h U z) + ∫ z in Ω \ Metric.ball z₀ (ρ * r), hDens K h U z at hsplit_U
      change ∫ z in Ω, hDens K h W z = (∫ z in Metric.ball z₀ (ρ * r), hDens K h W z) + ∫ z in Ω \ Metric.ball z₀ (ρ * r), hDens K h W z at hsplit_W
      rw [hsplit_U, hsplit_W, hdiff_zero] at hmin'
      exact le_of_add_le_add_right hmin'
    rw [integral_ball_rescale_mi2 hr_pos hρ_pos.le, integral_ball_rescale_mi2 hr_pos hρ_pos.le] at hball_le
    have hmul_le : ∫ w in Metric.ball (0 : ℂ) ρ, (2 * r ^ 2 * hDens K h U (z₀ + (r : ℂ) * w)) ≤
        ∫ w in Metric.ball (0 : ℂ) ρ, (2 * r ^ 2 * hDens K h W (z₀ + (r : ℂ) * w)) := by
      rw [integral_const_mul, integral_const_mul]; nlinarith only [hball_le, pow_pos hr_pos 2]
    have hsc_U : ∀ w ∈ Metric.ball (0 : ℂ) ρ,
        2 * r ^ 2 * hDens K h U (z₀ + (r : ℂ) * w) =
          covDensH Q Pg ra1 ra2 w + r ^ 2 * (B U (z₀ + (r : ℂ) * w) - h) ^ 2 := fun w hw => by
      have hw2 : w ∈ Metric.closedBall (0 : ℂ) (2 * t₀) := by
        simp only [Metric.mem_ball, Metric.mem_closedBall, dist_zero_right] at hw ⊢; linarith only [hw, hρ_hi]
      rw [hDens_eq, ← hPg_norm w]
      have hcov' := hcov_pg w hw2
      have h1 : r ^ 2 * K ^ 2 = Q ^ 2 := by rw [← hKQ]; ring
      dsimp [covDensH]; rw [hcov', ← h1]; ring
    have hsc_W : ∀ w ∈ Metric.ball (0 : ℂ) ρ,
        2 * r ^ 2 * hDens K h W (z₀ + (r : ℂ) * w) =
          covDensH Q P_c ra1 ra2 w + r ^ 2 * (B U (z₀ + (r : ℂ) * w) - h) ^ 2 := fun w hw => by
      have hwn : ‖w‖ < ρ := by simpa [Metric.mem_ball] using hw
      have hmem2 : w ∈ Metric.ball (0 : ℂ) (2 * t₀ + 1) := by
        simp only [Metric.mem_ball, dist_zero_right]; linarith only [hwn, hρ_hi]
      have hz_in : z₀ + (r : ℂ) * w ∈ Metric.ball z₀ ((2 * t₀ + 1 / 2) * r) := by
        simp only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg hr_pos.le]
        nlinarith only [hwn, hρ_hi, hr_pos]
      let P_c_phi : ℂ → ℂ := fun u => P_c u * Complex.exp (Complex.I * (φ u : ℂ))
      have hW_eq_in : (fun u => W.1 (z₀ + (r : ℂ) * u)) =ᶠ[𝓝 w] P_c_phi := by
        have hopen : IsOpen ((fun u : ℂ => z₀ + (r : ℂ) * u) ⁻¹' Metric.ball z₀ ((2 * t₀ + 1 / 2) * r)) :=
          Metric.isOpen_ball.preimage hlin_cd.continuous
        refine Filter.eventually_of_mem (hopen.mem_nhds hz_in) fun u hu => ?_
        have hu' : z₀ + (r : ℂ) * u ∈ Metric.ball z₀ ((2 * t₀ + 1 / 2) * r) := hu
        dsimp [W, P_c_phi]; rw [ite_eq_left hu']
        rw [show (z₀ + (r : ℂ) * u - z₀) / (r : ℂ) = u by
          rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hr_pos.ne')]]
      have htx : Tendsto (fun s : ℝ => w + (s : ℂ)) (𝓝 0) (𝓝 w) := by
        have hc : ContinuousAt (fun s : ℝ => w + (s : ℂ)) 0 := (continuous_const.add Complex.continuous_ofReal).continuousAt
        simpa only [Complex.ofReal_zero, add_zero] using hc.tendsto
      have hty : Tendsto (fun s : ℝ => w + Complex.I * (s : ℂ)) (𝓝 0) (𝓝 w) := by
        have hc : ContinuousAt (fun s : ℝ => w + Complex.I * (s : ℂ)) 0 :=
          (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousAt
        simpa only [Complex.ofReal_zero, mul_zero, add_zero] using hc.tendsto
      have hcdx_W : cdx P_c_phi w = (r : ℂ) * cdx W.1 (z₀ + (r : ℂ) * w) := by
        have h1 : cdx P_c_phi w = cdx (fun u => W.1 (z₀ + (r : ℂ) * u)) w :=
          (show (fun s : ℝ => W.1 (z₀ + (r : ℂ) * (w + (s : ℂ)))) =ᶠ[𝓝 (0 : ℝ)] fun s => P_c_phi (w + (s : ℂ)) from
            htx.eventually hW_eq_in).deriv_eq.symm
        rw [h1]
        have hl : HasDerivAt (fun s : ℝ => z₀ + (r : ℂ) * (w + (s : ℂ))) (r • (1 : ℂ)) 0 :=
          (((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add w).const_mul (r : ℂ)).const_add z₀
            |>.congr_deriv (by rw [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one, Complex.real_smul, mul_one])
        have hfu : HasFDerivAt W.1 (fderiv ℝ W.1 (z₀ + (r : ℂ) * w)) (z₀ + (r : ℂ) * (w + ((0 : ℝ) : ℂ))) := by
          simpa only [Complex.ofReal_zero, add_zero] using (hW_cd.1.differentiable smTop_ne_zero _).hasFDerivAt
        have hd := (hfu.comp_hasDerivAt (0 : ℝ) hl).deriv
        change cdx (fun u => W.1 (z₀ + (r : ℂ) * u)) w = _ at hd
        rw [hd, map_smul, ← deriv_x_eq_fderiv (hW_cd.1.differentiable smTop_ne_zero _), Complex.real_smul]; rfl
      have hcdy_W : cdy P_c_phi w = (r : ℂ) * cdy W.1 (z₀ + (r : ℂ) * w) := by
        have h1 : cdy P_c_phi w = cdy (fun u => W.1 (z₀ + (r : ℂ) * u)) w :=
          (show (fun s : ℝ => W.1 (z₀ + (r : ℂ) * (w + Complex.I * (s : ℂ)))) =ᶠ[𝓝 (0 : ℝ)] fun s => P_c_phi (w + Complex.I * (s : ℂ)) from
            hty.eventually hW_eq_in).deriv_eq.symm
        rw [h1]
        have hl : HasDerivAt (fun s : ℝ => z₀ + (r : ℂ) * (w + Complex.I * (s : ℂ))) (r • Complex.I) 0 :=
          ((((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul Complex.I).const_add w).const_mul (r : ℂ)).const_add z₀
            |>.congr_deriv (by rw [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one, Complex.real_smul])
        have hfu : HasFDerivAt W.1 (fderiv ℝ W.1 (z₀ + (r : ℂ) * w)) (z₀ + (r : ℂ) * (w + Complex.I * ((0 : ℝ) : ℂ))) := by
          simpa only [Complex.ofReal_zero, mul_zero, add_zero] using (hW_cd.1.differentiable smTop_ne_zero _).hasFDerivAt
        have hd := (hfu.comp_hasDerivAt (0 : ℝ) hl).deriv
        change cdy (fun u => W.1 (z₀ + (r : ℂ) * u)) w = _ at hd
        rw [hd, map_smul, ← deriv_y_eq_fderiv (hW_cd.1.differentiable smTop_ne_zero _), Complex.real_smul]; rfl
      have hWval : W.1 (z₀ + (r : ℂ) * w) = P_c_phi w := hW_eq_in.self_of_nhds
      have hcov_W1 : covX (P_c_phi, A1, A2) w = (r : ℂ) * covX W (z₀ + (r : ℂ) * w) := by
        change cdx P_c_phi w - Complex.I * (A1 w : ℂ) * P_c_phi w =
          (r : ℂ) * (cdx W.1 _ - Complex.I * (W.2.1 _ : ℂ) * W.1 _)
        rw [hcdx_W, hWval]; dsimp [A1, W]; push_cast; ring
      have hcov_W2 : covY (P_c_phi, A1, A2) w = (r : ℂ) * covY W (z₀ + (r : ℂ) * w) := by
        change cdy P_c_phi w - Complex.I * (A2 w : ℂ) * P_c_phi w =
          (r : ℂ) * (cdy W.1 _ - Complex.I * (W.2.2 _ : ℂ) * W.1 _)
        rw [hcdy_W, hWval]; dsimp [A2, W]; push_cast; ring
      obtain ⟨hpx, hpy⟩ := cov_phase_mul (P := P_c) (A1 := ra1) (A2 := ra2) (φ := φ) hPc_cd hφ_cd w
      have hA1_eq : ra1 w + dx φ w = A1 w := by linarith only [(hφ_eq w hmem2).1]
      have hA2_eq : ra2 w + dy φ w = A2 w := by linarith only [(hφ_eq w hmem2).2]
      have hpx' : covX (P_c_phi, A1, A2) w = covX (P_c, ra1, ra2) w * Complex.exp (Complex.I * (φ w : ℂ)) := by
        dsimp only [covX, P_c_phi] at hpx ⊢; rw [← hA1_eq]; exact hpx
      have hpy' : covY (P_c_phi, A1, A2) w = covY (P_c, ra1, ra2) w * Complex.exp (Complex.I * (φ w : ℂ)) := by
        dsimp only [covY, P_c_phi] at hpy ⊢; rw [← hA2_eq]; exact hpy
      have hne : ‖Complex.exp (Complex.I * (φ w : ℂ))‖ = 1 := by
        rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
      have hcov_eq : r ^ 2 * (‖covX W (z₀ + (r : ℂ) * w)‖ ^ 2 + ‖covY W (z₀ + (r : ℂ) * w)‖ ^ 2) =
          ‖covX (P_c, ra1, ra2) w‖ ^ 2 + ‖covY (P_c, ra1, ra2) w‖ ^ 2 := by
        have hx : r * ‖covX W (z₀ + (r : ℂ) * w)‖ = ‖covX (P_c, ra1, ra2) w‖ := by
          have := congrArg norm hcov_W1
          rw [hpx', norm_mul, norm_mul, hne, mul_one, Complex.norm_of_nonneg hr_pos.le] at this
          exact this.symm
        have hy : r * ‖covY W (z₀ + (r : ℂ) * w)‖ = ‖covY (P_c, ra1, ra2) w‖ := by
          have := congrArg norm hcov_W2
          rw [hpy', norm_mul, norm_mul, hne, mul_one, Complex.norm_of_nonneg hr_pos.le] at this
          exact this.symm
        have hx2 : r ^ 2 * ‖covX W (z₀ + (r : ℂ) * w)‖ ^ 2 = ‖covX (P_c, ra1, ra2) w‖ ^ 2 := by rw [← mul_pow, hx]
        have hy2 : r ^ 2 * ‖covY W (z₀ + (r : ℂ) * w)‖ ^ 2 = ‖covY (P_c, ra1, ra2) w‖ ^ 2 := by rw [← mul_pow, hy]
        linarith only [hx2, hy2]
      have hnW : ‖W.1 (z₀ + (r : ℂ) * w)‖ = ‖P_c w‖ := by rw [hWval]; dsimp [P_c_phi]; rw [norm_mul, hne, mul_one]
      have hBW : B W (z₀ + (r : ℂ) * w) = B U (z₀ + (r : ℂ) * w) := rfl
      rw [hDens_eq, hBW, hnW]
      have h1 : r ^ 2 * K ^ 2 = Q ^ 2 := by rw [← hKQ]; ring
      dsimp [covDensH]; rw [← hcov_eq, ← h1]; ring
    rw [setIntegral_congr_fun Metric.isOpen_ball.measurableSet hsc_U,
        setIntegral_congr_fun Metric.isOpen_ball.measurableSet hsc_W] at hmul_le
    have hi_mag : IntegrableOn (fun w => r ^ 2 * (B U (z₀ + (r : ℂ) * w) - h) ^ 2) (Metric.ball (0 : ℂ) ρ) :=
      ((continuous_const.mul ((((contDiff_B hm.1).continuous.comp hlin_cd.continuous).sub continuous_const).pow 2)).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 ρ)).mono_set Metric.ball_subset_closedBall
    have hi_U : IntegrableOn (covDensH Q Pg ra1 ra2) (Metric.ball (0 : ℂ) ρ) :=
      ((cont_covDensH hPg_cd hra1_cd hra2_cd).continuousOn.integrableOn_compact (isCompact_closedBall 0 ρ)).mono_set Metric.ball_subset_closedBall
    have hi_W : IntegrableOn (covDensH Q P_c ra1 ra2) (Metric.ball (0 : ℂ) ρ) :=
      ((cont_covDensH hPc_cd hra1_cd hra2_cd).continuousOn.integrableOn_compact (isCompact_closedBall 0 ρ)).mono_set Metric.ball_subset_closedBall
    rw [integral_add hi_U hi_mag, integral_add hi_W hi_mag] at hmul_le
    exact le_of_add_le_add_right hmul_le
  -- Apply `mi2_geom_iter` to `E r' = ∫ w in closedBall 0 r', covDens Q Pg ra1 ra2 w`!
  let E : ℝ → ℝ := fun s => ∫ w in Metric.closedBall (0 : ℂ) s, covDens Q Pg ra1 ra2 w
  have hE_mono : ∀ {s₁ s₂ : ℝ}, s₁ ≤ s₂ → E s₁ ≤ E s₂ := fun {s₁ s₂} hs =>
    setIntegral_mono_set ((cont_covDens hPg_cd hra1_cd hra2_cd).continuousOn.integrableOn_compact (isCompact_closedBall 0 s₂))
      (Eventually.of_forall fun _ => covDens_nonneg _ _ _ _ _) (Eventually.of_forall (Metric.closedBall_subset_closedBall hs))
  have hE_nn : ∀ s, 0 ≤ E s := fun s => setIntegral_nonneg measurableSet_closedBall fun _ _ => covDens_nonneg _ _ _ _ _
  have hE_init : E (2 * t₀) ≤ C_init * Q ^ 2 * t₀ ^ 2 := by
    have hpt : ∀ w ∈ Metric.closedBall (0 : ℂ) (2 * t₀), covDens Q Pg ra1 ra2 w ≤ (C_g ^ 2 + 1) * Q ^ 2 := fun w hw => by
      dsimp only [covDens]; rw [hcov_pg w hw]
      have hg := hgrad (z₀ + (r : ℂ) * w) (subset_closure (hball (hmem_Ω w hw)))
      have h1 : r ^ 2 * (‖covX U (z₀ + (r : ℂ) * w)‖ ^ 2 + ‖covY U (z₀ + (r : ℂ) * w)‖ ^ 2) ≤ C_g ^ 2 * Q ^ 2 := by
        calc _ ≤ r ^ 2 * (C_g * K) ^ 2 := mul_le_mul_of_nonneg_left hg (sq_nonneg r)
          _ = C_g ^ 2 * (K * r) ^ 2 := by ring
          _ = C_g ^ 2 * Q ^ 2 := by rw [hKQ]
      have h2 : (1 - ‖Pg w‖ ^ 2) ^ 2 ≤ 1 := by
        have hp1 := hPg1 w hw
        have hlo : 0 ≤ 1 - ‖Pg w‖ ^ 2 := by nlinarith only [hp1, norm_nonneg (Pg w)]
        have hhi : 1 - ‖Pg w‖ ^ 2 ≤ 1 := by linarith only [sq_nonneg ‖Pg w‖]
        nlinarith only [hlo, hhi]
      nlinarith only [h1, h2, sq_nonneg Q]
    have h1 := setIntegral_mono_on
      ((cont_covDens hPg_cd hra1_cd hra2_cd).continuousOn.integrableOn_compact (μ := volume) (isCompact_closedBall 0 (2 * t₀)))
      (integrableOn_const (μ := volume) measure_closedBall_lt_top.ne) measurableSet_closedBall hpt
    rw [setIntegral_const, smul_eq_mul, Measure.real, Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 * t₀), ENNReal.coe_toReal] at h1
    change E (2 * t₀) ≤ (2 * t₀) ^ 2 * Real.pi * ((C_g ^ 2 + 1) * Q ^ 2) at h1
    dsimp only [C_init]; linarith only [h1, show (2 * t₀) ^ 2 * Real.pi * ((C_g ^ 2 + 1) * Q ^ 2) =
      4 * Real.pi * (C_g ^ 2 + 1) * Q ^ 2 * t₀ ^ 2 by ring]
  have hiter := mi2_geom_iter (by linarith only [hC1_16]) hCadd_pos (by dsimp [C_init]; positivity)
    hQ ht₀ hlog_gt1 hE_mono hE_nn hE_init
    (fun {a b} ha hab hb hΔ => hstep_core hQ ht₀ ht₀_hi ha hab hb hΔ hBs_cd hPg_cd hb_bd.1 hb_bd.2 hA_diff hPg1
      (fun ρ P_c h1 h2 => hmin_res ρ P_c (ha.trans h1) (h2.trans hb)))
  -- Relate `∫ z in ball z₀ (t₀ / √h), ...` to `E t₀`!
  have hLHS_eq : ∫ z in Metric.ball z₀ (t₀ / Real.sqrt h),
      (‖covX U z‖ ^ 2 + ‖covY U z‖ ^ 2 + K ^ 2 * (1 - ‖U.1 z‖ ^ 2) ^ 2) =
      ∫ w in Metric.ball (0 : ℂ) t₀, covDens Q Pg ra1 ra2 w := by
    rw [show t₀ / Real.sqrt h = t₀ * r by dsimp [r]; ring, integral_ball_rescale_mi2 hr_pos (by linarith only [ht₀]),
        ← integral_const_mul]
    refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun w hw => ?_
    have hw2 : w ∈ Metric.closedBall (0 : ℂ) (2 * t₀) := by
      simp only [Metric.mem_ball, Metric.mem_closedBall, dist_zero_right] at hw ⊢; linarith only [hw, ht₀]
    dsimp only [covDens]; rw [hcov_pg w hw2, hPg_norm w]; dsimp only [Ps]
    have h1 : r ^ 2 * K ^ 2 = Q ^ 2 := by rw [← hKQ]; ring
    rw [← h1]; ring
  have hball_le_E : ∫ w in Metric.ball (0 : ℂ) t₀, covDens Q Pg ra1 ra2 w ≤ E t₀ :=
    setIntegral_mono_set ((cont_covDens hPg_cd hra1_cd hra2_cd).continuousOn.integrableOn_compact (isCompact_closedBall 0 t₀))
      (Eventually.of_forall fun _ => covDens_nonneg _ _ _ _ _) (Eventually.of_forall Metric.ball_subset_closedBall)
  rw [hLHS_eq]
  exact hball_le_E.trans (hiter.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

/-- Unified `(MI2)` bound valid for ALL `Q = K / √h > 0`, `L = max 2 (log Q) ≤ h`,
    and `√L ≤ √h * R ≤ C_t √L`. -/
lemma mi2_energy_all_Q {Ω : Set ℂ} (hΩ : SmoothDom Ω) {C_g C_t : ℝ} (hCg : 0 < C_g) (hCt : 1 ≤ C_t) :
    ∃ C_mi2 : ℝ, 1 ≤ C_mi2 ∧
      ∀ {K h R : ℝ} {U : Field} {z₀ : ℂ},
        1 ≤ K → 0 < h → 0 < R →
        max 2 (Real.log (K / Real.sqrt h)) ≤ h →
        Real.sqrt (max 2 (Real.log (K / Real.sqrt h))) ≤ Real.sqrt h * R →
        Real.sqrt h * R ≤ C_t * Real.sqrt (max 2 (Real.log (K / Real.sqrt h))) →
        hMin Ω K h U →
        Metric.closedBall z₀ (2 * R) ⊆ Ω →
        (∀ z ∈ closure Ω, ‖covX U z‖ ^ 2 + ‖covY U z‖ ^ 2 ≤ (C_g * K) ^ 2) →
        (∀ z ∈ Metric.closedBall z₀ (2 * R), h / 2 ≤ B U z ∧ B U z ≤ 2 * h) →
        ∫ z in Metric.ball z₀ R,
          (‖covX U z‖ ^ 2 + ‖covY U z‖ ^ 2 + K ^ 2 * (1 - ‖U.1 z‖ ^ 2) ^ 2) ≤
          C_mi2 * max 2 (Real.log (K / Real.sqrt h)) * (h * R ^ 2) := by
  obtain ⟨C_big, hCbig1, hbig⟩ := mi2_large_disc_energy hΩ hCg hCt
  let C_sm : ℝ := (C_g ^ 2 + 1) * 256 ^ 2 * Real.pi
  let C_mi2 : ℝ := max (2 * C_big) C_sm
  refine ⟨C_mi2, le_trans (by linarith only [hCbig1]) (le_max_left _ _), ?_⟩
  intro K h R U z₀ hK hh hR hLh ht_lo ht_hi hm hball hgrad hBbd
  have hK_pos : 0 < K := lt_of_lt_of_le one_pos hK
  have hsh_pos : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  set L : ℝ := max 2 (Real.log (K / Real.sqrt h))
  have hL2 : 2 ≤ L := le_max_left _ _
  have hL_pos : 0 < L := by linarith only [hL2]
  by_cases hQ : 256 ≤ K / Real.sqrt h
  · have hlog2 : 2 < Real.log (K / Real.sqrt h) := by
      have h1 : Real.exp 2 < 256 := by
        have : Real.exp 1 < 3 := by linarith only [Real.exp_one_lt_d9]
        rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]; nlinarith only [this, Real.exp_pos 1]
      exact (Real.log_exp 2) ▸ Real.log_lt_log (Real.exp_pos 2) (h1.trans_le hQ)
    have hLeq : L = Real.log (K / Real.sqrt h) := max_eq_right hlog2.le
    set t₀ : ℝ := Real.sqrt h * R
    have ht₀_ge1 : 1 ≤ t₀ := by
      have h1 : (1 : ℝ) ≤ Real.sqrt L := by rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]; exact Real.sqrt_le_sqrt (by linarith only [hL2])
      exact h1.trans ht_lo
    have hR_eq : t₀ / Real.sqrt h = R := by dsimp [t₀]; field_simp [hsh_pos.ne']
    have h2R_eq : 2 * t₀ / Real.sqrt h = 2 * R := by rw [mul_div_assoc, hR_eq]
    have hres := hbig hK hh hQ (hLeq ▸ hLh) ht₀_ge1 (hLeq ▸ ht_hi) hm (h2R_eq.symm ▸ hball) hgrad (h2R_eq.symm ▸ hBbd)
    rw [hR_eq, ← hLeq] at hres
    have hL_le_t2 : L ≤ t₀ ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg L) ht_lo 2; rwa [Real.sq_sqrt hL_pos.le] at this
    have ht2_eq : t₀ ^ 2 = h * R ^ 2 := by dsimp [t₀]; rw [mul_pow, Real.sq_sqrt hh.le]
    have h1 : L * t₀ ^ 2 + L ^ 2 ≤ 2 * (L * (h * R ^ 2)) := by
      rw [← ht2_eq]; nlinarith only [hL_le_t2, hL_pos]
    have h2 : C_big * (L * t₀ ^ 2 + L ^ 2) ≤ (2 * C_big) * L * (h * R ^ 2) := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ C_big); linarith only [this]
    exact hres.trans (h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hL_pos.le) (by positivity)))
  · have hQ_lt : K / Real.sqrt h < 256 := not_le.mp hQ
    have hK_le : K ≤ 256 * Real.sqrt h := (div_lt_iff₀ hsh_pos).mp hQ_lt |>.le
    have hK2 : K ^ 2 ≤ 256 ^ 2 * h := by
      have := pow_le_pow_left₀ hK_pos.le hK_le 2; rwa [mul_pow, Real.sq_sqrt hh.le] at this
    have hsub : Metric.ball z₀ R ⊆ Metric.closedBall z₀ (2 * R) :=
      Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith only [hR]))
    have hcont : Continuous (fun z => ‖covX U z‖ ^ 2 + ‖covY U z‖ ^ 2 + K ^ 2 * (1 - ‖U.1 z‖ ^ 2) ^ 2) :=
      (((contDiff_covX hm.1).continuous.norm.pow 2).add ((contDiff_covY hm.1).continuous.norm.pow 2)).add
        (continuous_const.mul ((continuous_const.sub (hm.1.1.continuous.norm.pow 2)).pow 2))
    have hpt : ∀ z ∈ Metric.ball z₀ R,
        ‖covX U z‖ ^ 2 + ‖covY U z‖ ^ 2 + K ^ 2 * (1 - ‖U.1 z‖ ^ 2) ^ 2 ≤ (C_g ^ 2 + 1) * 256 ^ 2 * h := fun z hz => by
      have hzcl : z ∈ closure Ω := subset_closure (hball (hsub hz))
      have hg := hgrad z hzcl
      have hp1 := hP_norm_le_one hΩ hK_pos hm z hzcl
      have hpot : (1 - ‖U.1 z‖ ^ 2) ^ 2 ≤ 1 := by
        have hlo : 0 ≤ 1 - ‖U.1 z‖ ^ 2 := by nlinarith only [hp1, norm_nonneg (U.1 z)]
        have hhi : 1 - ‖U.1 z‖ ^ 2 ≤ 1 := by linarith only [sq_nonneg ‖U.1 z‖]
        nlinarith only [hlo, hhi]
      have h1 : (C_g * K) ^ 2 ≤ C_g ^ 2 * (256 ^ 2 * h) := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_left hK2 (sq_nonneg C_g)
      nlinarith only [hg, h1, hpot, hK2]
    have hmono := setIntegral_mono_on
      ((hcont.continuousOn.integrableOn_compact (isCompact_closedBall z₀ R)).mono_set Metric.ball_subset_closedBall)
      (integrableOn_const (measure_ball_lt_top (μ := volume)).ne) Metric.isOpen_ball.measurableSet hpt
    rw [setIntegral_const, smul_eq_mul, Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal hR.le, ENNReal.coe_toReal] at hmono
    change _ ≤ R ^ 2 * Real.pi * ((C_g ^ 2 + 1) * 256 ^ 2 * h) at hmono
    have hrew : R ^ 2 * Real.pi * ((C_g ^ 2 + 1) * 256 ^ 2 * h) = C_sm * (h * R ^ 2) := by dsimp [C_sm]; ring
    rw [hrew] at hmono
    have hL1 : C_sm * (h * R ^ 2) ≤ C_mi2 * L * (h * R ^ 2) := by
      have h1 : C_sm ≤ C_mi2 := le_max_right _ _
      have hCmi2_nn : 0 ≤ C_mi2 := le_trans (by dsimp [C_sm]; positivity) h1
      have h2 : C_sm ≤ C_mi2 * L := h1.trans (le_mul_of_one_le_right hCmi2_nn (by linarith only [hL2]))
      exact mul_le_mul_of_nonneg_right h2 (by positivity)
    exact hmono.trans hL1

end GeoSampleMI1

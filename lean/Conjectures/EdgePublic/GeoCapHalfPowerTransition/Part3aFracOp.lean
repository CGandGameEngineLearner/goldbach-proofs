import Mathlib

namespace Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3aFracOp

open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace NNReal ENNReal

/-- d-dimensional Euclidean space. -/
abbrev Ed (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ## Section 1: Gaussian Positive-Definiteness of the Riesz Kernel -/

theorem rpow_neg_eq_gamma_integral {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    r ^ (-s) = (Real.Gamma (s / 2))⁻¹ *
      ∫ t in Ioi (0 : ℝ), Real.exp (-t * r ^ 2) * t ^ (s / 2 - 1) := by
  have hs2 : 0 < s / 2 := half_pos hs
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hGne : Real.Gamma (s / 2) ≠ 0 := (Real.Gamma_pos_of_pos hs2).ne'
  have hsub := integral_comp_mul_left_Ioi (fun x : ℝ => Real.exp (-x) * x ^ (s / 2 - 1)) 0 hr2
  simp only [mul_zero, smul_eq_mul] at hsub
  have hmul : ∫ t in Ioi (0 : ℝ), Real.exp (-(r ^ 2 * t)) * (r ^ 2 * t) ^ (s / 2 - 1) =
      (r ^ 2) ^ (s / 2 - 1) * ∫ t in Ioi (0 : ℝ), Real.exp (-t * r ^ 2) * t ^ (s / 2 - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [Real.mul_rpow hr2.le ht.le, show -(r ^ 2 * t) = -t * r ^ 2 by ring]; ring
  rw [hmul, ← Real.Gamma_eq_integral hs2, show (r ^ 2) ^ (s / 2 - 1) = r ^ (s - 2) by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]; congr 1; push_cast; ring] at hsub
  have hint : ∫ t in Ioi (0 : ℝ), Real.exp (-t * r ^ 2) * t ^ (s / 2 - 1) =
      (r ^ (s - 2))⁻¹ * ((r ^ 2)⁻¹ * Real.Gamma (s / 2)) := by
    rw [← hsub, inv_mul_cancel_left₀ (Real.rpow_pos_of_pos hr _).ne']
  rw [hint, show (Real.Gamma (s / 2))⁻¹ * ((r ^ (s - 2))⁻¹ * ((r ^ 2)⁻¹ * Real.Gamma (s / 2))) =
      (r ^ (s - 2))⁻¹ * (r ^ 2)⁻¹ by field_simp [hGne],
    ← Real.rpow_neg hr.le, ← Real.rpow_natCast r 2, ← Real.rpow_neg hr.le, ← Real.rpow_add hr]
  congr 1; push_cast; ring

lemma integrableOn_exp_mul_rpow_Ioi {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => Real.exp (-t * r ^ 2) * t ^ (s / 2 - 1)) (Ioi 0) volume := by
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hind := (Real.GammaIntegral_convergent (half_pos hs)).integrable_indicator measurableSet_Ioi
  have hcomp : IntegrableOn (fun t : ℝ => Real.exp (-(r ^ 2 * t)) * (r ^ 2 * t) ^ (s / 2 - 1))
      (Ioi 0) volume := by
    rw [← integrable_indicator_iff measurableSet_Ioi]
    refine (hind.comp_mul_left' hr2.ne').congr (ae_of_all _ fun t => ?_)
    by_cases ht : 0 < t
    · simp [indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht),
        indicator_of_mem (show r ^ 2 * t ∈ Ioi (0 : ℝ) from mul_pos hr2 ht)]
    · have hrt : ¬ (0 < r ^ 2 * t) := fun h => ht (pos_of_mul_pos_right h hr2.le)
      simp [indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht),
        indicator_of_notMem (show r ^ 2 * t ∉ Ioi (0 : ℝ) from hrt)]
  refine (hcomp.const_mul ((r ^ 2) ^ (s / 2 - 1))⁻¹).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hrp : (r ^ 2) ^ (s / 2 - 1) ≠ 0 := (Real.rpow_pos_of_pos hr2 _).ne'
  rw [Real.mul_rpow hr2.le ht.le, show -(r ^ 2 * t) = -t * r ^ 2 by ring]; field_simp [hrp]

private lemma lintegral_Ioi_rpow_eq_top {p : ℝ} (hp : -1 < p) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ p) = ⊤ := by
  have hle : ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (t ^ (-1 : ℝ)) ≤
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ p) :=
    (setLIntegral_mono' measurableSet_Ioi fun t ht => ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_exponent_le ht.le hp.le)).trans
      (lintegral_mono_set (Ioi_subset_Ioi zero_le_one))
  refine top_unique ((?_ : ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (t ^ (-1 : ℝ)) = ⊤) ▸ hle)
  by_contra hne
  have hint : IntegrableOn (fun t : ℝ => t ^ (-1 : ℝ)) (Ioi 1) volume :=
    ⟨(measurable_id.pow_const (-1 : ℝ)).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal]; exact lt_top_iff_ne_top.mpr hne
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact Real.rpow_nonneg (lt_trans zero_lt_one ht).le _⟩
  rw [integrableOn_Ioi_rpow_iff zero_lt_one] at hint; norm_num at hint

lemma ennreal_rpow_neg_eq_gamma_lintegral {s r : ℝ} (hs : 0 < s) (hr : 0 ≤ r) :
    ENNReal.ofReal (Real.Gamma (s / 2)) * (ENNReal.ofReal r) ^ (-s) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t * r ^ 2) * t ^ (s / 2 - 1)) := by
  have hGp : 0 < Real.Gamma (s / 2) := Real.Gamma_pos_of_pos (half_pos hs)
  rcases eq_or_lt_of_le hr with rfl | hrp
  · simp only [ENNReal.ofReal_zero, sq, mul_zero, Real.exp_zero, one_mul]
    rw [ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr hs),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hGp).ne']
    exact (lintegral_Ioi_rpow_eq_top (by linarith)).symm
  · have h2 : Real.Gamma (s / 2) * r ^ (-s) =
        ∫ t in Ioi (0 : ℝ), Real.exp (-t * r ^ 2) * t ^ (s / 2 - 1) := by
      rw [rpow_neg_eq_gamma_integral hs hrp, mul_inv_cancel_left₀ hGp.ne']
    rw [ENNReal.ofReal_rpow_of_pos hrp, ← ENNReal.ofReal_mul hGp.le, h2]
    refine ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_rpow_Ioi hs hrp) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht.le _)

lemma integrable_gaussian_ed {m : ℕ} {t : ℝ} (ht : 0 < t) :
    Integrable (fun ξ : Ed m => Real.exp (-t * ‖ξ‖ ^ 2)) volume := by
  have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin m)).symm
  rw [← hmp.integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin m → ℝ)).measurableEmbedding]
  change Integrable (fun x : Fin m → ℝ => Real.exp (-t * ‖WithLp.toLp 2 x‖ ^ 2)) volume
  rw [show (fun x : Fin m → ℝ => Real.exp (-t * ‖WithLp.toLp 2 x‖ ^ 2)) =
      fun x => ∏ i : Fin m, Real.exp (-t * x i ^ 2) from funext fun x => by
    rw [← Real.exp_sum, EuclideanSpace.norm_sq_eq, Finset.mul_sum]; congr 1
    exact Finset.sum_congr rfl fun i _ => by change -t * ‖x i‖ ^ 2 = _; rw [Real.norm_eq_abs, sq_abs]]
  exact Integrable.fintype_prod (μ := fun _ : Fin m => (volume : Measure ℝ))
    (f := fun _ (x : ℝ) => Real.exp (-t * x ^ 2)) (fun _ => integrable_exp_neg_mul_sq ht)

lemma integral_gaussian_ed {m : ℕ} {t : ℝ} (ht : 0 < t) :
    ∫ ξ : Ed m, Real.exp (-t * ‖ξ‖ ^ 2) = (Real.pi / t) ^ ((m : ℝ) / 2) := by
  have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin m)).symm
  rw [← hmp.integral_comp']
  have heq : (fun x : Fin m → ℝ => Real.exp (-t * ‖(MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm.symm x‖ ^ 2)) =
      fun x => ∏ i : Fin m, Real.exp (-t * x i ^ 2) := funext fun x => by
    change Real.exp (-t * ‖WithLp.toLp 2 x‖ ^ 2) = _
    rw [← Real.exp_sum, EuclideanSpace.norm_sq_eq, Finset.mul_sum]; congr 1
    exact Finset.sum_congr rfl fun i _ => by change -t * ‖x i‖ ^ 2 = _; rw [Real.norm_eq_abs, sq_abs]
  rw [heq]
  have hpi := integral_fintype_prod_eq_prod (μ := fun _ : Fin m => (volume : Measure ℝ))
    (fun _ (x : ℝ) => Real.exp (-t * x ^ 2))
  change (∫ x : Fin m → ℝ, ∏ i : Fin m, Real.exp (-t * x i ^ 2) ∂Measure.pi _) = _
  rw [hpi, Finset.prod_congr rfl fun _ _ => integral_gaussian t, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity)]
  congr 1; ring

/-! ## Real-Space Fractional Operator `L_α` -/

/-- Real-space fractional operator `L_α φ(x) = ∫ (φ x - φ y) / ‖x - y‖^(d + α) dy`. -/
noncomputable def fracOp (d : ℕ) (α : ℝ) (φ : Ed d → ℝ) (x : Ed d) : ℝ :=
  ∫ y : Ed d, (φ x - φ y) / ‖x - y‖ ^ ((d : ℝ) + α)

lemma volume_singleton_ed {d : ℕ} (hd : 1 ≤ d) (x : Ed d) :
    (volume : Measure (Ed d)) {x} = 0 := by
  have : Nontrivial (Ed d) := ⟨⟨0, WithLp.toLp 2 (fun _ : Fin d => (1 : ℝ)), fun h => by
    have h0 := congr_fun (congr_arg WithLp.ofLp h) ⟨0, hd⟩; simp at h0⟩⟩
  refine le_antisymm ?_ bot_le
  have h1 : Tendsto (fun n : ℕ => ((1 : ℝ) / ((n : ℝ) + 1)) ^ d) atTop (nhds 0) := by
    simpa [zero_pow (by omega : d ≠ 0)] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow d
  have h2 : Tendsto (fun n : ℕ => ENNReal.ofReal (((1 : ℝ) / ((n : ℝ) + 1)) ^ d)) atTop (nhds 0) := by
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp h1
  have hblt : (volume : Measure (Ed d)) (ball 0 1) < ⊤ := measure_ball_lt_top
  refine ge_of_tendsto' (by simpa using ENNReal.Tendsto.mul_const h2 (Or.inr hblt.ne)) fun n => ?_
  have hr : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  calc (volume : Measure (Ed d)) {x} ≤ volume (ball x (1 / ((n : ℝ) + 1))) :=
        measure_mono (singleton_subset_iff.mpr (mem_ball_self hr))
    _ = ENNReal.ofReal (((1 : ℝ) / ((n : ℝ) + 1)) ^ d) * volume (ball (0 : Ed d) 1) := by
        rw [Measure.addHaar_ball volume x hr.le, finrank_euclideanSpace_fin]
    _ = ENNReal.ofReal (((n : ℝ) + 1) ^ d)⁻¹ * volume (ball (0 : Ed d) 1) := by
        rw [one_div, inv_pow]

private lemma integrableOn_norm_rpow_ball_one {d : ℕ} {p : ℝ} (hp : p < (d : ℝ)) :
    IntegrableOn (fun u : Ed d => ‖u‖ ^ (-p)) (ball 0 1) volume := by
  have hmeas : AEStronglyMeasurable (fun u : Ed d => ‖u‖ ^ (-p)) (volume.restrict (ball 0 1)) :=
    (continuous_norm.measurable.pow_const (-p)).aestronglyMeasurable
  by_cases hp0 : p ≤ 0
  · refine (integrableOn_const (hs := measure_ball_lt_top.ne) (C := (1 : ℝ))).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with u hu
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg u) _)]
    exact Real.rpow_le_one (norm_nonneg u) (by simpa [mem_ball, dist_zero_right] using hu : ‖u‖ < 1).le (by linarith)
  · have hp_pos : 0 < p := not_le.mp hp0
    have hGp : 0 < Real.Gamma (p / 2) := Real.Gamma_pos_of_pos (half_pos hp_pos)
    refine ⟨hmeas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun u => Real.rpow_nonneg (norm_nonneg u) _)]
    suffices hmul : ENNReal.ofReal (Real.Gamma (p / 2)) *
        ∫⁻ u in ball (0 : Ed d) 1, ENNReal.ofReal (‖u‖ ^ (-p)) < ⊤ by
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hGp).ne'] at hmul
      exact lt_irrefl ⊤ hmul
    have hle1 : ∫⁻ u in ball (0 : Ed d) 1, ENNReal.ofReal (‖u‖ ^ (-p)) ≤
        ∫⁻ u in ball (0 : Ed d) 1, (ENNReal.ofReal ‖u‖) ^ (-p) := by
      refine lintegral_mono fun u => ?_
      rcases eq_or_lt_of_le (norm_nonneg u) with h0 | hpos
      · rw [← h0, Real.zero_rpow (by linarith), ENNReal.ofReal_zero]; exact bot_le
      · rw [ENNReal.ofReal_rpow_of_pos hpos]
    have hton : ENNReal.ofReal (Real.Gamma (p / 2)) *
        ∫⁻ u in ball (0 : Ed d) 1, (ENNReal.ofReal ‖u‖) ^ (-p) =
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p / 2 - 1)) *
          ∫⁻ u in ball (0 : Ed d) 1, ENNReal.ofReal (Real.exp (-t * ‖u‖ ^ 2)) := by
      rw [← lintegral_const_mul _ (by fun_prop),
        lintegral_congr fun u => ennreal_rpow_neg_eq_gamma_lintegral hp_pos (norm_nonneg u),
        lintegral_lintegral_swap (μ := volume.restrict (ball (0 : Ed d) 1)) (ν := volume.restrict (Ioi (0 : ℝ)))
          (f := fun u t => ENNReal.ofReal (Real.exp (-t * ‖u‖ ^ 2) * t ^ (p / 2 - 1))) (by fun_prop)]
      refine setLIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      rw [← lintegral_const_mul _ (by fun_prop)]
      exact lintegral_congr fun u => by rw [ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
    refine lt_of_le_of_lt ((mul_le_mul_right hle1 _).trans_eq hton) ?_
    have hsub : Ioi (0 : ℝ) ⊆ Ioc 0 1 ∪ Ioi 1 := fun t ht => by
      by_cases h : t ≤ 1; exact Or.inl ⟨ht, h⟩; exact Or.inr (not_le.mp h)
    refine lt_of_le_of_lt ((lintegral_mono_set hsub).trans (lintegral_union_le _ _ _)) (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
    · have h1 : ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (p / 2 - 1)) *
          ∫⁻ u in ball (0 : Ed d) 1, ENNReal.ofReal (Real.exp (-t * ‖u‖ ^ 2)) ≤
          (∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (p / 2 - 1))) * volume (ball (0 : Ed d) 1) := by
        rw [← lintegral_mul_const _ (by fun_prop)]
        refine setLIntegral_mono' measurableSet_Ioc fun t ht => mul_le_mul_right ?_ _
        have hle_one : ∫⁻ u in ball (0 : Ed d) 1, ENNReal.ofReal (Real.exp (-t * ‖u‖ ^ 2)) ≤
            ∫⁻ _ in ball (0 : Ed d) 1, (1 : ℝ≥0∞) := setLIntegral_mono' measurableSet_ball fun u _ => by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (by nlinarith [ht.1, sq_nonneg ‖u‖]))
        simpa using hle_one
      refine lt_of_le_of_lt h1 (ENNReal.mul_lt_top ?_ measure_ball_lt_top)
      have hint_ioc : IntegrableOn (fun t : ℝ => t ^ (p / 2 - 1)) (Ioc 0 1) volume :=
        (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < p / 2 - 1)).1
      rw [← ofReal_integral_eq_lintegral_ofReal hint_ioc
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht; exact Real.rpow_nonneg ht.1.le _)]
      exact ENNReal.ofReal_lt_top
    · have h2 : ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (t ^ (p / 2 - 1)) *
          ∫⁻ u in ball (0 : Ed d) 1, ENNReal.ofReal (Real.exp (-t * ‖u‖ ^ 2)) ≤
          ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (Real.pi ^ ((d : ℝ) / 2) * t ^ ((p - (d : ℝ)) / 2 - 1)) := by
        refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
        have htp : 0 < t := lt_trans zero_lt_one ht
        have hball_le : ∫⁻ u in ball (0 : Ed d) 1, ENNReal.ofReal (Real.exp (-t * ‖u‖ ^ 2)) ≤
            ENNReal.ofReal ((Real.pi / t) ^ ((d : ℝ) / 2)) := by
          calc ∫⁻ u in ball (0 : Ed d) 1, ENNReal.ofReal (Real.exp (-t * ‖u‖ ^ 2))
              ≤ ∫⁻ u : Ed d, ENNReal.ofReal (Real.exp (-t * ‖u‖ ^ 2)) := setLIntegral_le_lintegral _ _
            _ = ENNReal.ofReal ((Real.pi / t) ^ ((d : ℝ) / 2)) := by
                rw [← integral_gaussian_ed htp,
                  ofReal_integral_eq_lintegral_ofReal (integrable_gaussian_ed htp)
                    (ae_of_all _ fun _ => (Real.exp_pos _).le)]
        refine (mul_le_mul_right hball_le _).trans_eq ?_
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg htp.le _)]
        congr 1
        rw [Real.div_rpow Real.pi_pos.le htp.le, mul_div_assoc', mul_comm (t ^ (p / 2 - 1)),
          mul_div_assoc, ← Real.rpow_sub htp]
        congr 2; ring
      refine lt_of_le_of_lt h2 ?_
      have hint_ioi : IntegrableOn (fun t : ℝ => Real.pi ^ ((d : ℝ) / 2) * t ^ ((p - (d : ℝ)) / 2 - 1))
          (Ioi 1) volume := (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul _
      rw [← ofReal_integral_eq_lintegral_ofReal hint_ioi
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            exact mul_nonneg (by positivity) (Real.rpow_nonneg (lt_trans zero_lt_one ht).le _))]
      exact ENNReal.ofReal_lt_top

private lemma integrableOn_norm_rpow_compl_ball_one {d : ℕ} {q : ℝ} (hq : (d : ℝ) < q) :
    IntegrableOn (fun u : Ed d => ‖u‖ ^ (-q)) (ball 0 1)ᶜ volume := by
  have h1 : Integrable (fun u : Ed d => (1 + ‖u‖ ^ 2) ^ (-q / 2)) volume :=
    integrable_rpow_neg_one_add_norm_sq (by simpa [finrank_euclideanSpace_fin] using hq)
  refine ((h1.integrableOn (s := (ball (0 : Ed d) 1)ᶜ)).const_mul (2 ^ (q / 2))).mono'
    (continuous_norm.measurable.pow_const (-q)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_ball.compl] with u hu
  have hu1 : 1 ≤ ‖u‖ := by simpa [mem_ball, dist_zero_right] using hu
  have hq0 : 0 ≤ q := le_trans (Nat.cast_nonneg d) hq.le
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg u) _)]
  have hpow : (2 * ‖u‖ ^ 2) ^ (-q / 2) ≤ (1 + ‖u‖ ^ 2) ^ (-q / 2) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (by linarith)
  rw [show (2 * ‖u‖ ^ 2) ^ (-q / 2) = (2 ^ (q / 2))⁻¹ * ‖u‖ ^ (-q) by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg _), neg_div,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_natCast ‖u‖ 2,
      ← Real.rpow_mul (norm_nonneg u)]; congr 2; push_cast; ring] at hpow
  have h2p : (0 : ℝ) < 2 ^ (q / 2) := by positivity
  calc ‖u‖ ^ (-q) = 2 ^ (q / 2) * ((2 ^ (q / 2))⁻¹ * ‖u‖ ^ (-q)) := by rw [mul_inv_cancel_left₀ h2p.ne']
    _ ≤ 2 ^ (q / 2) * (1 + ‖u‖ ^ 2) ^ (-q / 2) := mul_le_mul_of_nonneg_left hpow h2p.le

private lemma integrableOn_norm_rpow_scale {d : ℕ} {s₁ sR : Set (Ed d)} {a R : ℝ}
    (hR : 0 < R) (hs₁ : MeasurableSet s₁) (hsR : MeasurableSet sR)
    (hmem : ∀ u : Ed d, R⁻¹ • u ∈ s₁ ↔ u ∈ sR)
    (h1 : IntegrableOn (fun u : Ed d => ‖u‖ ^ a) s₁ volume) :
    IntegrableOn (fun u : Ed d => ‖u‖ ^ a) sR volume := by
  rw [← integrable_indicator_iff hs₁] at h1; rw [← integrable_indicator_iff hsR]
  refine ((h1.comp_smul (inv_ne_zero hR.ne')).const_mul (R ^ a)).congr (ae_of_all _ fun u => ?_)
  by_cases hu : u ∈ sR
  · simp only [indicator_of_mem hu, indicator_of_mem ((hmem u).mpr hu), norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hR)]
    rw [Real.mul_rpow (inv_pos.mpr hR).le (norm_nonneg u), ← mul_assoc, Real.inv_rpow hR.le,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hR _).ne', one_mul]
  · simp [indicator_of_notMem hu, indicator_of_notMem (mt (hmem u).mp hu)]

private lemma setIntegral_norm_rpow_scale {d : ℕ} {s₁ sR : Set (Ed d)} {a R : ℝ}
    (hR : 0 < R) (hs₁ : MeasurableSet s₁) (hsR : MeasurableSet sR)
    (hmem : ∀ v : Ed d, R • v ∈ sR ↔ v ∈ s₁) :
    ∫ u in sR, ‖u‖ ^ a = R ^ ((d : ℝ) + a) * ∫ v in s₁, ‖v‖ ^ a := by
  rw [← integral_indicator hsR, ← integral_indicator hs₁]
  have hsm := Measure.integral_comp_smul (volume : Measure (Ed d)) (indicator sR (fun u : Ed d => ‖u‖ ^ a)) R
  rw [finrank_euclideanSpace_fin, smul_eq_mul, abs_of_pos (by positivity)] at hsm
  have hlhs : (∫ v : Ed d, indicator sR (fun u : Ed d => ‖u‖ ^ a) (R • v)) =
      R ^ a * ∫ v : Ed d, indicator s₁ (fun v : Ed d => ‖v‖ ^ a) v := by
    rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun v => ?_)
    by_cases hv : v ∈ s₁
    · simp only [indicator_of_mem hv, indicator_of_mem ((hmem v).mpr hv), norm_smul, Real.norm_eq_abs,
        abs_of_pos hR, Real.mul_rpow hR.le (norm_nonneg v)]
    · simp [indicator_of_notMem hv, indicator_of_notMem (mt (hmem v).mp hv)]
  rw [hlhs] at hsm
  have hmul : R ^ d * (R ^ a * ∫ v : Ed d, indicator s₁ (fun v : Ed d => ‖v‖ ^ a) v) =
      ∫ u : Ed d, indicator sR (fun u : Ed d => ‖u‖ ^ a) u := by
    rw [hsm, ← mul_assoc, mul_inv_cancel₀ (pow_pos hR d).ne', one_mul]
  rw [← hmul, ← mul_assoc, ← Real.rpow_natCast R d, ← Real.rpow_add hR]

lemma integrableOn_norm_rpow_ball {d : ℕ} {p R : ℝ} (hp : p < (d : ℝ)) (hR : 0 < R) :
    IntegrableOn (fun u : Ed d => ‖u‖ ^ (-p)) (ball 0 R) volume :=
  integrableOn_norm_rpow_scale hR measurableSet_ball measurableSet_ball (fun u => by
    simp [mem_ball, dist_zero_right, norm_smul, abs_of_pos hR, inv_mul_lt_iff₀ hR])
    (integrableOn_norm_rpow_ball_one hp)

lemma integrableOn_norm_rpow_compl_ball {d : ℕ} {q R : ℝ} (hq : (d : ℝ) < q) (hR : 0 < R) :
    IntegrableOn (fun u : Ed d => ‖u‖ ^ (-q)) (ball 0 R)ᶜ volume :=
  integrableOn_norm_rpow_scale hR measurableSet_ball.compl measurableSet_ball.compl (fun u => by
    simp [mem_ball, dist_zero_right, norm_smul, abs_of_pos hR, le_inv_mul_iff₀ hR])
    (integrableOn_norm_rpow_compl_ball_one hq)

lemma setIntegral_norm_rpow_ball {d : ℕ} {p R : ℝ} (hR : 0 < R) :
    ∫ u in ball (0 : Ed d) R, ‖u‖ ^ (-p) = R ^ ((d : ℝ) - p) * ∫ v in ball (0 : Ed d) 1, ‖v‖ ^ (-p) := by
  simpa [sub_eq_add_neg] using setIntegral_norm_rpow_scale (d := d) (a := -p) hR
    measurableSet_ball measurableSet_ball (fun v => by
      simp only [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
      exact mul_lt_iff_lt_one_right hR)

lemma setIntegral_norm_rpow_compl_ball {d : ℕ} {q R : ℝ} (hR : 0 < R) :
    ∫ u in (ball (0 : Ed d) R)ᶜ, ‖u‖ ^ (-q) = R ^ ((d : ℝ) - q) * ∫ v in (ball (0 : Ed d) 1)ᶜ, ‖v‖ ^ (-q) := by
  simpa [sub_eq_add_neg] using setIntegral_norm_rpow_scale (d := d) (a := -q) hR
    measurableSet_ball.compl measurableSet_ball.compl (fun v => by
      simp only [mem_compl_iff, mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hR, not_lt]
      exact ⟨fun h => (le_mul_iff_one_le_right hR).mp (by simpa using h),
        fun h => by simpa using mul_le_mul_of_nonneg_left h hR.le⟩)

lemma integrable_prod_mul_sub {d : ℕ} {a b : Ed d → ℝ}
    (ha : Integrable a volume) (hb : Integrable b volume) :
    Integrable (fun p : Ed d × Ed d => a p.1 * b (p.1 - p.2)) (volume.prod volume) := by
  have hqmp : QuasiMeasurePreserving (fun p : Ed d × Ed d => p.1 - p.2)
      (volume.prod volume) volume :=
    Measure.quasiMeasurePreserving_fst.comp (measurePreserving_sub_prod volume volume).quasiMeasurePreserving
  have hm : AEStronglyMeasurable (fun p : Ed d × Ed d => a p.1 * b (p.1 - p.2)) (volume.prod volume) :=
    (ha.aestronglyMeasurable.comp_fst).mul (hb.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp)
  rw [integrable_prod_iff hm]
  refine ⟨ae_of_all _ fun x => (hb.comp_sub_left x).const_mul (a x), ?_⟩
  refine (ha.norm.mul_const (∫ u : Ed d, ‖b u‖)).congr (ae_of_all _ fun x => ?_)
  simp_rw [norm_mul]; rw [integral_const_mul, integral_sub_left_eq_self (fun u => ‖b u‖) volume x]

private lemma fracOp_integrand_bound_ball {d : ℕ} {α : ℝ} {φ : Ed d → ℝ} {L : ℝ≥0}
    (hL : LipschitzWith L φ) (x u : Ed d) :
    ‖(φ x - φ (x - u)) / ‖u‖ ^ ((d : ℝ) + α)‖ ≤ (L : ℝ) * ‖u‖ ^ (-((d : ℝ) + α - 1)) := by
  rcases eq_or_lt_of_le (norm_nonneg u) with hu0 | hu_pos
  · rw [norm_eq_zero.mp hu0.symm]; simp only [sub_zero, sub_self, zero_div, norm_zero]
    exact mul_nonneg L.coe_nonneg (Real.rpow_nonneg (le_refl (0 : ℝ)) _)
  · rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hu_pos _)]
    have hlip : |φ x - φ (x - u)| ≤ (L : ℝ) * ‖u‖ := by
      simpa [Real.dist_eq, dist_eq_norm, sub_sub_cancel] using hL.dist_le_mul x (x - u)
    calc |φ x - φ (x - u)| / ‖u‖ ^ ((d : ℝ) + α) ≤ ((L : ℝ) * ‖u‖) / ‖u‖ ^ ((d : ℝ) + α) :=
          div_le_div_of_nonneg_right hlip (Real.rpow_pos_of_pos hu_pos _).le
      _ = (L : ℝ) * (‖u‖ ^ (1 : ℝ) / ‖u‖ ^ ((d : ℝ) + α)) := by rw [Real.rpow_one, mul_div_assoc]
      _ = (L : ℝ) * ‖u‖ ^ (-((d : ℝ) + α - 1)) := by rw [← Real.rpow_sub hu_pos]; congr 2; ring

private lemma fracOp_integrand_bound_compl {d : ℕ} {α M : ℝ} {φ : Ed d → ℝ}
    (hM : ∀ y, |φ y| ≤ M) (x : Ed d) {u : Ed d} (hu : 0 < ‖u‖) :
    ‖(φ x - φ (x - u)) / ‖u‖ ^ ((d : ℝ) + α)‖ ≤ 2 * M * ‖u‖ ^ (-((d : ℝ) + α)) := by
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hu _)]
  have hdiff : |φ x - φ (x - u)| ≤ 2 * M := by linarith [abs_sub (φ x) (φ (x - u)), hM x, hM (x - u)]
  calc |φ x - φ (x - u)| / ‖u‖ ^ ((d : ℝ) + α) ≤ (2 * M) / ‖u‖ ^ ((d : ℝ) + α) :=
        div_le_div_of_nonneg_right hdiff (Real.rpow_pos_of_pos hu _).le
    _ = 2 * M * ‖u‖ ^ (-((d : ℝ) + α)) := by rw [div_eq_mul_inv, Real.rpow_neg hu.le]

theorem fracOp_eq_sub (d : ℕ) (α : ℝ) (φ : Ed d → ℝ) (x : Ed d) :
    fracOp d α φ x = ∫ u : Ed d, (φ x - φ (x - u)) / ‖u‖ ^ ((d : ℝ) + α) := by
  unfold fracOp
  rw [← integral_sub_left_eq_self (fun y : Ed d => (φ x - φ y) / ‖x - y‖ ^ ((d : ℝ) + α)) volume x]
  exact integral_congr_ae (ae_of_all _ fun _ => by simp [sub_sub_cancel])

private lemma fracOp_integrable_sub {d : ℕ} (hd : 2 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {φ : Ed d → ℝ} (hφ_bdd : ∃ M, ∀ y, |φ y| ≤ M)
    (hφ_lip : ∃ L : ℝ≥0, LipschitzWith L φ) (x : Ed d) :
    Integrable (fun u : Ed d => (φ x - φ (x - u)) / ‖u‖ ^ ((d : ℝ) + α)) volume := by
  let _ := hd
  rcases hφ_bdd with ⟨M, hM⟩; rcases hφ_lip with ⟨L, hL⟩
  have hmeas : AEStronglyMeasurable (fun u : Ed d => (φ x - φ (x - u)) / ‖u‖ ^ ((d : ℝ) + α)) volume :=
    ((continuous_const.sub (hL.continuous.comp (continuous_const.sub continuous_id))).measurable.div
      (continuous_norm.measurable.pow_const _)).aestronglyMeasurable
  rw [← integrableOn_univ, ← union_compl_self (ball (0 : Ed d) 1)]
  refine IntegrableOn.union
    (((integrableOn_norm_rpow_ball (d := d) (p := (d : ℝ) + α - 1) (by linarith) zero_lt_one).const_mul (L : ℝ)).mono'
      hmeas.restrict (ae_of_all _ fun u => fracOp_integrand_bound_ball hL x u)) ?_
  refine ((integrableOn_norm_rpow_compl_ball (d := d) (q := (d : ℝ) + α) (by linarith) zero_lt_one).const_mul (2 * M)).mono'
    hmeas.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_ball.compl] with u hu
  exact fracOp_integrand_bound_compl hM x (lt_of_lt_of_le zero_lt_one (by simpa [mem_ball, dist_zero_right] using hu))

theorem fracOp_integrable {d : ℕ} (hd : 2 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {φ : Ed d → ℝ} (hφ_bdd : ∃ M, ∀ y, |φ y| ≤ M)
    (hφ_lip : ∃ L : ℝ≥0, LipschitzWith L φ) (x : Ed d) :
    Integrable (fun y : Ed d => (φ x - φ y) / ‖x - y‖ ^ ((d : ℝ) + α)) volume :=
  ((fracOp_integrable_sub hd hα0 hα1 hφ_bdd hφ_lip x).comp_sub_left x).congr
    (ae_of_all _ fun _ => by simp [sub_sub_cancel])

theorem fracOp_eq_neg_integral_outside {d : ℕ} {α : ℝ} {φ : Ed d → ℝ} {x : Ed d} {R : ℝ}
    (hR : 0 < R) (hvan : ∀ y ∈ ball x R, φ y = 0) :
    fracOp d α φ x = - ∫ y : Ed d, φ y / ‖x - y‖ ^ ((d : ℝ) + α) := by
  unfold fracOp; rw [hvan x (mem_ball_self hR), ← integral_neg]
  exact integral_congr_ae (ae_of_all _ fun _ => by simp [neg_div])

theorem fracOp_scaling {d : ℕ} {α c : ℝ} (hc : 0 < c) (φ : Ed d → ℝ) (x : Ed d) :
    fracOp d α (fun y => φ (c • y)) x = c ^ α * fracOp d α φ (c • x) := by
  unfold fracOp
  have h1 : (∫ y : Ed d, (φ (c • x) - φ (c • y)) / ‖x - y‖ ^ ((d : ℝ) + α)) =
      c ^ ((d : ℝ) + α) * ∫ y : Ed d, (φ (c • x) - φ (c • y)) / ‖c • x - c • y‖ ^ ((d : ℝ) + α) := by
    rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun y => ?_); dsimp only
    rw [show ‖c • x - c • y‖ = c * ‖x - y‖ by rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hc],
      Real.mul_rpow hc.le (norm_nonneg _)]
    have hc_ne : c ^ ((d : ℝ) + α) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
    field_simp [hc_ne]
  rw [h1]
  have hsm := Measure.integral_comp_smul (volume : Measure (Ed d))
    (fun z : Ed d => (φ (c • x) - φ z) / ‖c • x - z‖ ^ ((d : ℝ) + α)) c
  rw [finrank_euclideanSpace_fin, smul_eq_mul, abs_of_pos (by positivity)] at hsm
  rw [hsm, ← mul_assoc]; congr 1
  rw [← Real.rpow_natCast c d, ← Real.rpow_neg hc.le, ← Real.rpow_add hc]; congr 1; ring

theorem fracOp_translate {d : ℕ} {α : ℝ} (φ : Ed d → ℝ) (w x : Ed d) :
    fracOp d α (fun y => φ (y - w)) x = fracOp d α φ (x - w) := by
  unfold fracOp
  rw [← integral_sub_right_eq_self (fun y : Ed d => (φ (x - w) - φ y) / ‖(x - w) - y‖ ^ ((d : ℝ) + α)) w]
  exact integral_congr_ae (ae_of_all _ fun y => by dsimp only; rw [show (x - w) - (y - w) = x - y by abel])

lemma c1_compactSupport_bdd_lip {d : ℕ} {φ : Ed d → ℝ}
    (hφ_c1 : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ) :
    (∃ M : ℝ, 0 ≤ M ∧ ∀ x, |φ x| ≤ M) ∧ (∃ L : ℝ≥0, LipschitzWith L φ) := by
  refine ⟨?_, ?_⟩
  · rcases hφ_c1.continuous.bounded_above_of_compact_support hφ_supp with ⟨M, hM⟩
    exact ⟨max M 0, le_max_right _ _, fun x => (Real.norm_eq_abs _ ▸ hM x).trans (le_max_left _ _)⟩
  · rcases (hφ_c1.continuous_fderiv one_ne_zero).bounded_above_of_compact_support (hφ_supp.fderiv ℝ) with ⟨C, hC⟩
    refine ⟨Real.toNNReal (max C 0), lipschitzWith_of_nnNorm_fderiv_le (hφ_c1.differentiable one_ne_zero) fun x => ?_⟩
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right C 0)]
    exact (hC x).trans (le_max_left _ _)

private noncomputable def fracOpTrunc (d : ℕ) (α ε : ℝ) (φ : Ed d → ℝ) (x : Ed d) : ℝ :=
  ∫ y in (ball x ε)ᶜ, (φ x - φ y) / ‖x - y‖ ^ ((d : ℝ) + α)

private lemma fracOpTrunc_eq_sub (d : ℕ) (α ε : ℝ) (φ : Ed d → ℝ) (x : Ed d) :
    fracOpTrunc d α ε φ x = ∫ u in (ball (0 : Ed d) ε)ᶜ, (φ x - φ (x - u)) / ‖u‖ ^ ((d : ℝ) + α) := by
  unfold fracOpTrunc
  rw [← integral_indicator measurableSet_ball.compl, ← integral_indicator measurableSet_ball.compl,
    ← integral_sub_left_eq_self (indicator (ball x ε)ᶜ (fun y : Ed d => (φ x - φ y) / ‖x - y‖ ^ ((d : ℝ) + α))) volume x]
  refine integral_congr_ae (ae_of_all _ fun u => ?_); dsimp only
  have hmem : x - u ∈ (ball x ε)ᶜ ↔ u ∈ (ball (0 : Ed d) ε)ᶜ := by simp [mem_ball, dist_eq_norm]
  by_cases hu : u ∈ (ball (0 : Ed d) ε)ᶜ
  · simp [indicator_of_mem hu, indicator_of_mem (hmem.mpr hu), sub_sub_cancel]
  · simp [indicator_of_notMem hu, indicator_of_notMem (mt hmem.mp hu)]

private lemma fracOp_bdd_norm_integral {d : ℕ} (hd : 2 ≤ d) {α M : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {φ : Ed d → ℝ} (hM : ∀ y, |φ y| ≤ M) {L : ℝ≥0} (hL : LipschitzWith L φ) (x : Ed d) :
    ∫ u : Ed d, ‖(φ x - φ (x - u)) / ‖u‖ ^ ((d : ℝ) + α)‖ ≤
      (L : ℝ) * (∫ u in ball (0 : Ed d) 1, ‖u‖ ^ (-((d : ℝ) + α - 1))) +
        2 * M * (∫ u in (ball (0 : Ed d) 1)ᶜ, ‖u‖ ^ (-((d : ℝ) + α))) := by
  have hint := (fracOp_integrable_sub hd hα0 hα1 ⟨M, hM⟩ ⟨L, hL⟩ x).norm
  rw [← setIntegral_univ, ← union_compl_self (ball (0 : Ed d) 1),
    setIntegral_union disjoint_compl_right measurableSet_ball.compl hint.integrableOn hint.integrableOn]
  refine add_le_add ?_ ?_
  · rw [← integral_const_mul]
    exact setIntegral_mono_on hint.integrableOn
      ((integrableOn_norm_rpow_ball (d := d) (p := (d : ℝ) + α - 1) (by linarith) zero_lt_one).const_mul _)
      measurableSet_ball fun u _ => fracOp_integrand_bound_ball hL x u
  · rw [← integral_const_mul]
    exact setIntegral_mono_on hint.integrableOn
      ((integrableOn_norm_rpow_compl_ball (d := d) (q := (d : ℝ) + α) (by linarith) zero_lt_one).const_mul _)
      measurableSet_ball.compl fun u hu =>
        fracOp_integrand_bound_compl hM x (lt_of_lt_of_le zero_lt_one (by simpa [mem_ball, dist_zero_right] using hu))

lemma fracOp_abs_le {d : ℕ} (hd : 2 ≤ d) {α M : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {φ : Ed d → ℝ} (hM : ∀ y, |φ y| ≤ M) {L : ℝ≥0} (hL : LipschitzWith L φ) (x : Ed d) :
    |fracOp d α φ x| ≤
      (L : ℝ) * (∫ u in ball (0 : Ed d) 1, ‖u‖ ^ (-((d : ℝ) + α - 1))) +
        2 * M * (∫ u in (ball (0 : Ed d) 1)ᶜ, ‖u‖ ^ (-((d : ℝ) + α))) := by
  rw [fracOp_eq_sub, ← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans (fracOp_bdd_norm_integral hd hα0 hα1 hM hL x)

private lemma fracOpTrunc_abs_le {d : ℕ} (hd : 2 ≤ d) {α M : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {φ : Ed d → ℝ} (hM : ∀ y, |φ y| ≤ M) {L : ℝ≥0} (hL : LipschitzWith L φ) (ε : ℝ) (x : Ed d) :
    |fracOpTrunc d α ε φ x| ≤
      (L : ℝ) * (∫ u in ball (0 : Ed d) 1, ‖u‖ ^ (-((d : ℝ) + α - 1))) +
        2 * M * (∫ u in (ball (0 : Ed d) 1)ᶜ, ‖u‖ ^ (-((d : ℝ) + α))) := by
  rw [fracOpTrunc_eq_sub, ← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans
    ((setIntegral_le_integral (fracOp_integrable_sub hd hα0 hα1 ⟨M, hM⟩ ⟨L, hL⟩ x).norm
      (ae_of_all _ fun _ => norm_nonneg _)).trans (fracOp_bdd_norm_integral hd hα0 hα1 hM hL x))

private lemma fracOp_far_abs_le {d : ℕ} (hd : 2 ≤ d) {α R : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hR : 0 < R) {φ : Ed d → ℝ} (hφ_c1 : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ)
    (htsupp : tsupport φ ⊆ ball (0 : Ed d) R) {x : Ed d} (hx : 2 * R ≤ ‖x‖) :
    ∫ y : Ed d, ‖(φ x - φ y) / ‖x - y‖ ^ ((d : ℝ) + α)‖ ≤
      ((2 : ℝ) ^ ((d : ℝ) + α) * ∫ y : Ed d, |φ y|) * ‖x‖ ^ (-((d : ℝ) + α)) := by
  rcases c1_compactSupport_bdd_lip hφ_c1 hφ_supp with ⟨⟨M, _, hM⟩, ⟨L, hL⟩⟩
  have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le (by positivity) hx
  have hφx : φ x = 0 := by
    by_contra hne
    have : ‖x‖ < R := by simpa [mem_ball, dist_zero_right] using htsupp (subset_tsupport φ hne)
    linarith
  have hφ_int : Integrable (fun y : Ed d => |φ y|) volume :=
    hφ_c1.continuous.abs.integrable_of_hasCompactSupport hφ_supp.abs
  have hle : ∫ y : Ed d, ‖(φ x - φ y) / ‖x - y‖ ^ ((d : ℝ) + α)‖ ≤
      ∫ y : Ed d, |φ y| * ((2 : ℝ) ^ ((d : ℝ) + α) * ‖x‖ ^ (-((d : ℝ) + α))) := by
    refine integral_mono (fracOp_integrable hd hα0 hα1 ⟨M, hM⟩ ⟨L, hL⟩ x).norm (hφ_int.mul_const _) fun y => ?_
    rw [hφx, zero_sub, neg_div, norm_neg]
    by_cases hφy : φ y = 0
    · simp [hφy]
    · have hy_lt : ‖y‖ < R := by simpa [mem_ball, dist_zero_right] using htsupp (subset_tsupport φ hφy)
      have hxy_ge : ‖x‖ / 2 ≤ ‖x - y‖ := by linarith [norm_sub_norm_le x y]
      have hxy_pos : 0 < ‖x - y‖ := lt_of_lt_of_le (half_pos hx_pos) hxy_ge
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hxy_pos _), div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [← Real.rpow_neg hxy_pos.le]
      calc ‖x - y‖ ^ (-((d : ℝ) + α)) ≤ (‖x‖ / 2) ^ (-((d : ℝ) + α)) :=
            Real.rpow_le_rpow_of_nonpos (half_pos hx_pos) hxy_ge (by linarith)
        _ = (2 : ℝ) ^ ((d : ℝ) + α) * ‖x‖ ^ (-((d : ℝ) + α)) := by
            rw [div_eq_mul_inv, Real.mul_rpow hx_pos.le (by norm_num),
              Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
              Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv, mul_comm]
  calc ∫ y : Ed d, ‖(φ x - φ y) / ‖x - y‖ ^ ((d : ℝ) + α)‖
      ≤ (∫ y : Ed d, |φ y|) * ((2 : ℝ) ^ ((d : ℝ) + α) * ‖x‖ ^ (-((d : ℝ) + α))) :=
        hle.trans_eq (integral_mul_const _ _)
    _ = ((2 : ℝ) ^ ((d : ℝ) + α) * ∫ y : Ed d, |φ y|) * ‖x‖ ^ (-((d : ℝ) + α)) := by ring

private lemma fracOp_aestronglyMeasurable {d : ℕ} {α : ℝ} {f : Ed d → ℝ} (hf : Continuous f) :
    AEStronglyMeasurable (fracOp d α f) volume := by
  rw [show fracOp d α f = fun x => ∫ u : Ed d, (f x - f (x - u)) / ‖u‖ ^ ((d : ℝ) + α) from funext (fracOp_eq_sub d α f)]
  exact (((hf.comp continuous_fst).sub (hf.comp (continuous_fst.sub continuous_snd))).measurable.div
    ((continuous_norm.comp continuous_snd).measurable.pow_const _)).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable

private lemma fracOpTrunc_aestronglyMeasurable {d : ℕ} {α ε : ℝ} {f : Ed d → ℝ} (hf : Continuous f) :
    AEStronglyMeasurable (fracOpTrunc d α ε f) volume := by
  rw [show fracOpTrunc d α ε f = fun x => ∫ u in (ball (0 : Ed d) ε)ᶜ, (f x - f (x - u)) / ‖u‖ ^ ((d : ℝ) + α)
    from funext (fracOpTrunc_eq_sub d α ε f)]
  exact (((hf.comp continuous_fst).sub (hf.comp (continuous_fst.sub continuous_snd))).measurable.div
    ((continuous_norm.comp continuous_snd).measurable.pow_const _)).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable

lemma fracOp_integrable_of_c1_compact {d : ℕ} (hd : 2 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {φ : Ed d → ℝ} (hφ_c1 : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ) :
    Integrable (fracOp d α φ) volume := by
  rcases c1_compactSupport_bdd_lip hφ_c1 hφ_supp with ⟨⟨M, _, hM⟩, ⟨L, hL⟩⟩
  rcases hφ_supp.isBounded.subset_ball (0 : Ed d) with ⟨R₀, hR₀⟩
  let R := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have htsupp : tsupport φ ⊆ ball (0 : Ed d) R := hR₀.trans (ball_subset_ball (le_max_left _ _))
  have hmeas := fracOp_aestronglyMeasurable (α := α) hφ_c1.continuous
  let Cn := (L : ℝ) * (∫ u in ball (0 : Ed d) 1, ‖u‖ ^ (-((d : ℝ) + α - 1))) +
    2 * M * (∫ u in (ball (0 : Ed d) 1)ᶜ, ‖u‖ ^ (-((d : ℝ) + α)))
  let Cf := (2 : ℝ) ^ ((d : ℝ) + α) * ∫ y : Ed d, |φ y|
  rw [← integrableOn_univ, ← union_compl_self (ball (0 : Ed d) (2 * R))]
  refine IntegrableOn.union
    ((integrableOn_const (hs := measure_ball_lt_top.ne) (C := Cn)).mono' hmeas.restrict
      (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (fracOp_abs_le hd hα0 hα1 hM hL x))) ?_
  refine ((integrableOn_norm_rpow_compl_ball (d := d) (q := (d : ℝ) + α) (by linarith)
      (by positivity : 0 < 2 * R)).const_mul Cf).mono' hmeas.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_ball.compl] with x hx
  exact (norm_integral_le_integral_norm _).trans
    (fracOp_far_abs_le hd hα0 hα1 hR_pos hφ_c1 hφ_supp htsupp (by simpa [mem_ball, dist_zero_right] using hx))

private lemma fracOpTrunc_tendsto_pointwise {d : ℕ} (hd : 2 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {f : Ed d → ℝ} (hfb : ∃ M, ∀ y, |f y| ≤ M) (hfl : ∃ L : ℝ≥0, LipschitzWith L f) (x : Ed d) :
    Tendsto (fun n : ℕ => fracOpTrunc d α (1 / ((n : ℝ) + 1)) f x) atTop (nhds (fracOp d α f x)) := by
  have hint := fracOp_integrable hd hα0 hα1 hfb hfl x
  simp_rw [show ∀ n : ℕ, fracOpTrunc d α (1 / ((n : ℝ) + 1)) f x =
      ∫ y : Ed d, indicator (ball x (1 / ((n : ℝ) + 1)))ᶜ (fun y => (f x - f y) / ‖x - y‖ ^ ((d : ℝ) + α)) y
    from fun _ => (integral_indicator measurableSet_ball.compl).symm]
  refine tendsto_integral_of_dominated_convergence (fun y => ‖(f x - f y) / ‖x - y‖ ^ ((d : ℝ) + α)‖)
    (fun _ => hint.aestronglyMeasurable.indicator measurableSet_ball.compl) hint.norm
    (fun n => ae_of_all _ fun y => by
      by_cases hy : y ∈ (ball x (1 / ((n : ℝ) + 1)))ᶜ
      · rw [indicator_of_mem hy]
      · rw [indicator_of_notMem hy, norm_zero]; exact norm_nonneg _) ?_
  have hne : ∀ᵐ y ∂(volume : Measure (Ed d)), y ≠ x := by
    rw [ae_iff, show {y : Ed d | ¬ y ≠ x} = {x} by ext y; simp]
    exact volume_singleton_ed (by omega) x
  filter_upwards [hne] with y hy
  have hev : ∀ᶠ n : ℕ in atTop, y ∈ (ball x (1 / ((n : ℝ) + 1)))ᶜ := by
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (Iio_mem_nhds (dist_pos.mpr hy))] with n hn
    simp only [mem_compl_iff, mem_ball, not_lt]; exact hn.le
  exact tendsto_const_nhds.congr' (hev.mono fun n hn => (indicator_of_mem hn _).symm)

private lemma fracOpTrunc_mul_tendsto {d : ℕ} (hd : 2 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {g φ : Ed d → ℝ} {Mg : ℝ} (hg_cont : Continuous g) (hMg : ∀ y, |g y| ≤ Mg)
    (hφ_c1 : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ) :
    Tendsto (fun n : ℕ => ∫ x : Ed d, g x * fracOpTrunc d α (1 / ((n : ℝ) + 1)) φ x)
      atTop (nhds (∫ x : Ed d, g x * fracOp d α φ x)) := by
  rcases c1_compactSupport_bdd_lip hφ_c1 hφ_supp with ⟨⟨Mφ, _, hMφ⟩, ⟨Lφ, hLφ⟩⟩
  have hMg0 : 0 ≤ Mg := le_trans (abs_nonneg (g 0)) (hMg 0)
  rcases hφ_supp.isBounded.subset_ball (0 : Ed d) with ⟨R₀, hR₀⟩
  let R := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have htsupp : tsupport φ ⊆ ball (0 : Ed d) R := hR₀.trans (ball_subset_ball (le_max_left _ _))
  let Cn := (Lφ : ℝ) * (∫ u in ball (0 : Ed d) 1, ‖u‖ ^ (-((d : ℝ) + α - 1))) +
    2 * Mφ * (∫ u in (ball (0 : Ed d) 1)ᶜ, ‖u‖ ^ (-((d : ℝ) + α)))
  let Cf := (2 : ℝ) ^ ((d : ℝ) + α) * ∫ y : Ed d, |φ y|
  let boundL : Ed d → ℝ := fun x => if ‖x‖ < 2 * R then Mg * Cn else Mg * Cf * ‖x‖ ^ (-((d : ℝ) + α))
  have hboundL : Integrable boundL volume := by
    rw [← integrableOn_univ, ← union_compl_self (ball (0 : Ed d) (2 * R))]
    refine IntegrableOn.union
      ((integrableOn_const (hs := measure_ball_lt_top.ne) (C := Mg * Cn)).congr ?_)
      (((integrableOn_norm_rpow_compl_ball (d := d) (q := (d : ℝ) + α) (by linarith)
        (by positivity : 0 < 2 * R)).const_mul (Mg * Cf)).congr ?_)
    · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      simp [boundL, (by simpa [mem_ball, dist_zero_right] using hx : ‖x‖ < 2 * R)]
    · filter_upwards [ae_restrict_mem measurableSet_ball.compl] with x hx
      simp [boundL, (by simpa [mem_ball, dist_zero_right] using hx : ¬ ‖x‖ < 2 * R)]
  refine tendsto_integral_of_dominated_convergence boundL
    (fun _ => hg_cont.aestronglyMeasurable.mul (fracOpTrunc_aestronglyMeasurable hφ_c1.continuous))
    hboundL (fun n => ae_of_all _ fun x => ?_)
    (ae_of_all _ fun x => tendsto_const_nhds.mul (fracOpTrunc_tendsto_pointwise hd hα0 hα1 ⟨Mφ, hMφ⟩ ⟨Lφ, hLφ⟩ x))
  rw [norm_mul, Real.norm_eq_abs (g x), Real.norm_eq_abs]
  by_cases hlt : ‖x‖ < 2 * R
  · simp only [boundL, hlt, ite_true]
    exact mul_le_mul (hMg x) (fracOpTrunc_abs_le hd hα0 hα1 hMφ hLφ _ x) (abs_nonneg _) hMg0
  · simp only [boundL, hlt, ite_false]
    have hT : |fracOpTrunc d α (1 / ((n : ℝ) + 1)) φ x| ≤ Cf * ‖x‖ ^ (-((d : ℝ) + α)) := by
      rw [← Real.norm_eq_abs]
      exact (norm_integral_le_integral_norm _).trans
        ((setIntegral_le_integral (fracOp_integrable hd hα0 hα1 ⟨Mφ, hMφ⟩ ⟨Lφ, hLφ⟩ x).norm
          (ae_of_all _ fun _ => norm_nonneg _)).trans
          (fracOp_far_abs_le hd hα0 hα1 hR_pos hφ_c1 hφ_supp htsupp (not_lt.mp hlt)))
    calc |g x| * |fracOpTrunc d α (1 / ((n : ℝ) + 1)) φ x|
        ≤ Mg * (Cf * ‖x‖ ^ (-((d : ℝ) + α))) := mul_le_mul (hMg x) hT (abs_nonneg _) hMg0
      _ = Mg * Cf * ‖x‖ ^ (-((d : ℝ) + α)) := by ring

private lemma fracOpTrunc_symm_and_dirichlet {d : ℕ} {α ε Mg : ℝ} (hα0 : 0 < α) (hε : 0 < ε)
    {g φ : Ed d → ℝ} (hg_cont : Continuous g) (hMg : ∀ y, |g y| ≤ Mg)
    (hφ_cont : Continuous φ) (hφ_int : Integrable (fun x => |φ x|) volume) :
    (∫ x : Ed d, g x * fracOpTrunc d α ε φ x = ∫ x : Ed d, fracOpTrunc d α ε g x * φ x) ∧
    (∫ x : Ed d, g x * fracOpTrunc d α ε φ x =
      (1 / 2 : ℝ) * ∫ p : Ed d × Ed d, indicator {q : Ed d × Ed d | ε ≤ ‖q.1 - q.2‖}
        (fun q => (g q.1 - g q.2) * (φ q.1 - φ q.2) / ‖q.1 - q.2‖ ^ ((d : ℝ) + α)) p ∂(volume.prod volume)) := by
  let S : Set (Ed d × Ed d) := {p | ε ≤ ‖p.1 - p.2‖}
  have hS : MeasurableSet S := (isClosed_le continuous_const (continuous_fst.sub continuous_snd).norm).measurableSet
  let kε : Ed d → ℝ := indicator (ball (0 : Ed d) ε)ᶜ (fun u => ‖u‖ ^ (-((d : ℝ) + α)))
  have hkε : Integrable kε volume :=
    (integrableOn_norm_rpow_compl_ball (d := d) (q := (d : ℝ) + α) (by linarith) hε).integrable_indicator
      measurableSet_ball.compl
  let f₁ : Ed d × Ed d → ℝ := indicator S (fun p => g p.1 * φ p.2 / ‖p.1 - p.2‖ ^ ((d : ℝ) + α))
  let f₂ : Ed d × Ed d → ℝ := indicator S (fun p => g p.1 * φ p.1 / ‖p.1 - p.2‖ ^ ((d : ℝ) + α))
  let f₃ : Ed d × Ed d → ℝ := indicator S (fun p => g p.2 * φ p.1 / ‖p.1 - p.2‖ ^ ((d : ℝ) + α))
  let f₄ : Ed d × Ed d → ℝ := indicator S (fun p => g p.2 * φ p.2 / ‖p.1 - p.2‖ ^ ((d : ℝ) + α))
  have hswap_int : ∀ (u v : Ed d × Ed d → ℝ), Integrable u (volume.prod volume) →
      (∀ p, u (p.2, p.1) = v p) → Integrable v (volume.prod volume) ∧
        ∫ p, u p ∂(volume.prod volume) = ∫ p, v p ∂(volume.prod volume) := by
    intro u v hu huv
    have hv : Integrable v (volume.prod volume) := hu.swap.congr (ae_of_all _ huv)
    refine ⟨hv, ?_⟩
    rw [integral_prod_symm _ hu, integral_prod _ hv]
    exact integral_congr_ae (ae_of_all _ fun y => integral_congr_ae (ae_of_all _ fun x => huv (y, x)))
  have h3 : Integrable f₃ (volume.prod volume) := by
    refine (integrable_prod_mul_sub (hφ_int.const_mul Mg) hkε).mono'
      (((((hg_cont.comp continuous_snd).mul (hφ_cont.comp continuous_fst)).measurable.div
        (((continuous_fst.sub continuous_snd).norm).measurable.pow_const _)).indicator hS).aestronglyMeasurable)
      (ae_of_all _ fun p => ?_)
    dsimp only [f₃, kε]
    by_cases hp : p ∈ S
    · have hm : p.1 - p.2 ∈ (ball (0 : Ed d) ε)ᶜ := by simpa [S, mem_ball, dist_zero_right] using hp
      have hpos : 0 < ‖p.1 - p.2‖ := lt_of_lt_of_le hε hp
      rw [indicator_of_mem hp, indicator_of_mem hm, Real.norm_eq_abs, abs_div, abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos hpos _), div_eq_mul_inv, ← Real.rpow_neg hpos.le]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hMg p.2) (abs_nonneg _)) (Real.rpow_nonneg hpos.le _)
    · have hm : p.1 - p.2 ∉ (ball (0 : Ed d) ε)ᶜ := by simpa [S, mem_ball, dist_zero_right] using hp
      simp [indicator_of_notMem hp, indicator_of_notMem hm]
  have h2 : Integrable f₂ (volume.prod volume) := by
    refine (integrable_prod_mul_sub (hφ_int.const_mul Mg) hkε).mono'
      (((((hg_cont.comp continuous_fst).mul (hφ_cont.comp continuous_fst)).measurable.div
        (((continuous_fst.sub continuous_snd).norm).measurable.pow_const _)).indicator hS).aestronglyMeasurable)
      (ae_of_all _ fun p => ?_)
    dsimp only [f₂, kε]
    by_cases hp : p ∈ S
    · have hm : p.1 - p.2 ∈ (ball (0 : Ed d) ε)ᶜ := by simpa [S, mem_ball, dist_zero_right] using hp
      have hpos : 0 < ‖p.1 - p.2‖ := lt_of_lt_of_le hε hp
      rw [indicator_of_mem hp, indicator_of_mem hm, Real.norm_eq_abs, abs_div, abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos hpos _), div_eq_mul_inv, ← Real.rpow_neg hpos.le]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hMg p.1) (abs_nonneg _)) (Real.rpow_nonneg hpos.le _)
    · have hm : p.1 - p.2 ∉ (ball (0 : Ed d) ε)ᶜ := by simpa [S, mem_ball, dist_zero_right] using hp
      simp [indicator_of_notMem hp, indicator_of_notMem hm]
  have h31 := hswap_int f₃ f₁ h3 fun p => by
    dsimp only [f₃, f₁]
    have hm : (p.2, p.1) ∈ S ↔ p ∈ S := by simp [S, norm_sub_rev]
    by_cases hp : p ∈ S
    · rw [indicator_of_mem hp, indicator_of_mem (hm.mpr hp)]; simp [norm_sub_rev]
    · rw [indicator_of_notMem hp, indicator_of_notMem (mt hm.mp hp)]
  have h24 := hswap_int f₂ f₄ h2 fun p => by
    dsimp only [f₂, f₄]
    have hm : (p.2, p.1) ∈ S ↔ p ∈ S := by simp [S, norm_sub_rev]
    by_cases hp : p ∈ S
    · rw [indicator_of_mem hp, indicator_of_mem (hm.mpr hp)]; simp [norm_sub_rev]
    · rw [indicator_of_notMem hp, indicator_of_notMem (mt hm.mp hp)]
  have hL : ∫ x : Ed d, g x * fracOpTrunc d α ε φ x =
      (∫ p, f₂ p ∂(volume.prod volume)) - ∫ p, f₁ p ∂(volume.prod volume) := by
    rw [← integral_sub h2 h31.1, integral_prod (fun p => f₂ p - f₁ p) (h2.sub h31.1)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_); dsimp only [fracOpTrunc]
    rw [← integral_const_mul, ← integral_indicator measurableSet_ball.compl]
    refine integral_congr_ae (ae_of_all _ fun y => ?_); dsimp only [f₁, f₂]
    have hm : y ∈ (ball x ε)ᶜ ↔ (x, y) ∈ S := by simp [S, mem_ball, dist_eq_norm, norm_sub_rev]
    by_cases hy : (x, y) ∈ S
    · rw [indicator_of_mem hy, indicator_of_mem hy, indicator_of_mem (hm.mpr hy)]; ring
    · rw [indicator_of_notMem hy, indicator_of_notMem hy, indicator_of_notMem (mt hm.mp hy), sub_self]
  have hR : ∫ x : Ed d, fracOpTrunc d α ε g x * φ x =
      (∫ p, f₂ p ∂(volume.prod volume)) - ∫ p, f₃ p ∂(volume.prod volume) := by
    rw [← integral_sub h2 h3, integral_prod (fun p => f₂ p - f₃ p) (h2.sub h3)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_); dsimp only [fracOpTrunc]
    rw [← integral_mul_const, ← integral_indicator measurableSet_ball.compl]
    refine integral_congr_ae (ae_of_all _ fun y => ?_); dsimp only [f₂, f₃]
    have hm : y ∈ (ball x ε)ᶜ ↔ (x, y) ∈ S := by simp [S, mem_ball, dist_eq_norm, norm_sub_rev]
    by_cases hy : (x, y) ∈ S
    · rw [indicator_of_mem hy, indicator_of_mem hy, indicator_of_mem (hm.mpr hy)]; ring
    · rw [indicator_of_notMem hy, indicator_of_notMem hy, indicator_of_notMem (mt hm.mp hy), sub_self]
  refine ⟨by rw [hL, hR, h31.2], ?_⟩
  have hsum : ∫ p : Ed d × Ed d, ((f₂ p - f₁ p) + (f₄ p - f₃ p)) ∂(volume.prod volume) =
      ∫ p : Ed d × Ed d, indicator S (fun q => (g q.1 - g q.2) * (φ q.1 - φ q.2) / ‖q.1 - q.2‖ ^ ((d : ℝ) + α)) p
        ∂(volume.prod volume) := by
    refine integral_congr_ae (ae_of_all _ fun p => ?_); dsimp only [f₁, f₂, f₃, f₄]
    by_cases hp : p ∈ S
    · rw [indicator_of_mem hp, indicator_of_mem hp, indicator_of_mem hp, indicator_of_mem hp, indicator_of_mem hp]; ring
    · simp [indicator_of_notMem hp]
  have hadd := integral_add (h2.sub h31.1) (h24.1.sub h3)
  simp only [Pi.sub_apply] at hadd
  rw [hadd, integral_sub h2 h31.1, integral_sub h24.1 h3] at hsum
  linarith [hL, h31.2, h24.2, hsum]

theorem fracOp_symm {d : ℕ} (hd : 2 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {g φ : Ed d → ℝ}
    (hg_bdd : ∃ Mg, ∀ y, |g y| ≤ Mg) (hg_lip : ∃ Lg : ℝ≥0, LipschitzWith Lg g)
    (hφ_c1 : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ) :
    Integrable (fun x => g x * fracOp d α φ x) volume ∧
    Integrable (fun x => fracOp d α g x * φ x) volume ∧
    ∫ x : Ed d, g x * fracOp d α φ x = ∫ x : Ed d, fracOp d α g x * φ x := by
  rcases hg_bdd with ⟨Mg, hMg⟩; rcases hg_lip with ⟨Lg, hLg⟩
  have hLφ := fracOp_integrable_of_c1_compact hd hα0 hα1 hφ_c1 hφ_supp
  have hφ_int : Integrable (fun x : Ed d => |φ x|) volume :=
    hφ_c1.continuous.abs.integrable_of_hasCompactSupport hφ_supp.abs
  let Cg := (Lg : ℝ) * (∫ u in ball (0 : Ed d) 1, ‖u‖ ^ (-((d : ℝ) + α - 1))) +
    2 * Mg * (∫ u in (ball (0 : Ed d) 1)ᶜ, ‖u‖ ^ (-((d : ℝ) + α)))
  refine ⟨(hLφ.norm.const_mul Mg).mono' (hLg.continuous.aestronglyMeasurable.mul hLφ.aestronglyMeasurable)
      (ae_of_all _ fun x => by rw [norm_mul, Real.norm_eq_abs (g x)]; exact mul_le_mul_of_nonneg_right (hMg x) (norm_nonneg _)),
    (hφ_int.const_mul Cg).mono' ((fracOp_aestronglyMeasurable hLg.continuous).mul hφ_c1.continuous.aestronglyMeasurable)
      (ae_of_all _ fun x => by rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
                               exact mul_le_mul_of_nonneg_right (fracOp_abs_le hd hα0 hα1 hMg hLg x) (abs_nonneg _)), ?_⟩
  have hlhs := fracOpTrunc_mul_tendsto hd hα0 hα1 hLg.continuous hMg hφ_c1 hφ_supp
  have hrhs : Tendsto (fun n : ℕ => ∫ x : Ed d, fracOpTrunc d α (1 / ((n : ℝ) + 1)) g x * φ x)
      atTop (nhds (∫ x : Ed d, fracOp d α g x * φ x)) :=
    tendsto_integral_of_dominated_convergence (fun x => Cg * |φ x|)
      (fun _ => (fracOpTrunc_aestronglyMeasurable hLg.continuous).mul hφ_c1.continuous.aestronglyMeasurable)
      (hφ_int.const_mul Cg)
      (fun _ => ae_of_all _ fun x => by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (fracOpTrunc_abs_le hd hα0 hα1 hMg hLg _ x) (abs_nonneg _))
      (ae_of_all _ fun x => (fracOpTrunc_tendsto_pointwise hd hα0 hα1 ⟨Mg, hMg⟩ ⟨Lg, hLg⟩ x).mul tendsto_const_nhds)
  rw [show (fun n : ℕ => ∫ x : Ed d, g x * fracOpTrunc d α (1 / ((n : ℝ) + 1)) φ x) =
      fun n : ℕ => ∫ x : Ed d, fracOpTrunc d α (1 / ((n : ℝ) + 1)) g x * φ x from
    funext fun n => (fracOpTrunc_symm_and_dirichlet hα0 (by positivity) hLg.continuous hMg hφ_c1.continuous hφ_int).1] at hlhs
  exact tendsto_nhds_unique hlhs hrhs

theorem fracOp_integral_zero {d : ℕ} (hd : 2 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {φ : Ed d → ℝ} (hφ_c1 : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ) :
    Integrable (fracOp d α φ) volume ∧ ∫ x : Ed d, fracOp d α φ x = 0 := by
  refine ⟨fracOp_integrable_of_c1_compact hd hα0 hα1 hφ_c1 hφ_supp, ?_⟩
  have hsym := (fracOp_symm hd hα0 hα1 (g := fun _ : Ed d => (1 : ℝ))
    ⟨1, fun _ => by norm_num⟩ ⟨0, LipschitzWith.const 1⟩ hφ_c1 hφ_supp).2.2
  simpa [show ∀ x : Ed d, fracOp d α (fun _ => (1 : ℝ)) x = 0 from fun _ => by simp [fracOp]] using hsym

theorem fracOp_dirichlet_form {d : ℕ} (hd : 2 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {g φ : Ed d → ℝ}
    (hg_bdd : ∃ Mg, ∀ y, |g y| ≤ Mg) (hg_lip : ∃ Lg : ℝ≥0, LipschitzWith Lg g)
    (hφ_c1 : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ) :
    Integrable (fun p : Ed d × Ed d =>
      (g p.1 - g p.2) * (φ p.1 - φ p.2) / ‖p.1 - p.2‖ ^ ((d : ℝ) + α)) (volume.prod volume) ∧
    ∫ x : Ed d, g x * fracOp d α φ x =
      (1 / 2 : ℝ) * ∫ p : Ed d × Ed d,
        (g p.1 - g p.2) * (φ p.1 - φ p.2) / ‖p.1 - p.2‖ ^ ((d : ℝ) + α) := by
  rcases hg_bdd with ⟨Mg, hMg⟩; rcases hg_lip with ⟨Lg, hLg⟩
  rcases c1_compactSupport_bdd_lip hφ_c1 hφ_supp with ⟨⟨Mφ, _, hMφ⟩, ⟨Lφ, hLφ⟩⟩
  have hMg0 : 0 ≤ Mg := le_trans (abs_nonneg (g 0)) (hMg 0)
  rcases hφ_supp.isBounded.subset_ball (0 : Ed d) with ⟨R₀, hR₀⟩
  let R := max R₀ 1
  have htsupp : tsupport φ ⊆ ball (0 : Ed d) R := hR₀.trans (ball_subset_ball (le_max_left _ _))
  let D : Ed d × Ed d → ℝ := fun p => (g p.1 - g p.2) * (φ p.1 - φ p.2) / ‖p.1 - p.2‖ ^ ((d : ℝ) + α)
  have hD_meas : AEStronglyMeasurable D (volume.prod volume) :=
    ((((hLg.continuous.comp continuous_fst).sub (hLg.continuous.comp continuous_snd)).mul
      ((hφ_c1.continuous.comp continuous_fst).sub (hφ_c1.continuous.comp continuous_snd))).measurable.div
      (((continuous_fst.sub continuous_snd).norm).measurable.pow_const ((d : ℝ) + α))).aestronglyMeasurable
  let w : Ed d → ℝ := fun u =>
    if ‖u‖ < 1 then (Lg : ℝ) * (Lφ : ℝ) * ‖u‖ ^ (-((d : ℝ) + α - 2)) else 4 * Mg * Mφ * ‖u‖ ^ (-((d : ℝ) + α))
  have hw_int : Integrable w volume := by
    rw [← integrableOn_univ, ← union_compl_self (ball (0 : Ed d) 1)]
    refine IntegrableOn.union
      (((integrableOn_norm_rpow_ball (d := d) (p := (d : ℝ) + α - 2) (by linarith) zero_lt_one).const_mul ((Lg : ℝ) * (Lφ : ℝ))).congr ?_)
      (((integrableOn_norm_rpow_compl_ball (d := d) (q := (d : ℝ) + α) (by linarith) zero_lt_one).const_mul (4 * Mg * Mφ)).congr ?_)
    · filter_upwards [ae_restrict_mem measurableSet_ball] with u hu
      simp [w, (by simpa [mem_ball, dist_zero_right] using hu : ‖u‖ < 1)]
    · filter_upwards [ae_restrict_mem measurableSet_ball.compl] with u hu
      simp [w, (by simpa [mem_ball, dist_zero_right] using hu : ¬ ‖u‖ < 1)]
  have hw_nn : ∀ u, 0 ≤ w u := fun u => by
    dsimp only [w]; split_ifs
    · exact mul_nonneg (mul_nonneg Lg.coe_nonneg Lφ.coe_nonneg) (Real.rpow_nonneg (norm_nonneg _) _)
    · exact mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) _)
  have hind_int : Integrable (indicator (ball (0 : Ed d) R) (fun _ : Ed d => (1 : ℝ))) volume :=
    (integrableOn_const (hs := measure_ball_lt_top.ne) (C := (1 : ℝ))).integrable_indicator measurableSet_ball
  have hB1 := integrable_prod_mul_sub hind_int hw_int
  have hB2 : Integrable (fun p : Ed d × Ed d => indicator (ball (0 : Ed d) R) (fun _ => (1 : ℝ)) p.2 * w (p.1 - p.2))
      (volume.prod volume) := hB1.swap.congr (ae_of_all _ fun p => by
    dsimp only [Function.comp_apply, Prod.swap]; congr 1; simp [w, norm_sub_rev])
  have hD_int : Integrable D (volume.prod volume) := by
    refine (hB1.add hB2).mono' hD_meas (ae_of_all _ fun p => ?_)
    rw [Pi.add_apply, ← add_mul]
    by_cases hmem : p.1 ∈ ball (0 : Ed d) R ∨ p.2 ∈ ball (0 : Ed d) R
    · have hind_ge : 1 ≤ indicator (ball (0 : Ed d) R) (fun _ => (1 : ℝ)) p.1 +
          indicator (ball (0 : Ed d) R) (fun _ => (1 : ℝ)) p.2 := by
        rcases hmem with h1 | h2
        · rw [indicator_of_mem h1]; linarith [indicator_nonneg (s := ball (0 : Ed d) R) (f := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) p.2]
        · rw [indicator_of_mem h2]; linarith [indicator_nonneg (s := ball (0 : Ed d) R) (f := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) p.1]
      refine le_trans ?_ (le_mul_of_one_le_left (hw_nn _) hind_ge)
      dsimp only [D, w]; split_ifs with hlt
      · rcases eq_or_lt_of_le (norm_nonneg (p.1 - p.2)) with h0 | hpos
        · rw [sub_eq_zero.mp (norm_eq_zero.mp h0.symm), sub_self, zero_mul, zero_div, norm_zero]
          exact mul_nonneg (mul_nonneg Lg.coe_nonneg Lφ.coe_nonneg) (Real.rpow_nonneg (norm_nonneg _) _)
        · rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hpos _)]
          have h1 : |g p.1 - g p.2| ≤ (Lg : ℝ) * ‖p.1 - p.2‖ := by simpa [Real.dist_eq, dist_eq_norm] using hLg.dist_le_mul p.1 p.2
          have h2 : |φ p.1 - φ p.2| ≤ (Lφ : ℝ) * ‖p.1 - p.2‖ := by simpa [Real.dist_eq, dist_eq_norm] using hLφ.dist_le_mul p.1 p.2
          calc |g p.1 - g p.2| * |φ p.1 - φ p.2| / ‖p.1 - p.2‖ ^ ((d : ℝ) + α)
              ≤ ((Lg : ℝ) * ‖p.1 - p.2‖) * ((Lφ : ℝ) * ‖p.1 - p.2‖) / ‖p.1 - p.2‖ ^ ((d : ℝ) + α) :=
                div_le_div_of_nonneg_right (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)) (Real.rpow_pos_of_pos hpos _).le
            _ = (Lg : ℝ) * (Lφ : ℝ) * (‖p.1 - p.2‖ ^ (2 : ℝ) / ‖p.1 - p.2‖ ^ ((d : ℝ) + α)) := by rw [Real.rpow_two, sq]; ring
            _ = (Lg : ℝ) * (Lφ : ℝ) * ‖p.1 - p.2‖ ^ (-((d : ℝ) + α - 2)) := by rw [← Real.rpow_sub hpos]; congr 2; ring
      · have hpos : 0 < ‖p.1 - p.2‖ := lt_of_lt_of_le zero_lt_one (not_lt.mp hlt)
        rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hpos _)]
        have h1 : |g p.1 - g p.2| ≤ 2 * Mg := by linarith [abs_sub (g p.1) (g p.2), hMg p.1, hMg p.2]
        have h2 : |φ p.1 - φ p.2| ≤ 2 * Mφ := by linarith [abs_sub (φ p.1) (φ p.2), hMφ p.1, hMφ p.2]
        calc |g p.1 - g p.2| * |φ p.1 - φ p.2| / ‖p.1 - p.2‖ ^ ((d : ℝ) + α)
            ≤ (2 * Mg) * (2 * Mφ) / ‖p.1 - p.2‖ ^ ((d : ℝ) + α) :=
              div_le_div_of_nonneg_right (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)) (Real.rpow_pos_of_pos hpos _).le
          _ = 4 * Mg * Mφ * ‖p.1 - p.2‖ ^ (-((d : ℝ) + α)) := by rw [div_eq_mul_inv, Real.rpow_neg hpos.le]; ring
    · have h1 : p.1 ∉ ball (0 : Ed d) R := fun h => hmem (Or.inl h)
      have h2 : p.2 ∉ ball (0 : Ed d) R := fun h => hmem (Or.inr h)
      have hφ1 : φ p.1 = 0 := by by_contra hne; exact h1 (htsupp (subset_tsupport φ hne))
      have hφ2 : φ p.2 = 0 := by by_contra hne; exact h2 (htsupp (subset_tsupport φ hne))
      simp [D, hφ1, hφ2, indicator_of_notMem h1, indicator_of_notMem h2]
  refine ⟨hD_int, ?_⟩
  have hφ_int : Integrable (fun x : Ed d => |φ x|) volume :=
    hφ_c1.continuous.abs.integrable_of_hasCompactSupport hφ_supp.abs
  have hlhs := fracOpTrunc_mul_tendsto hd hα0 hα1 hLg.continuous hMg hφ_c1 hφ_supp
  have hrhs : Tendsto (fun n : ℕ => (1 / 2 : ℝ) * ∫ p : Ed d × Ed d,
      indicator {q : Ed d × Ed d | 1 / ((n : ℝ) + 1) ≤ ‖q.1 - q.2‖} D p ∂(volume.prod volume))
      atTop (nhds ((1 / 2 : ℝ) * ∫ p : Ed d × Ed d, D p ∂(volume.prod volume))) := by
    refine tendsto_const_nhds.mul (tendsto_integral_of_dominated_convergence (fun p => ‖D p‖)
      (fun _ => hD_meas.indicator (isClosed_le continuous_const (continuous_fst.sub continuous_snd).norm).measurableSet)
      hD_int.norm (fun n => ae_of_all _ fun p => by
        by_cases hp : p ∈ {q : Ed d × Ed d | 1 / ((n : ℝ) + 1) ≤ ‖q.1 - q.2‖}
        · rw [indicator_of_mem hp]
        · rw [indicator_of_notMem hp, norm_zero]; exact norm_nonneg _) ?_)
    have hdiag : (volume.prod volume : Measure (Ed d × Ed d)) {p : Ed d × Ed d | p.1 = p.2} = 0 := by
      rw [Measure.prod_apply (isClosed_eq continuous_fst continuous_snd).measurableSet]
      have h0 : ∀ x : Ed d, (volume : Measure (Ed d)) (Prod.mk x ⁻¹' {p : Ed d × Ed d | p.1 = p.2}) = 0 := fun x => by
        rw [show Prod.mk x ⁻¹' {p : Ed d × Ed d | p.1 = p.2} = {x} by ext y; simp [eq_comm]]
        exact volume_singleton_ed (by omega) x
      rw [lintegral_congr h0]; simp
    have hne : ∀ᵐ p ∂(volume.prod volume : Measure (Ed d × Ed d)), p.1 ≠ p.2 := by
      rw [ae_iff]; simpa using hdiag
    filter_upwards [hne] with p hp
    have hev : ∀ᶠ n : ℕ in atTop, p ∈ {q : Ed d × Ed d | 1 / ((n : ℝ) + 1) ≤ ‖q.1 - q.2‖} := by
      filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
        (Iio_mem_nhds (norm_pos_iff.mpr (sub_ne_zero.mpr hp)))] with n hn
      exact hn.le
    exact tendsto_const_nhds.congr' (hev.mono fun n hn => (indicator_of_mem hn D).symm)
  rw [show (fun n : ℕ => ∫ x : Ed d, g x * fracOpTrunc d α (1 / ((n : ℝ) + 1)) φ x) =
      fun n : ℕ => (1 / 2 : ℝ) * ∫ p : Ed d × Ed d,
        indicator {q : Ed d × Ed d | 1 / ((n : ℝ) + 1) ≤ ‖q.1 - q.2‖} D p ∂(volume.prod volume) from
    funext fun n => (fracOpTrunc_symm_and_dirichlet hα0 (by positivity) hLg.continuous hMg hφ_c1.continuous hφ_int).2] at hlhs
  exact tendsto_nhds_unique hlhs hrhs

/-! ### Higher Derivatives, Global Bound, and Far Decay for `fracOp` -/

private noncomputable def fracOpV {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : ℝ) (F : Ed d → E) (x : Ed d) : E :=
  ∫ u : Ed d, (‖u‖ ^ ((d : ℝ) + α))⁻¹ • (F x - F (x - u))

private lemma fracOpV_real_eq {d : ℕ} {α : ℝ} (φ : Ed d → ℝ) (x : Ed d) :
    fracOp d α φ x = fracOpV α φ x := by
  rw [fracOp_eq_sub]; unfold fracOpV
  exact integral_congr_ae (ae_of_all _ fun _ => by dsimp only; rw [smul_eq_mul, div_eq_inv_mul])

private lemma fracOpV_integrand_bound {d : ℕ} {α M₀ M₁ : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Ed d → E}
    (hF : ContDiff ℝ 1 F) (hM₀ : ∀ x, ‖F x‖ ≤ M₀) (hM₁ : ∀ x, ‖fderiv ℝ F x‖ ≤ M₁)
    (R : ℝ) (x u : Ed d) :
    ‖(‖u‖ ^ ((d : ℝ) + α))⁻¹ • (F x - F (x - u))‖ ≤
      if ‖u‖ < R then M₁ * ‖u‖ ^ (-((d : ℝ) + α - 1)) else 2 * M₀ * ‖u‖ ^ (-((d : ℝ) + α)) := by
  have hM₁0 : 0 ≤ M₁ := (norm_nonneg (fderiv ℝ F 0)).trans (hM₁ 0)
  have hdiff : ∀ z ∈ (univ : Set (Ed d)), DifferentiableAt ℝ F z := fun z _ => (hF.differentiable one_ne_zero).differentiableAt
  split_ifs with hlt
  · rcases eq_or_lt_of_le (norm_nonneg u) with hu0 | hu_pos
    · rw [norm_eq_zero.mp hu0.symm]; simp only [sub_zero, sub_self, smul_zero, norm_zero]
      exact mul_nonneg hM₁0 (Real.rpow_nonneg (le_refl (0 : ℝ)) _)
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.rpow_nonneg hu_pos.le _))]
      have hlip : ‖F x - F (x - u)‖ ≤ M₁ * ‖u‖ := by
        have h := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff (fun z _ => hM₁ z) convex_univ (mem_univ (x - u)) (mem_univ x)
        simpa [sub_sub_cancel] using h
      calc (‖u‖ ^ ((d : ℝ) + α))⁻¹ * ‖F x - F (x - u)‖
          ≤ (‖u‖ ^ ((d : ℝ) + α))⁻¹ * (M₁ * ‖u‖) :=
            mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr (Real.rpow_pos_of_pos hu_pos _).le)
        _ = M₁ * (‖u‖ ^ (1 : ℝ) / ‖u‖ ^ ((d : ℝ) + α)) := by rw [Real.rpow_one, div_eq_mul_inv]; ring
        _ = M₁ * ‖u‖ ^ (-((d : ℝ) + α - 1)) := by rw [← Real.rpow_sub hu_pos]; congr 2; ring
  · rcases eq_or_lt_of_le (norm_nonneg u) with hu0 | hu_pos
    · rw [norm_eq_zero.mp hu0.symm]; simp only [sub_zero, sub_self, smul_zero, norm_zero]
      have hM₀0 : 0 ≤ M₀ := (norm_nonneg (F 0)).trans (hM₀ 0)
      exact mul_nonneg (by linarith) (Real.rpow_nonneg (le_refl (0 : ℝ)) _)
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.rpow_pos_of_pos hu_pos _).le),
        ← Real.rpow_neg hu_pos.le, mul_comm]
      have hb : ‖F x - F (x - u)‖ ≤ 2 * M₀ := by linarith [norm_sub_le (F x) (F (x - u)), hM₀ x, hM₀ (x - u)]
      exact mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hu_pos.le _)

private lemma integrable_piecewise_rpow {d : ℕ} {α A B R : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hR : 0 < R) :
    Integrable (fun u : Ed d => if ‖u‖ < R then A * ‖u‖ ^ (-((d : ℝ) + α - 1)) else B * ‖u‖ ^ (-((d : ℝ) + α))) volume := by
  rw [← integrableOn_univ, ← union_compl_self (ball (0 : Ed d) R)]
  refine IntegrableOn.union
    (((integrableOn_norm_rpow_ball (d := d) (p := (d : ℝ) + α - 1) (by linarith) hR).const_mul A).congr ?_)
    (((integrableOn_norm_rpow_compl_ball (d := d) (q := (d : ℝ) + α) (by linarith) hR).const_mul B).congr ?_)
  · filter_upwards [ae_restrict_mem measurableSet_ball] with u hu
    simp [(by simpa [mem_ball, dist_zero_right] using hu : ‖u‖ < R)]
  · filter_upwards [ae_restrict_mem measurableSet_ball.compl] with u hu
    simp [(by simpa [mem_ball, dist_zero_right] using hu : ¬ ‖u‖ < R)]

private lemma fracOpV_integrable_cont_bound {d : ℕ} {α M₀ M₁ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Ed d → E}
    (hF : ContDiff ℝ 1 F) (hM₀ : ∀ x, ‖F x‖ ≤ M₀) (hM₁ : ∀ x, ‖fderiv ℝ F x‖ ≤ M₁) :
    (∀ x, Integrable (fun u : Ed d => (‖u‖ ^ ((d : ℝ) + α))⁻¹ • (F x - F (x - u))) volume) ∧
    Continuous (fracOpV α F) ∧
    (∀ T > 0, ∀ x : Ed d, ‖fracOpV α F x‖ ≤
      M₁ * (∫ u in ball (0 : Ed d) 1, ‖u‖ ^ (-((d : ℝ) + α - 1))) * T ^ (1 - α) +
        2 * M₀ * (∫ u in (ball (0 : Ed d) 1)ᶜ, ‖u‖ ^ (-((d : ℝ) + α))) * T ^ (-α)) := by
  have hmeas : ∀ x, AEStronglyMeasurable (fun u : Ed d => (‖u‖ ^ ((d : ℝ) + α))⁻¹ • (F x - F (x - u))) volume := fun x =>
    ((continuous_norm.measurable.pow_const ((d : ℝ) + α)).inv.aestronglyMeasurable).smul
      (continuous_const.sub (hF.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  have hint : ∀ x, Integrable (fun u : Ed d => (‖u‖ ^ ((d : ℝ) + α))⁻¹ • (F x - F (x - u))) volume := fun x =>
    (integrable_piecewise_rpow (d := d) (A := M₁) (B := 2 * M₀) hα0 hα1 zero_lt_one).mono' (hmeas x)
      (ae_of_all _ fun u => fracOpV_integrand_bound hF hM₀ hM₁ 1 x u)
  refine ⟨hint, ?_, ?_⟩
  · refine continuous_of_dominated (fun x => hmeas x)
      (fun x => ae_of_all _ fun u => fracOpV_integrand_bound hF hM₀ hM₁ 1 x u)
      (integrable_piecewise_rpow hα0 hα1 zero_lt_one)
      (ae_of_all _ fun u => continuous_const.smul (hF.continuous.sub (hF.continuous.comp (continuous_id.sub continuous_const))))
  · intro T hT x
    refine (norm_integral_le_integral_norm _).trans ?_
    have hdom := integrable_piecewise_rpow (d := d) (A := M₁) (B := 2 * M₀) hα0 hα1 hT
    refine (integral_mono (hint x).norm hdom (fun u => fracOpV_integrand_bound hF hM₀ hM₁ T x u)).trans ?_
    rw [← setIntegral_univ, ← union_compl_self (ball (0 : Ed d) T),
      setIntegral_union disjoint_compl_right measurableSet_ball.compl hdom.integrableOn hdom.integrableOn]
    have h1 : ∫ u in ball (0 : Ed d) T, (if ‖u‖ < T then M₁ * ‖u‖ ^ (-((d : ℝ) + α - 1)) else 2 * M₀ * ‖u‖ ^ (-((d : ℝ) + α))) =
        M₁ * (∫ u in ball (0 : Ed d) 1, ‖u‖ ^ (-((d : ℝ) + α - 1))) * T ^ (1 - α) := by
      rw [setIntegral_congr_fun measurableSet_ball (g := fun u => M₁ * ‖u‖ ^ (-((d : ℝ) + α - 1))) fun u hu => by
            split_ifs with h
            · rfl
            · exact absurd (by simpa [mem_ball, dist_zero_right] using hu) h,
        integral_const_mul, setIntegral_norm_rpow_ball hT,
        show (d : ℝ) - ((d : ℝ) + α - 1) = 1 - α by ring]; ring
    have h2 : ∫ u in (ball (0 : Ed d) T)ᶜ, (if ‖u‖ < T then M₁ * ‖u‖ ^ (-((d : ℝ) + α - 1)) else 2 * M₀ * ‖u‖ ^ (-((d : ℝ) + α))) =
        2 * M₀ * (∫ u in (ball (0 : Ed d) 1)ᶜ, ‖u‖ ^ (-((d : ℝ) + α))) * T ^ (-α) := by
      rw [setIntegral_congr_fun measurableSet_ball.compl (g := fun u => 2 * M₀ * ‖u‖ ^ (-((d : ℝ) + α))) fun u hu => by
            split_ifs with h
            · exact absurd h (by simpa [mem_ball, dist_zero_right] using hu)
            · rfl,
        integral_const_mul, setIntegral_norm_rpow_compl_ball hT,
        show (d : ℝ) - ((d : ℝ) + α) = -α by ring]; ring
    rw [h1, h2]

private lemma completeSpace_multilinear {d j : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] :
    CompleteSpace (Ed d [×j]→L[ℝ] F) := inferInstance

private lemma fracOpV_hasFDerivAt {d : ℕ} {α M₀ M₁ M₂ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {F : Ed d → E}
    (hF : ContDiff ℝ 2 F) (hM₀ : ∀ x, ‖F x‖ ≤ M₀) (hM₁ : ∀ x, ‖fderiv ℝ F x‖ ≤ M₁)
    (hM₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ M₂) (x₀ : Ed d) :
    HasFDerivAt (fracOpV α F) (fracOpV α (fderiv ℝ F) x₀) x₀ := by
  have hF1 : ContDiff ℝ 1 F := hF.of_le (by norm_num)
  have hF2' : ContDiff ℝ (((1 : ℕ) : WithTop ℕ∞) + 1) F := by
    have h2 : ((1 : ℕ) : WithTop ℕ∞) + 1 = 2 := by norm_cast
    rwa [h2]
  have hFd1 : ContDiff ℝ 1 (fderiv ℝ F) := ((contDiff_succ_iff_fderiv (n := (1 : ℕ))).mp hF2').2.2
  have h1 := (fracOpV_integrable_cont_bound hα0 hα1 hF1 hM₀ hM₁).1
  have h2 := (fracOpV_integrable_cont_bound hα0 hα1 hFd1 hM₁ hM₂).1
  unfold fracOpV
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x u => (‖u‖ ^ ((d : ℝ) + α))⁻¹ • (F x - F (x - u)))
    (F' := fun x u => (‖u‖ ^ ((d : ℝ) + α))⁻¹ • (fderiv ℝ F x - fderiv ℝ F (x - u)))
    (s := univ) univ_mem
    (Filter.Eventually.of_forall fun x => (h1 x).aestronglyMeasurable) (h1 x₀)
    (h2 x₀).aestronglyMeasurable
    (ae_of_all _ fun u x _ => fracOpV_integrand_bound hFd1 hM₁ hM₂ 1 x u)
    (integrable_piecewise_rpow hα0 hα1 zero_lt_one)
    (ae_of_all _ fun u x _ => ?_)
  have hd1 := (hF1.differentiable one_ne_zero x).hasFDerivAt
  have hd2 := ((hF1.differentiable one_ne_zero (x - u)).hasFDerivAt).comp x ((hasFDerivAt_id x).sub_const u)
  rw [ContinuousLinearMap.comp_id] at hd2
  exact (hd1.sub hd2).const_smul _

private lemma fracOpV_contDiff_iteratedFDeriv {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∀ (k : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {F : Ed d → E}, ContDiff ℝ (k + 1 : ℕ) F →
      (∀ j ≤ k + 1, ∃ M, ∀ x : Ed d, ‖iteratedFDeriv ℝ j F x‖ ≤ M) →
      ContDiff ℝ k (fracOpV α F) ∧
      ∀ j ≤ k, ∀ x : Ed d, iteratedFDeriv ℝ j (fracOpV α F) x = fracOpV α (iteratedFDeriv ℝ j F) x := by
  intro k
  induction k with
  | zero =>
    intro E _ _ _ F hF hB
    rcases hB 0 (by omega) with ⟨M₀, hM₀⟩; rcases hB 1 (by omega) with ⟨M₁, hM₁⟩
    have hM₀' : ∀ x, ‖F x‖ ≤ M₀ := fun x => by simpa [norm_iteratedFDeriv_zero] using hM₀ x
    have hM₁' : ∀ x, ‖fderiv ℝ F x‖ ≤ M₁ := fun x => by
      simpa [norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] using hM₁ x
    have hbase := fracOpV_integrable_cont_bound hα0 hα1 (by simpa using hF) hM₀' hM₁'
    refine ⟨contDiff_zero.mpr hbase.2.1, fun j hj x => ?_⟩
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
    rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    let L := (continuousMultilinearCurryFin0 ℝ (Ed d) E).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hL : ∀ v : E, (continuousMultilinearCurryFin0 ℝ (Ed d) E).symm v = L v := fun _ => rfl
    rw [hL]; unfold fracOpV
    rw [← L.integral_comp_comm (hbase.1 x)]
    exact integral_congr_ae (ae_of_all _ fun u => by
      dsimp only; simp only [map_smul, map_sub, iteratedFDeriv_zero_eq_comp, Function.comp_apply]; rfl)
  | succ k ih =>
    intro E _ _ _ F hF hB
    rcases hB 0 (by omega) with ⟨M₀, hM₀⟩; rcases hB 1 (by omega) with ⟨M₁, hM₁⟩
    rcases hB 2 (by omega) with ⟨M₂, hM₂⟩
    have hM₀' : ∀ x, ‖F x‖ ≤ M₀ := fun x => by simpa [norm_iteratedFDeriv_zero] using hM₀ x
    have hM₁' : ∀ x, ‖fderiv ℝ F x‖ ≤ M₁ := fun x => by
      simpa [norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] using hM₁ x
    have hM₂' : ∀ x, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ M₂ := fun x => by
      have h := hM₂ x; rwa [← norm_iteratedFDeriv_fderiv (n := 1), ← norm_iteratedFDeriv_fderiv (n := 0),
        norm_iteratedFDeriv_zero] at h
    have hF2 : ContDiff ℝ 2 F := hF.of_le (by exact_mod_cast (by omega : 2 ≤ k + 1 + 1))
    have hhas : ∀ x, HasFDerivAt (fracOpV α F) (fracOpV α (fderiv ℝ F) x) x :=
      fracOpV_hasFDerivAt hα0 hα1 hF2 hM₀' hM₁' hM₂'
    have hdiff : Differentiable ℝ (fracOpV α F) := fun x => (hhas x).differentiableAt
    have hfderiv : fderiv ℝ (fracOpV α F) = fracOpV α (fderiv ℝ F) := funext fun x => (hhas x).fderiv
    have hFd : ContDiff ℝ (k + 1 : ℕ) (fderiv ℝ F) :=
      ((contDiff_succ_iff_fderiv (n := ((k + 1 : ℕ) : WithTop ℕ∞))).mp (by simpa [Nat.cast_add] using hF)).2.2
    have hBd : ∀ j ≤ k + 1, ∃ M, ∀ x : Ed d, ‖iteratedFDeriv ℝ j (fderiv ℝ F) x‖ ≤ M := fun j hj => by
      rcases hB (j + 1) (by omega) with ⟨M, hM⟩
      exact ⟨M, fun x => by rw [norm_iteratedFDeriv_fderiv]; exact hM x⟩
    rcases ih hFd hBd with ⟨hcd_d, hiter_d⟩
    have hcd : ContDiff ℝ (k + 1 : ℕ) (fracOpV α F) := by
      rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by norm_cast]
      exact contDiff_succ_iff_fderiv.mpr ⟨hdiff, fun h => by simp at h, hfderiv ▸ hcd_d⟩
    refine ⟨hcd, fun j hj x => ?_⟩
    cases j with
    | zero =>
      rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
      let L := (continuousMultilinearCurryFin0 ℝ (Ed d) E).symm.toContinuousLinearEquiv.toContinuousLinearMap
      have hL : ∀ v : E, (continuousMultilinearCurryFin0 ℝ (Ed d) E).symm v = L v := fun _ => rfl
      rw [hL]; unfold fracOpV
      rw [← L.integral_comp_comm ((fracOpV_integrable_cont_bound hα0 hα1 (hF2.of_le (by norm_num)) hM₀' hM₁').1 x)]
      exact integral_congr_ae (ae_of_all _ fun u => by
        dsimp only; simp only [map_smul, map_sub, iteratedFDeriv_zero_eq_comp, Function.comp_apply]; rfl)
    | succ j =>
      rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, hfderiv, hiter_d j (by omega) x]
      let L := (continuousMultilinearCurryRightEquiv' ℝ j (Ed d) E).symm.toContinuousLinearEquiv.toContinuousLinearMap
      have hG_cd : ContDiff ℝ 1 (iteratedFDeriv ℝ j (fderiv ℝ F)) :=
        hFd.iteratedFDeriv_right (by exact_mod_cast (by omega : 1 + j ≤ k + 1))
      rcases hBd j (by omega) with ⟨Ma, hMa⟩; rcases hBd (j + 1) (by omega) with ⟨Mb, hMb⟩
      have hMb' : ∀ y, ‖fderiv ℝ (iteratedFDeriv ℝ j (fderiv ℝ F)) y‖ ≤ Mb := fun y => by
        have h := hMb y
        rwa [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, LinearIsometryEquiv.norm_map] at h
      have hint_j := (fracOpV_integrable_cont_bound hα0 hα1 hG_cd hMa hMb').1 x
      have _ : CompleteSpace (Ed d [×j]→L[ℝ] (Ed d →L[ℝ] E)) := completeSpace_multilinear
      have hL : ∀ v, (continuousMultilinearCurryRightEquiv' ℝ j (Ed d) E).symm v = L v := fun _ => rfl
      rw [hL]; unfold fracOpV
      rw [← L.integral_comp_comm hint_j]
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      dsimp only; simp only [map_smul, map_sub, iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]; rfl

private lemma eventuallyEq_iteratedFDeriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → F} {x : E} (h : f =ᶠ[nhds x] g) :
    ∀ j : ℕ, iteratedFDeriv ℝ j f =ᶠ[nhds x] iteratedFDeriv ℝ j g := by
  intro j; induction j with
  | zero => exact h.mono fun y hy => by simp [iteratedFDeriv_zero_eq_comp, hy]
  | succ j ih => exact (ih.fderiv (𝕜 := ℝ)).mono fun y hy => by simp [iteratedFDeriv_succ_eq_comp_left, hy]

private noncomputable def rieszKern (d : ℕ) (α : ℝ) (w : Ed d) : ℝ := ‖w‖ ^ (-((d : ℝ) + α))

private lemma rieszKern_contDiffAt {d : ℕ} {α : ℝ} (hα0 : 0 < α) {w : Ed d} (hw : w ≠ 0) (n : ℕ) :
    ContDiffAt ℝ (n : ℕ) (rieszKern d α) w := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have heq : rieszKern d α = fun v : Ed d => (‖v‖ ^ 2) ^ (-((d : ℝ) + α) / 2) := funext fun v => by
    unfold rieszKern
    rcases eq_or_lt_of_le (norm_nonneg v) with h0 | hp
    · rw [← h0, sq, mul_zero, Real.zero_rpow (by linarith : -((d : ℝ) + α) ≠ 0),
        Real.zero_rpow (by linarith : -((d : ℝ) + α) / 2 ≠ 0)]
    · rw [← Real.rpow_natCast ‖v‖ 2, ← Real.rpow_mul hp.le]; congr 1; push_cast; ring
  rw [heq]
  have hsq : ContDiffAt ℝ (n : ℕ) (fun v : Ed d => ‖v‖ ^ 2) w :=
    ((contDiff_id.inner ℝ contDiff_id).of_le le_top).contDiffAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun v => (real_inner_self_eq_norm_sq v).symm)
  exact (Real.contDiffAt_rpow_const (Or.inl (sq_pos_of_pos (norm_pos_iff.mpr hw)).ne')).comp w hsq

private lemma rieszKern_iteratedFDeriv_smul {d : ℕ} {α : ℝ} (hα0 : 0 < α) :
    ∀ (j : ℕ) {r : ℝ}, 0 < r → ∀ {w : Ed d}, w ≠ 0 →
      iteratedFDeriv ℝ j (rieszKern d α) (r • w) =
        r ^ (-((d : ℝ) + α + (j : ℝ))) • iteratedFDeriv ℝ j (rieszKern d α) w := by
  intro j; induction j with
  | zero =>
    intro r hr w _
    rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply, Function.comp_apply, ← map_smul]
    congr 1; unfold rieszKern
    rw [norm_smul, Real.norm_of_nonneg hr.le, Real.mul_rpow hr.le (norm_nonneg w), smul_eq_mul,
      Nat.cast_zero, add_zero]
  | succ j ih =>
    intro r hr w hw
    have hopen : IsOpen ({0}ᶜ : Set (Ed d)) := isClosed_singleton.isOpen_compl
    have hev : (fun v : Ed d => iteratedFDeriv ℝ j (rieszKern d α) (r • v)) =ᶠ[nhds w]
        (fun v : Ed d => r ^ (-((d : ℝ) + α + (j : ℝ))) • iteratedFDeriv ℝ j (rieszKern d α) v) :=
      Filter.eventually_of_mem (hopen.mem_nhds hw) fun v hv => ih hr hv
    have hfd := hev.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp_smul (𝕜 := ℝ) r] at hfd
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ j (rieszKern d α)) w :=
      ((rieszKern_contDiffAt hα0 hw (j + 1)).iteratedFDeriv_right (by exact_mod_cast (by omega : 1 + j ≤ j + 1))).differentiableAt one_ne_zero
    rw [show (fun v => r ^ (-((d : ℝ) + α + (j : ℝ))) • iteratedFDeriv ℝ j (rieszKern d α) v) =
        r ^ (-((d : ℝ) + α + (j : ℝ))) • iteratedFDeriv ℝ j (rieszKern d α) from rfl,
      fderiv_const_smul hdiff] at hfd
    have hfd' : fderiv ℝ (iteratedFDeriv ℝ j (rieszKern d α)) (r • w) =
        r ^ (-((d : ℝ) + α + ((j + 1 : ℕ) : ℝ))) • fderiv ℝ (iteratedFDeriv ℝ j (rieszKern d α)) w := by
      have h1 := congr_arg (fun T : Ed d →L[ℝ] (Ed d [×j]→L[ℝ] ℝ) => r⁻¹ • T) hfd
      rw [inv_smul_smul₀ hr.ne', smul_smul] at h1
      rw [h1]; congr 1
      rw [← Real.rpow_neg_one, ← Real.rpow_add hr]; congr 1; push_cast; ring
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, Function.comp_apply, hfd', map_smul]

private lemma rieszKern_iteratedFDeriv_bound {d : ℕ} {α : ℝ} (hα0 : 0 < α) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Ed d, w ≠ 0 →
      ‖iteratedFDeriv ℝ j (rieszKern d α) w‖ ≤ C * ‖w‖ ^ (-((d : ℝ) + α + (j : ℝ))) := by
  have hcont : ContinuousOn (iteratedFDeriv ℝ j (rieszKern d α)) (sphere (0 : Ed d) 1) := fun u hu => by
    have hu1 : ‖u‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hu
    have hune : u ≠ 0 := norm_pos_iff.mp (by rw [hu1]; exact zero_lt_one)
    exact ((rieszKern_contDiffAt hα0 hune j).continuousAt_iteratedFDeriv le_rfl).continuousWithinAt
  rcases (isCompact_sphere (0 : Ed d) 1).exists_bound_of_continuousOn hcont with ⟨C, hC⟩
  refine ⟨max C 0, le_max_right _ _, fun w hw => ?_⟩
  have hwp : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let u : Ed d := ‖w‖⁻¹ • w
  have hu_mem : u ∈ sphere (0 : Ed d) 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ hwp.ne']
  have hu_ne : u ≠ 0 := by
    have hu1 : ‖u‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hu_mem
    exact norm_pos_iff.mp (by rw [hu1]; exact zero_lt_one)
  have hw_eq : w = ‖w‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hwp.ne']
  calc ‖iteratedFDeriv ℝ j (rieszKern d α) w‖
      = ‖iteratedFDeriv ℝ j (rieszKern d α) (‖w‖ • u)‖ := by rw [← hw_eq]
    _ = ‖iteratedFDeriv ℝ j (rieszKern d α) u‖ * ‖w‖ ^ (-((d : ℝ) + α + (j : ℝ))) := by
        rw [rieszKern_iteratedFDeriv_smul hα0 j hwp hu_ne, norm_smul,
          Real.norm_of_nonneg (Real.rpow_nonneg hwp.le _), mul_comm]
    _ ≤ max C 0 * ‖w‖ ^ (-((d : ℝ) + α + (j : ℝ))) :=
        mul_le_mul_of_nonneg_right ((hC u hu_mem).trans (le_max_left _ _)) (Real.rpow_nonneg hwp.le _)

private lemma hasFDerivAt_setIntegral_compact {d : ℕ} {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {s : Set (Ed d)} (hs : IsCompact s) {z : Ed d} {r B : ℝ} (hr : 0 < r)
    {φ : Ed d → ℝ} {F : Ed d → G} {F' : Ed d → (Ed d →L[ℝ] G)}
    (hF_cont : ∀ w ∈ ball z r, ContinuousOn (fun y => φ y • F (w - y)) s)
    (hF'_cont : ContinuousOn (fun y => φ y • F' (z - y)) s)
    (hbound : ∀ y ∈ s, ∀ w ∈ ball z r, ‖φ y • F' (w - y)‖ ≤ B)
    (hderiv : ∀ y ∈ s, ∀ w ∈ ball z r,
      HasFDerivAt (fun v => φ y • F (v - y)) (φ y • F' (w - y)) w) :
    HasFDerivAt (fun w => ∫ y in s, φ y • F (w - y)) (∫ y in s, φ y • F' (z - y)) z :=
  hasFDerivAt_integral_of_dominated_of_fderiv_le (s := ball z r) (ball_mem_nhds z hr)
    (Filter.eventually_of_mem (ball_mem_nhds z hr) fun w hw =>
      (hF_cont w hw).aestronglyMeasurable hs.measurableSet)
    ((hF_cont z (mem_ball_self hr)).integrableOn_compact hs)
    (hF'_cont.aestronglyMeasurable hs.measurableSet)
    (by filter_upwards [ae_restrict_mem hs.measurableSet] with y hy w hw; exact hbound y hy w hw)
    (integrableOn_const (hs := hs.measure_lt_top.ne) (C := B))
    (by filter_upwards [ae_restrict_mem hs.measurableSet] with y hy w hw; exact hderiv y hy w hw)

private lemma clm_integral_comp_comm_set {d : ℕ} {G H : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (L : (Ed d →L[ℝ] G) →L[ℝ] H) {s : Set (Ed d)} (hs : IsCompact s)
    {f : Ed d → (Ed d →L[ℝ] G)} (hf : ContinuousOn f s) :
    L (∫ y in s, f y) = ∫ y in s, L (f y) := (L.integral_comp_comm (hf.integrableOn_compact hs)).symm

private lemma far_integral_iteratedFDeriv {d : ℕ} {α R : ℝ} (hα0 : 0 < α) (hR : 0 < R)
    {x₀ : Ed d} {φ : Ed d → ℝ} (hφ_cont : Continuous φ) :
    ∀ (j : ℕ) {z : Ed d}, (3 / 2 : ℝ) * R < ‖z - x₀‖ →
      iteratedFDeriv ℝ j (fun w => ∫ y in closedBall x₀ R, φ y * rieszKern d α (w - y)) z =
        ∫ y in closedBall x₀ R, φ y • iteratedFDeriv ℝ j (rieszKern d α) (z - y) := by
  intro j; induction j with
  | zero =>
    intro z hz
    rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    let L := (continuousMultilinearCurryFin0 ℝ (Ed d) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hint : IntegrableOn (fun y : Ed d => φ y * rieszKern d α (z - y)) (closedBall x₀ R) volume := by
      refine ContinuousOn.integrableOn_compact (isCompact_closedBall x₀ R) (hφ_cont.continuousOn.mul fun y hy => ?_)
      have hne : z - y ≠ 0 := norm_pos_iff.mp (by
        have hy_le : ‖y - x₀‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hy
        have htri : ‖z - x₀‖ - ‖y - x₀‖ ≤ ‖z - y‖ := by
          have := norm_sub_norm_le (z - x₀) (y - x₀); simpa [sub_sub_sub_cancel_right] using this
        linarith)
      exact (rieszKern_contDiffAt hα0 hne 0).continuousAt.comp (continuousAt_const.sub continuousAt_id) |>.continuousWithinAt
    have hL : ∀ v : ℝ, (continuousMultilinearCurryFin0 ℝ (Ed d) ℝ).symm v = L v := fun _ => rfl
    rw [hL, ← L.integral_comp_comm hint]
    exact integral_congr_ae (ae_of_all _ fun y => by
      dsimp only; rw [← smul_eq_mul, map_smul]; simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]; rfl)
  | succ j ih =>
    intro z hz
    have _ : CompleteSpace (Ed d [×j]→L[ℝ] ℝ) := completeSpace_multilinear
    have hopen : IsOpen {w : Ed d | (3 / 2 : ℝ) * R < ‖w - x₀‖} :=
      isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
    let r := (‖z - x₀‖ - (3 / 2 : ℝ) * R) / 2
    have hr : 0 < r := by dsimp [r]; linarith
    have hsub : ball z r ⊆ {w : Ed d | (3 / 2 : ℝ) * R < ‖w - x₀‖} := by
      intro w hw
      have hzw : ‖w - z‖ < r := by simpa [mem_ball, dist_eq_norm] using hw
      have htri : ‖z - x₀‖ - ‖w - z‖ ≤ ‖w - x₀‖ := by
        have := norm_sub_norm_le (z - x₀) (z - w); simpa [sub_sub_sub_cancel_left, norm_sub_rev] using this
      dsimp [r] at hzw; show (3 / 2 : ℝ) * R < ‖w - x₀‖; linarith
    have hev : iteratedFDeriv ℝ j (fun w => ∫ y in closedBall x₀ R, φ y * rieszKern d α (w - y)) =ᶠ[nhds z]
        fun w => ∫ y in closedBall x₀ R, φ y • iteratedFDeriv ℝ j (rieszKern d α) (w - y) :=
      Filter.eventually_of_mem (hopen.mem_nhds hz) fun w hw => ih hw
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, hev.fderiv_eq]
    rcases (isCompact_closedBall x₀ R).exists_bound_of_continuousOn hφ_cont.continuousOn with ⟨Mφ, hMφ⟩
    rcases rieszKern_iteratedFDeriv_bound (d := d) hα0 (j + 1) with ⟨C1, hC1, hK1⟩
    have hdist : ∀ w ∈ ball z r, ∀ y ∈ closedBall x₀ R, R / 2 ≤ ‖w - y‖ := by
      intro w hw y hy
      have hw' : (3 / 2 : ℝ) * R < ‖w - x₀‖ := hsub hw
      have hy' : ‖y - x₀‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hy
      have htri : ‖w - x₀‖ - ‖y - x₀‖ ≤ ‖w - y‖ := by
        have := norm_sub_norm_le (w - x₀) (y - x₀); simpa [sub_sub_sub_cancel_right] using this
      linarith
    have hcont_j : ∀ w ∈ ball z r, ContinuousOn (fun y => φ y • iteratedFDeriv ℝ j (rieszKern d α) (w - y))
        (closedBall x₀ R) := fun w hw => hφ_cont.continuousOn.smul fun y hy =>
      ((rieszKern_contDiffAt hα0 (norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hdist w hw y hy))) j).continuousAt_iteratedFDeriv le_rfl).comp
        (continuousAt_const.sub continuousAt_id) |>.continuousWithinAt
    have hcont_fd : ContinuousOn (fun y => φ y • fderiv ℝ (iteratedFDeriv ℝ j (rieszKern d α)) (z - y))
        (closedBall x₀ R) := hφ_cont.continuousOn.smul fun y hy => by
      have hne : z - y ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hdist z (mem_ball_self hr) y hy))
      have hca := ((rieszKern_contDiffAt hα0 hne (j + 1)).iteratedFDeriv_right
        (by exact_mod_cast (by omega : 1 + j ≤ j + 1))).continuousAt_fderiv one_ne_zero
      exact (hca.comp (continuousAt_const.sub continuousAt_id)).continuousWithinAt
    let Bconst := max Mφ 0 * (C1 * (R / 2) ^ (-((d : ℝ) + α + ((j + 1 : ℕ) : ℝ))))
    have hhas := hasFDerivAt_setIntegral_compact (G := Ed d [×j]→L[ℝ] ℝ)
      (isCompact_closedBall x₀ R) hr hcont_j hcont_fd
      (B := Bconst)
      (fun y hy w hw => by
        have hd_ge := hdist w hw y hy
        have hpos : 0 < ‖w - y‖ := lt_of_lt_of_le (by positivity) hd_ge
        rw [norm_smul, Real.norm_eq_abs]
        have hfd_norm : ‖fderiv ℝ (iteratedFDeriv ℝ j (rieszKern d α)) (w - y)‖ =
            ‖iteratedFDeriv ℝ (j + 1) (rieszKern d α) (w - y)‖ := by
          rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, LinearIsometryEquiv.norm_map]
        rw [hfd_norm]
        have hexp_np : -((d : ℝ) + α + ((j + 1 : ℕ) : ℝ)) ≤ 0 := by
          have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; push_cast; linarith
        refine mul_le_mul ((Real.norm_eq_abs _ ▸ hMφ y hy).trans (le_max_left _ _))
          ((hK1 (w - y) (norm_pos_iff.mp hpos)).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (by positivity) hd_ge hexp_np) hC1))
          (norm_nonneg _) (le_max_right _ _))
      (fun y hy w hw => by
        have hne : w - y ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hdist w hw y hy))
        have hd : HasFDerivAt (fun v => iteratedFDeriv ℝ j (rieszKern d α) (v - y))
            (fderiv ℝ (iteratedFDeriv ℝ j (rieszKern d α)) (w - y)) w := by
          have h1 := (((rieszKern_contDiffAt hα0 hne (j + 1)).iteratedFDeriv_right
            (by exact_mod_cast (by omega : 1 + j ≤ j + 1))).differentiableAt one_ne_zero).hasFDerivAt
          have h2 : HasFDerivAt (fun v => iteratedFDeriv ℝ j (rieszKern d α) (v - y))
              ((fderiv ℝ (iteratedFDeriv ℝ j (rieszKern d α)) (w - y)).comp (ContinuousLinearMap.id ℝ (Ed d))) w :=
            h1.comp w ((hasFDerivAt_id w).sub_const y)
          rwa [ContinuousLinearMap.comp_id] at h2
        exact hd.const_smul (φ y))
    rw [hhas.fderiv]
    have _ : CompleteSpace (Ed d [×(j + 1)]→L[ℝ] ℝ) := completeSpace_multilinear
    let L : (Ed d →L[ℝ] (Ed d [×j]→L[ℝ] ℝ)) →L[ℝ] (Ed d [×(j + 1)]→L[ℝ] ℝ) :=
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Ed d) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hL : ∀ v, (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Ed d) ℝ).symm v = L v := fun _ => rfl
    rw [hL, clm_integral_comp_comm_set (G := Ed d [×j]→L[ℝ] ℝ) L (isCompact_closedBall x₀ R) hcont_fd]
    exact integral_congr_ae (ae_of_all _ fun y => by
      dsimp only; simp only [map_smul, iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]; rfl)

theorem fracOp_bound_and_decay {d : ℕ} (hd : 2 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (T B R₀ : ℝ) (x₀ : Ed d) (φ : Ed d → ℝ),
        0 < T → 0 ≤ B → 0 < R₀ →
        ContDiff ℝ (k + 1 : ℕ) φ →
        tsupport φ ⊆ closedBall x₀ (R₀ * T) →
        (∀ j ≤ k + 1, ∀ x : Ed d, ‖iteratedFDeriv ℝ j φ x‖ ≤ B * T ^ (-(j : ℝ))) →
        ContDiff ℝ k (fracOp d α φ) ∧
        (∀ j ≤ k, ∀ x : Ed d,
          ‖iteratedFDeriv ℝ j (fracOp d α φ) x‖ ≤ C * B * T ^ (-α - (j : ℝ))) ∧
        (∀ j ≤ k, ∀ x : Ed d, 2 * R₀ * T ≤ ‖x - x₀‖ →
          ‖iteratedFDeriv ℝ j (fracOp d α φ) x‖ ≤
            C * (R₀ ^ d) * B * T ^ (d : ℝ) * ‖x - x₀‖ ^ (-((d : ℝ) + α + (j : ℝ)))) := by
  let _ := hd
  let C_near := ∫ u in ball (0 : Ed d) 1, ‖u‖ ^ (-((d : ℝ) + α - 1))
  let C_far := ∫ u in (ball (0 : Ed d) 1)ᶜ, ‖u‖ ^ (-((d : ℝ) + α))
  let ω := (volume (ball (0 : Ed d) 1)).toReal
  have hK_ex : ∀ j : ℕ, ∃ Cj : ℝ, 0 ≤ Cj ∧ ∀ w : Ed d, w ≠ 0 →
      ‖iteratedFDeriv ℝ j (rieszKern d α) w‖ ≤ Cj * ‖w‖ ^ (-((d : ℝ) + α + (j : ℝ))) :=
    fun j => rieszKern_iteratedFDeriv_bound hα0 j
  choose Cj hCj_nn hCj_bd using hK_ex
  let C_far_k : ℝ := ∑ j ∈ Finset.range (k + 1), Cj j * (2 : ℝ) ^ ((d : ℝ) + α + (j : ℝ)) * ω
  let C : ℝ := max 1 (max (C_near + 2 * C_far) C_far_k)
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun T B R₀ x₀ φ hT hB hR₀ hφ hsupp hbd => ?_⟩
  have heq_V : fracOp d α φ = fracOpV α φ := funext (fracOpV_real_eq φ)
  rcases fracOpV_contDiff_iteratedFDeriv hα0 hα1 k hφ (fun j hj => ⟨B * T ^ (-(j : ℝ)), hbd j hj⟩) with ⟨hcd, hiter⟩
  refine ⟨heq_V ▸ hcd, fun j hj x => ?_, fun j hj x hx => ?_⟩
  · rw [heq_V, hiter j hj x]
    have hGj : ContDiff ℝ 1 (iteratedFDeriv ℝ j φ) :=
      hφ.iteratedFDeriv_right (by exact_mod_cast (by omega : 1 + j ≤ k + 1))
    have hM₁ : ∀ y, ‖fderiv ℝ (iteratedFDeriv ℝ j φ) y‖ ≤ B * T ^ (-((j + 1 : ℕ) : ℝ)) := fun y => by
      have h := hbd (j + 1) (by omega) y
      rwa [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, LinearIsometryEquiv.norm_map] at h
    have hb := (fracOpV_integrable_cont_bound hα0 hα1 hGj (hbd j (by omega)) hM₁).2.2 T hT x
    have hp1 : T ^ (-((j + 1 : ℕ) : ℝ)) * T ^ (1 - α) = T ^ (-α - (j : ℝ)) := by
      rw [← Real.rpow_add hT]; congr 1; push_cast; ring
    have hp2 : T ^ (-(j : ℝ)) * T ^ (-α) = T ^ (-α - (j : ℝ)) := by
      rw [← Real.rpow_add hT]; congr 1; ring
    have hC_ge : C_near + 2 * C_far ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    calc ‖fracOpV α (iteratedFDeriv ℝ j φ) x‖
        ≤ B * T ^ (-((j + 1 : ℕ) : ℝ)) * C_near * T ^ (1 - α) +
            2 * (B * T ^ (-(j : ℝ))) * C_far * T ^ (-α) := hb
      _ = (C_near + 2 * C_far) * B * T ^ (-α - (j : ℝ)) := by
          calc B * T ^ (-((j + 1 : ℕ) : ℝ)) * C_near * T ^ (1 - α) +
                2 * (B * T ^ (-(j : ℝ))) * C_far * T ^ (-α)
              = C_near * B * (T ^ (-((j + 1 : ℕ) : ℝ)) * T ^ (1 - α)) +
                2 * C_far * B * (T ^ (-(j : ℝ)) * T ^ (-α)) := by ring
            _ = (C_near + 2 * C_far) * B * T ^ (-α - (j : ℝ)) := by rw [hp1, hp2]; ring
      _ ≤ C * B * T ^ (-α - (j : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_ge hB) (Real.rpow_nonneg hT.le _)
  · let R := R₀ * T
    have hR : 0 < R := mul_pos hR₀ hT
    have hx_gt : (3 / 2 : ℝ) * R < ‖x - x₀‖ := by dsimp [R]; linarith
    have hopen : IsOpen {w : Ed d | (3 / 2 : ℝ) * R < ‖w - x₀‖} :=
      isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
    have hev : fracOp d α φ =ᶠ[nhds x] fun w => -(∫ y in closedBall x₀ R, φ y * rieszKern d α (w - y)) := by
      refine Filter.eventually_of_mem (hopen.mem_nhds hx_gt) fun w hw => ?_
      have hw' : (3 / 2 : ℝ) * R < ‖w - x₀‖ := hw
      have hvan : ∀ y ∈ ball w (R / 4), φ y = 0 := fun y hy => by
        by_contra hne
        have hy_le : ‖y - x₀‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hsupp (subset_tsupport φ hne)
        have hwy : ‖y - w‖ < R / 4 := by simpa [mem_ball, dist_eq_norm] using hy
        have : ‖w - x₀‖ ≤ ‖y - x₀‖ + ‖y - w‖ := by
          calc ‖w - x₀‖ = ‖(y - x₀) - (y - w)‖ := by congr 1; abel
            _ ≤ ‖y - x₀‖ + ‖y - w‖ := norm_sub_le _ _
        linarith
      rw [fracOp_eq_neg_integral_outside (by positivity : 0 < R / 4) hvan]
      congr 1; rw [← integral_indicator measurableSet_closedBall]
      refine integral_congr_ae (ae_of_all _ fun y => ?_); dsimp only
      by_cases hy : y ∈ closedBall x₀ R
      · rw [indicator_of_mem hy]; unfold rieszKern
        rw [div_eq_mul_inv, Real.rpow_neg (norm_nonneg _)]
      · have hφ0 : φ y = 0 := by by_contra hne; exact hy (hsupp (subset_tsupport φ hne))
        rw [indicator_of_notMem hy, hφ0, zero_div]
    rw [(eventuallyEq_iteratedFDeriv hev j).eq_of_nhds]
    change ‖iteratedFDeriv ℝ j (-(fun w => ∫ y in closedBall x₀ R, φ y * rieszKern d α (w - y))) x‖ ≤ _
    rw [iteratedFDeriv_neg_apply, norm_neg, far_integral_iteratedFDeriv hα0 hR hφ.continuous j hx_gt]
    have hx_pos : 0 < ‖x - x₀‖ := lt_of_lt_of_le (by positivity) hx
    have hnorm_y : ∀ y ∈ closedBall x₀ R, ‖φ y • iteratedFDeriv ℝ j (rieszKern d α) (x - y)‖ ≤
        Cj j * (2 : ℝ) ^ ((d : ℝ) + α + (j : ℝ)) * B * ‖x - x₀‖ ^ (-((d : ℝ) + α + (j : ℝ))) := by
      intro y hy
      have hy_le : ‖y - x₀‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hy
      have hxy_ge : ‖x - x₀‖ / 2 ≤ ‖x - y‖ := by
        have htri : ‖x - x₀‖ - ‖y - x₀‖ ≤ ‖x - y‖ := by
          have := norm_sub_norm_le (x - x₀) (y - x₀); simpa [sub_sub_sub_cancel_right] using this
        dsimp [R] at hy_le; linarith
      have hxy_pos : 0 < ‖x - y‖ := lt_of_lt_of_le (half_pos hx_pos) hxy_ge
      have hφy : |φ y| ≤ B := by simpa [norm_iteratedFDeriv_zero] using hbd 0 (by omega) y
      rw [norm_smul, Real.norm_eq_abs]
      have hk_le : ‖iteratedFDeriv ℝ j (rieszKern d α) (x - y)‖ ≤
          Cj j * (2 : ℝ) ^ ((d : ℝ) + α + (j : ℝ)) * ‖x - x₀‖ ^ (-((d : ℝ) + α + (j : ℝ))) := by
        refine (hCj_bd j (x - y) (norm_pos_iff.mp hxy_pos)).trans ?_
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (hCj_nn j)
        have hexp_np : -((d : ℝ) + α + (j : ℝ)) ≤ 0 := by
          have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith
        calc ‖x - y‖ ^ (-((d : ℝ) + α + (j : ℝ))) ≤ (‖x - x₀‖ / 2) ^ (-((d : ℝ) + α + (j : ℝ))) :=
              Real.rpow_le_rpow_of_nonpos (half_pos hx_pos) hxy_ge hexp_np
          _ = (2 : ℝ) ^ ((d : ℝ) + α + (j : ℝ)) * ‖x - x₀‖ ^ (-((d : ℝ) + α + (j : ℝ))) := by
              rw [div_eq_mul_inv, Real.mul_rpow hx_pos.le (by norm_num),
                Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
                Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv, mul_comm]
      calc |φ y| * ‖iteratedFDeriv ℝ j (rieszKern d α) (x - y)‖
          ≤ B * (Cj j * (2 : ℝ) ^ ((d : ℝ) + α + (j : ℝ)) * ‖x - x₀‖ ^ (-((d : ℝ) + α + (j : ℝ)))) :=
            mul_le_mul hφy hk_le (norm_nonneg _) hB
        _ = Cj j * (2 : ℝ) ^ ((d : ℝ) + α + (j : ℝ)) * B * ‖x - x₀‖ ^ (-((d : ℝ) + α + (j : ℝ))) := by ring
    have hint_far : IntegrableOn (fun y => ‖φ y • iteratedFDeriv ℝ j (rieszKern d α) (x - y)‖) (closedBall x₀ R) volume := by
      refine ContinuousOn.integrableOn_compact (isCompact_closedBall x₀ R) ((hφ.continuous.continuousOn.smul fun y hy => ?_).norm)
      have hy_le : ‖y - x₀‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hy
      have hne : x - y ≠ 0 := norm_pos_iff.mp (by
        have htri : ‖x - x₀‖ - ‖y - x₀‖ ≤ ‖x - y‖ := by
          have := norm_sub_norm_le (x - x₀) (y - x₀); simpa [sub_sub_sub_cancel_right] using this
        linarith)
      exact ((rieszKern_contDiffAt hα0 hne j).continuousAt_iteratedFDeriv le_rfl).comp
        (continuousAt_const.sub continuousAt_id) |>.continuousWithinAt
    have hvol : (volume (closedBall x₀ R)).toReal = R₀ ^ d * T ^ (d : ℝ) * ω := by
      rw [Measure.addHaar_closedBall volume x₀ hR.le, finrank_euclideanSpace_fin,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hR.le _), mul_pow, Real.rpow_natCast]
    have hC_ge : Cj j * (2 : ℝ) ^ ((d : ℝ) + α + (j : ℝ)) * ω ≤ C := by
      have hmem : j ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
      have hle_sum : Cj j * (2 : ℝ) ^ ((d : ℝ) + α + (j : ℝ)) * ω ≤ C_far_k :=
        Finset.single_le_sum (f := fun i => Cj i * (2 : ℝ) ^ ((d : ℝ) + α + (i : ℝ)) * ω)
          (fun i _ => mul_nonneg (mul_nonneg (hCj_nn i) (by positivity)) ENNReal.toReal_nonneg) hmem
      exact hle_sum.trans ((le_max_right _ _).trans (le_max_right _ _))
    calc ‖∫ y in closedBall x₀ R, φ y • iteratedFDeriv ℝ j (rieszKern d α) (x - y)‖
        ≤ ∫ y in closedBall x₀ R, ‖φ y • iteratedFDeriv ℝ j (rieszKern d α) (x - y)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ in closedBall x₀ R, Cj j * (2 : ℝ) ^ ((d : ℝ) + α + (j : ℝ)) * B * ‖x - x₀‖ ^ (-((d : ℝ) + α + (j : ℝ))) :=
          setIntegral_mono_on hint_far (integrableOn_const (hs := measure_closedBall_lt_top.ne)) measurableSet_closedBall hnorm_y
      _ = (volume (closedBall x₀ R)).toReal * (Cj j * (2 : ℝ) ^ ((d : ℝ) + α + (j : ℝ)) * B * ‖x - x₀‖ ^ (-((d : ℝ) + α + (j : ℝ)))) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real]
      _ = (Cj j * (2 : ℝ) ^ ((d : ℝ) + α + (j : ℝ)) * ω) * (R₀ ^ d * B * T ^ (d : ℝ) * ‖x - x₀‖ ^ (-((d : ℝ) + α + (j : ℝ)))) := by
          rw [hvol]; ring
      _ ≤ C * (R₀ ^ d * B * T ^ (d : ℝ) * ‖x - x₀‖ ^ (-((d : ℝ) + α + (j : ℝ)))) :=
          mul_le_mul_of_nonneg_right hC_ge (by positivity)
      _ = C * R₀ ^ d * B * T ^ (d : ℝ) * ‖x - x₀‖ ^ (-((d : ℝ) + α + (j : ℝ))) := by ring

end Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3aFracOp

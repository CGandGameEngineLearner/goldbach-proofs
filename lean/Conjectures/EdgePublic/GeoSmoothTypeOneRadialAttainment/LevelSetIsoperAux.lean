import Conjectures.EdgePublic.GeoSmoothTypeOneRadialAttainment.LevelSetPushforward

/-!
  Completion of JT3 (V01/paper.md):
  1. `poly_disk_lower_bound`: given a polynomial field `P` on `closedBall 0 R` with
     `t₀^2 < ‖P‖^2` on `∂B_R` and boundary winding number `n > 0`,
       `t₀ ^ 2 * radInf ell n ≤ ∫ z in Metric.ball (0 : ℂ) R, dens ell (P, A1, A2) z`.
     Uses `poly_disk_pushforward`, builds `(v_ext, u_ext)` on `[r₀/2, 2r₂]`, clamps via
     `exists_clamp_pair`, applies `exists_genuine_radial_le_relaxed` and
     `radInf_le_of_C1_radial`, and lets `r₂ → ∞`, `r₀ ↓ 0`.
  2. `radInf_le_en`: for any admissible `U` with `deg U = n > 0`,
       `radInf ell n ≤ en ell U`.
     Uses `exists_good_circle`, `exists_poly_C1_approx_complex`, `winding_eq_int`, and
     `poly_disk_lower_bound`, then lets `η ↓ 0`, `t₀ ↑ 1`.
-/

noncomputable section
namespace GeoSmoothTypeOne

open MeasureTheory Set Filter Topology Real Complex
open scoped BigOperators Classical ENNReal

/-! ### 1. Core polynomial disk lower bound -/

private lemma poly_disk_pull_props {ell t₀ enDisk : ℝ} {n : ℤ}
    (d : PolyDiskData ell n t₀ enDisk) {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀R : r₀ < d.R₀) :
    ∀ᵐ x ∂volume.restrict (Ioo r₀ d.R₀),
      d.T x ∈ d.Ureg ∧
      0 < d.I_fn (d.T x) ∧
      4 * Real.pi * d.sArea (d.T x) ≤ d.J_fn (d.T x) * d.I_fn (d.T x) ∧
      d.Jdiv_fn (d.T x) = d.J_fn (d.T x) / (4 * d.T x) ∧
      (d.Bp_fn (d.T x) - d.Bn_fn (d.T x)) ^ 2 ≤ d.B2_fn (d.T x) * d.I_fn (d.T x) ∧
      (2 * Real.pi * |((n : ℝ) - d.flux (d.T x))|) ^ 2 ≤ d.J_fn (d.T x) * d.tK_fn (d.T x) / d.T x := by
  have hU_m : MeasurableSet d.Ureg := d.hUreg_open.measurableSet
  let gB : ℝ → ℝ := d.Ureg.indicator (fun t => d.Bp_fn t - d.Bn_fn t)
  have hgB_int : Integrable gB := (d.hBpint.sub d.hBnint).indicator hU_m
  let flux_rep : ℝ → ℝ := fun t => (1 / (2 * Real.pi)) * ∫ s in (0 : ℝ)..t, gB s
  have hflux_rep_cont : Continuous flux_rep :=
    continuous_const.mul (intervalIntegral.continuous_primitive (fun a b => hgB_int.intervalIntegrable) 0)
  have hflux_eq_rep : ∀ t ∈ Icc 0 (t₀ ^ 2), d.flux t = flux_rep t := fun t ht => by
    have h1 := d.hflux_diff le_rfl ht.1 ht.2
    rw [d.hflux_0, sub_zero] at h1
    rw [h1]; congr 1
    dsimp [flux_rep, gB]
    rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo,
      setIntegral_indicator hU_m]
  let gI : ℝ → ℝ := d.Ureg.indicator d.I_fn
  have hgI_int : Integrable gI := d.hIint.indicator hU_m
  let sArea_rep : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, gI s
  have hsArea_rep_cont : Continuous sArea_rep :=
    intervalIntegral.continuous_primitive (fun a b => hgI_int.intervalIntegrable) 0
  have hsArea_eq_rep : ∀ t ∈ Icc 0 (t₀ ^ 2), d.sArea t = sArea_rep t := fun t ht => by
    have h1 := d.hS_int_I le_rfl ht.1 ht.2
    rw [d.hs0, sub_zero] at h1
    rw [h1]; dsimp [sArea_rep, gI]
    rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo,
      setIntegral_indicator hU_m]
  have hnull_pre : ∀ {S : Set ℝ}, MeasurableSet S → volume (d.Ureg ∩ S) = 0 →
      volume (Ioo r₀ d.R₀ ∩ d.T ⁻¹' (d.Ureg ∩ S)) = 0 := by
    intro S hSm hS0
    have hUSm : MeasurableSet (d.Ureg ∩ S) := hU_m.inter hSm
    have h0 : ∫⁻ x in Ioo r₀ d.R₀,
        (d.Ureg ∩ S).indicator (fun _ => (1 : ℝ≥0∞)) (d.T x) * ENNReal.ofReal (2 * Real.pi * x) = 0 := by
      rw [d.hpush_lint hr₀.le hr₀R.le le_rfl (measurable_const.indicator hUSm)]
      have hz : ∫⁻ t in Ioo (d.T r₀) (d.T d.R₀),
          (d.Ureg ∩ S).indicator (fun _ => (1 : ℝ≥0∞)) t * ENNReal.ofReal (d.I_fn t) =
          ∫⁻ t in Ioo (d.T r₀) (d.T d.R₀) ∩ (d.Ureg ∩ S), ENNReal.ofReal (d.I_fn t) := by
        rw [show (fun t => (d.Ureg ∩ S).indicator (fun _ => (1 : ℝ≥0∞)) t * ENNReal.ofReal (d.I_fn t)) =
            (d.Ureg ∩ S).indicator (fun t => ENNReal.ofReal (d.I_fn t)) from
          funext fun t => by
            by_cases h : t ∈ d.Ureg ∩ S
            · simp [Set.indicator_of_mem h]
            · simp [Set.indicator_of_notMem h],
          lintegral_indicator hUSm, Measure.restrict_restrict hUSm, inter_comm]
      rw [hz]
      exact setLIntegral_measure_zero _ _
        (le_antisymm ((measure_mono inter_subset_right).trans_eq hS0) bot_le)
    have h1 : ENNReal.ofReal (2 * Real.pi * r₀) * volume (Ioo r₀ d.R₀ ∩ d.T ⁻¹' (d.Ureg ∩ S)) ≤ 0 := by
      rw [← h0, show ENNReal.ofReal (2 * Real.pi * r₀) * volume (Ioo r₀ d.R₀ ∩ d.T ⁻¹' (d.Ureg ∩ S)) =
          ∫⁻ x in Ioo r₀ d.R₀,
            (d.Ureg ∩ S).indicator (fun _ => (1 : ℝ≥0∞)) (d.T x) * ENNReal.ofReal (2 * Real.pi * r₀) by
        rw [show (fun x => (d.Ureg ∩ S).indicator (fun _ => (1 : ℝ≥0∞)) (d.T x) * ENNReal.ofReal (2 * Real.pi * r₀)) =
            (d.T ⁻¹' (d.Ureg ∩ S)).indicator (fun _ => ENNReal.ofReal (2 * Real.pi * r₀)) from
          funext fun x => by
            by_cases h : d.T x ∈ d.Ureg ∩ S
            · simp only [Set.indicator_of_mem h, Set.indicator_of_mem (show x ∈ d.T ⁻¹' (d.Ureg ∩ S) from h), one_mul]
            · simp only [Set.indicator_of_notMem h, Set.indicator_of_notMem (show x ∉ d.T ⁻¹' (d.Ureg ∩ S) from h), zero_mul],
          lintegral_indicator (hUSm.preimage d.hT_cont.measurable),
          Measure.restrict_restrict (hUSm.preimage d.hT_cont.measurable),
          setLIntegral_const, inter_comm, mul_comm]]
      refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono fun x hx => ?_)
      have hle : r₀ ≤ x := hx.1.le
      gcongr
    exact (mul_eq_zero.mp (le_antisymm h1 bot_le)).resolve_left
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hUreg_ae_T : ∀ᵐ x ∂volume.restrict (Ioo r₀ d.R₀), d.T x ∈ d.Ureg := by
    have h0 : ∫⁻ x in Ioo r₀ d.R₀,
        d.Uregᶜ.indicator (fun _ => (1 : ℝ≥0∞)) (d.T x) * ENNReal.ofReal (2 * Real.pi * x) = 0 := by
      rw [d.hpush_lint hr₀.le hr₀R.le le_rfl (measurable_const.indicator hU_m.compl)]
      refine (setLIntegral_eq_zero_iff measurableSet_Ioo
        ((measurable_const.indicator hU_m.compl).mul (ENNReal.measurable_ofReal.comp d.hIm))).mpr ?_
      filter_upwards with t
      by_cases hU : t ∈ d.Ureg
      · simp [hU]
      · simp [hU, d.hIout t hU]
    have h1 : ENNReal.ofReal (2 * Real.pi * r₀) * volume (Ioo r₀ d.R₀ ∩ d.T ⁻¹' d.Uregᶜ) ≤ 0 := by
      rw [← h0, show ENNReal.ofReal (2 * Real.pi * r₀) * volume (Ioo r₀ d.R₀ ∩ d.T ⁻¹' d.Uregᶜ) =
          ∫⁻ x in Ioo r₀ d.R₀,
            d.Uregᶜ.indicator (fun _ => (1 : ℝ≥0∞)) (d.T x) * ENNReal.ofReal (2 * Real.pi * r₀) by
        rw [show (fun x => d.Uregᶜ.indicator (fun _ => (1 : ℝ≥0∞)) (d.T x) * ENNReal.ofReal (2 * Real.pi * r₀)) =
            (d.T ⁻¹' d.Uregᶜ).indicator (fun _ => ENNReal.ofReal (2 * Real.pi * r₀)) from
          funext fun x => by
            by_cases h : d.T x ∈ d.Uregᶜ
            · simp only [Set.indicator_of_mem h, Set.indicator_of_mem (show x ∈ d.T ⁻¹' d.Uregᶜ from h), one_mul]
            · simp only [Set.indicator_of_notMem h, Set.indicator_of_notMem (show x ∉ d.T ⁻¹' d.Uregᶜ from h), zero_mul],
          lintegral_indicator (hU_m.compl.preimage d.hT_cont.measurable),
          Measure.restrict_restrict (hU_m.compl.preimage d.hT_cont.measurable),
          setLIntegral_const, inter_comm, mul_comm]]
      refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono fun x hx => ?_)
      have hle : r₀ ≤ x := hx.1.le
      gcongr
    have hm0 := (mul_eq_zero.mp (le_antisymm h1 bot_le)).resolve_left
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    rw [ae_iff]
    change volume.restrict (Ioo r₀ d.R₀) (d.T ⁻¹' d.Uregᶜ) = 0
    rw [Measure.restrict_apply (hU_m.compl.preimage d.hT_cont.measurable), inter_comm]
    exact hm0
  let Good : Set ℝ :=
    {t | 0 < d.I_fn t} ∩
    {t | 4 * Real.pi * sArea_rep t ≤ d.J_fn t * d.I_fn t} ∩
    {t | d.Jdiv_fn t = d.J_fn t / (4 * t)} ∩
    {t | (d.Bp_fn t - d.Bn_fn t) ^ 2 ≤ d.B2_fn t * d.I_fn t} ∩
    {t | (2 * Real.pi * |((n : ℝ) - flux_rep t)|) ^ 2 ≤ d.J_fn t * d.tK_fn t / t}
  have hGood_m : MeasurableSet Good :=
    (((((measurableSet_lt measurable_const d.hIm).inter
      (measurableSet_le (measurable_const.mul hsArea_rep_cont.measurable) (d.hJm.mul d.hIm))).inter
      (measurableSet_eq_fun d.hJdm (d.hJm.div (measurable_const.mul measurable_id)))).inter
      (measurableSet_le ((d.hBpm.sub d.hBnm).pow_const 2) (d.hB2m.mul d.hIm))).inter
      (measurableSet_le
        ((measurable_const.mul (measurable_const.sub hflux_rep_cont.measurable).abs).pow_const 2)
        ((d.hJm.mul d.hKm).div measurable_id)))
  have hBad_0 : volume (d.Ureg ∩ Goodᶜ) = 0 := by
    have hae : ∀ᵐ t ∂volume.restrict d.Ureg, t ∈ Good := by
      filter_upwards [ae_restrict_mem hU_m, d.hlevel_ae] with t ht hlev
      have htm : t ∈ Icc 0 (t₀ ^ 2) := Ioo_subset_Icc_self (d.hUreg_sub ht)
      refine ⟨⟨⟨⟨hlev.1, ?_⟩, hlev.2.2.1⟩, hlev.2.2.2.1⟩, ?_⟩
      · show 4 * Real.pi * sArea_rep t ≤ _; rw [← hsArea_eq_rep t htm]; exact hlev.2.1
      · show (2 * Real.pi * |((n : ℝ) - flux_rep t)|) ^ 2 ≤ _; rw [← hflux_eq_rep t htm]; exact hlev.2.2.2.2
    rw [ae_iff] at hae
    change volume.restrict d.Ureg Goodᶜ = 0 at hae
    rw [Measure.restrict_apply hGood_m.compl, inter_comm] at hae
    exact hae
  have hpre_0 := hnull_pre hGood_m.compl hBad_0
  have hgood_T : ∀ᵐ x ∂volume.restrict (Ioo r₀ d.R₀), d.T x ∉ d.Ureg ∩ Goodᶜ := by
    rw [ae_iff]; simp only [not_not]
    change volume.restrict (Ioo r₀ d.R₀) (d.T ⁻¹' (d.Ureg ∩ Goodᶜ)) = 0
    rw [Measure.restrict_apply ((hU_m.inter hGood_m.compl).preimage d.hT_cont.measurable), inter_comm]
    exact hpre_0
  filter_upwards [hUreg_ae_T, hgood_T] with x hU hng
  have hg : d.T x ∈ Good := by by_contra hc; exact hng ⟨hU, hc⟩
  have htm : d.T x ∈ Icc 0 (t₀ ^ 2) := Ioo_subset_Icc_self (d.hUreg_sub hU)
  refine ⟨hU, hg.1.1.1.1, ?_, hg.1.1.2, hg.1.2, ?_⟩
  · rw [hsArea_eq_rep _ htm]; exact hg.1.1.1.2
  · rw [hflux_eq_rep _ htm]; exact hg.2

private lemma poly_disk_E_mid_lint {ell t₀ enDisk : ℝ} (hell : 0 < ell) (ht₀ : 0 < t₀) (ht₀1 : t₀ < 1)
    {n : ℤ} (hn : 0 < n) (d : PolyDiskData ell n t₀ enDisk)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀R : r₀ < d.R₀) (hT₀_pos : 0 < d.T r₀)
    (hlev_T : ∀ᵐ x ∂volume.restrict (Ioo r₀ d.R₀),
      d.T x ∈ d.Ureg ∧
      0 < d.I_fn (d.T x) ∧
      4 * Real.pi * d.sArea (d.T x) ≤ d.J_fn (d.T x) * d.I_fn (d.T x) ∧
      d.Jdiv_fn (d.T x) = d.J_fn (d.T x) / (4 * d.T x) ∧
      (d.Bp_fn (d.T x) - d.Bn_fn (d.T x)) ^ 2 ≤ d.B2_fn (d.T x) * d.I_fn (d.T x) ∧
      (2 * Real.pi * |((n : ℝ) - d.flux (d.T x))|) ^ 2 ≤ d.J_fn (d.T x) * d.tK_fn (d.T x) / d.T x) :
    let v_mid : ℝ → ℝ := fun x => Real.pi * x / (t₀ * Real.sqrt (d.T x) * d.I_fn (d.T x))
    let u_mid : ℝ → ℝ := fun x => x * ((d.Bp_fn (d.T x) - d.Bn_fn (d.T x)) / d.I_fn (d.T x))
    ∫⁻ x in Ioo r₀ d.R₀,
      ENNReal.ofReal (Real.pi * t₀ ^ 2 *
        relDens ell (n : ℝ) x (Real.sqrt (d.T x) / t₀) (v_mid x) (max 0 (min (n : ℝ) (d.flux (d.T x)))) (u_mid x)) ≤
      ENNReal.ofReal enDisk := by
  intro v_mid u_mid
  have hU_m : MeasurableSet d.Ureg := d.hUreg_open.measurableSet
  let Ψ : ℝ → ℝ≥0∞ := d.Ureg.indicator fun t =>
    ENNReal.ofReal ((d.Jdiv_fn t + d.tK_fn t + d.B2_fn t + ell * (1 - t) ^ 2 / 4 * d.I_fn t) / (2 * d.I_fn t))
  have hnum_m : Measurable (fun t : ℝ => d.Jdiv_fn t + d.tK_fn t + d.B2_fn t + ell * (1 - t) ^ 2 / 4 * d.I_fn t) := by
    have hW : Measurable (fun t : ℝ => ell * (1 - t) ^ 2 / 4 * d.I_fn t) :=
      (((measurable_const.mul ((measurable_const.sub measurable_id).pow_const 2)).div_const 4).mul d.hIm)
    exact ((d.hJdm.add d.hKm).add d.hB2m).add hW
  have hden_m : Measurable (fun t : ℝ => 2 * d.I_fn t) := measurable_const.mul d.hIm
  have hΨ_m : Measurable Ψ := (ENNReal.measurable_ofReal.comp (hnum_m.div hden_m)).indicator hU_m
  have hle_pt : ∀ᵐ x ∂volume.restrict (Ioo r₀ d.R₀),
      ENNReal.ofReal (Real.pi * t₀ ^ 2 *
        relDens ell (n : ℝ) x (Real.sqrt (d.T x) / t₀) (v_mid x) (max 0 (min (n : ℝ) (d.flux (d.T x)))) (u_mid x)) ≤
      Ψ (d.T x) * ENNReal.ofReal (2 * Real.pi * x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hlev_T] with x hx hlev
    rcases hlev with ⟨hU, hIpos, hiso, hJdiv_eq, hB_cs, hcirc_cs⟩
    have hx_pos : 0 < x := lt_trans hr₀ hx.1
    have hx_mem : x ∈ Icc 0 d.R₀ := ⟨hr₀.le.trans hx.1.le, hx.2.le⟩
    have hTx_pos : 0 < d.T x := lt_trans hT₀_pos (d.hT_strict ⟨hr₀.le, hr₀R.le⟩ hx_mem hx.1)
    have hTx_lt : d.T x < t₀ ^ 2 := (d.hUreg_sub hU).2
    have hS_eq : d.sArea (d.T x) = Real.pi * x ^ 2 := d.hS_T x hx_mem
    have hs_pos : 0 < d.sArea (d.T x) := by rw [hS_eq]; positivity
    set q' : ℝ := (n : ℝ) - max 0 (min (n : ℝ) (d.flux (d.T x)))
    have hq'_nn : 0 ≤ q' := by
      dsimp [q']; linarith only [max_le (show (0 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn.le) (min_le_left (n : ℝ) (d.flux (d.T x)))]
    have hq'_le : q' ≤ |((n : ℝ) - d.flux (d.T x))| := by
      dsimp [q']
      by_cases hfl : d.flux (d.T x) ≤ (n : ℝ)
      · rw [abs_of_nonneg (sub_nonneg.mpr hfl), min_eq_right hfl]
        rcases le_total 0 (d.flux (d.T x)) with h0 | h0
        · rw [max_eq_right h0]
        · rw [max_eq_left h0, sub_zero]; linarith only [h0]
      · push Not at hfl
        rw [min_eq_left hfl.le, max_eq_right (by exact_mod_cast hn.le), sub_self]; exact abs_nonneg _
    have hcirc_q' : 2 * Real.pi * q' ≤ Real.sqrt (d.J_fn (d.T x) * (d.tK_fn (d.T x) / d.T x)) := by
      have h1 : (2 * Real.pi * q') ^ 2 ≤ d.J_fn (d.T x) * (d.tK_fn (d.T x) / d.T x) := by
        calc (2 * Real.pi * q') ^ 2
            ≤ (2 * Real.pi * |((n : ℝ) - d.flux (d.T x))|) ^ 2 :=
              pow_le_pow_left₀ (by positivity) (by gcongr) 2
          _ ≤ d.J_fn (d.T x) * d.tK_fn (d.T x) / d.T x := hcirc_cs
          _ = d.J_fn (d.T x) * (d.tK_fn (d.T x) / d.T x) := by ring
      exact Real.le_sqrt_of_sq_le h1
    have halg := level_algebra_bound ht₀ hTx_pos hs_pos hIpos
      (d.hJnn _) (div_nonneg (d.hKnn _) hTx_pos.le) hq'_nn hiso hcirc_q'
    have hr_eq : Real.sqrt (d.sArea (d.T x) / Real.pi) = x := by
      rw [hS_eq, mul_div_cancel_left₀ _ Real.pi_pos.ne', Real.sqrt_sq hx_pos.le]
    dsimp only at halg; rw [hr_eq] at halg
    have hterm1 : Real.pi * t₀ ^ 2 *
        (x * (max 0 (v_mid x - q' * (Real.sqrt (d.T x) / t₀) / x)) ^ 2 +
          2 * q' * (Real.sqrt (d.T x) / t₀) * v_mid x) ≤
        (d.Jdiv_fn (d.T x) + d.tK_fn (d.T x)) / (2 * d.I_fn (d.T x)) * (2 * Real.pi * x) := by
      have hdiv := mul_le_mul_of_nonneg_right halg (by positivity : 0 ≤ 2 * Real.pi * x / d.I_fn (d.T x))
      have hL : Real.pi * t₀ ^ 2 *
          (x * (max 0 (v_mid x - q' * (Real.sqrt (d.T x) / t₀) / x)) ^ 2 +
            2 * q' * (Real.sqrt (d.T x) / t₀) * v_mid x) * (d.I_fn (d.T x) / (2 * Real.pi * x)) *
          (2 * Real.pi * x / d.I_fn (d.T x)) =
          Real.pi * t₀ ^ 2 *
          (x * (max 0 (v_mid x - q' * (Real.sqrt (d.T x) / t₀) / x)) ^ 2 +
            2 * q' * (Real.sqrt (d.T x) / t₀) * v_mid x) := by
        field_simp [Real.pi_pos.ne', hx_pos.ne', hIpos.ne']
      rw [hL] at hdiv
      rw [show d.T x * (d.tK_fn (d.T x) / d.T x) = d.tK_fn (d.T x) by field_simp [hTx_pos.ne']] at hdiv
      rw [hJdiv_eq]
      calc _ ≤ (d.J_fn (d.T x) / (4 * d.T x) + d.tK_fn (d.T x)) / 2 * (2 * Real.pi * x / d.I_fn (d.T x)) := hdiv
        _ = _ := by ring
    have hterm2 : Real.pi * t₀ ^ 2 * (u_mid x ^ 2 / x) ≤
        d.B2_fn (d.T x) / (2 * d.I_fn (d.T x)) * (2 * Real.pi * x) := by
      have hsq : u_mid x ^ 2 / x = x * ((d.Bp_fn (d.T x) - d.Bn_fn (d.T x)) ^ 2 / d.I_fn (d.T x) ^ 2) := by
        dsimp [u_mid]; field_simp [hx_pos.ne', hIpos.ne']
      rw [hsq]
      have hbd1 : (d.Bp_fn (d.T x) - d.Bn_fn (d.T x)) ^ 2 / d.I_fn (d.T x) ^ 2 ≤
          d.B2_fn (d.T x) / d.I_fn (d.T x) := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hIpos) hIpos]; nlinarith only [hB_cs, hIpos]
      have ht0_sq : t₀ ^ 2 ≤ 1 := by nlinarith only [ht₀, ht₀1]
      calc Real.pi * t₀ ^ 2 * (x * ((d.Bp_fn (d.T x) - d.Bn_fn (d.T x)) ^ 2 / d.I_fn (d.T x) ^ 2))
          ≤ Real.pi * 1 * (x * (d.B2_fn (d.T x) / d.I_fn (d.T x))) := by gcongr
        _ = d.B2_fn (d.T x) / (2 * d.I_fn (d.T x)) * (2 * Real.pi * x) := by field_simp [hIpos.ne']
    have hterm3 : Real.pi * t₀ ^ 2 * (ell * x * wPot (Real.sqrt (d.T x) / t₀) ^ 2) ≤
        (ell * (1 - d.T x) ^ 2 / 4 * d.I_fn (d.T x)) / (2 * d.I_fn (d.T x)) * (2 * Real.pi * x) := by
      have hw : t₀ ^ 2 * (1 - d.T x / t₀ ^ 2) ^ 2 ≤ (1 - d.T x) ^ 2 := by
        have h0 : 0 ≤ 1 - d.T x / t₀ ^ 2 := by linarith only [(div_le_one (sq_pos_of_pos ht₀)).mpr hTx_lt.le]
        have h1 : 1 - d.T x / t₀ ^ 2 ≤ 1 - d.T x := by
          have ht2 : t₀ ^ 2 ≤ 1 := by nlinarith only [ht₀, ht₀1]
          have : d.T x ≤ d.T x / t₀ ^ 2 := (le_div_iff₀ (sq_pos_of_pos ht₀)).mpr (by nlinarith only [hTx_pos, ht2])
          linarith only [this]
        have ht0_sq : t₀ ^ 2 ≤ 1 := by nlinarith only [ht₀, ht₀1]
        calc t₀ ^ 2 * (1 - d.T x / t₀ ^ 2) ^ 2
            ≤ 1 * (1 - d.T x) ^ 2 := mul_le_mul ht0_sq (pow_le_pow_left₀ h0 h1 2) (sq_nonneg _) zero_le_one
          _ = _ := one_mul _
      have hw_eq : wPot (Real.sqrt (d.T x) / t₀) ^ 2 = (1 - d.T x / t₀ ^ 2) ^ 2 / 4 := by
        unfold wPot; rw [div_pow, div_pow, Real.sq_sqrt hTx_pos.le]; ring
      rw [hw_eq]
      calc Real.pi * t₀ ^ 2 * (ell * x * ((1 - d.T x / t₀ ^ 2) ^ 2 / 4))
          = Real.pi * ell * x / 4 * (t₀ ^ 2 * (1 - d.T x / t₀ ^ 2) ^ 2) := by ring
        _ ≤ Real.pi * ell * x / 4 * (1 - d.T x) ^ 2 := by gcongr
        _ = (ell * (1 - d.T x) ^ 2 / 4 * d.I_fn (d.T x)) / (2 * d.I_fn (d.T x)) * (2 * Real.pi * x) := by
            field_simp [hIpos.ne']
    dsimp [Ψ]; rw [Set.indicator_of_mem hU, ← ENNReal.ofReal_mul (by
      positivity [d.hJdnn (d.T x), d.hKnn (d.T x), d.hB2nn (d.T x), d.hInn (d.T x), hell])]
    apply ENNReal.ofReal_le_ofReal
    unfold relDens
    have hsum := add_le_add (add_le_add hterm1 hterm2) hterm3
    have hrhs : (d.Jdiv_fn (d.T x) + d.tK_fn (d.T x)) / (2 * d.I_fn (d.T x)) * (2 * Real.pi * x) +
        d.B2_fn (d.T x) / (2 * d.I_fn (d.T x)) * (2 * Real.pi * x) +
        ell * (1 - d.T x) ^ 2 / 4 * d.I_fn (d.T x) / (2 * d.I_fn (d.T x)) * (2 * Real.pi * x) =
        (d.Jdiv_fn (d.T x) + d.tK_fn (d.T x) + d.B2_fn (d.T x) + ell * (1 - d.T x) ^ 2 / 4 * d.I_fn (d.T x)) /
          (2 * d.I_fn (d.T x)) * (2 * Real.pi * x) := by ring
    linarith only [hsum, hrhs]
  have hstep1 : ∫⁻ x in Ioo r₀ d.R₀,
      ENNReal.ofReal (Real.pi * t₀ ^ 2 *
        relDens ell (n : ℝ) x (Real.sqrt (d.T x) / t₀) (v_mid x) (max 0 (min (n : ℝ) (d.flux (d.T x)))) (u_mid x)) ≤
      ∫⁻ t in Ioo (d.T r₀) (d.T d.R₀), Ψ t * ENNReal.ofReal (d.I_fn t) :=
    (lintegral_mono_ae hle_pt).trans_eq (d.hpush_lint hr₀.le hr₀R.le le_rfl hΨ_m)
  have hstep2 : ∫⁻ t in Ioo (d.T r₀) (d.T d.R₀), Ψ t * ENNReal.ofReal (d.I_fn t) ≤
      ∫⁻ t in d.Ureg, ENNReal.ofReal ((d.Jdiv_fn t + d.tK_fn t + d.B2_fn t + ell * (1 - t) ^ 2 / 4 * d.I_fn t) / 2) := by
    have hind : (fun t => Ψ t * ENNReal.ofReal (d.I_fn t)) =
        d.Ureg.indicator (fun t => ENNReal.ofReal ((d.Jdiv_fn t + d.tK_fn t + d.B2_fn t + ell * (1 - t) ^ 2 / 4 * d.I_fn t) / (2 * d.I_fn t)) * ENNReal.ofReal (d.I_fn t)) := by
      funext t
      by_cases h : t ∈ d.Ureg
      · dsimp only [Ψ]; rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
      · dsimp only [Ψ]; rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, zero_mul]
    have hsub_u : ∀ (f : ℝ → ℝ≥0∞),
        ∫⁻ t in Ioo (d.T r₀) (d.T d.R₀), d.Ureg.indicator f t ≤ ∫⁻ t in d.Ureg, f t := fun f => by
      rw [lintegral_indicator hU_m, Measure.restrict_restrict hU_m]
      exact lintegral_mono_set inter_subset_left
    have h1 := hsub_u fun t => ENNReal.ofReal ((d.Jdiv_fn t + d.tK_fn t + d.B2_fn t + ell * (1 - t) ^ 2 / 4 * d.I_fn t) / (2 * d.I_fn t)) * ENNReal.ofReal (d.I_fn t)
    rw [← hind] at h1
    refine h1.trans_eq (lintegral_congr_ae ?_)
    filter_upwards [d.hlevel_ae] with t hlev
    rw [← ENNReal.ofReal_mul (by positivity [d.hJdnn t, d.hKnn t, d.hB2nn t, d.hInn t, hell])]
    congr 1; field_simp [hlev.1.ne']
  have hW_int : IntegrableOn (fun t => ell * (1 - t) ^ 2 / 4 * d.I_fn t) d.Ureg := by
    have hWm : Measurable (fun t : ℝ => ell * (1 - t) ^ 2 / 4 * d.I_fn t) :=
      ((measurable_const.mul ((measurable_const.sub measurable_id).pow_const 2)).div_const 4).mul d.hIm
    refine (d.hIint.integrableOn.const_mul (ell / 4)).mono' hWm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hU_m] with t ht
    have htm := d.hUreg_sub ht
    rw [Real.norm_of_nonneg (by positivity [d.hInn t, hell])]
    have ht1 : t < 1 := lt_trans htm.2 (by nlinarith only [ht₀, ht₀1])
    have h1t : (1 - t) ^ 2 ≤ 1 := by nlinarith only [htm.1, ht1]
    have hle : ell * (1 - t) ^ 2 / 4 ≤ ell / 4 := by
      have := mul_le_mul_of_nonneg_left h1t (div_nonneg hell.le (by norm_num : (0 : ℝ) ≤ 4))
      linarith only [this]
    exact mul_le_mul_of_nonneg_right hle (d.hInn t)
  have htot_int : IntegrableOn (fun t => (d.Jdiv_fn t + d.tK_fn t + d.B2_fn t + ell * (1 - t) ^ 2 / 4 * d.I_fn t) / 2) d.Ureg :=
    (((d.hJdint.integrableOn.add d.hKint.integrableOn).add d.hB2int.integrableOn).add hW_int).div_const 2
  have hstep3 : ∫⁻ t in d.Ureg, ENNReal.ofReal ((d.Jdiv_fn t + d.tK_fn t + d.B2_fn t + ell * (1 - t) ^ 2 / 4 * d.I_fn t) / 2) =
      ENNReal.ofReal (((∫ t in d.Ureg, d.Jdiv_fn t) + (∫ t in d.Ureg, d.tK_fn t) +
        (∫ t in d.Ureg, d.B2_fn t) + (∫ t in d.Ureg, ell * (1 - t) ^ 2 / 4 * d.I_fn t)) / 2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal htot_int
      (Eventually.of_forall fun t => by positivity [d.hJdnn t, d.hKnn t, d.hB2nn t, d.hInn t, hell])]
    congr 1
    rw [integral_div]
    congr 1
    rw [integral_add (f := fun t => d.Jdiv_fn t + d.tK_fn t + d.B2_fn t) (g := fun t => ell * (1 - t) ^ 2 / 4 * d.I_fn t)
        ((d.hJdint.integrableOn.add d.hKint.integrableOn).add d.hB2int.integrableOn) hW_int,
      integral_add (f := fun t => d.Jdiv_fn t + d.tK_fn t) (g := d.B2_fn)
        (d.hJdint.integrableOn.add d.hKint.integrableOn) d.hB2int.integrableOn,
      integral_add (f := d.Jdiv_fn) (g := d.tK_fn) d.hJdint.integrableOn d.hKint.integrableOn]
  exact (hstep1.trans hstep2).trans (hstep3.trans_le (ENNReal.ofReal_le_ofReal (by linarith only [d.hE_tot_bd])))

private lemma poly_disk_mid_lp {ell t₀ enDisk : ℝ} (ht₀ : 0 < t₀)
    {n : ℤ} (d : PolyDiskData ell n t₀ enDisk)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀R : r₀ < d.R₀) (hT₀_pos : 0 < d.T r₀)
    (hlev_T : ∀ᵐ x ∂volume.restrict (Ioo r₀ d.R₀),
      d.T x ∈ d.Ureg ∧
      0 < d.I_fn (d.T x) ∧
      4 * Real.pi * d.sArea (d.T x) ≤ d.J_fn (d.T x) * d.I_fn (d.T x) ∧
      d.Jdiv_fn (d.T x) = d.J_fn (d.T x) / (4 * d.T x) ∧
      (d.Bp_fn (d.T x) - d.Bn_fn (d.T x)) ^ 2 ≤ d.B2_fn (d.T x) * d.I_fn (d.T x) ∧
      (2 * Real.pi * |((n : ℝ) - d.flux (d.T x))|) ^ 2 ≤ d.J_fn (d.T x) * d.tK_fn (d.T x) / d.T x) :
    let v_mid : ℝ → ℝ := fun x => Real.pi * x / (t₀ * Real.sqrt (d.T x) * d.I_fn (d.T x))
    let u_mid : ℝ → ℝ := fun x => x * ((d.Bp_fn (d.T x) - d.Bn_fn (d.T x)) / d.I_fn (d.T x))
    MemLp v_mid 2 (volume.restrict (Ioo r₀ d.R₀)) ∧
    MemLp u_mid 2 (volume.restrict (Ioo r₀ d.R₀)) := by
  intro v_mid u_mid
  have hU_m : MeasurableSet d.Ureg := d.hUreg_open.measurableSet
  have hv_mid_m : Measurable v_mid :=
    (measurable_const.mul measurable_id).div
      ((measurable_const.mul d.hT_cont.measurable.sqrt).mul (d.hIm.comp d.hT_cont.measurable))
  have hu_mid_m : Measurable u_mid :=
    measurable_id.mul (((d.hBpm.sub d.hBnm).div d.hIm).comp d.hT_cont.measurable)
  constructor
  · let ΦJ : ℝ → ℝ≥0∞ := d.Ureg.indicator fun t => ENNReal.ofReal (d.Jdiv_fn t / (2 * Real.pi * t₀ ^ 2 * d.I_fn t))
    have hΦJ_m : Measurable ΦJ :=
      (ENNReal.measurable_ofReal.comp (d.hJdm.div (measurable_const.mul d.hIm))).indicator hU_m
    have hlint : ∫⁻ x in Ioo r₀ d.R₀, ENNReal.ofReal (x * v_mid x ^ 2) < ⊤ := by
      have hle : ∀ᵐ x ∂volume.restrict (Ioo r₀ d.R₀),
          ENNReal.ofReal (x * v_mid x ^ 2) ≤ ΦJ (d.T x) * ENNReal.ofReal (2 * Real.pi * x) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo, hlev_T] with x hx ⟨hU, hIpos, hiso, hJd, _, _⟩
        dsimp [ΦJ]; rw [Set.indicator_of_mem hU, ← ENNReal.ofReal_mul (by positivity [d.hJdnn (d.T x), hIpos])]
        apply ENNReal.ofReal_le_ofReal
        have hx_pos : 0 < x := lt_trans hr₀ hx.1
        have hTx_pos : 0 < d.T x := lt_trans hT₀_pos (d.hT_strict ⟨hr₀.le, hr₀R.le⟩ ⟨hr₀.le.trans hx.1.le, hx.2.le⟩ hx.1)
        rw [d.hS_T x ⟨hr₀.le.trans hx.1.le, hx.2.le⟩] at hiso
        have hiso' : Real.pi ^ 2 * x ^ 2 ≤ d.T x * d.Jdiv_fn (d.T x) * d.I_fn (d.T x) := by
          rw [hJd]; field_simp [hTx_pos.ne']; linarith only [hiso]
        dsimp [v_mid]
        have hsq : x * (Real.pi * x / (t₀ * Real.sqrt (d.T x) * d.I_fn (d.T x))) ^ 2 =
            x * (Real.pi ^ 2 * x ^ 2) / (t₀ ^ 2 * d.T x * d.I_fn (d.T x) ^ 2) := by
          rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hTx_pos.le]; ring
        rw [hsq]
        calc x * (Real.pi ^ 2 * x ^ 2) / (t₀ ^ 2 * d.T x * d.I_fn (d.T x) ^ 2)
            ≤ x * (d.T x * d.Jdiv_fn (d.T x) * d.I_fn (d.T x)) / (t₀ ^ 2 * d.T x * d.I_fn (d.T x) ^ 2) := by gcongr
          _ = d.Jdiv_fn (d.T x) / (2 * Real.pi * t₀ ^ 2 * d.I_fn (d.T x)) * (2 * Real.pi * x) := by
              field_simp [Real.pi_pos.ne', ht₀.ne', hTx_pos.ne', hIpos.ne']
      have h1 : ∫⁻ x in Ioo r₀ d.R₀, ENNReal.ofReal (x * v_mid x ^ 2) ≤
          ∫⁻ t in Ioo (d.T r₀) (d.T d.R₀), ΦJ t * ENNReal.ofReal (d.I_fn t) :=
        (lintegral_mono_ae hle).trans_eq (d.hpush_lint hr₀.le hr₀R.le le_rfl hΦJ_m)
      have hind : (fun t => ΦJ t * ENNReal.ofReal (d.I_fn t)) =
          d.Ureg.indicator (fun t => ENNReal.ofReal (d.Jdiv_fn t / (2 * Real.pi * t₀ ^ 2 * d.I_fn t)) * ENNReal.ofReal (d.I_fn t)) := by
        funext t
        by_cases h : t ∈ d.Ureg
        · dsimp only [ΦJ]; rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
        · dsimp only [ΦJ]; rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, zero_mul]
      have h2 : ∫⁻ t in Ioo (d.T r₀) (d.T d.R₀), ΦJ t * ENNReal.ofReal (d.I_fn t) ≤
          ∫⁻ t in d.Ureg, ENNReal.ofReal (d.Jdiv_fn t / (2 * Real.pi * t₀ ^ 2)) := by
        rw [hind, lintegral_indicator hU_m, Measure.restrict_restrict hU_m]
        have h2a : ∫⁻ t in d.Ureg ∩ Ioo (d.T r₀) (d.T d.R₀),
            ENNReal.ofReal (d.Jdiv_fn t / (2 * Real.pi * t₀ ^ 2 * d.I_fn t)) * ENNReal.ofReal (d.I_fn t) ≤
            ∫⁻ t in d.Ureg, ENNReal.ofReal (d.Jdiv_fn t / (2 * Real.pi * t₀ ^ 2 * d.I_fn t)) * ENNReal.ofReal (d.I_fn t) :=
          lintegral_mono_set inter_subset_left
        refine h2a.trans_eq (lintegral_congr_ae ?_)
        filter_upwards [d.hlevel_ae] with t hlev
        rw [← ENNReal.ofReal_mul (by positivity [d.hJdnn t, hlev.1])]
        congr 1; field_simp [Real.pi_pos.ne', ht₀.ne', hlev.1.ne']
      refine (h1.trans h2).trans_lt ?_
      rw [← ofReal_integral_eq_lintegral_ofReal (d.hJdint.integrableOn.div_const _)
        (Eventually.of_forall fun t => by positivity [d.hJdnn t])]
      exact ENNReal.ofReal_lt_top
    rw [memLp_two_iff_integrable_sq hv_mid_m.aestronglyMeasurable]
    refine ⟨(hv_mid_m.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    calc ∫⁻ x in Ioo r₀ d.R₀, ‖v_mid x ^ 2‖ₑ
        ≤ ∫⁻ x in Ioo r₀ d.R₀, ENNReal.ofReal r₀⁻¹ * ENNReal.ofReal (x * v_mid x ^ 2) := by
          refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx => ?_)
          rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by
            have : 1 ≤ r₀⁻¹ * x := by rw [← div_eq_inv_mul, one_le_div hr₀]; exact hx.1.le
            nlinarith only [this, sq_nonneg (v_mid x)])
      _ = ENNReal.ofReal r₀⁻¹ * ∫⁻ x in Ioo r₀ d.R₀, ENNReal.ofReal (x * v_mid x ^ 2) :=
          lintegral_const_mul _ (ENNReal.measurable_ofReal.comp (measurable_id.mul (hv_mid_m.pow_const 2)))
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlint
  · let ΦB : ℝ → ℝ≥0∞ := d.Ureg.indicator fun t => ENNReal.ofReal (d.B2_fn t / (2 * Real.pi * d.I_fn t))
    have hΦB_m : Measurable ΦB :=
      (ENNReal.measurable_ofReal.comp (d.hB2m.div (measurable_const.mul d.hIm))).indicator hU_m
    have hlint : ∫⁻ x in Ioo r₀ d.R₀, ENNReal.ofReal (u_mid x ^ 2 / x) < ⊤ := by
      have hle : ∀ᵐ x ∂volume.restrict (Ioo r₀ d.R₀),
          ENNReal.ofReal (u_mid x ^ 2 / x) ≤ ΦB (d.T x) * ENNReal.ofReal (2 * Real.pi * x) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo, hlev_T] with x hx ⟨hU, hIpos, _, _, hBcs, _⟩
        dsimp [ΦB]; rw [Set.indicator_of_mem hU, ← ENNReal.ofReal_mul (by positivity [d.hB2nn (d.T x), hIpos])]
        apply ENNReal.ofReal_le_ofReal
        have hx_pos : 0 < x := lt_trans hr₀ hx.1
        have hsq : u_mid x ^ 2 / x = x * ((d.Bp_fn (d.T x) - d.Bn_fn (d.T x)) ^ 2 / d.I_fn (d.T x) ^ 2) := by
          dsimp [u_mid]; field_simp [hx_pos.ne', hIpos.ne']
        rw [hsq]
        have hbd1 : (d.Bp_fn (d.T x) - d.Bn_fn (d.T x)) ^ 2 / d.I_fn (d.T x) ^ 2 ≤ d.B2_fn (d.T x) / d.I_fn (d.T x) := by
          rw [div_le_div_iff₀ (sq_pos_of_pos hIpos) hIpos]; nlinarith only [hBcs, hIpos]
        calc _ ≤ x * (d.B2_fn (d.T x) / d.I_fn (d.T x)) := by gcongr
          _ = d.B2_fn (d.T x) / (2 * Real.pi * d.I_fn (d.T x)) * (2 * Real.pi * x) := by
              field_simp [Real.pi_pos.ne', hIpos.ne']
      have h1 : ∫⁻ x in Ioo r₀ d.R₀, ENNReal.ofReal (u_mid x ^ 2 / x) ≤
          ∫⁻ t in Ioo (d.T r₀) (d.T d.R₀), ΦB t * ENNReal.ofReal (d.I_fn t) :=
        (lintegral_mono_ae hle).trans_eq (d.hpush_lint hr₀.le hr₀R.le le_rfl hΦB_m)
      have hind : (fun t => ΦB t * ENNReal.ofReal (d.I_fn t)) =
          d.Ureg.indicator (fun t => ENNReal.ofReal (d.B2_fn t / (2 * Real.pi * d.I_fn t)) * ENNReal.ofReal (d.I_fn t)) := by
        funext t
        by_cases h : t ∈ d.Ureg
        · dsimp only [ΦB]; rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
        · dsimp only [ΦB]; rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, zero_mul]
      have h2 : ∫⁻ t in Ioo (d.T r₀) (d.T d.R₀), ΦB t * ENNReal.ofReal (d.I_fn t) ≤
          ∫⁻ t in d.Ureg, ENNReal.ofReal (d.B2_fn t / (2 * Real.pi)) := by
        rw [hind, lintegral_indicator hU_m, Measure.restrict_restrict hU_m]
        have h2a : ∫⁻ t in d.Ureg ∩ Ioo (d.T r₀) (d.T d.R₀),
            ENNReal.ofReal (d.B2_fn t / (2 * Real.pi * d.I_fn t)) * ENNReal.ofReal (d.I_fn t) ≤
            ∫⁻ t in d.Ureg, ENNReal.ofReal (d.B2_fn t / (2 * Real.pi * d.I_fn t)) * ENNReal.ofReal (d.I_fn t) :=
          lintegral_mono_set inter_subset_left
        refine h2a.trans_eq (lintegral_congr_ae ?_)
        filter_upwards [d.hlevel_ae] with t hlev
        rw [← ENNReal.ofReal_mul (by positivity [d.hB2nn t, hlev.1])]
        congr 1; field_simp [Real.pi_pos.ne', hlev.1.ne']
      refine (h1.trans h2).trans_lt ?_
      rw [← ofReal_integral_eq_lintegral_ofReal (d.hB2int.integrableOn.div_const _)
        (Eventually.of_forall fun t => by positivity [d.hB2nn t])]
      exact ENNReal.ofReal_lt_top
    rw [memLp_two_iff_integrable_sq hu_mid_m.aestronglyMeasurable]
    refine ⟨(hu_mid_m.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    calc ∫⁻ x in Ioo r₀ d.R₀, ‖u_mid x ^ 2‖ₑ
        ≤ ∫⁻ x in Ioo r₀ d.R₀, ENNReal.ofReal d.R₀ * ENNReal.ofReal (u_mid x ^ 2 / x) := by
          refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx => ?_)
          rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _), ← ENNReal.ofReal_mul d.hR₀_pos.le]
          exact ENNReal.ofReal_le_ofReal (by
            have hx_pos : 0 < x := lt_trans hr₀ hx.1
            rw [mul_div_assoc', le_div_iff₀ hx_pos]; nlinarith only [hx.2, sq_nonneg (u_mid x)])
      _ = ENNReal.ofReal d.R₀ * ∫⁻ x in Ioo r₀ d.R₀, ENNReal.ofReal (u_mid x ^ 2 / x) :=
          lintegral_const_mul _ (ENNReal.measurable_ofReal.comp ((hu_mid_m.pow_const 2).div measurable_id))
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlint

private lemma poly_disk_mid_int {ell t₀ enDisk : ℝ} (ht₀ : 0 < t₀)
    {n : ℤ} (d : PolyDiskData ell n t₀ enDisk)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀R : r₀ < d.R₀) (hT₀_pos : 0 < d.T r₀)
    (hlev_T : ∀ᵐ x ∂volume.restrict (Ioo r₀ d.R₀),
      d.T x ∈ d.Ureg ∧
      0 < d.I_fn (d.T x) ∧
      4 * Real.pi * d.sArea (d.T x) ≤ d.J_fn (d.T x) * d.I_fn (d.T x) ∧
      d.Jdiv_fn (d.T x) = d.J_fn (d.T x) / (4 * d.T x) ∧
      (d.Bp_fn (d.T x) - d.Bn_fn (d.T x)) ^ 2 ≤ d.B2_fn (d.T x) * d.I_fn (d.T x) ∧
      (2 * Real.pi * |((n : ℝ) - d.flux (d.T x))|) ^ 2 ≤ d.J_fn (d.T x) * d.tK_fn (d.T x) / d.T x) :
    let f₀ : ℝ := Real.sqrt (d.T r₀) / t₀
    let v_mid : ℝ → ℝ := fun x => Real.pi * x / (t₀ * Real.sqrt (d.T x) * d.I_fn (d.T x))
    let u_mid : ℝ → ℝ := fun x => x * ((d.Bp_fn (d.T x) - d.Bn_fn (d.T x)) / d.I_fn (d.T x))
    (∀ x ∈ Icc r₀ d.R₀, IntegrableOn v_mid (Ioo r₀ x) ∧ ∫ s in Ioo r₀ x, v_mid s = Real.sqrt (d.T x) / t₀ - f₀) ∧
    (∀ x ∈ Icc r₀ d.R₀, IntegrableOn u_mid (Ioo r₀ x) ∧ ∫ s in Ioo r₀ x, u_mid s = d.flux (d.T x) - d.flux (d.T r₀)) := by
  intro f₀ v_mid u_mid
  have hU_m : MeasurableSet d.Ureg := d.hUreg_open.measurableSet
  have hv_mid_m : Measurable v_mid :=
    (measurable_const.mul measurable_id).div
      ((measurable_const.mul d.hT_cont.measurable.sqrt).mul (d.hIm.comp d.hT_cont.measurable))
  have hU_sub_t : ∀ {x : ℝ}, x ∈ Icc r₀ d.R₀ →
      ∀ᵐ t ∂volume.restrict (Ioo (d.T r₀) (d.T x)), t ∈ d.Ureg := fun {x} hx => by
    rw [ae_iff]
    change volume.restrict (Ioo (d.T r₀) (d.T x)) d.Uregᶜ = 0
    rw [Measure.restrict_apply hU_m.compl, inter_comm]
    have hsub : Ioo (d.T r₀) (d.T x) ∩ d.Uregᶜ ⊆ Ioo 0 (t₀ ^ 2) \ d.Ureg := fun t ⟨⟨h1, h2⟩, h3⟩ =>
      ⟨⟨lt_trans hT₀_pos h1, lt_of_lt_of_le h2 (d.hT_mem x ⟨hr₀.le.trans hx.1, hx.2⟩).2⟩, h3⟩
    exact le_antisymm ((measure_mono hsub).trans_eq d.hUreg_null) bot_le
  have hv_mid_int : ∀ x ∈ Icc r₀ d.R₀,
      IntegrableOn v_mid (Ioo r₀ x) ∧
      ∫ s in Ioo r₀ x, v_mid s = Real.sqrt (d.T x) / t₀ - f₀ := by
    intro x hx
    let Φv : ℝ → ℝ≥0∞ := d.Ureg.indicator fun t => ENNReal.ofReal (1 / (2 * t₀ * Real.sqrt t * d.I_fn t))
    have hΦv_m : Measurable Φv :=
      (ENNReal.measurable_ofReal.comp
        (measurable_const.div ((measurable_const.mul measurable_id.sqrt).mul d.hIm))).indicator hU_m
    have hlint' : ∫⁻ s in Ioo r₀ x, ENNReal.ofReal (v_mid s) =
        ∫⁻ t in Ioo (d.T r₀) (d.T x), ENNReal.ofReal (1 / (2 * t₀ * Real.sqrt t)) := by
      have h1 : ∫⁻ s in Ioo r₀ x, ENNReal.ofReal (v_mid s) =
          ∫⁻ s in Ioo r₀ x, Φv (d.T s) * ENNReal.ofReal (2 * Real.pi * s) := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo,
          ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hx.2) hlev_T] with s hs hlev
        dsimp [Φv]; rw [Set.indicator_of_mem hlev.1, ← ENNReal.ofReal_mul (by positivity [ht₀, hlev.2.1])]
        congr 1; dsimp [v_mid]
        have hTpos : 0 < d.T s := lt_trans hT₀_pos
          (d.hT_strict ⟨hr₀.le, hr₀R.le⟩ ⟨(lt_trans hr₀ hs.1).le, (lt_of_lt_of_le hs.2 hx.2).le⟩ hs.1)
        field_simp [ht₀.ne', (Real.sqrt_pos.mpr hTpos).ne', hlev.2.1.ne']
      rw [h1, d.hpush_lint hr₀.le hx.1 hx.2 hΦv_m]
      have hIpos_t : ∀ᵐ t ∂volume.restrict (Ioo (d.T r₀) (d.T x)), t ∈ d.Ureg ∧ 0 < d.I_fn t := by
        have hae_pos : ∀ᵐ t ∂volume.restrict d.Ureg, 0 < d.I_fn t := by
          filter_upwards [d.hlevel_ae] with t ht; exact ht.1
        have hae_sub : ∀ᵐ t ∂volume.restrict (Ioo (d.T r₀) (d.T x) ∩ d.Ureg), 0 < d.I_fn t :=
          ae_restrict_of_ae_restrict_of_subset inter_subset_right hae_pos
        have heq_m : volume.restrict (Ioo (d.T r₀) (d.T x) ∩ d.Ureg) = volume.restrict (Ioo (d.T r₀) (d.T x)) := by
          refine Measure.restrict_congr_set (MeasureTheory.ae_eq_set.mpr ⟨?_, ?_⟩)
          · rw [Set.sdiff_eq_empty.mpr inter_subset_left, measure_empty]
          · have hsub : Ioo (d.T r₀) (d.T x) \ (Ioo (d.T r₀) (d.T x) ∩ d.Ureg) ⊆ Ioo 0 (t₀ ^ 2) \ d.Ureg :=
              fun t ht => ⟨⟨lt_trans hT₀_pos ht.1.1, lt_of_lt_of_le ht.1.2 (d.hT_mem x ⟨hr₀.le.trans hx.1, hx.2⟩).2⟩,
                fun hU => ht.2 ⟨ht.1, hU⟩⟩
            exact measure_mono_null hsub d.hUreg_null
        rw [heq_m] at hae_sub
        filter_upwards [hU_sub_t hx, hae_sub] with t hU hp; exact ⟨hU, hp⟩
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hIpos_t] with t ht ⟨hU, hIp⟩
      have htp : 0 < t := lt_trans hT₀_pos ht.1
      dsimp [Φv]; rw [Set.indicator_of_mem hU, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; field_simp [hIp.ne']
    have hTx_ge : d.T r₀ ≤ d.T x := d.hT_strict.monotoneOn ⟨hr₀.le, hr₀R.le⟩ ⟨hr₀.le.trans hx.1, hx.2⟩ hx.1
    have hf_cont_t : ContinuousOn (fun t : ℝ => 1 / (2 * t₀ * Real.sqrt t)) (Icc (d.T r₀) (d.T x)) :=
      continuousOn_const.div
        (continuousOn_const.mul (continuous_sqrt.continuousOn))
        fun t ht => (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) ht₀) (Real.sqrt_pos.mpr (lt_of_lt_of_le hT₀_pos ht.1))).ne'
    have hf_int_t : IntegrableOn (fun t : ℝ => 1 / (2 * t₀ * Real.sqrt t)) (Ioo (d.T r₀) (d.T x)) :=
      hf_cont_t.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hval_t : ∫ t in Ioo (d.T r₀) (d.T x), 1 / (2 * t₀ * Real.sqrt t) = Real.sqrt (d.T x) / t₀ - f₀ := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hTx_ge]
      have hd : ∀ t ∈ Icc (d.T r₀) (d.T x), HasDerivAt (fun s : ℝ => Real.sqrt s / t₀) (1 / (2 * t₀ * Real.sqrt t)) t := by
        intro t ht
        have htp : 0 < t := lt_of_lt_of_le hT₀_pos ht.1
        exact ((Real.hasDerivAt_sqrt htp.ne').div_const t₀).congr_deriv (by
          field_simp [ht₀.ne', (Real.sqrt_pos.mpr htp).ne'])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hd t (by rwa [uIcc_of_le hTx_ge] at ht))
        (hf_cont_t.intervalIntegrable_of_Icc hTx_ge)]
    have hfin : ∫⁻ s in Ioo r₀ x, ENNReal.ofReal (v_mid s) < ⊤ := by
      rw [hlint', ← ofReal_integral_eq_lintegral_ofReal hf_int_t (Eventually.of_forall fun _ => by positivity)]
      exact ENNReal.ofReal_lt_top
    have hv_nn : ∀ s ∈ Ioo r₀ x, 0 ≤ v_mid s := fun s hs => by
      dsimp [v_mid]; positivity [lt_trans hr₀ hs.1, d.hInn (d.T s)]
    have hv_int : IntegrableOn v_mid (Ioo r₀ x) :=
      ⟨hv_mid_m.aestronglyMeasurable, by
        rw [HasFiniteIntegral]
        refine (lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => by
          rw [← ofReal_norm, Real.norm_of_nonneg (hv_nn s hs)])).trans_lt hfin⟩
    refine ⟨hv_int, ?_⟩
    have h1 := ofReal_integral_eq_lintegral_ofReal hv_int (ae_restrict_of_forall_mem measurableSet_Ioo hv_nn)
    rw [hlint', ← ofReal_integral_eq_lintegral_ofReal hf_int_t (Eventually.of_forall fun _ => by positivity), hval_t] at h1
    exact ENNReal.ofReal_eq_ofReal_iff
      (setIntegral_nonneg measurableSet_Ioo hv_nn)
      (by rw [← hval_t]; exact setIntegral_nonneg measurableSet_Ioo fun _ _ => by positivity) |>.mp h1
  have hu_mid_int : ∀ x ∈ Icc r₀ d.R₀,
      IntegrableOn u_mid (Ioo r₀ x) ∧
      ∫ s in Ioo r₀ x, u_mid s = d.flux (d.T x) - d.flux (d.T r₀) := by
    intro x hx
    let bp : ℝ → ℝ := fun t => max (d.Bp_fn t - d.Bn_fn t) 0
    let bn : ℝ → ℝ := fun t => max (d.Bn_fn t - d.Bp_fn t) 0
    have hpm : Measurable bp := (d.hBpm.sub d.hBnm).max measurable_const
    have hnm : Measurable bn := (d.hBnm.sub d.hBpm).max measurable_const
    have hp_int : IntegrableOn bp d.Ureg :=
      ((d.hBpint.sub d.hBnint).norm).mono' hpm.aestronglyMeasurable
        (Eventually.of_forall fun t => by
          rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
          exact max_le (le_abs_self _) (abs_nonneg _)) |>.integrableOn
    have hn_int : IntegrableOn bn d.Ureg :=
      ((d.hBpint.sub d.hBnint).norm).mono' hnm.aestronglyMeasurable
        (Eventually.of_forall fun t => by
          rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
          dsimp only [Pi.sub_apply]
          exact max_le (by rw [abs_sub_comm]; exact le_abs_self _) (abs_nonneg _)) |>.integrableOn
    have hpart : ∀ (q : ℝ → ℝ), Measurable q → (∀ t, 0 ≤ q t) → IntegrableOn q d.Ureg →
        IntegrableOn (fun s => s * (q (d.T s) / d.I_fn (d.T s))) (Ioo r₀ x) ∧
        ∫ s in Ioo r₀ x, s * (q (d.T s) / d.I_fn (d.T s)) =
          (1 / (2 * Real.pi)) * ∫ t in Ioo (d.T r₀) (d.T x) ∩ d.Ureg, q t := by
      intro q hqm hqnn hqint
      let Φq : ℝ → ℝ≥0∞ := d.Ureg.indicator fun t => ENNReal.ofReal (q t / (2 * Real.pi * d.I_fn t))
      have hΦq_m : Measurable Φq :=
        (ENNReal.measurable_ofReal.comp (hqm.div (measurable_const.mul d.hIm))).indicator hU_m
      have hlint : ∫⁻ s in Ioo r₀ x, ENNReal.ofReal (s * (q (d.T s) / d.I_fn (d.T s))) =
          ∫⁻ t in Ioo (d.T r₀) (d.T x) ∩ d.Ureg, ENNReal.ofReal (q t / (2 * Real.pi)) := by
        have h1 : ∫⁻ s in Ioo r₀ x, ENNReal.ofReal (s * (q (d.T s) / d.I_fn (d.T s))) =
            ∫⁻ s in Ioo r₀ x, Φq (d.T s) * ENNReal.ofReal (2 * Real.pi * s) := by
          refine lintegral_congr_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo,
            ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hx.2) hlev_T] with s hs hlev
          dsimp [Φq]; rw [Set.indicator_of_mem hlev.1, ← ENNReal.ofReal_mul (by positivity [hqnn (d.T s), hlev.2.1])]
          congr 1; field_simp [Real.pi_pos.ne', hlev.2.1.ne']
        rw [h1, d.hpush_lint hr₀.le hx.1 hx.2 hΦq_m]
        have h2 : ∫⁻ t in Ioo (d.T r₀) (d.T x), Φq t * ENNReal.ofReal (d.I_fn t) =
            ∫⁻ t in Ioo (d.T r₀) (d.T x) ∩ d.Ureg,
              ENNReal.ofReal (q t / (2 * Real.pi * d.I_fn t)) * ENNReal.ofReal (d.I_fn t) := by
          rw [show (fun t => Φq t * ENNReal.ofReal (d.I_fn t)) =
              d.Ureg.indicator (fun t => ENNReal.ofReal (q t / (2 * Real.pi * d.I_fn t)) * ENNReal.ofReal (d.I_fn t)) from
            funext fun t => by by_cases h : t ∈ d.Ureg <;> simp [Φq, h],
            lintegral_indicator hU_m, Measure.restrict_restrict hU_m, inter_comm]
        rw [h2]
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_right d.hlevel_ae] with t hlev
        rw [← ENNReal.ofReal_mul (by positivity [hqnn t, d.hInn t])]
        congr 1; field_simp [Real.pi_pos.ne', hlev.1.ne']
      have hq_div_int : IntegrableOn (fun t => q t / (2 * Real.pi)) (Ioo (d.T r₀) (d.T x) ∩ d.Ureg) :=
        (hqint.mono_set inter_subset_right).div_const (2 * Real.pi)
      have hfin : ∫⁻ s in Ioo r₀ x, ENNReal.ofReal (s * (q (d.T s) / d.I_fn (d.T s))) < ⊤ := by
        rw [hlint, ← ofReal_integral_eq_lintegral_ofReal hq_div_int (Eventually.of_forall fun t => by positivity [hqnn t])]
        exact ENNReal.ofReal_lt_top
      have hf_nn : ∀ s ∈ Ioo r₀ x, 0 ≤ s * (q (d.T s) / d.I_fn (d.T s)) := fun s hs =>
        mul_nonneg (lt_trans hr₀ hs.1).le (div_nonneg (hqnn _) (d.hInn _))
      have hf_int : IntegrableOn (fun s => s * (q (d.T s) / d.I_fn (d.T s))) (Ioo r₀ x) :=
        ⟨(measurable_id.mul ((hqm.div d.hIm).comp d.hT_cont.measurable)).aestronglyMeasurable, by
          rw [HasFiniteIntegral]
          exact (lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => by
            rw [← ofReal_norm, Real.norm_of_nonneg (hf_nn s hs)])).trans_lt hfin⟩
      refine ⟨hf_int, ?_⟩
      have h1 := ofReal_integral_eq_lintegral_ofReal hf_int (ae_restrict_of_forall_mem measurableSet_Ioo hf_nn)
      rw [hlint, ← ofReal_integral_eq_lintegral_ofReal hq_div_int (Eventually.of_forall fun t => by positivity [hqnn t])] at h1
      have hval := (ENNReal.ofReal_eq_ofReal_iff
        (setIntegral_nonneg measurableSet_Ioo hf_nn)
        (setIntegral_nonneg (isOpen_Ioo.measurableSet.inter hU_m) fun t _ => by positivity [hqnn t])).mp h1
      rw [hval, integral_div]; ring
    obtain ⟨hpi, hpeq⟩ := hpart bp hpm (fun _ => le_max_right _ _) hp_int
    obtain ⟨hni, hneq⟩ := hpart bn hnm (fun _ => le_max_right _ _) hn_int
    have hsub_fn : ∀ s : ℝ, u_mid s = s * (bp (d.T s) / d.I_fn (d.T s)) - s * (bn (d.T s) / d.I_fn (d.T s)) :=
      fun s => by
        dsimp [u_mid, bp, bn]
        rw [← mul_sub, ← sub_div]
        have : max (d.Bp_fn (d.T s) - d.Bn_fn (d.T s)) 0 - max (d.Bn_fn (d.T s) - d.Bp_fn (d.T s)) 0 =
            d.Bp_fn (d.T s) - d.Bn_fn (d.T s) := by
          rw [show d.Bn_fn (d.T s) - d.Bp_fn (d.T s) = -(d.Bp_fn (d.T s) - d.Bn_fn (d.T s)) by ring]
          rcases le_total 0 (d.Bp_fn (d.T s) - d.Bn_fn (d.T s)) with h | h
          · rw [max_eq_left h, max_eq_right (by linarith only [h])]; ring
          · rw [max_eq_right h, max_eq_left (by linarith only [h])]; ring
        rw [this]
    have hu_int : IntegrableOn u_mid (Ioo r₀ x) := (hpi.sub hni).congr_fun (fun s _ => (hsub_fn s).symm) measurableSet_Ioo
    refine ⟨hu_int, ?_⟩
    have h1 : ∫ s in Ioo r₀ x, u_mid s =
        (∫ s in Ioo r₀ x, s * (bp (d.T s) / d.I_fn (d.T s))) -
        (∫ s in Ioo r₀ x, s * (bn (d.T s) / d.I_fn (d.T s))) := by
      rw [setIntegral_congr_fun measurableSet_Ioo fun s _ => hsub_fn s, integral_sub hpi hni]
    rw [h1, hpeq, hneq, ← mul_sub, ← integral_sub (hp_int.mono_set inter_subset_right) (hn_int.mono_set inter_subset_right)]
    have hdiff_bp : ∫ t in Ioo (d.T r₀) (d.T x) ∩ d.Ureg, (bp t - bn t) =
        ∫ t in Ioo (d.T r₀) (d.T x) ∩ d.Ureg, (d.Bp_fn t - d.Bn_fn t) :=
      setIntegral_congr_fun (isOpen_Ioo.measurableSet.inter hU_m) fun t _ => by
        dsimp [bp, bn]
        rw [show d.Bn_fn t - d.Bp_fn t = -(d.Bp_fn t - d.Bn_fn t) by ring]
        rcases le_total 0 (d.Bp_fn t - d.Bn_fn t) with h | h
        · rw [max_eq_left h, max_eq_right (by linarith only [h])]; ring
        · rw [max_eq_right h, max_eq_left (by linarith only [h])]; ring
    rw [hdiff_bp, ← d.hflux_diff hT₀_pos.le (d.hT_strict.monotoneOn ⟨hr₀.le, hr₀R.le⟩ ⟨hr₀.le.trans hx.1, hx.2⟩ hx.1)
      (d.hT_mem x ⟨hr₀.le.trans hx.1, hx.2⟩).2]
  exact ⟨hv_mid_int, hu_mid_int⟩

private lemma poly_disk_E1 {ell r₀ f₀ fl₀ : ℝ} {n : ℤ} (hell : 0 < ell) (hn : 0 < n)
    (hr₀ : 0 < r₀) (hf₀_pos : 0 < f₀) (hf₀_lt : f₀ < 1) {T₀ t₀ : ℝ}
    (hT₀_pos : 0 < T₀) (hf₀_def : f₀ = Real.sqrt T₀ / t₀)
    {v_ext u_ext : ℝ → ℝ}
    (hfv_1 : ∀ x ∈ Icc (r₀ / 2) r₀, prim (r₀ / 2) v_ext x = (2 * f₀ / r₀) * (x - r₀ / 2))
    (hv_1 : ∀ x ∈ Icc (r₀ / 2) r₀, v_ext x = 2 * f₀ / r₀)
    (hu_1 : ∀ x ∈ Icc (r₀ / 2) r₀, u_ext x = 2 * fl₀ / r₀)
    (hrel_1 : IntegrableOn (fun x => relDens ell (n : ℝ) x (prim (r₀ / 2) v_ext x) (v_ext x)
      (max 0 (min (n : ℝ) (prim (r₀ / 2) u_ext x))) (u_ext x)) (Ioc (r₀ / 2) r₀)) :
    ∫ x in (r₀ / 2)..r₀, relDens ell (n : ℝ) x (prim (r₀ / 2) v_ext x) (v_ext x)
      (max 0 (min (n : ℝ) (prim (r₀ / 2) u_ext x))) (u_ext x) ≤
    (3 / 2 + 2 * (n : ℝ)) * (T₀ / t₀ ^ 2) +
    (4 * Real.log 2) * (fl₀ ^ 2 / r₀ ^ 2) + 3 * ell * r₀ ^ 2 / 32 := by
  have hr₀_half : 0 < r₀ / 2 := half_pos hr₀
  have hlog2_eq : ∀ {c : ℝ}, 0 < c → ∫ x in c..(2 * c), x⁻¹ = Real.log 2 := fun {c} hc => by
    rw [integral_inv_of_pos hc (show 0 < 2 * c by linarith only [hc]), show 2 * c / c = 2 by field_simp [hc.ne']]
  have hrhs_c : ContinuousOn (fun x : ℝ =>
      x * (2 * f₀ / r₀) ^ 2 + 2 * (n : ℝ) * ((2 * f₀ / r₀) * (x - r₀ / 2)) * (2 * f₀ / r₀) +
      (2 * fl₀ / r₀) ^ 2 * x⁻¹ + ell * x / 4) (Icc (r₀ / 2) r₀) :=
    (((continuousOn_id.mul continuousOn_const).add
      ((continuousOn_const.mul (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))).mul continuousOn_const)).add
      (continuousOn_const.mul (continuousOn_id.inv₀ fun (x : ℝ) (hx : x ∈ Icc (r₀ / 2) r₀) => (lt_of_lt_of_le hr₀_half hx.1).ne'))).add
      ((continuousOn_const.mul continuousOn_id).div_const 4)
  rw [intervalIntegral.integral_of_le (by linarith only [hr₀])]
  have hle := setIntegral_mono_on hrel_1
    (hrhs_c.integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc fun x hx => by
    have hxm : x ∈ Icc (r₀ / 2) r₀ := Ioc_subset_Icc_self hx
    have hxp : 0 < x := lt_of_lt_of_le hr₀_half hxm.1
    rw [hfv_1 x hxm, hv_1 x hxm, hu_1 x hxm]
    set q' := (n : ℝ) - max 0 (min (n : ℝ) (prim (r₀ / 2) u_ext x))
    have hq'0 : 0 ≤ q' := by
      dsimp [q']; linarith only [max_le (show (0 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn.le) (min_le_left (n : ℝ) (prim (r₀ / 2) u_ext x))]
    have hq'n : q' ≤ (n : ℝ) := by dsimp [q']; linarith only [le_max_left (0 : ℝ) (min (n : ℝ) (prim (r₀ / 2) u_ext x))]
    have hf0_le : 0 ≤ (2 * f₀ / r₀) * (x - r₀ / 2) := by positivity [hxm.1]
    have hf1_le : (2 * f₀ / r₀) * (x - r₀ / 2) ≤ 1 := by
      have : (2 * f₀ / r₀) * (x - r₀ / 2) ≤ (2 * f₀ / r₀) * (r₀ / 2) := by gcongr; linarith only [hxm.2]
      have : (2 * f₀ / r₀) * (r₀ / 2) = f₀ := by field_simp [hr₀.ne']
      linarith only [hf₀_lt, ‹(2 * f₀ / r₀) * (x - r₀ / 2) ≤ (2 * f₀ / r₀) * (r₀ / 2)›, this]
    unfold relDens
    have hm1 : (max 0 (2 * f₀ / r₀ - q' * ((2 * f₀ / r₀) * (x - r₀ / 2)) / x)) ^ 2 ≤ (2 * f₀ / r₀) ^ 2 :=
      pow_le_pow_left₀ (le_max_left _ _) (max_le (by positivity) (by
        linarith only [show 0 ≤ q' * ((2 * f₀ / r₀) * (x - r₀ / 2)) / x by positivity])) 2
    have hw1 : wPot ((2 * f₀ / r₀) * (x - r₀ / 2)) ^ 2 ≤ 1 / 4 := by
      unfold wPot
      have h1 : 0 ≤ (1 - ((2 * f₀ / r₀) * (x - r₀ / 2)) ^ 2) / 2 := by nlinarith only [hf0_le, hf1_le]
      have h2 : (1 - ((2 * f₀ / r₀) * (x - r₀ / 2)) ^ 2) / 2 ≤ 1 / 2 := by nlinarith only [sq_nonneg ((2 * f₀ / r₀) * (x - r₀ / 2))]
      nlinarith only [h1, h2]
    rw [div_eq_mul_inv ((2 * fl₀ / r₀) ^ 2) x]
    have hv0 : 0 ≤ 2 * f₀ / r₀ := by positivity
    have hs1 : x * (max 0 (2 * f₀ / r₀ - q' * ((2 * f₀ / r₀) * (x - r₀ / 2)) / x)) ^ 2 ≤ x * (2 * f₀ / r₀) ^ 2 :=
      mul_le_mul_of_nonneg_left hm1 hxp.le
    have hs2 : 2 * q' * ((2 * f₀ / r₀) * (x - r₀ / 2)) * (2 * f₀ / r₀) ≤
        2 * (n : ℝ) * ((2 * f₀ / r₀) * (x - r₀ / 2)) * (2 * f₀ / r₀) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hq'n]) hf0_le) hv0
    have hs4 : ell * x * wPot ((2 * f₀ / r₀) * (x - r₀ / 2)) ^ 2 ≤ ell * x / 4 := by
      have := mul_le_mul_of_nonneg_left hw1 (mul_nonneg hell.le hxp.le)
      linarith only [this]
    linarith only [hs1, hs2, hs4]
  refine hle.trans ?_
  rw [← intervalIntegral.integral_of_le (by linarith only [hr₀])]
  have hi_inv : ∫ x in (r₀ / 2)..r₀, x⁻¹ = Real.log 2 := by
    simpa [show 2 * (r₀ / 2) = r₀ by ring] using hlog2_eq hr₀_half
  have hi_x : ∫ x in (r₀ / 2)..r₀, x = 3 * r₀ ^ 2 / 8 := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := r₀ / 2) (b := r₀)
      (f := fun s : ℝ => s ^ 2 / 2) (f' := fun s : ℝ => s)
      (fun s _ => ((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by simp))
      (continuous_id.intervalIntegrable _ _)
    rw [this]; ring
  have hi_dx : ∫ x in (r₀ / 2)..r₀, (x - r₀ / 2) = r₀ ^ 2 / 8 := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := r₀ / 2) (b := r₀)
      (f := fun s : ℝ => (s - r₀ / 2) ^ 2 / 2) (f' := fun s => s - r₀ / 2)
      (fun s _ => ((((hasDerivAt_id s).sub_const (r₀ / 2)).pow 2).div_const 2).congr_deriv (by simp))
      ((continuous_id.sub continuous_const).intervalIntegrable _ _)
    rw [this]; ring
  have h_le_r0 : r₀ / 2 ≤ r₀ := by linarith only [hr₀]
  have hii1 : IntervalIntegrable (fun x : ℝ => x * (2 * f₀ / r₀) ^ 2) volume (r₀ / 2) r₀ :=
    (continuousOn_id.mul continuousOn_const).intervalIntegrable_of_Icc h_le_r0
  have hii2 : IntervalIntegrable (fun x : ℝ => 2 * (n : ℝ) * ((2 * f₀ / r₀) * (x - r₀ / 2)) * (2 * f₀ / r₀)) volume (r₀ / 2) r₀ :=
    ((continuousOn_const.mul (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))).mul continuousOn_const).intervalIntegrable_of_Icc h_le_r0
  have hii3 : IntervalIntegrable (fun x : ℝ => (2 * fl₀ / r₀) ^ 2 * x⁻¹) volume (r₀ / 2) r₀ :=
    (continuousOn_const.mul (continuousOn_id.inv₀ fun (x : ℝ) (hx : x ∈ Icc (r₀ / 2) r₀) => (lt_of_lt_of_le hr₀_half hx.1).ne')).intervalIntegrable_of_Icc h_le_r0
  have hii4 : IntervalIntegrable (fun x : ℝ => ell * x / 4) volume (r₀ / 2) r₀ :=
    ((continuousOn_const.mul continuousOn_id).div_const 4).intervalIntegrable_of_Icc h_le_r0
  rw [intervalIntegral.integral_add ((hii1.add hii2).add hii3) hii4,
    intervalIntegral.integral_add (hii1.add hii2) hii3,
    intervalIntegral.integral_add hii1 hii2]
  rw [intervalIntegral.integral_mul_const,
    show (∫ x in (r₀ / 2)..r₀, 2 * (n : ℝ) * ((2 * f₀ / r₀) * (x - r₀ / 2)) * (2 * f₀ / r₀)) =
      (2 * (n : ℝ) * (2 * f₀ / r₀) ^ 2) * ∫ x in (r₀ / 2)..r₀, (x - r₀ / 2) by
      rw [← intervalIntegral.integral_const_mul]; exact intervalIntegral.integral_congr fun _ _ => by ring,
    intervalIntegral.integral_const_mul,
    show (∫ x in (r₀ / 2)..r₀, ell * x / 4) = (ell / 4) * ∫ x in (r₀ / 2)..r₀, x by
      rw [← intervalIntegral.integral_const_mul]; exact intervalIntegral.integral_congr fun _ _ => by ring,
    hi_x, hi_dx, hi_inv]
  have hf0_sq : f₀ ^ 2 = T₀ / t₀ ^ 2 := by rw [hf₀_def, div_pow, Real.sq_sqrt hT₀_pos.le]
  have hcalc : 3 * r₀ ^ 2 / 8 * (2 * f₀ / r₀) ^ 2 +
      2 * (n : ℝ) * (2 * f₀ / r₀) ^ 2 * (r₀ ^ 2 / 8) +
      (2 * fl₀ / r₀) ^ 2 * Real.log 2 + ell / 4 * (3 * r₀ ^ 2 / 8) =
      (3 / 2 + (n : ℝ)) * (T₀ / t₀ ^ 2) +
      4 * Real.log 2 * (fl₀ ^ 2 / r₀ ^ 2) + 3 * ell * r₀ ^ 2 / 32 := by
    rw [← hf0_sq]; field_simp [hr₀.ne']; ring
  rw [hcalc]
  have hnt : 0 ≤ (n : ℝ) * (T₀ / t₀ ^ 2) :=
    mul_nonneg (by exact_mod_cast hn.le) (div_nonneg hT₀_pos.le (sq_nonneg t₀))
  linarith only [hnt]

lemma poly_disk_lower_bound {ell : ℝ} (hell : 0 < ell) (hell1 : ell < 1)
    {n : ℤ} (hn : 0 < n) {pRe pIm : Polynomial (Polynomial ℝ)} {A1 A2 : ℂ → ℝ}
    (hA1 : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) A1)
    (hA2 : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) A2)
    {R t₀ : ℝ} (hR : 0 < R) (ht₀ : 0 < t₀) (ht₀1 : t₀ < 1)
    (hbd : ∀ p ∈ closedBall2 R, p.1 ^ 2 + p.2 ^ 2 = R ^ 2 →
      t₀ ^ 2 < poly2Eval pRe p ^ 2 + poly2Eval pIm p ^ 2)
    (hwind :
      let P : ℂ → ℂ := fun z => ⟨poly2Eval pRe (z.re, z.im), poly2Eval pIm (z.re, z.im)⟩
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (starRingEnd ℂ (P ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) /
            (‖P ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ : ℂ)) *
          deriv (fun t : ℝ => P ((R : ℂ) * Complex.exp (Complex.I * (t : ℂ))) /
            (‖P ((R : ℂ) * Complex.exp (Complex.I * (t : ℂ)))‖ : ℂ)) θ).im =
        2 * Real.pi * (n : ℝ)) :
    let P : ℂ → ℂ := fun z => ⟨poly2Eval pRe (z.re, z.im), poly2Eval pIm (z.re, z.im)⟩
    t₀ ^ 2 * radInf ell n ≤ ∫ z in Metric.ball (0 : ℂ) R, dens ell (P, A1, A2) z := by
  intro P
  set enDisk : ℝ := ∫ z in Metric.ball (0 : ℂ) R, dens ell (P, A1, A2) z
  obtain ⟨d⟩ := poly_disk_pushforward hell hell1 hn hA1 hA2 hR ht₀ ht₀1 hbd hwind
  -- Helper: pull back `d.hlevel_ae` onto `Ioo r₀ R₀` for any `r₀ ∈ (0, R₀)`
  have hpull_props : ∀ {r₀ : ℝ}, 0 < r₀ → r₀ < d.R₀ →
      ∀ᵐ x ∂volume.restrict (Ioo r₀ d.R₀),
        d.T x ∈ d.Ureg ∧
        0 < d.I_fn (d.T x) ∧
        4 * Real.pi * d.sArea (d.T x) ≤ d.J_fn (d.T x) * d.I_fn (d.T x) ∧
        d.Jdiv_fn (d.T x) = d.J_fn (d.T x) / (4 * d.T x) ∧
        (d.Bp_fn (d.T x) - d.Bn_fn (d.T x)) ^ 2 ≤ d.B2_fn (d.T x) * d.I_fn (d.T x) ∧
        (2 * Real.pi * |((n : ℝ) - d.flux (d.T x))|) ^ 2 ≤ d.J_fn (d.T x) * d.tK_fn (d.T x) / d.T x :=
    fun hr₀ hr₀R => poly_disk_pull_props d hr₀ hr₀R
  -- Main estimate for any `r₀ ∈ (0, R₀)` and `r₂ > R₀`
  have hmain_r0_r2 : ∀ {r₀ r₂ : ℝ}, 0 < r₀ → r₀ < d.R₀ → d.R₀ < r₂ →
      t₀ ^ 2 * radInf ell n ≤ enDisk +
        Real.pi * t₀ ^ 2 * ((3 / 2 + 2 * (n : ℝ)) * (d.T r₀ / t₀ ^ 2) +
          (4 * Real.log 2) * (d.MB' ^ 2 / 4 * r₀ ^ 2) +
          ell * r₀ ^ 2 / 8 +
          ((n : ℝ) - d.flux (t₀ ^ 2)) ^ 2 * Real.log 2 / r₂ ^ 2) := by
    intro r₀ r₂ hr₀ hr₀R hRr₂
    have hT₀_pos : 0 < d.T r₀ := by
      rw [← d.hT_0]; exact d.hT_strict ⟨le_rfl, d.hR₀_pos.le⟩ ⟨hr₀.le, hr₀R.le⟩ hr₀
    have hT₀_lt : d.T r₀ < t₀ ^ 2 := by
      rw [← d.hT_top]; exact d.hT_strict ⟨hr₀.le, hr₀R.le⟩ ⟨d.hR₀_pos.le, le_rfl⟩ hr₀R
    have h01_ext : r₀ / 2 < 2 * r₂ := by linarith
    have hr₀_half : 0 < r₀ / 2 := half_pos hr₀
    let f₀ : ℝ := Real.sqrt (d.T r₀) / t₀
    have hf₀_pos : 0 < f₀ := div_pos (Real.sqrt_pos.mpr hT₀_pos) ht₀
    have hf₀_lt : f₀ < 1 := by
      dsimp [f₀]; rw [div_lt_one ht₀]
      calc Real.sqrt (d.T r₀) < Real.sqrt (t₀ ^ 2) := Real.sqrt_lt_sqrt hT₀_pos.le hT₀_lt
        _ = t₀ := Real.sqrt_sq ht₀.le
    let bAvg : ℝ → ℝ := fun t => (d.Bp_fn t - d.Bn_fn t) / d.I_fn t
    let v_mid : ℝ → ℝ := fun x => Real.pi * x / (t₀ * Real.sqrt (d.T x) * d.I_fn (d.T x))
    let u_mid : ℝ → ℝ := fun x => x * bAvg (d.T x)
    let v_ext : ℝ → ℝ := fun x =>
      if x ≤ r₀ then 2 * f₀ / r₀
      else if x ≤ d.R₀ then v_mid x
      else 0
    let u_ext : ℝ → ℝ := fun x =>
      if x ≤ r₀ then 2 * d.flux (d.T r₀) / r₀
      else if x ≤ d.R₀ then u_mid x
      else if x ≤ r₂ then 0
      else ((n : ℝ) - d.flux (t₀ ^ 2)) / r₂
    have hv_mid_m : Measurable v_mid :=
      (measurable_const.mul measurable_id).div
        ((measurable_const.mul d.hT_cont.measurable.sqrt).mul (d.hIm.comp d.hT_cont.measurable))
    have hu_mid_m : Measurable u_mid :=
      measurable_id.mul (((d.hBpm.sub d.hBnm).div d.hIm).comp d.hT_cont.measurable)
    have hv_ext_m : Measurable v_ext :=
      measurable_const.ite measurableSet_Iic (hv_mid_m.ite measurableSet_Iic measurable_const)
    have hu_ext_m : Measurable u_ext :=
      measurable_const.ite measurableSet_Iic
        (hu_mid_m.ite measurableSet_Iic (measurable_const.ite measurableSet_Iic measurable_const))
    have hlev_T := hpull_props hr₀ hr₀R
    have hIoo_ae_Ioc : (Ioo r₀ d.R₀ : Set ℝ) =ᵐ[volume] Ioc r₀ d.R₀ := Ioo_ae_eq_Ioc
    -- `v_mid` and `u_mid` integrals and L² bounds via `d.hpush_lint`
    have hU_m : MeasurableSet d.Ureg := d.hUreg_open.measurableSet
    obtain ⟨hv_mid_int, hu_mid_int⟩ := poly_disk_mid_int ht₀ d hr₀ hr₀R hT₀_pos hlev_T
    -- L² integrability on `(r₀, R₀)` for `v_mid` and `u_mid`
    have hE_mid_lint : ∫⁻ x in Ioo r₀ d.R₀,
        ENNReal.ofReal (Real.pi * t₀ ^ 2 *
          relDens ell (n : ℝ) x (Real.sqrt (d.T x) / t₀) (v_mid x) (max 0 (min (n : ℝ) (d.flux (d.T x)))) (u_mid x)) ≤
        ENNReal.ofReal enDisk :=
      poly_disk_E_mid_lint hell ht₀ ht₀1 hn d hr₀ hr₀R hT₀_pos hlev_T
    -- MemLp 2 bounds for `v_ext` and `u_ext` on `Ioc (r₀/2) (2*r₂)`
    obtain ⟨hv_mid_lp, hu_mid_lp⟩ := poly_disk_mid_lp ht₀ d hr₀ hr₀R hT₀_pos hlev_T
    -- Combine piecewise `MemLp 2` on `Ioc (r₀/2) (2*r₂)`
    have hsplit_lp : ∀ (g : ℝ → ℝ), Measurable g →
        IntegrableOn (fun x => g x ^ 2) (Ioc (r₀ / 2) r₀) →
        IntegrableOn (fun x => g x ^ 2) (Ioo r₀ d.R₀) →
        IntegrableOn (fun x => g x ^ 2) (Ioc d.R₀ r₂) →
        IntegrableOn (fun x => g x ^ 2) (Ioc r₂ (2 * r₂)) →
        MemLp g 2 (volume.restrict (Ioc (r₀ / 2) (2 * r₂))) := fun g hgm h1 h2 h3 h4 => by
      rw [memLp_two_iff_integrable_sq hgm.aestronglyMeasurable]
      have h2' : IntegrableOn (fun x => g x ^ 2) (Ioc r₀ d.R₀) := h2.congr_set_ae hIoo_ae_Ioc.symm
      have h12 : IntegrableOn (fun x => g x ^ 2) (Ioc (r₀ / 2) d.R₀) := by
        rw [← Ioc_union_Ioc_eq_Ioc (by linarith) hr₀R.le]; exact h1.union h2'
      have h123 : IntegrableOn (fun x => g x ^ 2) (Ioc (r₀ / 2) r₂) := by
        rw [← Ioc_union_Ioc_eq_Ioc (by linarith) hRr₂.le]; exact h12.union h3
      rw [← Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith : r₂ ≤ 2 * r₂)]; exact h123.union h4
    have hv_ext_lp : MemLp v_ext 2 (volume.restrict (Ioc (r₀ / 2) (2 * r₂))) :=
      hsplit_lp v_ext hv_ext_m
        (IntegrableOn.congr_fun
          (integrableOn_const (C := (2 * f₀ / r₀) ^ 2) (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
          (fun x hx => by simp [v_ext, hx.2]) measurableSet_Ioc)
        (IntegrableOn.congr_fun
          ((memLp_two_iff_integrable_sq hv_mid_m.aestronglyMeasurable).mp hv_mid_lp)
          (fun x hx => by simp [v_ext, not_le.mpr hx.1, hx.2.le]) measurableSet_Ioo)
        (IntegrableOn.congr_fun
          (integrableOn_const (C := (0 : ℝ)) (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
          (fun x hx => by simp [v_ext, not_le.mpr (lt_trans hr₀R hx.1), not_le.mpr hx.1]) measurableSet_Ioc)
        (IntegrableOn.congr_fun
          (integrableOn_const (C := (0 : ℝ)) (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
          (fun x hx => by simp [v_ext, not_le.mpr (lt_trans hr₀R (lt_trans hRr₂ hx.1)), not_le.mpr (lt_trans hRr₂ hx.1)]) measurableSet_Ioc)
    have hu_ext_lp : MemLp u_ext 2 (volume.restrict (Ioc (r₀ / 2) (2 * r₂))) :=
      hsplit_lp u_ext hu_ext_m
        (IntegrableOn.congr_fun
          (integrableOn_const (C := (2 * d.flux (d.T r₀) / r₀) ^ 2) (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
          (fun x hx => by simp [u_ext, hx.2]) measurableSet_Ioc)
        (IntegrableOn.congr_fun
          ((memLp_two_iff_integrable_sq hu_mid_m.aestronglyMeasurable).mp hu_mid_lp)
          (fun x hx => by simp [u_ext, not_le.mpr hx.1, hx.2.le]) measurableSet_Ioo)
        (IntegrableOn.congr_fun
          (integrableOn_const (C := (0 : ℝ)) (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
          (fun x hx => by simp [u_ext, not_le.mpr (lt_trans hr₀R hx.1), not_le.mpr hx.1, hx.2]) measurableSet_Ioc)
        (IntegrableOn.congr_fun
          (integrableOn_const (C := (((n : ℝ) - d.flux (t₀ ^ 2)) / r₂) ^ 2) (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
          (fun x hx => by simp [u_ext, not_le.mpr (lt_trans hr₀R (lt_trans hRr₂ hx.1)), not_le.mpr (lt_trans hRr₂ hx.1), not_le.mpr hx.1]) measurableSet_Ioc)
    have hv_ext_int := integrableOn_Ioc_of_memLp_two hv_ext_lp
    have hu_ext_int := integrableOn_Ioc_of_memLp_two hu_ext_lp
    have hv_ii : ∀ {a b : ℝ}, r₀ / 2 ≤ a → a ≤ b → b ≤ 2 * r₂ → IntervalIntegrable v_ext volume a b :=
      fun ha hab hb => (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (hv_ext_int.mono_set (Ioc_subset_Ioc ha hb))
    have hu_ii : ∀ {a b : ℝ}, r₀ / 2 ≤ a → a ≤ b → b ≤ 2 * r₂ → IntervalIntegrable u_ext volume a b :=
      fun ha hab hb => (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (hu_ext_int.mono_set (Ioc_subset_Ioc ha hb))
    have hv_ext_nn : ∀ᵐ x ∂volume.restrict (Ioc (r₀ / 2) (2 * r₂)), 0 ≤ v_ext x :=
      ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => by
        dsimp [v_ext]; split_ifs with h1 h2
        · positivity
        · dsimp [v_mid]; positivity [lt_trans hr₀_half hx.1, d.hInn (d.T x)]
        · exact le_rfl
    -- Exact primitives `prim (r₀/2) v_ext` and `prim (r₀/2) u_ext` on all 4 intervals
    have hfv_1 : ∀ x ∈ Icc (r₀ / 2) r₀, prim (r₀ / 2) v_ext x = (2 * f₀ / r₀) * (x - r₀ / 2) := fun x hx => by
      dsimp [prim]; rw [intervalIntegral.integral_of_le hx.1]
      rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => 2 * f₀ / r₀) fun s hs => by simp [v_ext, hs.2.trans hx.2]]
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hx.1)]; ring
    have hfv_2 : ∀ x ∈ Icc r₀ d.R₀, prim (r₀ / 2) v_ext x = Real.sqrt (d.T x) / t₀ := fun x hx => by
      dsimp [prim]
      rw [← intervalIntegral.integral_add_adjacent_intervals (μ := volume) (b := r₀)
        (hv_ii le_rfl (by linarith) (by linarith)) (hv_ii (by linarith) hx.1 (by linarith [hx.2]))]
      have h1 : ∫ s in (r₀ / 2)..r₀, v_ext s = f₀ := by
        have := hfv_1 r₀ ⟨by linarith, le_rfl⟩; dsimp [prim] at this; rw [this]; field_simp [hr₀.ne']; ring
      have h2 : ∫ s in r₀..x, v_ext s = Real.sqrt (d.T x) / t₀ - f₀ := by
        rw [intervalIntegral.integral_of_le hx.1, integral_Ioc_eq_integral_Ioo,
          setIntegral_congr_fun measurableSet_Ioo (g := v_mid) fun s hs => by simp [v_ext, not_le.mpr hs.1, hs.2.le.trans hx.2],
          (hv_mid_int x hx).2]
      rw [h1, h2]; ring
    have hfv_3 : ∀ x ∈ Icc d.R₀ (2 * r₂), prim (r₀ / 2) v_ext x = 1 := fun x hx => by
      dsimp [prim]
      rw [← intervalIntegral.integral_add_adjacent_intervals (μ := volume) (b := d.R₀)
        (hv_ii le_rfl (by linarith) (by linarith)) (hv_ii (by linarith) hx.1 hx.2)]
      have h1 : ∫ s in (r₀ / 2)..d.R₀, v_ext s = 1 := by
        have := hfv_2 d.R₀ ⟨hr₀R.le, le_rfl⟩; dsimp [prim] at this
        rw [this, d.hT_top, Real.sqrt_sq ht₀.le, div_self ht₀.ne']
      have h2 : ∫ s in d.R₀..x, v_ext s = 0 := by
        rw [intervalIntegral.integral_of_le hx.1,
          setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (0 : ℝ)) fun s hs => by simp [v_ext, not_le.mpr (lt_trans hr₀R hs.1), not_le.mpr hs.1],
          integral_zero]
      rw [h1, h2, add_zero]
    have hau_1 : ∀ x ∈ Icc (r₀ / 2) r₀, prim (r₀ / 2) u_ext x = (2 * d.flux (d.T r₀) / r₀) * (x - r₀ / 2) := fun x hx => by
      dsimp [prim]; rw [intervalIntegral.integral_of_le hx.1]
      rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => 2 * d.flux (d.T r₀) / r₀) fun s hs => by simp [u_ext, hs.2.trans hx.2]]
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hx.1)]; ring
    have hau_2 : ∀ x ∈ Icc r₀ d.R₀, prim (r₀ / 2) u_ext x = d.flux (d.T x) := fun x hx => by
      dsimp [prim]
      rw [← intervalIntegral.integral_add_adjacent_intervals (μ := volume) (b := r₀)
        (hu_ii le_rfl (by linarith) (by linarith)) (hu_ii (by linarith) hx.1 (by linarith [hx.2]))]
      have h1 : ∫ s in (r₀ / 2)..r₀, u_ext s = d.flux (d.T r₀) := by
        have := hau_1 r₀ ⟨by linarith, le_rfl⟩; dsimp [prim] at this; rw [this]; field_simp [hr₀.ne']; ring
      have h2 : ∫ s in r₀..x, u_ext s = d.flux (d.T x) - d.flux (d.T r₀) := by
        rw [intervalIntegral.integral_of_le hx.1, integral_Ioc_eq_integral_Ioo,
          setIntegral_congr_fun measurableSet_Ioo (g := u_mid) fun s hs => by simp [u_ext, not_le.mpr hs.1, hs.2.le.trans hx.2],
          (hu_mid_int x hx).2]
      rw [h1, h2]; ring
    have hau_3 : ∀ x ∈ Icc d.R₀ r₂, prim (r₀ / 2) u_ext x = d.flux (t₀ ^ 2) := fun x hx => by
      dsimp [prim]
      rw [← intervalIntegral.integral_add_adjacent_intervals (μ := volume) (b := d.R₀)
        (hu_ii le_rfl (by linarith) (by linarith)) (hu_ii (by linarith) hx.1 (by linarith [hx.2]))]
      have h1 : ∫ s in (r₀ / 2)..d.R₀, u_ext s = d.flux (t₀ ^ 2) := by
        have := hau_2 d.R₀ ⟨hr₀R.le, le_rfl⟩; dsimp [prim] at this; rwa [d.hT_top] at this
      have h2 : ∫ s in d.R₀..x, u_ext s = 0 := by
        rw [intervalIntegral.integral_of_le hx.1,
          setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (0 : ℝ)) fun s hs => by simp [u_ext, not_le.mpr (lt_trans hr₀R hs.1), not_le.mpr hs.1, hs.2.trans hx.2],
          integral_zero]
      rw [h1, h2, add_zero]
    have hf1_ext : prim (r₀ / 2) v_ext (2 * r₂) = 1 := hfv_3 (2 * r₂) ⟨by linarith, le_rfl⟩
    have ha1_ext : prim (r₀ / 2) u_ext (2 * r₂) = (n : ℝ) := by
      dsimp [prim]
      rw [← intervalIntegral.integral_add_adjacent_intervals (μ := volume) (b := r₂)
        (hu_ii le_rfl (by linarith) (by linarith)) (hu_ii (by linarith) (by linarith) le_rfl)]
      have h1 : ∫ s in (r₀ / 2)..r₂, u_ext s = d.flux (t₀ ^ 2) := hau_3 r₂ ⟨hRr₂.le, le_rfl⟩
      have h2 : ∫ s in r₂..(2 * r₂), u_ext s = (n : ℝ) - d.flux (t₀ ^ 2) := by
        rw [intervalIntegral.integral_of_le (by linarith),
          setIntegral_congr_fun measurableSet_Ioc (g := fun _ => ((n : ℝ) - d.flux (t₀ ^ 2)) / r₂) fun s hs => by
            simp [u_ext, not_le.mpr (lt_trans hr₀R (lt_trans hRr₂ hs.1)), not_le.mpr (lt_trans hRr₂ hs.1), not_le.mpr hs.1],
          setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
        have hr2p : 0 < r₂ := lt_trans d.hR₀_pos hRr₂
        field_simp [hr2p.ne']; ring
      rw [h1, h2]; ring
    -- Clamp `u_ext` to `[0, n]`, run `exists_genuine_radial_le_relaxed` → `radInf_le_of_C1_radial`
    obtain ⟨u_cl, hu_cl_lp, hu_cl_abs, hu_cl_prim⟩ :=
      exists_clamp_pair h01_ext (by exact_mod_cast hn.le) hu_ext_lp ha1_ext
    have ha1_cl : prim (r₀ / 2) u_cl (2 * r₂) = (n : ℝ) := by
      rw [hu_cl_prim (2 * r₂) ⟨h01_ext.le, le_rfl⟩, ha1_ext, min_self, max_eq_right (by exact_mod_cast hn.le)]
    obtain ⟨f, a, vc, uc, hvc_cont, huc_cont, hf_eq_p, ha_eq_p, _,
      hf0, hf1, ha0, ha1, hf_bd, ha_bd, hrad_le_rel⟩ :=
      exists_genuine_radial_le_relaxed hell hell1 (by exact_mod_cast hn) hr₀_half h01_ext
        v_ext u_cl hv_ext_lp hu_cl_lp hv_ext_nn hf1_ext ha1_cl
    have hn_eq : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by
      have : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn.le
      exact_mod_cast this
    have hrad_bd := radInf_le_of_C1_radial hell (k := n.toNat) (by omega) hr₀_half h01_ext
      hvc_cont huc_cont hf_eq_p ha_eq_p hf0 hf1
      ha0 (by rwa [hn_eq]) hf_bd (fun r hr => by rw [hn_eq]; exact ha_bd r hr)
    rw [Int.toNat_of_nonneg hn.le, hn_eq] at hrad_bd
    have hrad_step : radInf ell n ≤ Real.pi * (relEnergy ell (n : ℝ) (r₀ / 2) (2 * r₂) v_ext u_cl + ell * r₀ ^ 2 / 32) := by
      refine hrad_bd.trans (mul_le_mul_of_nonneg_left (add_le_add hrad_le_rel (by ring_nf; rfl)) Real.pi_pos.le)
    -- Bound `relEnergy` on each of the 4 intervals!
    let φ_rel : ℝ → ℝ := fun x =>
      relDens ell (n : ℝ) x (prim (r₀ / 2) v_ext x) (v_ext x) (prim (r₀ / 2) u_cl x) (u_cl x)
    have hφ_le_cl : ∀ x ∈ Icc (r₀ / 2) (2 * r₂),
        φ_rel x ≤ relDens ell (n : ℝ) x (prim (r₀ / 2) v_ext x) (v_ext x)
          (max 0 (min (n : ℝ) (prim (r₀ / 2) u_ext x))) (u_ext x) := fun x hx => by
      dsimp [φ_rel]; rw [hu_cl_prim x hx]; unfold relDens
      have hsq : u_cl x ^ 2 ≤ u_ext x ^ 2 := by
        rw [← sq_abs (u_cl x), ← sq_abs (u_ext x)]; exact pow_le_pow_left₀ (abs_nonneg _) (hu_cl_abs x) 2
      gcongr; exact (lt_of_lt_of_le hr₀_half hx.1).le
    have hrel_int : ∀ {a b : ℝ}, r₀ / 2 ≤ a → a ≤ b → b ≤ 2 * r₂ →
        IntegrableOn (fun x => relDens ell (n : ℝ) x (prim (r₀ / 2) v_ext x) (v_ext x)
          (max 0 (min (n : ℝ) (prim (r₀ / 2) u_ext x))) (u_ext x)) (Ioc a b) := by
      intro a b ha hab hb
      have hbd_int : IntegrableOn (fun x => 2 * (x * v_ext x ^ 2) + 2 * ((n : ℝ) ^ 2 / x) + u_ext x ^ 2 / x + ell * x / 4) (Ioc a b) := by
        have h1 : IntegrableOn (fun x => x * v_ext x ^ 2) (Ioc a b) :=
          (IntegrableOn.mono_set ((memLp_two_iff_integrable_sq hv_ext_lp.aestronglyMeasurable).mp hv_ext_lp)
            (Ioc_subset_Ioc ha hb)).bdd_mul continuous_id.aestronglyMeasurable
            (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => by
              rw [Real.norm_of_nonneg (lt_of_lt_of_le hr₀_half (ha.trans hx.1.le)).le]; exact hx.2.trans hb)
        have h2 : IntegrableOn (fun x => (n : ℝ) ^ 2 / x) (Ioc a b) :=
          (continuousOn_const.div continuousOn_id fun (x : ℝ) (hx : x ∈ Icc a b) =>
            (lt_of_lt_of_le hr₀_half (ha.trans hx.1)).ne').integrableOn_Icc.mono_set Ioc_subset_Icc_self
        have h3 : IntegrableOn (fun x => u_ext x ^ 2 / x) (Ioc a b) := by
          have hinv_m : AEStronglyMeasurable (fun x : ℝ => x⁻¹) (volume.restrict (Ioc a b)) :=
            measurable_inv.aestronglyMeasurable
          have h3' := (IntegrableOn.mono_set ((memLp_two_iff_integrable_sq hu_ext_lp.aestronglyMeasurable).mp hu_ext_lp)
            (Ioc_subset_Ioc ha hb)).bdd_mul hinv_m
            (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => by
              have hxp : 0 < x := lt_of_lt_of_le hr₀_half (ha.trans hx.1.le)
              rw [Real.norm_of_nonneg (inv_nonneg.mpr hxp.le)]
              exact inv_anti₀ hr₀_half (ha.trans hx.1.le))
          exact IntegrableOn.congr_fun h3' (fun x _ => by rw [div_eq_inv_mul]) measurableSet_Ioc
        have h4 : IntegrableOn (fun x => ell * x / 4) (Ioc a b) :=
          ((continuous_const.mul continuous_id).div_const 4).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
        exact (((h1.const_mul 2).add (h2.const_mul 2)).add h3).add h4
      have hfc := prim_continuousOn h01_ext.le hv_ext_int
      have hac := prim_continuousOn h01_ext.le hu_ext_int
      have hfm : AEStronglyMeasurable (prim (r₀ / 2) v_ext) (volume.restrict (Ioc a b)) :=
        (hfc.mono (Icc_subset_Icc ha hb)).aestronglyMeasurable measurableSet_Icc |>.mono_set Ioc_subset_Icc_self
      have ham : AEStronglyMeasurable (fun x => max 0 (min (n : ℝ) (prim (r₀ / 2) u_ext x))) (volume.restrict (Ioc a b)) :=
        (ContinuousOn.sup continuousOn_const (ContinuousOn.inf continuousOn_const hac) |>.mono (Icc_subset_Icc ha hb)).aestronglyMeasurable measurableSet_Icc |>.mono_set Ioc_subset_Icc_self
      have hrel_m : AEStronglyMeasurable (fun x => relDens ell (n : ℝ) x (prim (r₀ / 2) v_ext x) (v_ext x)
          (max 0 (min (n : ℝ) (prim (r₀ / 2) u_ext x))) (u_ext x)) (volume.restrict (Ioc a b)) := by
        have hxm : AEStronglyMeasurable (fun x : ℝ => x) (volume.restrict (Ioc a b)) := measurable_id.aestronglyMeasurable
        have hxim : AEStronglyMeasurable (fun x : ℝ => x⁻¹) (volume.restrict (Ioc a b)) := measurable_inv.aestronglyMeasurable
        have hvm : AEStronglyMeasurable v_ext (volume.restrict (Ioc a b)) := hv_ext_m.aestronglyMeasurable
        have hum : AEStronglyMeasurable u_ext (volume.restrict (Ioc a b)) := hu_ext_m.aestronglyMeasurable
        have hqm : AEStronglyMeasurable (fun x => (n : ℝ) - max 0 (min (n : ℝ) (prim (r₀ / 2) u_ext x))) (volume.restrict (Ioc a b)) :=
          aestronglyMeasurable_const.sub ham
        have ht1 := hxm.mul ((AEStronglyMeasurable.sup (aestronglyMeasurable_const (b := (0 : ℝ))) (hvm.sub ((hqm.mul hfm).mul hxim))).pow 2)
        have ht2 := (((aestronglyMeasurable_const (b := (2 : ℝ))).mul hqm).mul hfm).mul hvm
        have ht3 := (hum.pow 2).mul hxim
        have ht4 := ((aestronglyMeasurable_const (b := ell)).mul hxm).mul ((((aestronglyMeasurable_const (b := (1 : ℝ))).sub (hfm.pow 2)).mul_const (2⁻¹ : ℝ)).pow 2)
        have hsum := ((ht1.add ht2).add ht3).add ht4
        refine hsum.congr (Eventually.of_forall fun x => ?_)
        unfold relDens wPot; simp only [div_eq_mul_inv]; rfl
      refine hbd_int.mono' hrel_m ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioc,
          ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc ha hb) hv_ext_nn] with x hx hvx
        have hxm : x ∈ Icc (r₀ / 2) (2 * r₂) := ⟨ha.trans hx.1.le, hx.2.trans hb⟩
        have hxp : 0 < x := lt_of_lt_of_le hr₀_half hxm.1
        have hfx_bd : 0 ≤ prim (r₀ / 2) v_ext x ∧ prim (r₀ / 2) v_ext x ≤ 1 := by
          by_cases h1 : x ≤ r₀
          · rw [hfv_1 x ⟨hxm.1, h1⟩]
            exact ⟨by positivity [hxm.1], by
              have : (2 * f₀ / r₀) * (x - r₀ / 2) ≤ (2 * f₀ / r₀) * (r₀ / 2) := by gcongr; linarith
              have : (2 * f₀ / r₀) * (r₀ / 2) = f₀ := by field_simp [hr₀.ne']
              linarith [hf₀_lt]⟩
          · by_cases h2 : x ≤ d.R₀
            · rw [hfv_2 x ⟨not_le.mp h1 |>.le, h2⟩]
              exact ⟨by positivity, by
                rw [div_le_one ht₀]
                calc Real.sqrt (d.T x) ≤ Real.sqrt (t₀ ^ 2) := Real.sqrt_le_sqrt (d.hT_mem x ⟨by linarith, h2⟩).2
                  _ = t₀ := Real.sqrt_sq ht₀.le⟩
            · rw [hfv_3 x ⟨not_le.mp h2 |>.le, hxm.2⟩]; exact ⟨zero_le_one, le_rfl⟩
        set q' := (n : ℝ) - max 0 (min (n : ℝ) (prim (r₀ / 2) u_ext x))
        have hq'_bd : 0 ≤ q' ∧ q' ≤ (n : ℝ) := by
          have hlo : 0 ≤ max 0 (min (n : ℝ) (prim (r₀ / 2) u_ext x)) := le_max_left _ _
          have hhi : max 0 (min (n : ℝ) (prim (r₀ / 2) u_ext x)) ≤ (n : ℝ) :=
            max_le (by exact_mod_cast hn.le) (min_le_left _ _)
          exact ⟨by linarith only [hhi], by linarith only [hlo]⟩
        have hnn : 0 ≤ relDens ell (n : ℝ) x (prim (r₀ / 2) v_ext x) (v_ext x)
            (max 0 (min (n : ℝ) (prim (r₀ / 2) u_ext x))) (u_ext x) := by
          unfold relDens; positivity [hq'_bd.1, hfx_bd.1, hvx, hxp, hell]
        rw [Real.norm_of_nonneg hnn]; unfold relDens
        have hm1 : (max 0 (v_ext x - q' * prim (r₀ / 2) v_ext x / x)) ^ 2 ≤ v_ext x ^ 2 := by
          have hle : v_ext x - q' * prim (r₀ / 2) v_ext x / x ≤ v_ext x := by
            linarith only [show 0 ≤ q' * prim (r₀ / 2) v_ext x / x by positivity [hq'_bd.1, hfx_bd.1, hxp]]
          exact pow_le_pow_left₀ (le_max_left _ _) (max_le hvx hle) 2
        have h2qf : 2 * q' * prim (r₀ / 2) v_ext x * v_ext x ≤ x * v_ext x ^ 2 + (n : ℝ) ^ 2 / x := by
          have hsq_nn : 0 ≤ (x * v_ext x - q' * prim (r₀ / 2) v_ext x) ^ 2 / x := div_nonneg (sq_nonneg _) hxp.le
          have h1 : 2 * q' * prim (r₀ / 2) v_ext x * v_ext x ≤ x * v_ext x ^ 2 + q' ^ 2 * prim (r₀ / 2) v_ext x ^ 2 / x := by
            have heq : x * v_ext x ^ 2 + q' ^ 2 * prim (r₀ / 2) v_ext x ^ 2 / x - 2 * q' * prim (r₀ / 2) v_ext x * v_ext x =
                (x * v_ext x - q' * prim (r₀ / 2) v_ext x) ^ 2 / x := by field_simp [hxp.ne']; ring
            linarith only [hsq_nn, heq]
          have h2 : q' ^ 2 * prim (r₀ / 2) v_ext x ^ 2 ≤ (n : ℝ) ^ 2 := by
            have hf1 : prim (r₀ / 2) v_ext x ^ 2 ≤ 1 := by nlinarith only [hfx_bd.1, hfx_bd.2]
            have hq2 : q' ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith only [hq'_bd.1, hq'_bd.2]
            calc q' ^ 2 * prim (r₀ / 2) v_ext x ^ 2 ≤ q' ^ 2 * 1 := mul_le_mul_of_nonneg_left hf1 (sq_nonneg _)
              _ ≤ (n : ℝ) ^ 2 := by linarith only [hq2]
          exact h1.trans (add_le_add le_rfl (div_le_div_of_nonneg_right h2 hxp.le))
        have hw1 : wPot (prim (r₀ / 2) v_ext x) ^ 2 ≤ 1 / 4 := by
          unfold wPot
          have h1 : 0 ≤ (1 - prim (r₀ / 2) v_ext x ^ 2) / 2 := by nlinarith only [hfx_bd.1, hfx_bd.2]
          have h2 : (1 - prim (r₀ / 2) v_ext x ^ 2) / 2 ≤ 1 / 2 := by nlinarith only [sq_nonneg (prim (r₀ / 2) v_ext x)]
          nlinarith only [h1, h2]
        have hs1 : x * (max 0 (v_ext x - q' * prim (r₀ / 2) v_ext x / x)) ^ 2 ≤ x * v_ext x ^ 2 :=
          mul_le_mul_of_nonneg_left hm1 hxp.le
        have hs4 : ell * x * wPot (prim (r₀ / 2) v_ext x) ^ 2 ≤ ell * x / 4 := by
          have := mul_le_mul_of_nonneg_left hw1 (mul_nonneg hell.le hxp.le)
          linarith only [this]
        have hnx_nn : 0 ≤ (n : ℝ) ^ 2 / x := div_nonneg (sq_nonneg _) hxp.le
        linarith only [hs1, h2qf, hs4, hnx_nn]
    have hlog2_eq : ∀ {c : ℝ}, 0 < c → ∫ x in c..(2 * c), x⁻¹ = Real.log 2 := fun {c} hc => by
      rw [integral_inv_of_pos hc (show 0 < 2 * c by linarith only [hc]), show 2 * c / c = 2 by field_simp [hc.ne']]
    -- Piece 1: `[r₀/2, r₀]`
    have hE1 := poly_disk_E1 (fl₀ := d.flux (d.T r₀)) hell hn hr₀ hf₀_pos hf₀_lt hT₀_pos (rfl : f₀ = Real.sqrt (d.T r₀) / t₀)
      hfv_1 (fun x hx => by simp [v_ext, hx.2]) (fun x hx => by simp [u_ext, hx.2])
      (hrel_int le_rfl (by linarith only [hr₀]) (by linarith only [hr₀, hr₀R, hRr₂]))
    -- Piece 2: `[r₀, R₀]`
    have hE2 : t₀ ^ 2 * ∫ x in r₀..d.R₀, relDens ell (n : ℝ) x (prim (r₀ / 2) v_ext x) (v_ext x)
          (max 0 (min (n : ℝ) (prim (r₀ / 2) u_ext x))) (u_ext x) ≤ enDisk / Real.pi := by
      have hi := hrel_int (by linarith only [hr₀]) hr₀R.le (by linarith only [hRr₂, d.hR₀_pos])
      rw [intervalIntegral.integral_of_le hr₀R.le, integral_Ioc_eq_integral_Ioo]
      have heq_f : ∀ x ∈ Ioo r₀ d.R₀,
          Real.pi * t₀ ^ 2 * relDens ell (n : ℝ) x (prim (r₀ / 2) v_ext x) (v_ext x)
            (max 0 (min (n : ℝ) (prim (r₀ / 2) u_ext x))) (u_ext x) =
          Real.pi * t₀ ^ 2 * relDens ell (n : ℝ) x (Real.sqrt (d.T x) / t₀) (v_mid x)
            (max 0 (min (n : ℝ) (d.flux (d.T x)))) (u_mid x) := fun x hx => by
        rw [hfv_2 x (Ioo_subset_Icc_self hx), hau_2 x (Ioo_subset_Icc_self hx)]
        simp [v_ext, u_ext, not_le.mpr hx.1, hx.2.le]
      have hnn_f : ∀ x ∈ Ioo r₀ d.R₀,
          0 ≤ Real.pi * t₀ ^ 2 * relDens ell (n : ℝ) x (prim (r₀ / 2) v_ext x) (v_ext x)
            (max 0 (min (n : ℝ) (prim (r₀ / 2) u_ext x))) (u_ext x) := fun x hx => by
        have hxp : 0 < x := lt_trans hr₀ hx.1
        have hvx : 0 ≤ v_mid x := by dsimp [v_mid]; positivity [d.hInn (d.T x)]
        have hfx : 0 ≤ Real.sqrt (d.T x) / t₀ := by positivity
        have hq' : 0 ≤ (n : ℝ) - max 0 (min (n : ℝ) (prim (r₀ / 2) u_ext x)) := by
          linarith only [max_le (show (0 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn.le) (min_le_left (n : ℝ) (prim (r₀ / 2) u_ext x))]
        rw [heq_f x hx, ← hau_2 x (Ioo_subset_Icc_self hx)]
        unfold relDens; positivity [hxp, hvx, hfx, hq', hell]
      have hof : ENNReal.ofReal (Real.pi * t₀ ^ 2 * ∫ x in Ioo r₀ d.R₀,
            relDens ell (n : ℝ) x (prim (r₀ / 2) v_ext x) (v_ext x)
              (max 0 (min (n : ℝ) (prim (r₀ / 2) u_ext x))) (u_ext x)) ≤ ENNReal.ofReal enDisk := by
        rw [← integral_const_mul,
          ofReal_integral_eq_lintegral_ofReal ((hi.congr_set_ae hIoo_ae_Ioc).const_mul (Real.pi * t₀ ^ 2))
            (ae_restrict_of_forall_mem measurableSet_Ioo hnn_f),
          lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx => congr_arg ENNReal.ofReal (heq_f x hx))]
        exact hE_mid_lint
      have hen_nn : 0 ≤ enDisk :=
        setIntegral_nonneg Metric.isOpen_ball.measurableSet fun z _ => by unfold dens; positivity [hell]
      have hmul := (ENNReal.ofReal_le_ofReal_iff hen_nn).mp hof
      rw [le_div_iff₀ Real.pi_pos]; linarith only [hmul]
    -- Piece 3: `[R₀, r₂]` vanishes identically
    have hE3 : ∫ x in d.R₀..r₂, relDens ell (n : ℝ) x (prim (r₀ / 2) v_ext x) (v_ext x)
          (max 0 (min (n : ℝ) (prim (r₀ / 2) u_ext x))) (u_ext x) = 0 := by
      rw [intervalIntegral.integral_of_le hRr₂.le]
      refine (setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (0 : ℝ)) fun x hx => ?_).trans (integral_zero ℝ ℝ)
      rw [hfv_3 x ⟨hx.1.le, by linarith [hx.2]⟩]
      simp only [v_ext, u_ext, not_le.mpr (lt_trans hr₀R hx.1), not_le.mpr hx.1, hx.2, ↓reduceIte]
      have hq' : 0 ≤ (n : ℝ) - max 0 (min (n : ℝ) (prim (r₀ / 2) u_ext x)) := by
        linarith only [max_le (show (0 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn.le) (min_le_left (n : ℝ) (prim (r₀ / 2) u_ext x))]
      have hxp : 0 < x := lt_trans d.hR₀_pos hx.1
      unfold relDens wPot
      rw [max_eq_left (by simp only [zero_sub, neg_nonpos]; positivity), zero_pow (by decide)]; ring
    -- Piece 4: `[r₂, 2*r₂]`
    have hE4 : ∫ x in r₂..(2 * r₂), relDens ell (n : ℝ) x (prim (r₀ / 2) v_ext x) (v_ext x)
          (max 0 (min (n : ℝ) (prim (r₀ / 2) u_ext x))) (u_ext x) =
        ((n : ℝ) - d.flux (t₀ ^ 2)) ^ 2 * Real.log 2 / r₂ ^ 2 := by
      have hr2p : 0 < r₂ := lt_trans d.hR₀_pos hRr₂
      rw [intervalIntegral.integral_of_le (by linarith only [hr2p])]
      have hcongr : ∀ x ∈ Ioc r₂ (2 * r₂),
          relDens ell (n : ℝ) x (prim (r₀ / 2) v_ext x) (v_ext x)
            (max 0 (min (n : ℝ) (prim (r₀ / 2) u_ext x))) (u_ext x) =
          (((n : ℝ) - d.flux (t₀ ^ 2)) ^ 2 / r₂ ^ 2) * x⁻¹ := fun x hx => by
        rw [hfv_3 x ⟨by linarith only [hRr₂, hx.1], hx.2⟩]
        simp only [v_ext, u_ext, not_le.mpr (lt_trans hr₀R (lt_trans hRr₂ hx.1)),
          not_le.mpr (lt_trans hRr₂ hx.1), not_le.mpr hx.1, ↓reduceIte]
        have hq' : 0 ≤ (n : ℝ) - max 0 (min (n : ℝ) (prim (r₀ / 2) u_ext x)) := by
          linarith only [max_le (show (0 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn.le) (min_le_left (n : ℝ) (prim (r₀ / 2) u_ext x))]
        have hxp : 0 < x := lt_trans hr2p hx.1
        unfold relDens wPot
        rw [max_eq_left (by simp only [zero_sub, neg_nonpos]; positivity), zero_pow (by decide), div_pow]
        ring
      rw [setIntegral_congr_fun measurableSet_Ioc hcongr, ← intervalIntegral.integral_of_le (by linarith only [hr2p]),
        intervalIntegral.integral_const_mul, hlog2_eq hr2p]; ring
    -- Combine all 4 pieces!
    have htot_rel : relEnergy ell (n : ℝ) (r₀ / 2) (2 * r₂) v_ext u_cl ≤
        (∫ x in (r₀ / 2)..r₀, relDens ell (n : ℝ) x (prim (r₀ / 2) v_ext x) (v_ext x)
          (max 0 (min (n : ℝ) (prim (r₀ / 2) u_ext x))) (u_ext x)) +
        (∫ x in r₀..d.R₀, relDens ell (n : ℝ) x (prim (r₀ / 2) v_ext x) (v_ext x)
          (max 0 (min (n : ℝ) (prim (r₀ / 2) u_ext x))) (u_ext x)) +
        (∫ x in d.R₀..r₂, relDens ell (n : ℝ) x (prim (r₀ / 2) v_ext x) (v_ext x)
          (max 0 (min (n : ℝ) (prim (r₀ / 2) u_ext x))) (u_ext x)) +
        (∫ x in r₂..(2 * r₂), relDens ell (n : ℝ) x (prim (r₀ / 2) v_ext x) (v_ext x)
          (max 0 (min (n : ℝ) (prim (r₀ / 2) u_ext x))) (u_ext x)) := by
      unfold relEnergy
      have hle_c : ∫ x in (r₀ / 2)..(2 * r₂), φ_rel x ≤
          ∫ x in (r₀ / 2)..(2 * r₂), relDens ell (n : ℝ) x (prim (r₀ / 2) v_ext x) (v_ext x)
            (max 0 (min (n : ℝ) (prim (r₀ / 2) u_ext x))) (u_ext x) := by
        rw [intervalIntegral.integral_of_le h01_ext.le, intervalIntegral.integral_of_le h01_ext.le]
        have hcl_int : IntegrableOn φ_rel (Ioc (r₀ / 2) (2 * r₂)) := by
          have := hrel_int le_rfl h01_ext.le le_rfl
          refine this.mono' ?_ ?_
          · have hfc := prim_continuousOn h01_ext.le hv_ext_int
            have hac := prim_continuousOn h01_ext.le (integrableOn_Ioc_of_memLp_two hu_cl_lp)
            have hfm : AEStronglyMeasurable (prim (r₀ / 2) v_ext) (volume.restrict (Ioc (r₀ / 2) (2 * r₂))) :=
              (hfc.aestronglyMeasurable measurableSet_Icc).mono_set Ioc_subset_Icc_self
            have ham : AEStronglyMeasurable (prim (r₀ / 2) u_cl) (volume.restrict (Ioc (r₀ / 2) (2 * r₂))) :=
              (hac.aestronglyMeasurable measurableSet_Icc).mono_set Ioc_subset_Icc_self
            have hxm : AEStronglyMeasurable (fun x : ℝ => x) (volume.restrict (Ioc (r₀ / 2) (2 * r₂))) := measurable_id.aestronglyMeasurable
            have hxim : AEStronglyMeasurable (fun x : ℝ => x⁻¹) (volume.restrict (Ioc (r₀ / 2) (2 * r₂))) := measurable_inv.aestronglyMeasurable
            have hvm : AEStronglyMeasurable v_ext (volume.restrict (Ioc (r₀ / 2) (2 * r₂))) := hv_ext_m.aestronglyMeasurable
            have hum : AEStronglyMeasurable u_cl (volume.restrict (Ioc (r₀ / 2) (2 * r₂))) := hu_cl_lp.aestronglyMeasurable
            have hqm : AEStronglyMeasurable (fun x => (n : ℝ) - prim (r₀ / 2) u_cl x) (volume.restrict (Ioc (r₀ / 2) (2 * r₂))) :=
              aestronglyMeasurable_const.sub ham
            have ht1 := hxm.mul ((AEStronglyMeasurable.sup (aestronglyMeasurable_const (b := (0 : ℝ))) (hvm.sub ((hqm.mul hfm).mul hxim))).pow 2)
            have ht2 := (((aestronglyMeasurable_const (b := (2 : ℝ))).mul hqm).mul hfm).mul hvm
            have ht3 := (hum.pow 2).mul hxim
            have ht4 := ((aestronglyMeasurable_const (b := ell)).mul hxm).mul ((((aestronglyMeasurable_const (b := (1 : ℝ))).sub (hfm.pow 2)).mul_const (2⁻¹ : ℝ)).pow 2)
            exact (((ht1.add ht2).add ht3).add ht4).congr (Eventually.of_forall fun x => by
              dsimp [φ_rel]; unfold relDens wPot; simp only [div_eq_mul_inv])
          · filter_upwards [ae_restrict_mem measurableSet_Ioc, hv_ext_nn] with x hx hvx
            have hxm : x ∈ Icc (r₀ / 2) (2 * r₂) := Ioc_subset_Icc_self hx
            have hxp : 0 < x := lt_of_lt_of_le hr₀_half hxm.1
            have hq' : 0 ≤ (n : ℝ) - prim (r₀ / 2) u_cl x := by
              rw [hu_cl_prim x hxm]
              linarith only [max_le (show (0 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn.le) (min_le_left (n : ℝ) (prim (r₀ / 2) u_ext x))]
            have hfx : 0 ≤ prim (r₀ / 2) v_ext x := by
              dsimp [prim]; rw [intervalIntegral.integral_of_le hxm.1]
              exact setIntegral_nonneg_of_ae_restrict
                (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc le_rfl hxm.2) hv_ext_nn)
            rw [Real.norm_of_nonneg (by dsimp [φ_rel]; unfold relDens; positivity [hq', hfx, hvx, hxp, hell])]
            exact hφ_le_cl x hxm
        exact setIntegral_mono_on hcl_int (hrel_int le_rfl h01_ext.le le_rfl) measurableSet_Ioc
          fun x hx => hφ_le_cl x (Ioc_subset_Icc_self hx)
      refine hle_c.trans_eq ?_
      have hrel_ii : ∀ {a b : ℝ}, r₀ / 2 ≤ a → a ≤ b → b ≤ 2 * r₂ →
          IntervalIntegrable (fun x => relDens ell (n : ℝ) x (prim (r₀ / 2) v_ext x) (v_ext x)
            (max 0 (min (n : ℝ) (prim (r₀ / 2) u_ext x))) (u_ext x)) volume a b :=
        fun ha hab hb => (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (hrel_int ha hab hb)
      rw [← intervalIntegral.integral_add_adjacent_intervals (μ := volume) (b := r₂)
          (hrel_ii le_rfl (by linarith only [hr₀, hr₀R, hRr₂]) (by linarith only [d.hR₀_pos, hRr₂]))
          (hrel_ii (by linarith only [hr₀, hr₀R, hRr₂]) (by linarith only [d.hR₀_pos, hRr₂]) le_rfl),
        ← intervalIntegral.integral_add_adjacent_intervals (μ := volume) (b := d.R₀)
          (hrel_ii le_rfl (by linarith only [hr₀, hr₀R]) (by linarith only [d.hR₀_pos, hRr₂]))
          (hrel_ii (by linarith only [hr₀, hr₀R]) hRr₂.le (by linarith only [d.hR₀_pos, hRr₂])),
        ← intervalIntegral.integral_add_adjacent_intervals (μ := volume) (b := r₀)
          (hrel_ii le_rfl (by linarith only [hr₀]) (by linarith only [hr₀R, d.hR₀_pos, hRr₂]))
          (hrel_ii (by linarith only [hr₀]) hr₀R.le (by linarith only [d.hR₀_pos, hRr₂]))]
    have hfl_bd : d.flux (d.T r₀) ^ 2 / r₀ ^ 2 ≤ d.MB' ^ 2 / 4 * r₀ ^ 2 := by
      have h1 := d.hflux_bd (d.T r₀) (d.hT_mem r₀ ⟨hr₀.le, hr₀R.le⟩)
      rw [d.hS_T r₀ ⟨hr₀.le, hr₀R.le⟩] at h1
      have h2 : |d.flux (d.T r₀)| ≤ d.MB' / 2 * r₀ ^ 2 := by
        calc |d.flux (d.T r₀)| ≤ d.MB' / (2 * Real.pi) * (Real.pi * r₀ ^ 2) := h1
          _ = d.MB' / 2 * r₀ ^ 2 := by field_simp [Real.pi_pos.ne']
      have h3 : d.flux (d.T r₀) ^ 2 ≤ (d.MB' / 2 * r₀ ^ 2) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
      rw [div_le_iff₀ (sq_pos_of_pos hr₀)]; linarith only [h3]
    have h1 := mul_le_mul_of_nonneg_left hrad_step (sq_nonneg t₀)
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htot_rel Real.pi_pos.le) (sq_nonneg t₀)
    have h3 : t₀ ^ 2 * Real.pi * ∫ x in r₀..d.R₀, relDens ell (n : ℝ) x (prim (r₀ / 2) v_ext x) (v_ext x)
          (max 0 (min (n : ℝ) (prim (r₀ / 2) u_ext x))) (u_ext x) ≤ enDisk := by
      have := mul_le_mul_of_nonneg_left hE2 Real.pi_pos.le
      rw [mul_div_cancel₀ _ Real.pi_pos.ne'] at this; linarith only [this]
    have ht0_le1 : t₀ ^ 2 ≤ 1 := by nlinarith only [ht₀, ht₀1]
    have hE1_bd : (3 / 2 + 2 * (n : ℝ)) * (d.T r₀ / t₀ ^ 2) +
        (4 * Real.log 2) * (d.flux (d.T r₀) ^ 2 / r₀ ^ 2) + 3 * ell * r₀ ^ 2 / 32 ≤
        (3 / 2 + 2 * (n : ℝ)) * (d.T r₀ / t₀ ^ 2) +
        (4 * Real.log 2) * (d.MB' ^ 2 / 4 * r₀ ^ 2) + 3 * ell * r₀ ^ 2 / 32 := by
      exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hfl_bd (by positivity : 0 ≤ 4 * Real.log 2))) le_rfl
    have h1' : t₀ ^ 2 * radInf ell n ≤
        t₀ ^ 2 * (Real.pi * relEnergy ell (n : ℝ) (r₀ / 2) (2 * r₂) v_ext u_cl) +
        t₀ ^ 2 * Real.pi * (ell * r₀ ^ 2 / 32) := by linarith only [h1]
    have h2' := mul_le_mul_of_nonneg_left (hE1.trans hE1_bd) (mul_nonneg (sq_nonneg t₀) Real.pi_pos.le)
    have h2'' : t₀ ^ 2 * (Real.pi * relEnergy ell (n : ℝ) (r₀ / 2) (2 * r₂) v_ext u_cl) ≤
        t₀ ^ 2 * Real.pi * ((3 / 2 + 2 * (n : ℝ)) * (d.T r₀ / t₀ ^ 2) +
          (4 * Real.log 2) * (d.MB' ^ 2 / 4 * r₀ ^ 2) + 3 * ell * r₀ ^ 2 / 32) +
        enDisk +
        t₀ ^ 2 * Real.pi * (((n : ℝ) - d.flux (t₀ ^ 2)) ^ 2 * Real.log 2 / r₂ ^ 2) := by
      rw [hE3, hE4] at h2; linarith only [h2, h2', h3]
    linarith only [h1', h2'']
  -- Step 1: Let `r₂ → ∞`
  have hmain_r0 : ∀ {r₀ : ℝ}, 0 < r₀ → r₀ < d.R₀ →
      t₀ ^ 2 * radInf ell n ≤ enDisk +
        Real.pi * t₀ ^ 2 * ((3 / 2 + 2 * (n : ℝ)) * (d.T r₀ / t₀ ^ 2) +
          (4 * Real.log 2) * (d.MB' ^ 2 / 4 * r₀ ^ 2) +
          ell * r₀ ^ 2 / 8) := by
    intro r₀ hr₀ hr₀R
    have htend : Tendsto (fun r₂ : ℝ => enDisk +
        Real.pi * t₀ ^ 2 * ((3 / 2 + 2 * (n : ℝ)) * (d.T r₀ / t₀ ^ 2) +
          (4 * Real.log 2) * (d.MB' ^ 2 / 4 * r₀ ^ 2) +
          ell * r₀ ^ 2 / 8 +
          ((n : ℝ) - d.flux (t₀ ^ 2)) ^ 2 * Real.log 2 / r₂ ^ 2))
        atTop (nhds (enDisk +
        Real.pi * t₀ ^ 2 * ((3 / 2 + 2 * (n : ℝ)) * (d.T r₀ / t₀ ^ 2) +
          (4 * Real.log 2) * (d.MB' ^ 2 / 4 * r₀ ^ 2) +
          ell * r₀ ^ 2 / 8))) := by
      have h0 : Tendsto (fun r₂ : ℝ => ((n : ℝ) - d.flux (t₀ ^ 2)) ^ 2 * Real.log 2 / r₂ ^ 2) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
      simpa only [add_zero] using
        tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_const_nhds.add h0))
    exact ge_of_tendsto htend (by
      filter_upwards [eventually_gt_atTop d.R₀] with r₂ hr₂
      exact hmain_r0_r2 hr₀ hr₀R hr₂)
  -- Step 2: Let `r₀ ↓ 0`
  have htend0 : Tendsto (fun r₀ : ℝ => enDisk +
      Real.pi * t₀ ^ 2 * ((3 / 2 + 2 * (n : ℝ)) * (d.T r₀ / t₀ ^ 2) +
        (4 * Real.log 2) * (d.MB' ^ 2 / 4 * r₀ ^ 2) +
        ell * r₀ ^ 2 / 8))
      (nhdsWithin 0 (Ioi 0)) (nhds enDisk) := by
    have hc : Continuous (fun r₀ : ℝ => enDisk +
      Real.pi * t₀ ^ 2 * ((3 / 2 + 2 * (n : ℝ)) * (d.T r₀ / t₀ ^ 2) +
        (4 * Real.log 2) * (d.MB' ^ 2 / 4 * r₀ ^ 2) +
        ell * r₀ ^ 2 / 8)) :=
      continuous_const.add (continuous_const.mul
        (((continuous_const.mul (d.hT_cont.div_const _)).add
          (continuous_const.mul (continuous_const.mul (continuous_id.pow 2)))).add
          ((continuous_const.mul (continuous_id.pow 2)).div_const 8)))
    simpa [d.hT_0] using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto htend0 (by
    filter_upwards [Ioo_mem_nhdsGT d.hR₀_pos] with r₀ hr₀
    exact hmain_r0 hr₀.1 hr₀.2)


end GeoSmoothTypeOne

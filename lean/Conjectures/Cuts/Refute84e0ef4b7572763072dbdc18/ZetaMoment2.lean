import Mathlib
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.ZetaMoment

noncomputable section
namespace BH04
open Complex MeasureTheory Filter Topology Set Finset
open scoped Classical

private def smoothZetaSum (U : ℝ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊U⌋₊, (n : ℂ) ^ (-s) * (((1 - ((n : ℝ) / U) ^ 2) ^ 3 : ℝ) : ℂ)

private lemma smoothZetaSum_eq_mellin {U : ℝ} (hU : 1 ≤ U) {s : ℂ} (hs : 0 < s.re) :
    smoothZetaSum U s =
      (1 / (2 * Real.pi : ℂ)) * ∫ v : ℝ,
        riemannZeta (s + ((2 : ℂ) + (v : ℂ) * Complex.I)) *
        ker4 ((2 : ℂ) + (v : ℂ) * Complex.I) * (U : ℂ) ^ ((2 : ℂ) + (v : ℂ) * Complex.I) := by
  have hU_pos : 0 < U := by linarith
  have hU_ne : (U : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hU_pos.ne'
  let F : ℕ → ℝ → ℂ := fun n v =>
    if n = 0 then 0 else (n : ℂ) ^ (-s) * (ker4 ((2 : ℂ) + (v : ℂ) * Complex.I) *
      ((U / (n : ℝ) : ℝ) : ℂ) ^ ((2 : ℂ) + (v : ℂ) * Complex.I))
  have hF_m : ∀ n, AEStronglyMeasurable (F n) volume := fun n => by
    by_cases hn0 : n = 0
    · subst hn0; exact aestronglyMeasurable_const
    · have hc : Continuous (fun v : ℝ => (n : ℂ) ^ (-s) * (ker4 ((2 : ℂ) + (v : ℂ) * Complex.I) *
          ((U / (n : ℝ) : ℝ) : ℂ) ^ ((2 : ℂ) + (v : ℂ) * Complex.I))) :=
        continuous_iff_continuousAt.mpr fun v =>
          continuousAt_const.mul (((ker4_diff
            (fun h => by have := congrArg Complex.re h; simp at this)
            (fun h => by have := congrArg Complex.re h; simp at this)
            (fun h => by have := congrArg Complex.re h; simp at this; norm_num at this)
            (fun h => by have := congrArg Complex.re h; simp at this; norm_num at this)).fun_mul
            (differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr (div_pos hU_pos (by exact_mod_cast Nat.pos_of_ne_zero hn0)).ne')))).continuousAt.comp
            (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt)
      exact (hc.aestronglyMeasurable).congr (Filter.Eventually.of_forall fun v => by simp [F, hn0])
  have hker2 : Integrable (fun v : ℝ => ‖ker4 ((2 : ℂ) + (v : ℂ) * Complex.I)‖) volume :=
    ker4_integrable_vert (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hF_bd : ∀ n v, ‖F n v‖ ≤ (U ^ 2 * (n : ℝ) ^ (-(2 : ℝ))) * ‖ker4 ((2 : ℂ) + (v : ℂ) * Complex.I)‖ := fun n v => by
    by_cases hn0 : n = 0
    · subst hn0; simp [F]
    · have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
      simp only [F, hn0, ↓reduceIte, norm_mul,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0),
        Complex.norm_cpow_eq_rpow_re_of_pos (div_pos hU_pos hnp),
        show ((2 : ℂ) + (v : ℂ) * Complex.I).re = 2 by simp,
        show (-s).re = -s.re by simp,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hn1 : (n : ℝ) ^ (-s.re) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast Nat.pos_of_ne_zero hn0) (by linarith)
      have hdiv : (U / (n : ℝ)) ^ 2 = U ^ 2 * (n : ℝ) ^ (-(2 : ℝ)) := by
        rw [div_pow, Real.rpow_neg hnp.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_eq_mul_inv]
      calc (n : ℝ) ^ (-s.re) * (‖ker4 ((2 : ℂ) + (v : ℂ) * Complex.I)‖ * (U / (n : ℝ)) ^ 2)
          ≤ 1 * (‖ker4 ((2 : ℂ) + (v : ℂ) * Complex.I)‖ * (U ^ 2 * (n : ℝ) ^ (-(2 : ℝ)))) := by
            rw [hdiv]; exact mul_le_mul_of_nonneg_right hn1 (by positivity)
        _ = _ := by ring
  have hF_int : ∀ n, Integrable (F n) volume := fun n =>
    (hker2.const_mul _).mono' (hF_m n) (Filter.Eventually.of_forall (hF_bd n))
  have hs2 : Summable (fun n : ℕ => U ^ 2 * (n : ℝ) ^ (-(2 : ℝ))) :=
    (Real.summable_nat_rpow.mpr (by norm_num)).mul_left _
  have hF_sum : ∑' n, ∫⁻ v, ‖F n v‖ₑ ≠ ⊤ := by
    let g : ℕ → ℝ := fun n => (U ^ 2 * (n : ℝ) ^ (-(2 : ℝ))) * ∫ v : ℝ, ‖ker4 ((2 : ℂ) + (v : ℂ) * Complex.I)‖
    have hg_nn : ∀ n, 0 ≤ g n := fun n => mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)
    have hg_sm : Summable g := hs2.mul_right _
    have hle : ∀ n, ∫⁻ v, ‖F n v‖ₑ ≤ ENNReal.ofReal (g n) := fun n => by
      rw [← ofReal_integral_norm_eq_lintegral_eNorm (hF_int n)]
      exact ENNReal.ofReal_le_ofReal ((integral_mono (hF_int n).norm (hker2.const_mul _) (hF_bd n)).trans_eq (integral_const_mul _ _))
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal (∑' n : ℕ, g n)) ENNReal.ofReal_ne_top ?_
    rw [ENNReal.ofReal_tsum_of_nonneg hg_nn hg_sm]
    exact tsum_le_tsum hle
  have hRHS : (1 / (2 * Real.pi : ℂ)) * ∫ v : ℝ,
      riemannZeta (s + ((2 : ℂ) + (v : ℂ) * Complex.I)) *
      ker4 ((2 : ℂ) + (v : ℂ) * Complex.I) * (U : ℂ) ^ ((2 : ℂ) + (v : ℂ) * Complex.I) =
      (1 / (2 * Real.pi : ℂ)) * ∫ v : ℝ, ∑' n : ℕ, F n v := by
    congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    dsimp only
    set w : ℂ := (2 : ℂ) + (v : ℂ) * Complex.I
    have hre : 1 < (s + w).re := by simp [w]; linarith
    have hsw_ne : s + w ≠ 0 := fun h0 => by rw [h0] at hre; simp at hre; linarith
    rw [zeta_eq_tsum_one_div_nat_cpow hre, ← tsum_mul_right, ← tsum_mul_right]
    refine tsum_congr fun n => ?_
    by_cases hn0 : n = 0
    · subst hn0; simp [F, Complex.zero_cpow hsw_ne]
    · have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
      simp only [F, hn0, ↓reduceIte, one_div]
      rw [Complex.cpow_neg, Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg hU_pos.le hnp.le,
        Complex.ofReal_natCast, Complex.cpow_add _ _ (by exact_mod_cast hnp.ne'), mul_inv]
      ring
  rw [hRHS, MeasureTheory.integral_tsum hF_m hF_sum, ← tsum_mul_left]
  have hterm : ∀ n : ℕ, (1 / (2 * Real.pi : ℂ)) * ∫ v : ℝ, F n v =
      if n ∈ Finset.Icc 1 ⌊U⌋₊ then
        (n : ℂ) ^ (-s) * (((1 - ((n : ℝ) / U) ^ 2) ^ 3 : ℝ) : ℂ)
      else 0 := fun n => by
    by_cases hn0 : n = 0
    · subst hn0; simp [F]
    · have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
      have hpull : (∫ v : ℝ, F n v) = (n : ℂ) ^ (-s) * ∫ v : ℝ,
          ker4 ((2 : ℂ) + (v : ℂ) * Complex.I) * ((U / (n : ℝ) : ℝ) : ℂ) ^ ((2 : ℂ) + (v : ℂ) * Complex.I) := by
        rw [← integral_const_mul]; refine integral_congr_ae (Filter.Eventually.of_forall fun v => by simp [F, hn0])
      rw [hpull, mul_left_comm, kernel4_mellin_inv (div_pos hU_pos hnp)]
      by_cases hnU : (n : ℝ) < U
      · have hmem : n ∈ Finset.Icc 1 ⌊U⌋₊ := Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn0, Nat.le_floor hnU.le⟩
        have hgt1 : 1 < U / (n : ℝ) := (one_lt_div hnp).mpr hnU
        rw [ite_eq_left hgt1, ite_eq_left hmem]
        congr 1; congr 1
        rw [Real.rpow_neg (div_pos hU_pos hnp).le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, div_pow, inv_div, ← div_pow]
      · push Not at hnU
        have hle1 : ¬(1 < U / (n : ℝ)) := by rw [one_lt_div hnp]; linarith
        rw [ite_eq_right hle1, mul_zero]
        by_cases hmem : n ∈ Finset.Icc 1 ⌊U⌋₊
        · have heqU : (n : ℝ) = U := le_antisymm ((Nat.le_floor_iff hU_pos.le).mp (Finset.mem_Icc.mp hmem).2) hnU
          rw [ite_eq_left hmem, heqU, div_self hU_pos.ne']; norm_num
        · rw [ite_eq_right hmem]
  rw [tsum_congr hterm, tsum_eq_sum (fun n hn => ite_eq_right hn)]
  unfold smoothZetaSum
  exact Finset.sum_congr rfl fun n hn => (ite_eq_left hn).symm

private lemma diffAt_Z_one :
    DifferentiableAt ℂ (fun z : ℂ => if z = 1 then (1 : ℂ) else (z - 1) * riemannZeta z) 1 := by
  have hres := riemannZeta_residue_one
  have hcont : ContinuousAt (fun z : ℂ => if z = 1 then (1 : ℂ) else (z - 1) * riemannZeta z) 1 := by
    rw [ContinuousAt, show (if (1 : ℂ) = 1 then (1 : ℂ) else _) = 1 by simp]
    rw [Metric.tendsto_nhdsWithin_nhds] at hres
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨δ, hδ, hδp⟩ := hres ε hε
    exact Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun z hz => by
      by_cases hz1 : z = 1
      · subst hz1; simp [hε]
      · simp only [hz1, ↓reduceIte]; exact hδp hz1 hz⟩
  exact (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    (Filter.Eventually.mono self_mem_nhdsWithin fun z hz =>
      (((differentiableAt_id.sub_const (1 : ℂ)).fun_mul (differentiableAt_riemannZeta hz)).congr_of_eventuallyEq
        (Filter.Eventually.mono (isOpen_ne.mem_nhds hz) fun u hu => by simp [hu]))) hcont).differentiableAt

private lemma int_finset_sum_zm {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    Integrable (fun v : ℝ => ∑ i ∈ s, f i v) volume ∧
    ∫ v : ℝ, ∑ i ∈ s, f i v = ∑ i ∈ s, ∫ v : ℝ, f i v := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have ⟨hi_int, hi_eq⟩ := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have ha_int := hf a (Finset.mem_insert_self a t)
    simp_rw [Finset.sum_insert ha]
    exact ⟨ha_int.add hi_int, by rw [MeasureTheory.integral_add ha_int hi_int, hi_eq]⟩

private lemma norm_ker4_res_le {U σ t : ℝ} (hU : 1 ≤ U) (hσ0 : 1 / 2 ≤ σ) (hσ1 : σ ≤ 3 / 4)
    (ht0 : U ≤ t) {s : ℂ} (hs_re : s.re = σ) (hs_im : s.im = t) :
    ‖ker4 (1 - s) * (U : ℂ) ^ (1 - s)‖ ≤ 48 := by
  have hU_pos : 0 < U := by linarith
  have hre1 : (1 - s).re = 1 - σ := by simp [hs_re]
  rw [norm_mul, ker4_norm_eq, Complex.norm_cpow_eq_rpow_re_of_pos hU_pos, hre1]
  have hlb : ∀ r : ℝ, U ≤ ‖1 - s + (r : ℂ)‖ := fun r => by
    have h1 := Complex.abs_im_le_norm (1 - s + (r : ℂ))
    have h2 : (1 - s + (r : ℂ)).im = -t := by simp [hs_im]
    rw [h2, abs_neg, abs_of_pos (by linarith)] at h1; linarith
  have h0 : U ≤ ‖1 - s‖ := by simpa using hlb 0
  have h2 : U ≤ ‖1 - s + 2‖ := by simpa using hlb 2
  have h4 : U ≤ ‖1 - s + 4‖ := by simpa using hlb 4
  have h6 : U ≤ ‖1 - s + 6‖ := by simpa using hlb 6
  have h12 : U * U ≤ ‖1 - s‖ * ‖1 - s + 2‖ := mul_le_mul h0 h2 hU_pos.le (norm_nonneg _)
  have h34 : U * U ≤ ‖1 - s + 4‖ * ‖1 - s + 6‖ := mul_le_mul h4 h6 hU_pos.le (norm_nonneg _)
  have h1234 := mul_le_mul h12 h34 (mul_nonneg hU_pos.le hU_pos.le) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hd : U ^ 4 ≤ ‖1 - s‖ * ‖1 - s + 2‖ * ‖1 - s + 4‖ * ‖1 - s + 6‖ := by
    calc U ^ 4 = (U * U) * (U * U) := by ring
      _ ≤ (‖1 - s‖ * ‖1 - s + 2‖) * (‖1 - s + 4‖ * ‖1 - s + 6‖) := h1234
      _ = _ := by ring
  have hu : U ^ (1 - σ) ≤ U ^ 4 := by
    rw [show U ^ 4 = U ^ ((4 : ℕ) : ℝ) by rw [Real.rpow_natCast]]
    exact Real.rpow_le_rpow_of_exponent_le hU (by norm_num; linarith)
  calc 48 / (‖1 - s‖ * ‖1 - s + 2‖ * ‖1 - s + 4‖ * ‖1 - s + 6‖) * U ^ (1 - σ)
      ≤ (48 / U ^ 4) * U ^ 4 := mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (pow_pos hU_pos 4) hd) hu
          (Real.rpow_nonneg hU_pos.le _) (by positivity)
    _ = 48 := by field_simp [hU_pos.ne']

set_option maxHeartbeats 600000 in
private lemma norm_zeta_le_smooth {U σ t : ℝ} (hU : 1 ≤ U) (hσ0 : 1 / 2 ≤ σ) (hσ1 : σ ≤ 3 / 4)
    (ht0 : U ≤ t) (ht1 : t ≤ 2 * U) :
    ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ ‖smoothZetaSum U ((σ : ℂ) + (t : ℂ) * Complex.I)‖ + 10000 := by
  set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  set a : ℝ := -1 - σ
  have hs_re : s.re = σ := by simp [s]
  have hs_im : s.im = t := by simp [s]
  have hU_pos : 0 < U := by linarith
  have hU_ne : (U : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hU_pos.ne'
  have hs_ne1 : s ≠ 1 := fun h => by have := congrArg Complex.im h; simp [hs_im] at this; linarith
  let f : ℂ → ℂ := fun w => riemannZeta (s + w) * ker4 w * (U : ℂ) ^ w
  have hf_diff : ∀ w : ℂ, a ≤ w.re → w.re ≤ 2 → w ≠ 0 → w ≠ 1 - s → DifferentiableAt ℂ f w :=
    fun w hw1 hw2 hw0 hw1s => by
      have hne1 : s + w ≠ 1 := fun h => hw1s (by linear_combination h)
      have h2 : w + 2 ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
      have h4 : w + 4 ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
      have h6 : w + 6 ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
      exact (((differentiableAt_riemannZeta hne1).comp w (differentiableAt_id.const_add s)).fun_mul
        (ker4_diff hw0 h2 h4 h6)).fun_mul (differentiableAt_id.const_cpow (Or.inl hU_ne))
  have htend_1s : ∃ L : ℂ, Tendsto (fun w => f w - (ker4 (1 - s) * (U : ℂ) ^ (1 - s)) / (w - (1 - s)))
      (𝓝[≠] (1 - s)) (𝓝 L) := by
    let Z : ℂ → ℂ := fun z => if z = 1 then 1 else (z - 1) * riemannZeta z
    let hr : ℂ → ℂ := fun w => ker4 w * (U : ℂ) ^ w
    have h1s_ne0 : 1 - s ≠ 0 := fun h => by have := congrArg Complex.re h; simp [hs_re] at this; linarith
    have h1s_2 : 1 - s + 2 ≠ 0 := fun h => by have := congrArg Complex.re h; simp [hs_re] at this; linarith
    have h1s_4 : 1 - s + 4 ≠ 0 := fun h => by have := congrArg Complex.re h; simp [hs_re] at this; linarith
    have h1s_6 : 1 - s + 6 ≠ 0 := fun h => by have := congrArg Complex.re h; simp [hs_re] at this; linarith
    have hd_hr : DifferentiableAt ℂ hr (1 - s) :=
      (ker4_diff h1s_ne0 h1s_2 h1s_4 h1s_6).fun_mul (differentiableAt_id.const_cpow (Or.inl hU_ne))
    have ht_sub : Tendsto (fun w : ℂ => w - (1 - s)) (𝓝[≠] (1 - s)) (𝓝[≠] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun w : ℂ => w - (1 - s)) ?_ ?_
      · have h := ((continuousAt_id (x := 1 - s)).tendsto.mono_left (nhdsWithin_le_nhds (s := {1 - s}ᶜ))).sub (tendsto_const_nhds (x := 1 - s))
        rwa [id_eq, sub_self] at h
      · filter_upwards [self_mem_nhdsWithin (a := 1 - s)] with w hw he
        exact (Set.mem_compl_singleton_iff.mp hw) (by have he' : w - (1 - s) = 0 := Set.mem_singleton_iff.mp he; linear_combination he')
    have hZ_sl := diffAt_Z_one.hasDerivAt.tendsto_slope_zero.comp ht_sub
    have hhr_sl := hd_hr.hasDerivAt.tendsto_slope_zero.comp ht_sub
    have hhr_c : Tendsto hr (𝓝[≠] (1 - s)) (𝓝 (hr (1 - s))) := hd_hr.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine ⟨deriv Z 1 * hr (1 - s) + deriv hr (1 - s), (hZ_sl.mul hhr_c |>.add hhr_sl).congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin (a := 1 - s)] with w hw
    have hw' : w ≠ 1 - s := Set.mem_compl_singleton_iff.mp hw
    have hw_ne : w - (1 - s) ≠ 0 := sub_ne_zero.mpr hw'
    have hsw_ne1 : s + w ≠ 1 := fun h => hw' (by linear_combination h)
    dsimp only [Function.comp_apply, Z, f, hr, smul_eq_mul]
    rw [show (1 : ℂ) + (w - (1 - s)) = s + w by ring, show (1 - s) + (w - (1 - s)) = w by ring,
      ite_eq_right_iff.mpr (fun h => absurd h hsw_ne1), ite_eq_left_iff.mpr (fun h => absurd rfl h)]
    have hsw_eq : s + w - 1 = w - (1 - s) := by ring
    rw [hsw_eq]; field_simp [hw_ne]; ring
  have htend_0 : ∃ L : ℂ, Tendsto (fun w => f w - riemannZeta s / w) (𝓝[≠] (0 : ℂ)) (𝓝 L) := by
    let g : ℂ → ℂ := fun w => riemannZeta (s + w) * (U : ℂ) ^ w
    have hd_g : DifferentiableAt ℂ g 0 :=
      ((differentiableAt_riemannZeta (s := s + (0 : ℂ)) (by simpa using hs_ne1)).comp (0 : ℂ)
        ((differentiableAt_id (x := (0 : ℂ))).const_add s)).fun_mul
        ((differentiableAt_id (x := (0 : ℂ))).const_cpow (Or.inl hU_ne))
    have hg0 : g 0 = riemannZeta s := by simp [g]
    have hg_c : Tendsto g (𝓝[≠] (0 : ℂ)) (𝓝 (riemannZeta s)) := by
      simpa [hg0] using hd_g.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
    have hg_sl : Tendsto (fun w : ℂ => (g w - riemannZeta s) / w) (𝓝[≠] (0 : ℂ)) (𝓝 (deriv g 0)) :=
      hd_g.hasDerivAt.tendsto_slope_zero.congr fun w => by simp [hg0, smul_eq_mul, div_eq_inv_mul]
    refine ⟨(-3 / 2 + 3 / 4 - 1 / 6) * riemannZeta s + deriv g 0, (ker4_res_0.mul hg_c |>.add hg_sl).congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℂ))] with w hw
    have hw_ne : w ≠ 0 := Set.mem_compl_singleton_iff.mp hw
    dsimp only [f, g]; field_simp [hw_ne]; ring
  have hrect_tot : ∀ R : ℝ, 2 * U + 8 ≤ R →
      (∫ v in (-R)..R, f ((2 : ℂ) + (v : ℂ) * Complex.I)) -
      (∫ v in (-R)..R, f ((a : ℂ) + (v : ℂ) * Complex.I)) -
      2 * Real.pi * (riemannZeta s + ker4 (1 - s) * (U : ℂ) ^ (1 - s)) =
      Complex.I * ((∫ x in a..2, f ((x : ℂ) + ((-(R : ℝ) : ℝ) : ℂ) * Complex.I)) -
        (∫ x in a..2, f ((x : ℂ) + ((R : ℝ) : ℂ) * Complex.I))) := fun R hR => by
    obtain ⟨L1, hL1⟩ := htend_1s
    obtain ⟨L0, hL0⟩ := htend_0
    have hlow := rect_res_simple_pole (f := f) (a := a) (b := 2) (c := -R) (d := -(t / 2))
      (p := 1 - s) (r := ker4 (1 - s) * (U : ℂ) ^ (1 - s)) (L := L1)
      (by simp [a, hs_re]) (by simp [hs_re]; linarith)
      (by simp [hs_im]; linarith) (by simp [hs_im]; linarith)
      (fun w hw hwn => by
        simp only [Complex.mem_reProdIm, Set.uIcc_of_le (by dsimp only [a]; linarith : a ≤ 2),
          Set.uIcc_of_le (by linarith : -R ≤ -(t / 2))] at hw
        exact hf_diff w hw.1.1 hw.1.2 (fun h0 => by have := congrArg Complex.im h0; simp at this; linarith [hw.2.2]) hwn)
      hL1
    have hup := rect_res_simple_pole (f := f) (a := a) (b := 2) (c := -(t / 2)) (d := R)
      (p := 0) (r := riemannZeta s) (L := L0)
      (by simp [a]; linarith) (by norm_num)
      (by simp; linarith) (by simp; linarith)
      (fun w hw hwn => by
        simp only [Complex.mem_reProdIm, Set.uIcc_of_le (by dsimp only [a]; linarith : a ≤ 2),
          Set.uIcc_of_le (by linarith : -(t / 2) ≤ R)] at hw
        exact hf_diff w hw.1.1 hw.1.2 hwn (fun h1 => by have := congrArg Complex.im h1; simp [hs_im] at this; linarith [hw.2.1]))
      (by simpa using hL0)
    have hsp_b : (∫ v in (-R)..(-(t / 2)), f ((2 : ℂ) + (v : ℂ) * Complex.I)) +
        (∫ v in (-(t / 2))..R, f ((2 : ℂ) + (v : ℂ) * Complex.I)) =
        ∫ v in (-R)..R, f ((2 : ℂ) + (v : ℂ) * Complex.I) :=
      intervalIntegral.integral_add_adjacent_intervals
        ((continuous_iff_continuousAt.mpr fun v => (hf_diff _ (by simp [a]; linarith) (by simp)
          (fun h0 => by have := congrArg Complex.re h0; simp at this)
          (fun h1 => by have := congrArg Complex.re h1; simp [hs_re] at this; linarith)).continuousAt.comp
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt).intervalIntegrable _ _)
        ((continuous_iff_continuousAt.mpr fun v => (hf_diff _ (by simp [a]; linarith) (by simp)
          (fun h0 => by have := congrArg Complex.re h0; simp at this)
          (fun h1 => by have := congrArg Complex.re h1; simp [hs_re] at this; linarith)).continuousAt.comp
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt).intervalIntegrable _ _)
    have hsp_a : (∫ v in (-R)..(-(t / 2)), f ((a : ℂ) + (v : ℂ) * Complex.I)) +
        (∫ v in (-(t / 2))..R, f ((a : ℂ) + (v : ℂ) * Complex.I)) =
        ∫ v in (-R)..R, f ((a : ℂ) + (v : ℂ) * Complex.I) :=
      intervalIntegral.integral_add_adjacent_intervals
        ((continuous_iff_continuousAt.mpr fun v => (hf_diff _ (by simp) (by simp [a]; linarith)
          (fun h0 => by have := congrArg Complex.re h0; simp [a] at this; linarith)
          (fun h1 => by have := congrArg Complex.re h1; simp [a, hs_re] at this; linarith)).continuousAt.comp
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt).intervalIntegrable _ _)
        ((continuous_iff_continuousAt.mpr fun v => (hf_diff _ (by simp) (by simp [a]; linarith)
          (fun h0 => by have := congrArg Complex.re h0; simp [a] at this; linarith)
          (fun h1 => by have := congrArg Complex.re h1; simp [a, hs_re] at this; linarith)).continuousAt.comp
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt).intervalIntegrable _ _)
    have hsum : (∫ x in a..2, f ((x : ℂ) + ((-(R : ℝ) : ℝ) : ℂ) * Complex.I)) -
        (∫ x in a..2, f ((x : ℂ) + ((R : ℝ) : ℂ) * Complex.I)) +
        Complex.I * (∫ v in (-R)..R, f ((2 : ℂ) + (v : ℂ) * Complex.I)) -
        Complex.I * (∫ v in (-R)..R, f ((a : ℂ) + (v : ℂ) * Complex.I)) =
        2 * Real.pi * Complex.I * (riemannZeta s + ker4 (1 - s) * (U : ℂ) ^ (1 - s)) := by
      have htot := congrArg₂ (· + ·) hlow hup
      simp only [Complex.ofReal_neg] at htot ⊢
      linear_combination htot - Complex.I * hsp_b + Complex.I * hsp_a
    have hI := congrArg (-Complex.I * ·) hsum
    have hrhs : -Complex.I * (2 * Real.pi * Complex.I * (riemannZeta s + ker4 (1 - s) * (U : ℂ) ^ (1 - s))) =
        2 * Real.pi * (riemannZeta s + ker4 (1 - s) * (U : ℂ) ^ (1 - s)) := by
      calc _ = -(Complex.I * Complex.I) * (2 * Real.pi * (riemannZeta s + ker4 (1 - s) * (U : ℂ) ^ (1 - s))) := by ring
        _ = _ := by rw [Complex.I_mul_I]; ring
    rw [hrhs] at hI
    simp only [mul_add, mul_sub, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul] at hI
    linear_combination hI
  have hhoriz : ∀ (sgn : ℝ), |sgn| = 1 → ∀ R : ℝ, 2 * U + 8 ≤ R →
      ‖∫ x in a..2, f ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I)‖ ≤
        4 * (2 * R ^ 3 * (48 / (R - 6) ^ 4) * U ^ 2) := fun sgn hsgn R hR => by
    have hR8 : 8 ≤ R := by linarith
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := 2)
      (f := fun x : ℝ => f ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I))
      (C := 2 * R ^ 3 * (48 / (R - 6) ^ 4) * U ^ 2) fun x hx => by
        rw [Set.uIoc_of_le (by dsimp only [a]; linarith : a ≤ 2)] at hx
        set w : ℂ := (x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I
        have hre_sw : -1 ≤ (s + w).re := by simp [s, w, a] at hx ⊢; linarith [hx.1]
        have him_sw : R - 2 * U ≤ |(s + w).im| := by
          have : (s + w).im = t + sgn * R := by simp [s, w]
          rw [this]
          have hsr : |sgn * R| = R := by rw [abs_mul, hsgn, one_mul, abs_of_pos (by linarith)]
          have htri := abs_sub_abs_le_abs_sub (sgn * R) (-t)
          simp only [sub_neg_eq_add, abs_neg, abs_of_pos (by linarith : 0 < t)] at htri
          rw [add_comm] at htri; linarith
        have hnorm_1 : 1 / 2 ≤ ‖s + w - 1‖ := by
          have := Complex.abs_im_le_norm (s + w - 1)
          rw [show (s + w - 1).im = (s + w).im by simp] at this; linarith
        have hnorm_sw : ‖s + w‖ ≤ 2 * R := by
          have := Complex.norm_le_abs_re_add_abs_im (s + w)
          have hre_bd : |(s + w).re| ≤ 3 := abs_le.mpr ⟨by linarith, by simp [s, w]; linarith [hx.2]⟩
          have him_bd : |(s + w).im| ≤ 2 * U + R := by
            rw [show (s + w).im = t + sgn * R by simp [s, w]]
            calc |t + sgn * R| ≤ |t| + |sgn * R| := abs_add_le _ _
              _ = t + R := by rw [abs_of_pos (by linarith), abs_mul, hsgn, one_mul, abs_of_pos (by linarith)]
              _ ≤ 2 * U + R := by linarith
          linarith
        have hz : ‖riemannZeta (s + w)‖ ≤ 2 * R ^ 3 := by
          have hp := zeta_poly_bound hre_sw hnorm_1
          have h1n : ‖s + w + 1‖ ≤ 3 * R := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
          have h2n : ‖s + w + 2‖ ≤ 3 * R := (norm_add_le _ _).trans (by rw [Complex.norm_ofNat]; linarith)
          have hprod : ‖(s + w) * (s + w + 1) * (s + w + 2)‖ ≤ 18 * R ^ 3 := by
            rw [norm_mul, norm_mul]
            calc ‖s + w‖ * ‖s + w + 1‖ * ‖s + w + 2‖
                ≤ (2 * R) * (3 * R) * (3 * R) := by gcongr
              _ = 18 * R ^ 3 := by ring
          have hR3 : 16 ≤ R ^ 3 := by nlinarith [sq_nonneg R]
          have hR_le : R ≤ R ^ 3 := by nlinarith [sq_nonneg R]
          linarith
        have hk : ‖ker4 w‖ ≤ 48 / (R - 6) ^ 4 :=
          ker4_horiz_norm_le hR8 (by rw [show w.im = sgn * R by simp [w], abs_mul, hsgn, one_mul, abs_of_pos (by linarith)])
        have hu : ‖(U : ℂ) ^ w‖ ≤ U ^ 2 := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hU_pos, show w.re = x by simp [w]]
          exact (Real.rpow_le_rpow_of_exponent_le hU hx.2).trans_eq (by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast])
        dsimp only [f]; rw [norm_mul, norm_mul]
        exact mul_le_mul (mul_le_mul hz hk (norm_nonneg _) (by positivity)) hu (norm_nonneg _) (by positivity)
    rw [abs_of_nonneg (by dsimp only [a]; linarith : 0 ≤ 2 - a)] at h1
    exact h1.trans (by
      have hc : 0 ≤ 2 * R ^ 3 * (48 / (R - 6) ^ 4) * U ^ 2 := by positivity
      have ha4 : 2 - a ≤ 4 := by dsimp only [a]; linarith
      nlinarith)
  have hint_2 : Integrable (fun v : ℝ => f ((2 : ℂ) + (v : ℂ) * Complex.I)) volume := by
    have hcont : Continuous (fun v : ℝ => f ((2 : ℂ) + (v : ℂ) * Complex.I)) :=
      continuous_iff_continuousAt.mpr fun v => (hf_diff _ (by simp [a]; linarith) (by simp)
        (fun h0 => by have := congrArg Complex.re h0; simp at this)
        (fun h1 => by have := congrArg Complex.re h1; simp [hs_re] at this; linarith)).continuousAt.comp
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
    refine ((ker4_integrable_vert (c := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).const_mul (2 * U ^ 2)).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_)
    dsimp only [f]; rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hU_pos,
      show ((2 : ℂ) + (v : ℂ) * Complex.I).re = 2 by simp,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hz2 : ‖riemannZeta (s + ((2 : ℂ) + (v : ℂ) * Complex.I))‖ ≤ 2 := by
      have hre : 1 < (s + ((2 : ℂ) + (v : ℂ) * Complex.I)).re := by simp [s]; linarith
      rw [zeta_eq_tsum_one_div_nat_cpow hre]
      have hs2 : Summable (fun n : ℕ => (n : ℝ) ^ (-(2 : ℝ))) := Real.summable_nat_rpow.mpr (by norm_num)
      have hpt : ∀ n : ℕ, ‖(1 : ℂ) / (n : ℂ) ^ (s + ((2 : ℂ) + (v : ℂ) * Complex.I))‖ ≤ (n : ℝ) ^ (-(2 : ℝ)) := fun n => by
        by_cases hn0 : n = 0
        · subst hn0; simp [Complex.zero_cpow (show s + ((2 : ℂ) + (v : ℂ) * Complex.I) ≠ 0 from fun h0 => by have := congrArg Complex.re h0; simp at this; linarith)]
        · rw [norm_div, norm_one, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0), one_div, Real.rpow_neg (Nat.cast_nonneg _)]
          exact inv_anti₀ (Real.rpow_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hn0) _)
            (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.pos_of_ne_zero hn0) (by simp [s]; linarith))
      have hsn := hs2.of_nonneg_of_le (fun _ => norm_nonneg _) hpt
      refine (norm_tsum_le_tsum_norm hsn).trans ((hsn.tsum_le_tsum hpt hs2).trans ?_)
      have hval : ∑' n : ℕ, (n : ℝ) ^ (-(2 : ℝ)) = Real.pi ^ 2 / 6 :=
        (tsum_congr fun n => by rw [Real.rpow_neg (Nat.cast_nonneg _), show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast, one_div]).trans hasSum_zeta_two.tsum_eq
      rw [hval]; nlinarith [Real.pi_lt_d2, Real.pi_pos]
    calc ‖riemannZeta (s + ((2 : ℂ) + (v : ℂ) * Complex.I))‖ * ‖ker4 ((2 : ℂ) + (v : ℂ) * Complex.I)‖ * U ^ 2
        ≤ 2 * ‖ker4 ((2 : ℂ) + (v : ℂ) * Complex.I)‖ * U ^ 2 := by gcongr
      _ = 2 * U ^ 2 * ‖ker4 ((2 : ℂ) + (v : ℂ) * Complex.I)‖ := by ring
  have hpt_a : ∀ v : ℝ, ‖f ((a : ℂ) + (v : ℂ) * Complex.I)‖ ≤ 18432 * (1 + v ^ 2)⁻¹ := fun v => by
    have hsw : s + ((a : ℂ) + (v : ℂ) * Complex.I) = (-1 : ℂ) + ((t + v : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [s, a] <;> ring
    dsimp only [f]; rw [hsw, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hU_pos,
      show ((a : ℂ) + (v : ℂ) * Complex.I).re = a by simp]
    have hz : ‖riemannZeta ((-1 : ℂ) + ((t + v : ℝ) : ℂ) * Complex.I)‖ ≤ 48 * U ^ ((3 : ℝ) / 2) * (1 + |v|) ^ ((3 : ℝ) / 2) := by
      refine (norm_zeta_neg_one_line_le (t + v)).trans ?_
      have htv : 1 + |t + v| ≤ 3 * U * (1 + |v|) := by
        calc 1 + |t + v| ≤ 1 + (|t| + |v|) := by linarith [abs_add_le t v]
          _ = 1 + t + |v| := by rw [abs_of_pos (by linarith)]; ring
          _ ≤ 3 * U + |v| := by linarith
          _ ≤ 3 * U * (1 + |v|) := by nlinarith [abs_nonneg v]
      have h332 : (3 : ℝ) ^ ((3 : ℝ) / 2) ≤ 6 := by
        refine le_of_sq_le_sq ?_ (by norm_num)
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]; norm_num
      calc 8 * (1 + |t + v|) ^ ((3 : ℝ) / 2)
          ≤ 8 * (3 * U * (1 + |v|)) ^ ((3 : ℝ) / 2) := by gcongr
        _ = 8 * (3 : ℝ) ^ ((3 : ℝ) / 2) * U ^ ((3 : ℝ) / 2) * (1 + |v|) ^ ((3 : ℝ) / 2) := by
            rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by norm_num) (by linarith)]; ring
        _ ≤ 8 * 6 * U ^ ((3 : ℝ) / 2) * (1 + |v|) ^ ((3 : ℝ) / 2) := by gcongr
        _ = _ := by ring
    have hUa : U ^ a ≤ U ^ (-(3 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hU (by dsimp only [a]; linarith)
    have hUcancel : U ^ ((3 : ℝ) / 2) * U ^ (-(3 : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add hU_pos, show (3 : ℝ) / 2 + -(3 : ℝ) / 2 = 0 by ring, Real.rpow_zero]
    have hk : ‖ker4 ((a : ℂ) + (v : ℂ) * Complex.I)‖ ≤ 192 / (1 + v ^ 2) ^ 2 := by
      rw [ker4_norm_eq]
      have hlb : ∀ r : ℝ, (a + r) ^ 2 + v ^ 2 ≤ ‖((a : ℂ) + (v : ℂ) * Complex.I) + (r : ℂ)‖ ^ 2 := fun r => by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring_nf; rfl
      have h0 : 1 + v ^ 2 ≤ ‖(a : ℂ) + (v : ℂ) * Complex.I‖ ^ 2 := by
        have := hlb 0; simp only [add_zero, Complex.ofReal_zero] at this; dsimp only [a] at this; nlinarith
      have h2 : (1 + v ^ 2) / 16 ≤ ‖(a : ℂ) + (v : ℂ) * Complex.I + 2‖ ^ 2 := by
        have := hlb 2; push_cast at this; dsimp only [a] at this; nlinarith
      have h4 : 1 + v ^ 2 ≤ ‖(a : ℂ) + (v : ℂ) * Complex.I + 4‖ ^ 2 := by
        have := hlb 4; push_cast at this; dsimp only [a] at this; nlinarith
      have h6 : 1 + v ^ 2 ≤ ‖(a : ℂ) + (v : ℂ) * Complex.I + 6‖ ^ 2 := by
        have := hlb 6; push_cast at this; dsimp only [a] at this; nlinarith
      have hsq : (1 + v ^ 2) ^ 4 / 16 ≤
          (‖(a : ℂ) + (v : ℂ) * Complex.I‖ * ‖(a : ℂ) + (v : ℂ) * Complex.I + 2‖ *
           ‖(a : ℂ) + (v : ℂ) * Complex.I + 4‖ * ‖(a : ℂ) + (v : ℂ) * Complex.I + 6‖) ^ 2 := by
        have hm := mul_le_mul (mul_le_mul (mul_le_mul h0 h2 (by positivity) (by positivity))
          h4 (by positivity) (by positivity)) h6 (by positivity) (by positivity)
        linarith [show (‖(a : ℂ) + (v : ℂ) * Complex.I‖ * ‖(a : ℂ) + (v : ℂ) * Complex.I + 2‖ *
            ‖(a : ℂ) + (v : ℂ) * Complex.I + 4‖ * ‖(a : ℂ) + (v : ℂ) * Complex.I + 6‖) ^ 2 =
            ‖(a : ℂ) + (v : ℂ) * Complex.I‖ ^ 2 * ‖(a : ℂ) + (v : ℂ) * Complex.I + 2‖ ^ 2 *
            ‖(a : ℂ) + (v : ℂ) * Complex.I + 4‖ ^ 2 * ‖(a : ℂ) + (v : ℂ) * Complex.I + 6‖ ^ 2 by ring]
      have hden : (1 + v ^ 2) ^ 2 / 4 ≤
          ‖(a : ℂ) + (v : ℂ) * Complex.I‖ * ‖(a : ℂ) + (v : ℂ) * Complex.I + 2‖ *
          ‖(a : ℂ) + (v : ℂ) * Complex.I + 4‖ * ‖(a : ℂ) + (v : ℂ) * Complex.I + 6‖ :=
        le_of_sq_le_sq (by linarith) (by positivity)
      exact (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden).trans_eq (by
        have hpos : (1 + v ^ 2 : ℝ) ^ 2 ≠ 0 := by positivity
        field_simp [hpos]; ring)
    have h1v : (1 + |v|) ^ ((3 : ℝ) / 2) ≤ 2 * (1 + v ^ 2) := by
      have hsq : ((1 + |v|) ^ ((3 : ℝ) / 2)) ^ 2 ≤ (2 * (1 + v ^ 2)) ^ 2 := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
          show (3 : ℝ) / 2 * ((2 : ℕ) : ℝ) = 3 by norm_num,
          show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have h2 : (1 + |v|) ^ 2 ≤ 2 * (1 + v ^ 2) := by nlinarith [sq_abs v, sq_nonneg (|v| - 1)]
        have h3 : (1 + |v|) ^ 3 ≤ 4 * (1 + v ^ 2) ^ 2 := by
          have : 1 + |v| ≤ 2 * (1 + v ^ 2) := by nlinarith [sq_abs v, sq_nonneg (|v| - 1/2)]
          calc (1 + |v|) ^ 3 = (1 + |v|) ^ 2 * (1 + |v|) := by ring
            _ ≤ (2 * (1 + v ^ 2)) * (2 * (1 + v ^ 2)) := mul_le_mul h2 this (by positivity) (by positivity)
            _ = 4 * (1 + v ^ 2) ^ 2 := by ring
        linarith
      exact le_of_sq_le_sq hsq (by positivity)
    calc ‖riemannZeta ((-1 : ℂ) + ((t + v : ℝ) : ℂ) * Complex.I)‖ * ‖ker4 ((a : ℂ) + (v : ℂ) * Complex.I)‖ * U ^ a
        ≤ (48 * U ^ ((3 : ℝ) / 2) * (1 + |v|) ^ ((3 : ℝ) / 2)) * (192 / (1 + v ^ 2) ^ 2) * U ^ (-(3 : ℝ) / 2) :=
          mul_le_mul (mul_le_mul hz hk (norm_nonneg _) (by positivity)) hUa (Real.rpow_nonneg hU_pos.le _) (by positivity)
      _ = 48 * 192 * (U ^ ((3 : ℝ) / 2) * U ^ (-(3 : ℝ) / 2)) * ((1 + |v|) ^ ((3 : ℝ) / 2) / (1 + v ^ 2) ^ 2) := by ring
      _ ≤ 48 * 192 * 1 * (2 * (1 + v ^ 2) / (1 + v ^ 2) ^ 2) := by rw [hUcancel]; gcongr
      _ = 18432 * (1 + v ^ 2)⁻¹ := by field_simp [show (1 + v ^ 2 : ℝ) ≠ 0 by positivity]; ring
  have hint_a : Integrable (fun v : ℝ => f ((a : ℂ) + (v : ℂ) * Complex.I)) volume := by
    have hcont : Continuous (fun v : ℝ => f ((a : ℂ) + (v : ℂ) * Complex.I)) :=
      continuous_iff_continuousAt.mpr fun v => (hf_diff _ (by simp) (by simp [a]; linarith)
        (fun h0 => by have := congrArg Complex.re h0; simp [a] at this; linarith)
        (fun h1 => by have := congrArg Complex.re h1; simp [a, hs_re] at this; linarith)).continuousAt.comp
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
    exact (integrable_inv_one_add_sq.const_mul 18432).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall hpt_a)
  have hline_eq : (∫ v : ℝ, f ((2 : ℂ) + (v : ℂ) * Complex.I)) -
      (∫ v : ℝ, f ((a : ℂ) + (v : ℂ) * Complex.I)) =
      2 * Real.pi * (riemannZeta s + ker4 (1 - s) * (U : ℂ) ^ (1 - s)) := by
    have hl2 := intervalIntegral_tendsto_integral hint_2 (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop
    have hla := intervalIntegral_tendsto_integral hint_a (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop
    have h0 : Tendsto (fun n : ℕ =>
        (∫ v in (-(n : ℝ))..(n : ℝ), f ((2 : ℂ) + (v : ℂ) * Complex.I)) -
        (∫ v in (-(n : ℝ))..(n : ℝ), f ((a : ℂ) + (v : ℂ) * Complex.I)) -
        2 * Real.pi * (riemannZeta s + ker4 (1 - s) * (U : ℂ) ^ (1 - s))) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero_norm' (a := fun n : ℕ =>
        8 * (2 * (n : ℝ) ^ 3 * (48 / ((n : ℝ) - 6) ^ 4) * U ^ 2)) ?_ ?_)
      · filter_upwards [eventually_ge_atTop (Nat.ceil (2 * U + 8))] with n hn
        have hnR : 2 * U + 8 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
        rw [hrect_tot (n : ℝ) hnR, norm_mul, Complex.norm_I, one_mul, norm_norm]
        have hp := hhoriz 1 (by simp) (n : ℝ) hnR
        have hm := hhoriz (-1) (by simp) (n : ℝ) hnR
        simp only [one_mul, neg_one_mul] at hp hm
        have hns := norm_sub_le
          (∫ x in a..2, f ((x : ℂ) + ((-(n : ℝ) : ℝ) : ℂ) * Complex.I))
          (∫ x in a..2, f ((x : ℂ) + ((n : ℝ) : ℂ) * Complex.I))
        linarith
      · have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ 3 / ((n : ℝ) - 6) ^ 4) atTop (𝓝 0) := by
          have h1 : Tendsto (fun n : ℕ => ((n : ℝ) - 6)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ (-6) tendsto_natCast_atTop_atTop)
          have h2 : Tendsto (fun n : ℕ => (1 - 6 / (n : ℝ))⁻¹) atTop (𝓝 1) := by
            have := (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul 6)
            simpa [div_eq_mul_inv] using this.inv₀ (by norm_num)
          have hprod : Tendsto (fun n : ℕ => (1 - 6 / (n : ℝ))⁻¹ ^ 3 * ((n : ℝ) - 6)⁻¹) atTop (𝓝 0) := by
            simpa using (h2.pow 3).mul h1
          refine hprod.congr' ?_
          filter_upwards [eventually_ge_atTop 7] with n hn
          have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          have hn6 : (n : ℝ) - 6 ≠ 0 := by linarith [show (7 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
          field_simp [hnp.ne', hn6]
        simpa [show ∀ n : ℕ, 8 * (2 * (n : ℝ) ^ 3 * (48 / ((n : ℝ) - 6) ^ 4) * U ^ 2) =
          (768 * U ^ 2) * ((n : ℝ) ^ 3 / ((n : ℝ) - 6) ^ 4) by intro n; ring] using hlim.const_mul (768 * U ^ 2)
    exact sub_eq_zero.mp (tendsto_nhds_unique ((hl2.sub hla).sub_const _) h0)
  have hpi_ne : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hzeta_eq : riemannZeta s = smoothZetaSum U s - ker4 (1 - s) * (U : ℂ) ^ (1 - s) -
      (1 / (2 * Real.pi : ℂ)) * ∫ v : ℝ, f ((a : ℂ) + (v : ℂ) * Complex.I) := by
    have hs := smoothZetaSum_eq_mellin hU (show 0 < s.re by rw [hs_re]; linarith)
    have hdiv := congrArg ((1 / (2 * Real.pi : ℂ)) * ·) hline_eq
    rw [mul_sub, show (1 / (2 * Real.pi : ℂ)) * (2 * Real.pi * (riemannZeta s + ker4 (1 - s) * (U : ℂ) ^ (1 - s))) =
      riemannZeta s + ker4 (1 - s) * (U : ℂ) ^ (1 - s) by field_simp [hpi_ne]] at hdiv
    have hs_f : (1 / (2 * Real.pi : ℂ)) * (∫ v : ℝ, f ((2 : ℂ) + (v : ℂ) * Complex.I)) = smoothZetaSum U s := hs.symm
    rw [hs_f] at hdiv
    linear_combination -hdiv
  have hres_bd : ‖ker4 (1 - s) * (U : ℂ) ^ (1 - s)‖ ≤ 48 :=
    norm_ker4_res_le hU hσ0 hσ1 ht0 hs_re hs_im
  have hline_bd : ‖(1 / (2 * Real.pi : ℂ)) * ∫ v : ℝ, f ((a : ℂ) + (v : ℂ) * Complex.I)‖ ≤ 9216 := by
    have hnorm_pi : ‖(1 / (2 * Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
      rw [one_div, one_div, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
    rw [norm_mul, hnorm_pi]
    have hI : ‖∫ v : ℝ, f ((a : ℂ) + (v : ℂ) * Complex.I)‖ ≤ 18432 * Real.pi := by
      refine (norm_integral_le_integral_norm _).trans ((integral_mono hint_a.norm (integrable_inv_one_add_sq.const_mul 18432) hpt_a).trans_eq ?_)
      rw [integral_const_mul, integral_univ_inv_one_add_sq]
    calc (1 / (2 * Real.pi)) * ‖∫ v : ℝ, f ((a : ℂ) + (v : ℂ) * Complex.I)‖
        ≤ (1 / (2 * Real.pi)) * (18432 * Real.pi) := mul_le_mul_of_nonneg_left hI (by positivity)
      _ = 9216 := by field_simp [Real.pi_ne_zero]; norm_num
  rw [hzeta_eq]
  have htri1 := norm_sub_le (smoothZetaSum U s - ker4 (1 - s) * (U : ℂ) ^ (1 - s))
    ((1 / (2 * Real.pi : ℂ)) * ∫ v : ℝ, f ((a : ℂ) + (v : ℂ) * Complex.I))
  have htri2 := norm_sub_le (smoothZetaSum U s) (ker4 (1 - s) * (U : ℂ) ^ (1 - s))
  linarith

private lemma gaussian_fourier_shift {U : ℝ} (hU : 0 < U) (x : ℝ) :
    ∫ t : ℝ, ((Real.exp (-(t - 3 * U / 2) ^ 2 / U ^ 2) : ℝ) : ℂ) * Complex.exp (((x * t : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((x * (3 * U / 2) : ℝ) : ℂ) * Complex.I) *
        ((Real.sqrt Real.pi * U * Real.exp (-U ^ 2 * x ^ 2 / 4) : ℝ) : ℂ) := by
  have hshift := integral_add_right_eq_self (μ := volume) (f := fun t : ℝ =>
    ((Real.exp (-(t - 3 * U / 2) ^ 2 / U ^ 2) : ℝ) : ℂ) * Complex.exp (((x * t : ℝ) : ℂ) * Complex.I)) (3 * U / 2)
  rw [← hshift]
  have hrew : (fun u : ℝ => ((Real.exp (-(u + 3 * U / 2 - 3 * U / 2) ^ 2 / U ^ 2) : ℝ) : ℂ) *
      Complex.exp (((x * (u + 3 * U / 2) : ℝ) : ℂ) * Complex.I)) =
      fun u : ℝ => (Complex.exp (((x * (3 * U / 2) : ℝ) : ℂ) * Complex.I) *
        ((Real.exp (-U ^ 2 * x ^ 2 / 4) : ℝ) : ℂ)) *
        Complex.exp (-(((1 / U ^ 2 : ℝ) : ℂ)) * ((u : ℂ) + (((-(x * U ^ 2 / 2) : ℝ) : ℂ) * Complex.I)) ^ 2) := by
    ext u
    rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hU' : (U : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hU.ne'
    push_cast
    field_simp [hU']
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hrew, integral_const_mul,
    GaussianFourier.integral_cexp_neg_mul_sq_add_real_mul_I (b := ((1 / U ^ 2 : ℝ) : ℂ)) (by rw [Complex.ofReal_re]; positivity) (-(x * U ^ 2 / 2))]
  have hpow : ((Real.pi : ℂ) / ((1 / U ^ 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) = ((Real.sqrt Real.pi * U : ℝ) : ℂ) := by
    have hdiv : (Real.pi : ℂ) / ((1 / U ^ 2 : ℝ) : ℂ) = ((Real.pi * U ^ 2 : ℝ) : ℂ) := by push_cast; field_simp [hU.ne']
    rw [hdiv, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by positivity : 0 ≤ Real.pi * U ^ 2), ← Real.sqrt_eq_rpow,
      Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hU.le]
  rw [hpow]; push_cast; ring

private lemma continuous_smoothZetaSum (U σ : ℝ) :
    Continuous (fun t : ℝ => smoothZetaSum U ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
  unfold smoothZetaSum
  have haux : ∀ S : Finset ℕ, (∀ n ∈ S, n ≠ 0) →
      Continuous (fun t : ℝ => ∑ n ∈ S, (n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) *
        (((1 - ((n : ℝ) / U) ^ 2) ^ 3 : ℝ) : ℂ)) := fun S => by
    induction S using Finset.induction_on with
    | empty => intro _; simpa using continuous_const
    | @insert a S ha ih =>
      intro hS
      have hnp : a ≠ 0 := hS a (Finset.mem_insert_self a S)
      have hrest := ih fun n hn => hS n (Finset.mem_insert_of_mem hn)
      simp_rw [Finset.sum_insert ha]
      have hterm : Continuous (fun t : ℝ => (a : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) *
          (((1 - ((a : ℝ) / U) ^ 2) ^ 3 : ℝ) : ℂ)) := by
        have hne : (a : ℂ) ≠ 0 := by exact_mod_cast hnp
        have heq : (fun t : ℝ => (a : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) *
            (((1 - ((a : ℝ) / U) ^ 2) ^ 3 : ℝ) : ℂ)) =
            fun t : ℝ => Complex.exp (Complex.log (a : ℂ) * (-((σ : ℂ) + (t : ℂ) * Complex.I))) *
              (((1 - ((a : ℝ) / U) ^ 2) ^ 3 : ℝ) : ℂ) := by
          ext t; rw [Complex.cpow_def_of_ne_zero hne]
        rw [heq]
        exact (Complex.continuous_exp.comp (continuous_const.mul
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).neg)).mul continuous_const
      exact hterm.add hrest
  exact haux (Finset.Icc 1 ⌊U⌋₊) fun n hn => by have := (Finset.mem_Icc.mp hn).1; omega

private lemma smooth_gauss_expand {U σ : ℝ} (hU_pos : 0 < U)
    (c : ℕ → ℝ) (hc_eq : ∀ n, c n = (n : ℝ) ^ (-σ) * (1 - ((n : ℝ) / U) ^ 2) ^ 3)
    (hc_nn : ∀ n ∈ Finset.Icc 1 ⌊U⌋₊, 0 ≤ c n)
    (w : ℝ → ℝ) (hw_def : ∀ t, w t = Real.exp (-(t - 3 * U / 2) ^ 2 / U ^ 2))
    (hw_int : Integrable w volume)
    (hfull_int : Integrable (fun t : ℝ => w t * ‖smoothZetaSum U ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) volume) :
    ∫ t : ℝ, w t * ‖smoothZetaSum U ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 ≤
      Real.sqrt Real.pi * U * ∑ m ∈ Finset.Icc 1 ⌊U⌋₊, ∑ n ∈ Finset.Icc 1 ⌊U⌋₊,
        c m * c n * Real.exp (-U ^ 2 * (Real.log ((n : ℝ) / (m : ℝ))) ^ 2 / 4) := by
  have hterm_c : ∀ t : ℝ, (((w t * ‖smoothZetaSum U ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ)) =
      ∑ m ∈ Finset.Icc 1 ⌊U⌋₊, ∑ n ∈ Finset.Icc 1 ⌊U⌋₊,
        ((c m * c n : ℝ) : ℂ) * (((w t : ℝ) : ℂ) * Complex.exp (((Real.log ((n : ℝ) / (m : ℝ)) * t : ℝ) : ℂ) * Complex.I)) := fun t => by
    rw [Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    have hsm_eq : smoothZetaSum U ((σ : ℂ) + (t : ℂ) * Complex.I) =
        ∑ m ∈ Finset.Icc 1 ⌊U⌋₊, ((c m : ℝ) : ℂ) * Complex.exp (-((Real.log (m : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
      unfold smoothZetaSum; refine Finset.sum_congr rfl fun m hm => ?_
      have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
      have hm_ne : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
      rw [hc_eq m, show -((σ : ℂ) + (t : ℂ) * Complex.I) = ((-σ : ℝ) : ℂ) + (-((t : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        Complex.cpow_add _ _ hm_ne,
        show (m : ℂ) ^ ((-σ : ℝ) : ℂ) = (((m : ℝ) ^ (-σ) : ℝ) : ℂ) by rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hm0.le],
        Complex.cpow_def_of_ne_zero hm_ne, ← Complex.ofReal_natCast m, ← Complex.ofReal_log hm0.le,
        Complex.ofReal_mul, mul_right_comm]
      congr 1; congr 1; push_cast; ring
    rw [hsm_eq, map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
      show starRingEnd ℂ (-((Real.log (n : ℝ) * t : ℝ) : ℂ) * Complex.I) = ((Real.log (n : ℝ) * t : ℝ) : ℂ) * Complex.I by
        rw [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, neg_mul, mul_neg, neg_neg]]
    have hmul_e : Complex.exp (-((Real.log (m : ℝ) * t : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((Real.log (n : ℝ) * t : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((Real.log ((n : ℝ) / (m : ℝ)) * t : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add, Real.log_div hn0.ne' hm0.ne']; congr 1; push_cast; ring
    calc ((w t : ℝ) : ℂ) * (((c m : ℝ) : ℂ) * Complex.exp (-((Real.log (m : ℝ) * t : ℝ) : ℂ) * Complex.I) *
            (((c n : ℝ) : ℂ) * Complex.exp (((Real.log (n : ℝ) * t : ℝ) : ℂ) * Complex.I)))
        = ((c m * c n : ℝ) : ℂ) * (((w t : ℝ) : ℂ) * (Complex.exp (-((Real.log (m : ℝ) * t : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((Real.log (n : ℝ) * t : ℝ) : ℂ) * Complex.I))) := by push_cast; ring
      _ = ((c m * c n : ℝ) : ℂ) * (((w t : ℝ) : ℂ) * Complex.exp (((Real.log ((n : ℝ) / (m : ℝ)) * t : ℝ) : ℂ) * Complex.I)) := by rw [hmul_e]
  have hterm_int : ∀ x : ℝ, Integrable (fun t : ℝ =>
      ((w t : ℝ) : ℂ) * Complex.exp (((x * t : ℝ) : ℂ) * Complex.I)) volume := fun x =>
    hw_int.mono' (by
      have hwc : Continuous w := by
        rw [show w = fun t => Real.exp (-(t - 3 * U / 2) ^ 2 / U ^ 2) from funext hw_def]
        exact Real.continuous_exp.comp (((continuous_id.sub continuous_const).pow 2).neg.div_const _)
      exact ((Complex.continuous_ofReal.comp hwc).mul (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t => by
        rw [hw_def t, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          Complex.norm_exp_ofReal_mul_I, mul_one])
  have hce : ((∫ t : ℝ, w t * ‖smoothZetaSum U ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ Finset.Icc 1 ⌊U⌋₊, ∑ n ∈ Finset.Icc 1 ⌊U⌋₊,
        ((c m * c n : ℝ) : ℂ) *
        (Complex.exp (((Real.log ((n : ℝ) / (m : ℝ)) * (3 * U / 2) : ℝ) : ℂ) * Complex.I) *
          ((Real.sqrt Real.pi * U * Real.exp (-U ^ 2 * (Real.log ((n : ℝ) / (m : ℝ))) ^ 2 / 4) : ℝ) : ℂ)) := by
    rw [show ((∫ t : ℝ, w t * ‖smoothZetaSum U ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) =
        ∫ t : ℝ, ((w t * ‖smoothZetaSum U ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) from
          (Complex.ofRealCLM.integral_comp_comm hfull_int).symm,
      integral_congr_ae (Filter.Eventually.of_forall hterm_c),
      (int_finset_sum_zm _ _ fun m _ => (int_finset_sum_zm _ _ fun n _ => (hterm_int _).const_mul _).1).2]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [(int_finset_sum_zm _ _ fun n _ => (hterm_int _).const_mul _).2]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [integral_const_mul]
    simp_rw [hw_def]
    rw [gaussian_fourier_shift hU_pos]
  have hre := congrArg Complex.re hce
  rw [Complex.ofReal_re, Complex.re_sum] at hre
  rw [hre, Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm => ?_
  rw [Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn => ?_
  rw [← mul_assoc, show ((c m * c n : ℝ) : ℂ) * Complex.exp (((Real.log ((n : ℝ) / (m : ℝ)) * (3 * U / 2) : ℝ) : ℂ) * Complex.I) *
    ((Real.sqrt Real.pi * U * Real.exp (-U ^ 2 * (Real.log ((n : ℝ) / (m : ℝ))) ^ 2 / 4) : ℝ) : ℂ) =
    ((c m * c n * (Real.sqrt Real.pi * U * Real.exp (-U ^ 2 * (Real.log ((n : ℝ) / (m : ℝ))) ^ 2 / 4)) : ℝ) : ℂ) *
    Complex.exp (((Real.log ((n : ℝ) / (m : ℝ)) * (3 * U / 2) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
  have hnn : 0 ≤ c m * c n * (Real.sqrt Real.pi * U * Real.exp (-U ^ 2 * (Real.log ((n : ℝ) / (m : ℝ))) ^ 2 / 4)) :=
    mul_nonneg (mul_nonneg (hc_nn m hm) (hc_nn n hn)) (by positivity)
  have := mul_le_mul_of_nonneg_left (Real.cos_le_one (Real.log ((n : ℝ) / (m : ℝ)) * (3 * U / 2))) hnn
  linarith

private lemma smooth_diag_off {U : ℝ} (hU : 1 ≤ U) (c : ℕ → ℝ)
    (hc_nn : ∀ n ∈ Finset.Icc 1 ⌊U⌋₊, 0 ≤ c n)
    (hc_le : ∀ n ∈ Finset.Icc 1 ⌊U⌋₊, c n ≤ (n : ℝ) ^ (-(1 / 2 : ℝ))) :
    ∑ m ∈ Finset.Icc 1 ⌊U⌋₊, ∑ n ∈ Finset.Icc 1 ⌊U⌋₊,
      c m * c n * Real.exp (-U ^ 2 * (Real.log ((n : ℝ) / (m : ℝ))) ^ 2 / 4) ≤
      11 * (1 + Real.log U) := by
  have hU_pos : 0 < U := by linarith
  have hharm : ∑ m ∈ Finset.Icc 1 ⌊U⌋₊, (m : ℝ)⁻¹ ≤ 1 + Real.log U := by
    have hsub : ∀ M : ℕ, 1 ≤ M → ∑ m ∈ Finset.Icc 1 M, (m : ℝ)⁻¹ ≤ 1 + Real.log (M : ℝ) := by
      intro M hM
      induction M, hM using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
        have hk1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
        rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by ext m; simp; omega,
          Finset.sum_insert (by simp)]
        have hstep : ((k + 1 : ℕ) : ℝ)⁻¹ ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
          rw [← Real.log_div hk1.ne' hk0.ne']
          have h := Real.log_le_sub_one_of_pos (div_pos hk0 hk1)
          have hneg : Real.log ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) = -Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := by
            rw [← Real.log_inv, inv_div]
          rw [hneg] at h
          have heq : 1 - (k : ℝ) / ((k + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ)⁻¹ := by
            push_cast; field_simp [hk1.ne']; ring
          linarith
        linarith
    rcases eq_or_ne ⌊U⌋₊ 0 with h0 | hne
    · simp [h0]; linarith [Real.log_nonneg hU]
    · exact (hsub ⌊U⌋₊ (Nat.pos_of_ne_zero hne)).trans
        (by linarith [Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hne) (Nat.floor_le hU_pos.le)])
  have hgeom : ∑ k ∈ Finset.Icc 1 ⌊U⌋₊, Real.exp (-(k : ℝ) / 4) ≤ 5 := by
    have hr0 : 0 ≤ Real.exp (-(1 / 4 : ℝ)) := (Real.exp_pos _).le
    have hr1 : Real.exp (-(1 / 4 : ℝ)) ≤ 4 / 5 := by
      rw [Real.exp_neg, show (4 / 5 : ℝ) = (5 / 4 : ℝ)⁻¹ by norm_num]
      refine inv_anti₀ (by norm_num) ?_
      have := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 / 4 by norm_num) 2
      norm_num [Finset.sum_range_succ, Nat.factorial] at this; linarith
    have hrew : ∑ k ∈ Finset.Icc 1 ⌊U⌋₊, Real.exp (-(k : ℝ) / 4) =
        ∑ j ∈ Finset.range ⌊U⌋₊, (Real.exp (-(1 / 4 : ℝ))) ^ (j + 1) := by
      rw [show Finset.Icc 1 ⌊U⌋₊ = (Finset.range ⌊U⌋₊).image (fun j => j + 1) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        exact ⟨fun ⟨h1, h2⟩ => ⟨k - 1, by omega, by omega⟩, fun ⟨j, hj, h⟩ => by omega⟩,
        Finset.sum_image (fun a _ b _ h => by omega)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [hrew]
    have hsum_le : ∑ j ∈ Finset.range ⌊U⌋₊, (Real.exp (-(1 / 4 : ℝ))) ^ (j + 1) ≤
        ∑ j ∈ Finset.range ⌊U⌋₊, (4 / 5 : ℝ) ^ j :=
      Finset.sum_le_sum fun j _ =>
        (pow_le_pow_of_le_one hr0 (by linarith) (Nat.le_succ j)).trans (pow_le_pow_left₀ hr0 hr1 j)
    refine hsum_le.trans ?_
    rw [geom_sum_eq (by norm_num : (4 / 5 : ℝ) ≠ 1)]
    have hgeo : ((4 / 5 : ℝ) ^ ⌊U⌋₊ - 1) / (4 / 5 - 1) = 5 * (1 - (4 / 5 : ℝ) ^ ⌊U⌋₊) := by ring
    rw [hgeo]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 5) ⌊U⌋₊]
  have hpair : ∀ m n : ℕ, m ∈ Finset.Icc 1 ⌊U⌋₊ → n ∈ Finset.Icc 1 ⌊U⌋₊ → m < n →
      c m * c n * Real.exp (-U ^ 2 * (Real.log ((n : ℝ) / (m : ℝ))) ^ 2 / 4) ≤
        (m : ℝ)⁻¹ * Real.exp (-((n - m : ℕ) : ℝ) / 4) := fun m n hm hn hlt => by
    have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hnU : (n : ℝ) ≤ U := (Nat.le_floor_iff hU_pos.le).mp (Finset.mem_Icc.mp hn).2
    have hcm : c m * c n ≤ (m : ℝ)⁻¹ := by
      calc c m * c n ≤ (m : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul (hc_le m hm) (hc_le n hn) (hc_nn n hn) (by positivity)
        _ ≤ (m : ℝ) ^ (-(1 / 2 : ℝ)) * (m : ℝ) ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hm0 (by exact_mod_cast hlt.le) (by norm_num)) (by positivity)
        _ = (m : ℝ)⁻¹ := by
            rw [← Real.rpow_add hm0, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    have hlog_lb : ((n - m : ℕ) : ℝ) / U ≤ Real.log ((n : ℝ) / (m : ℝ)) := by
      have h := Real.log_le_sub_one_of_pos (div_pos hm0 hn0)
      rw [show Real.log ((m : ℝ) / (n : ℝ)) = -Real.log ((n : ℝ) / (m : ℝ)) by rw [← Real.log_inv, inv_div]] at h
      have hsub : 1 - (m : ℝ) / (n : ℝ) = ((n - m : ℕ) : ℝ) / (n : ℝ) := by
        rw [Nat.cast_sub hlt.le]; field_simp [hn0.ne']
      have hdiv : ((n - m : ℕ) : ℝ) / U ≤ ((n - m : ℕ) : ℝ) / (n : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) hn0 hnU
      linarith
    have hsq_lb : ((n - m : ℕ) : ℝ) ≤ U ^ 2 * (Real.log ((n : ℝ) / (m : ℝ))) ^ 2 := by
      have h1 : ((n - m : ℕ) : ℝ) ≤ U * Real.log ((n : ℝ) / (m : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hlog_lb hU_pos.le
        rwa [mul_div_cancel₀ _ hU_pos.ne'] at this
      have hge1 : (1 : ℝ) ≤ ((n - m : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - m)
      have h2 : ((n - m : ℕ) : ℝ) ^ 2 ≤ (U * Real.log ((n : ℝ) / (m : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (by linarith) h1 2
      nlinarith
    exact mul_le_mul hcm (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity)
  have hterm_le : ∀ m ∈ Finset.Icc 1 ⌊U⌋₊, ∀ n ∈ Finset.Icc 1 ⌊U⌋₊,
      c m * c n * Real.exp (-U ^ 2 * (Real.log ((n : ℝ) / (m : ℝ))) ^ 2 / 4) ≤
        (if m = n then (m : ℝ)⁻¹ else 0) +
        (if m < n then (m : ℝ)⁻¹ * Real.exp (-((n - m : ℕ) : ℝ) / 4) else 0) +
        (if n < m then (n : ℝ)⁻¹ * Real.exp (-((m - n : ℕ) : ℝ) / 4) else 0) := fun m hm n hn => by
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · simp only [hlt.ne, hlt, not_lt.mpr hlt.le, ↓reduceIte, zero_add, add_zero]; exact hpair m n hm hn hlt
    · have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
      simp only [lt_irrefl, ↓reduceIte, add_zero, div_self hm0.ne', Real.log_one, zero_pow two_ne_zero, mul_zero, zero_div, Real.exp_zero, mul_one]
      calc c m * c m ≤ (m : ℝ) ^ (-(1 / 2 : ℝ)) * (m : ℝ) ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul (hc_le m hm) (hc_le m hm) (hc_nn m hm) (by positivity)
        _ = (m : ℝ)⁻¹ := by
            rw [← Real.rpow_add hm0, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    · simp only [hgt.ne', hgt, not_lt.mpr hgt.le, ↓reduceIte, zero_add]
      rw [mul_comm (c m), show Real.log ((n : ℝ) / (m : ℝ)) = -Real.log ((m : ℝ) / (n : ℝ)) by rw [← Real.log_inv, inv_div], neg_sq]
      exact hpair n m hn hm hgt
  have htot := Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun n hn => hterm_le m hm n hn
  simp only [Finset.sum_add_distrib] at htot
  have hd_bd : ∑ m ∈ Finset.Icc 1 ⌊U⌋₊, ∑ n ∈ Finset.Icc 1 ⌊U⌋₊, (if m = n then (m : ℝ)⁻¹ else 0) ≤ 1 + Real.log U :=
    (Finset.sum_le_sum fun m hm => by simp [hm]).trans hharm
  have ho_bd : ∑ m ∈ Finset.Icc 1 ⌊U⌋₊, ∑ n ∈ Finset.Icc 1 ⌊U⌋₊,
      (if m < n then (m : ℝ)⁻¹ * Real.exp (-((n - m : ℕ) : ℝ) / 4) else 0) ≤ 5 * (1 + Real.log U) := by
    calc _ ≤ ∑ m ∈ Finset.Icc 1 ⌊U⌋₊, (m : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 ⌊U⌋₊, Real.exp (-(k : ℝ) / 4) :=
          Finset.sum_le_sum fun m _ => by
            rw [← Finset.sum_filter, ← Finset.mul_sum]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            let S : Finset ℕ := (Finset.Icc 1 ⌊U⌋₊).filter (m < ·)
            have himg : ∑ n ∈ S, Real.exp (-((n - m : ℕ) : ℝ) / 4) =
                ∑ k ∈ S.image (fun n : ℕ => n - m), Real.exp (-(k : ℝ) / 4) :=
              (Finset.sum_image (f := fun k : ℕ => Real.exp (-(k : ℝ) / 4)) (g := fun n : ℕ => n - m) (s := S)
                fun a ha b hb h => by
                  have ha' := (Finset.mem_filter.mp ha).2
                  have hb' := (Finset.mem_filter.mp hb).2
                  dsimp only at h; omega).symm
            rw [himg]
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (fun k hk => by
                rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩
                simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn
                exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
              (fun _ _ _ => (Real.exp_pos _).le)
      _ ≤ (∑ m ∈ Finset.Icc 1 ⌊U⌋₊, (m : ℝ)⁻¹) * 5 := by
          rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_left hgeom (Finset.sum_nonneg fun _ _ => by positivity)
      _ ≤ (1 + Real.log U) * 5 := mul_le_mul_of_nonneg_right hharm (by norm_num)
      _ = 5 * (1 + Real.log U) := by ring
  have ho2_bd : ∑ m ∈ Finset.Icc 1 ⌊U⌋₊, ∑ n ∈ Finset.Icc 1 ⌊U⌋₊,
      (if n < m then (n : ℝ)⁻¹ * Real.exp (-((m - n : ℕ) : ℝ) / 4) else 0) ≤ 5 * (1 + Real.log U) := by
    rw [Finset.sum_comm]; exact ho_bd
  linarith

lemma zeta_second_moment_dyadic {σ U : ℝ} (hσ0 : 1 / 2 ≤ σ) (hσ1 : σ ≤ 3 / 4) (hU : 1 ≤ U) :
    ∫ t in U..(2 * U), ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 ≤ 10 ^ 9 * U * Real.log (2 * U) := by
  have hU_pos : 0 < U := by linarith
  have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2U : (0.69 : ℝ) ≤ Real.log (2 * U) := hlog2.trans (Real.log_le_log (by norm_num) (by linarith))
  have h1log : 1 + Real.log U ≤ 3 * Real.log (2 * U) := by
    have : Real.log (2 * U) = Real.log 2 + Real.log U := Real.log_mul (by norm_num) hU_pos.ne'
    linarith [Real.log_nonneg hU]
  let c : ℕ → ℝ := fun n => (n : ℝ) ^ (-σ) * (1 - ((n : ℝ) / U) ^ 2) ^ 3
  have hc_nn : ∀ n ∈ Finset.Icc 1 ⌊U⌋₊, 0 ≤ c n := fun n hn => by
    have hnu : (n : ℝ) / U ≤ 1 := (div_le_one hU_pos).mpr ((Nat.le_floor_iff hU_pos.le).mp (Finset.mem_Icc.mp hn).2)
    have hsq : ((n : ℝ) / U) ^ 2 ≤ 1 := by nlinarith [div_nonneg (Nat.cast_nonneg n) hU_pos.le]
    exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (pow_nonneg (by linarith) 3)
  have hc_le : ∀ n ∈ Finset.Icc 1 ⌊U⌋₊, c n ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := fun n hn => by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hnu0 : 0 ≤ (n : ℝ) / U := div_nonneg (Nat.cast_nonneg n) hU_pos.le
    have hpow : (1 - ((n : ℝ) / U) ^ 2) ^ 3 ≤ 1 := pow_le_one₀ (by
      have hnu : (n : ℝ) / U ≤ 1 := (div_le_one hU_pos).mpr ((Nat.le_floor_iff hU_pos.le).mp (Finset.mem_Icc.mp hn).2)
      nlinarith) (by nlinarith)
    calc c n ≤ (n : ℝ) ^ (-σ) * 1 := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (by linarith) _)
      _ ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [mul_one]; exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hsmooth_int : ∫ t in U..(2 * U), ‖smoothZetaSum U ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 ≤
      132 * U * Real.log (2 * U) := by
    let w : ℝ → ℝ := fun t => Real.exp (-(t - 3 * U / 2) ^ 2 / U ^ 2)
    have hw_ge : ∀ t ∈ Set.Icc U (2 * U), (1 / 2 : ℝ) ≤ w t := fun t ht => by
      dsimp only [w]
      have hsq : (t - 3 * U / 2) ^ 2 ≤ U ^ 2 / 4 := by nlinarith [ht.1, ht.2]
      have hexp : -(1 / 4 : ℝ) ≤ -(t - 3 * U / 2) ^ 2 / U ^ 2 := by
        rw [le_div_iff₀ (by positivity)]; linarith
      have he : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
        rw [Real.exp_neg, show (1 / 2 : ℝ) = 2⁻¹ by norm_num]
        refine inv_anti₀ (Real.exp_pos _) ?_
        have h := Real.exp_bound (x := (1 / 4 : ℝ)) (by norm_num) (n := 2) (by norm_num)
        norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith [(abs_le.mp h).2]
      exact he.trans (Real.exp_le_exp.mpr hexp)
    have hsm_cont : Continuous (fun t : ℝ => smoothZetaSum U ((σ : ℂ) + (t : ℂ) * Complex.I)) :=
      continuous_smoothZetaSum U σ
    have hsm_bd : ∀ t : ℝ, ‖smoothZetaSum U ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 ≤
        (∑ n ∈ Finset.Icc 1 ⌊U⌋₊, c n) ^ 2 := fun t => by
      refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)) 2
      have hnp : 0 < n := (Finset.mem_Icc.mp hn).1
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos hnp, show (-((σ : ℂ) + (t : ℂ) * Complex.I)).re = -σ by simp,
        Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (by
          have hnu : (n : ℝ) / U ≤ 1 := (div_le_one hU_pos).mpr ((Nat.le_floor_iff hU_pos.le).mp (Finset.mem_Icc.mp hn).2)
          nlinarith [div_nonneg (Nat.cast_nonneg n) hU_pos.le]) 3)]
    have hw_int : Integrable w volume := by
      have := (integrable_exp_neg_mul_sq (show 0 < 1 / U ^ 2 by positivity)).comp_sub_right (3 * U / 2)
      refine this.congr (Filter.Eventually.of_forall fun t => by dsimp only [w]; congr 1; ring)
    have hfull_int : Integrable (fun t : ℝ => w t * ‖smoothZetaSum U ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) volume :=
      (hw_int.mul_const _).mono' (by
        have hwc : Continuous w := Real.continuous_exp.comp (((continuous_id.sub continuous_const).pow 2).neg.div_const _)
        exact (hwc.mul (hsm_cont.norm.pow 2)).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun t => by
          rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
          exact mul_le_mul_of_nonneg_left (hsm_bd t) (Real.exp_pos _).le)
    have hstep1 : ∫ t in U..(2 * U), ‖smoothZetaSum U ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 ≤
        2 * ∫ t : ℝ, w t * ‖smoothZetaSum U ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 := by
      calc ∫ t in U..(2 * U), ‖smoothZetaSum U ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2
          ≤ ∫ t in U..(2 * U), 2 * (w t * ‖smoothZetaSum U ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) :=
            intervalIntegral.integral_mono_on (by linarith)
              ((hsm_cont.norm.pow 2).intervalIntegrable _ _)
              ((Continuous.const_mul (Real.continuous_exp.comp (((continuous_id.sub continuous_const).pow 2).neg.div_const _) |>.mul (hsm_cont.norm.pow 2)) 2).intervalIntegrable _ _)
              fun t ht => by nlinarith [hw_ge t ht, sq_nonneg ‖smoothZetaSum U ((σ : ℂ) + (t : ℂ) * Complex.I)‖]
        _ = 2 * ∫ t in U..(2 * U), w t * ‖smoothZetaSum U ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ 2 * ∫ t : ℝ, w t * ‖smoothZetaSum U ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            rw [intervalIntegral.integral_of_le (by linarith)]
            exact setIntegral_le_integral hfull_int (Filter.Eventually.of_forall fun _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
    have hexpand := smooth_gauss_expand hU_pos c (fun _ => rfl) hc_nn w (fun _ => rfl) hw_int hfull_int
    have hdiag_off := smooth_diag_off hU c hc_nn hc_le
    have hsqrt_pi : Real.sqrt Real.pi ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
    calc ∫ t in U..(2 * U), ‖smoothZetaSum U ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2
        ≤ 2 * (Real.sqrt Real.pi * U * (11 * (1 + Real.log U))) :=
          hstep1.trans (mul_le_mul_of_nonneg_left (hexpand.trans (mul_le_mul_of_nonneg_left hdiag_off (by positivity))) (by norm_num))
      _ ≤ 2 * (2 * U * (11 * (3 * Real.log (2 * U)))) := by
          have hm1 : Real.sqrt Real.pi * U ≤ 2 * U := mul_le_mul_of_nonneg_right hsqrt_pi hU_pos.le
          have hm2 : 11 * (1 + Real.log U) ≤ 11 * (3 * Real.log (2 * U)) := by linarith
          have h11 : 0 ≤ 11 * (1 + Real.log U) := by linarith [Real.log_nonneg hU]
          linarith [mul_le_mul hm1 hm2 h11 (by positivity)]
      _ = 132 * U * Real.log (2 * U) := by ring
  have hζ_cont : Continuous (fun t : ℝ => riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (differentiableAt_riemannZeta (fun h => by have := congrArg Complex.re h; simp at this; linarith)).continuousAt.comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
  have hsm_cont : Continuous (fun t : ℝ => smoothZetaSum U ((σ : ℂ) + (t : ℂ) * Complex.I)) :=
    continuous_smoothZetaSum U σ
  calc ∫ t in U..(2 * U), ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2
      ≤ ∫ t in U..(2 * U), (2 * ‖smoothZetaSum U ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 + 2 * 10000 ^ 2) :=
        intervalIntegral.integral_mono_on (by linarith) ((hζ_cont.norm.pow 2).intervalIntegrable _ _)
          (((hsm_cont.norm.pow 2).const_mul 2 |>.add continuous_const).intervalIntegrable _ _)
          fun t ht => by
            have hb := norm_zeta_le_smooth hU hσ0 hσ1 ht.1 ht.2
            nlinarith [norm_nonneg (riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)),
              norm_nonneg (smoothZetaSum U ((σ : ℂ) + (t : ℂ) * Complex.I)),
              sq_nonneg (‖smoothZetaSum U ((σ : ℂ) + (t : ℂ) * Complex.I)‖ - 10000)]
    _ = 2 * (∫ t in U..(2 * U), ‖smoothZetaSum U ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) + 2 * 10000 ^ 2 * U := by
        rw [intervalIntegral.integral_add (f := fun t : ℝ => 2 * ‖smoothZetaSum U ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2)
          (g := fun _ : ℝ => (2 * 10000 ^ 2 : ℝ))
          (((hsm_cont.norm.pow 2).const_mul 2).intervalIntegrable _ _) intervalIntegrable_const,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]; ring
    _ ≤ 2 * (132 * U * Real.log (2 * U)) + 2 * 10000 ^ 2 * U := by linarith
    _ ≤ 10 ^ 9 * U * Real.log (2 * U) := by nlinarith

private lemma norm_zeta_conj_eq (σ t : ℝ) :
    ‖riemannZeta ((σ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)‖ = ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := by
  let g1 : ℂ → ℂ := fun s => riemannZeta s
  let g2 : ℂ → ℂ := fun s => starRingEnd ℂ (riemannZeta (starRingEnd ℂ s))
  have h1 : AnalyticOnNhd ℂ g1 ({(1 : ℂ)}ᶜ) :=
    DifferentiableOn.analyticOnNhd (fun s hs => (differentiableAt_riemannZeta hs).differentiableWithinAt) isOpen_compl_singleton
  have h2 : AnalyticOnNhd ℂ g2 ({(1 : ℂ)}ᶜ) := by
    refine DifferentiableOn.analyticOnNhd (fun s hs => ?_) isOpen_compl_singleton
    have hcs : starRingEnd ℂ s ≠ 1 := fun h => hs (by
      have := congrArg (starRingEnd ℂ) h; simpa using this)
    have hd := (differentiableAt_riemannZeta hcs).hasDerivAt
    have hdg : HasDerivAt g2 (starRingEnd ℂ (deriv riemannZeta (starRingEnd ℂ s))) s := by
      have hsc : Tendsto (fun z : ℂ => starRingEnd ℂ z) (𝓝[≠] s) (𝓝[≠] (starRingEnd ℂ s)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (Complex.continuous_conj.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {s}ᶜ)))
          (Filter.Eventually.mono (self_mem_nhdsWithin (a := s)) fun z hz he =>
            (Set.mem_compl_singleton_iff.mp hz) (by
              have he' : starRingEnd ℂ z = starRingEnd ℂ s := Set.mem_singleton_iff.mp he
              simpa using congrArg (starRingEnd ℂ) he'))
      have ht := (Complex.continuous_conj.continuousAt.tendsto.comp
        ((hasDerivAt_iff_tendsto_slope.mp hd).comp hsc))
      refine hasDerivAt_iff_tendsto_slope.mpr (ht.congr fun z => ?_)
      dsimp only [Function.comp_apply, g2]
      rw [slope_def_field, slope_def_field, map_div₀, map_sub, map_sub, Complex.conj_conj, Complex.conj_conj]
    exact hdg.differentiableAt.differentiableWithinAt
  have heq_gt1 : ∀ s : ℂ, 1 < s.re → g1 s = g2 s := fun s hs => by
    have hcs : 1 < (starRingEnd ℂ s).re := by simpa using hs
    dsimp only [g1, g2]
    have hsm : Summable (fun n : ℕ => (1 : ℂ) / (n : ℂ) ^ (starRingEnd ℂ s)) :=
      Summable.of_norm_bounded (g := fun n : ℕ => (n : ℝ) ^ (-(starRingEnd ℂ s).re))
        (Real.summable_nat_rpow.mpr (by linarith)) fun n => by
        by_cases hn0 : n = 0
        · subst hn0
          have hne0 : starRingEnd ℂ s ≠ 0 := fun h => by rw [h] at hcs; simp at hcs; linarith
          simp only [Nat.cast_zero, Complex.zero_cpow hne0, div_zero, norm_zero]
          exact Real.rpow_nonneg le_rfl _
        · rw [norm_div, norm_one, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0),
            one_div, Real.rpow_neg (Nat.cast_nonneg _)]
    rw [zeta_eq_tsum_one_div_nat_cpow hs, zeta_eq_tsum_one_div_nat_cpow hcs,
      show starRingEnd ℂ (∑' n : ℕ, (1 : ℂ) / (n : ℂ) ^ (starRingEnd ℂ s)) =
        ∑' n : ℕ, starRingEnd ℂ ((1 : ℂ) / (n : ℂ) ^ (starRingEnd ℂ s)) from
        Complex.conjCLE.toContinuousLinearMap.map_tsum hsm]
    refine tsum_congr fun n => ?_
    by_cases hn0 : n = 0
    · subst hn0
      have hs0 : s ≠ 0 := fun h => by rw [h] at hs; simp at hs; linarith
      have hcs0 : starRingEnd ℂ s ≠ 0 := fun h => hs0 (by simpa using congrArg (starRingEnd ℂ) h)
      simp [Complex.zero_cpow hs0, Complex.zero_cpow hcs0]
    · have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
      have hne : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
      rw [map_div₀, map_one]; congr 1
      rw [Complex.cpow_def_of_ne_zero hne, Complex.cpow_def_of_ne_zero hne,
        ← Complex.exp_conj, map_mul, Complex.conj_conj,
        show Complex.log (n : ℂ) = ((Real.log (n : ℝ) : ℝ) : ℂ) by
          rw [← Complex.ofReal_natCast n, Complex.ofReal_log hnp.le],
        Complex.conj_ofReal]
  have hpre : IsPreconnected ({(1 : ℂ)}ᶜ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp : 1 < Module.rank ℝ ℂ) (1 : ℂ)).isPreconnected
  have hall : ∀ s : ℂ, s ≠ 1 → riemannZeta s = starRingEnd ℂ (riemannZeta (starRingEnd ℂ s)) := fun s hs =>
    h1.eqOn_of_preconnected_of_eventuallyEq h2 hpre (show (2 : ℂ) ∈ ({(1 : ℂ)}ᶜ) by norm_num)
      (Filter.Eventually.mono ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp : (1 : ℝ) < (2 : ℂ).re)) heq_gt1) hs
  by_cases h1eq : (σ : ℂ) + (t : ℂ) * Complex.I = 1
  · have ht0 : t = 0 := by have := congrArg Complex.im h1eq; simpa using this
    rw [ht0]; simp
  · have h := hall ((σ : ℂ) + (t : ℂ) * Complex.I) h1eq
    rw [show starRingEnd ℂ ((σ : ℂ) + (t : ℂ) * Complex.I) = (σ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I by
      apply Complex.ext <;> simp] at h
    rw [h, Complex.norm_conj]

private lemma boxcar4_dyadic_le {σ Δ0 : ℝ} (hσ0 : 1 / 2 ≤ σ) (hσ1 : σ ≤ 3 / 4) (hΔ0 : 0 < Δ0) (k : ℕ) :
    ∫ t in ((2 : ℝ) ^ k)..((2 : ℝ) ^ (k + 1)),
      ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ / (1 + Δ0 * |t|) ^ 4 ≤
      4 * 10 ^ 4 * (2 : ℝ) ^ k * Real.sqrt (k + 1 : ℝ) / (1 + Δ0 * (2 : ℝ) ^ k) ^ 4 := by
  let g : ℝ → ℝ := fun t => ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ / (1 + Δ0 * |t|) ^ 4
  have hζ_cont : Continuous (fun t : ℝ => riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (differentiableAt_riemannZeta (fun h => by have := congrArg Complex.re h; simp at this; linarith)).continuousAt.comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
  have hg_cont : Continuous g :=
    hζ_cont.norm.div ((continuous_const.add (continuous_const.mul continuous_abs)).pow 4)
      fun t => pow_ne_zero 4 (by positivity)
  set U : ℝ := (2 : ℝ) ^ k
  have hU1 : 1 ≤ U := one_le_pow₀ (by norm_num)
  have hU_pos : 0 < U := by linarith
  have h2U : (2 : ℝ) ^ (k + 1) = 2 * U := by dsimp only [U]; ring
  rw [h2U]
  have hpt : ∫ t in U..(2 * U), g t ≤ (1 / (1 + Δ0 * U) ^ 4) * ∫ t in U..(2 * U), ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by linarith) (hg_cont.intervalIntegrable _ _)
      ((hζ_cont.norm.const_mul _).intervalIntegrable _ _) fun t ht => ?_
    dsimp only [g]; rw [one_div_mul_eq_div]
    refine div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) (pow_le_pow_left₀ (by positivity) ?_ 4)
    rw [abs_of_pos (by linarith [ht.1])]; nlinarith [ht.1]
  have hcs : (∫ t in U..(2 * U), ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖) ^ 2 ≤
      U * ∫ t in U..(2 * U), ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 := by
    let f : ℝ → ℝ := fun t => ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖
    let avg : ℝ := (∫ t in U..(2 * U), f t) / U
    have hnn : 0 ≤ ∫ t in U..(2 * U), (f t - avg) ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
    have hf1 : IntervalIntegrable f volume U (2 * U) := hζ_cont.norm.intervalIntegrable _ _
    have hf2 : IntervalIntegrable (fun t => f t ^ 2) volume U (2 * U) := (hζ_cont.norm.pow 2).intervalIntegrable _ _
    have hexp : ∫ t in U..(2 * U), (f t - avg) ^ 2 =
        (∫ t in U..(2 * U), f t ^ 2) - 2 * avg * (∫ t in U..(2 * U), f t) + avg ^ 2 * U := by
      have hrew : (fun t => (f t - avg) ^ 2) = fun t => (f t ^ 2 - 2 * avg * f t) + avg ^ 2 := by
        ext t; ring
      rw [hrew, intervalIntegral.integral_add (hf2.sub (hf1.const_mul _)) intervalIntegrable_const,
        intervalIntegral.integral_sub hf2 (hf1.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [hexp] at hnn
    have hmul := mul_le_mul_of_nonneg_left hnn hU_pos.le
    dsimp only [avg] at hmul
    field_simp [hU_pos.ne'] at hmul
    rw [mul_comm U 2] at hmul
    linarith
  have hzm := zeta_second_moment_dyadic hσ0 hσ1 hU1
  have hlog_eq : Real.log (2 * U) ≤ (k + 1 : ℝ) := by
    rw [← h2U, Real.log_pow]; push_cast
    nlinarith [Real.log_two_lt_d9]
  have hsq : (∫ t in U..(2 * U), ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖) ^ 2 ≤
      (4 * 10 ^ 4 * U * Real.sqrt (k + 1 : ℝ)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    calc _ ≤ U * (10 ^ 9 * U * Real.log (2 * U)) := hcs.trans (mul_le_mul_of_nonneg_left hzm hU_pos.le)
      _ ≤ U * (10 ^ 9 * U * (k + 1 : ℝ)) := by gcongr
      _ ≤ (4 * 10 ^ 4) ^ 2 * U ^ 2 * (k + 1 : ℝ) := by nlinarith [sq_nonneg U]
  have hI : ∫ t in U..(2 * U), ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      4 * 10 ^ 4 * U * Real.sqrt (k + 1 : ℝ) := le_of_sq_le_sq hsq (by positivity)
  calc ∫ t in U..(2 * U), g t
      ≤ (1 / (1 + Δ0 * U) ^ 4) * (4 * 10 ^ 4 * U * Real.sqrt (k + 1 : ℝ)) :=
        hpt.trans (mul_le_mul_of_nonneg_left hI (by positivity))
    _ = _ := by ring

lemma boxcar4_zeta_L1_bound {σ Δ0 : ℝ} (hσ0 : 1 / 2 ≤ σ) (hσ1 : σ ≤ 3 / 4) (hΔ0 : 0 < Δ0) (hΔ1 : Δ0 ≤ 1 / 4) :
    ∫ t : ℝ, ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ / (1 + Δ0 * |t|) ^ 4 ≤
      2 * 10 ^ 6 * Δ0⁻¹ * Real.sqrt (Real.log (2 + Δ0⁻¹)) := by
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (2 + Δ0⁻¹) := by
    have h4 : (4 : ℝ) ≤ Δ0⁻¹ := by rw [le_inv_comm₀ (by norm_num) hΔ0]; linarith
    have he : Real.exp 1 ≤ 2 + Δ0⁻¹ := by linarith [Real.exp_one_lt_d9]
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) he
  have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  let g : ℝ → ℝ := fun t => ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ / (1 + Δ0 * |t|) ^ 4
  have hg_nn : ∀ t, 0 ≤ g t := fun t => div_nonneg (norm_nonneg _) (by positivity)
  have hζ_cont : Continuous (fun t : ℝ => riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (differentiableAt_riemannZeta (fun h => by have := congrArg Complex.re h; simp at this; linarith)).continuousAt.comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
  have hg_cont : Continuous g :=
    hζ_cont.norm.div ((continuous_const.add (continuous_const.mul continuous_abs)).pow 4)
      fun t => pow_ne_zero 4 (by positivity)
  have hdyadic : ∀ k : ℕ, ∫ t in ((2 : ℝ) ^ k)..((2 : ℝ) ^ (k + 1)), g t ≤
      4 * 10 ^ 4 * (2 : ℝ) ^ k * Real.sqrt (k + 1 : ℝ) / (1 + Δ0 * (2 : ℝ) ^ k) ^ 4 :=
    fun k => boxcar4_dyadic_le hσ0 hσ1 hΔ0 k
  have h01 : ∫ t in (0 : ℝ)..1, g t ≤ 9 := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (f := g) (C := 9) fun t ht => by
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      rw [Real.norm_of_nonneg (hg_nn t)]
      set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
      have hs1_lb : 1 / 4 ≤ ‖s - 1‖ := by
        have := Complex.abs_re_le_norm (s - 1)
        rw [show (s - 1).re = σ - 1 by simp [s], abs_of_neg (by linarith)] at this; linarith
      have hns : ‖s‖ ≤ 2 := (Complex.norm_le_abs_re_add_abs_im s).trans (by
        simp [s, abs_of_pos (by linarith : 0 < σ), abs_of_pos ht.1]; linarith [ht.2])
      have hns1 : ‖s + 1‖ ≤ 3 := (norm_add_le s 1).trans (by rw [norm_one]; linarith)
      have hns2 : ‖s + 2‖ ≤ 4 := (norm_add_le s 2).trans (by rw [Complex.norm_ofNat]; linarith)
      have hz_bd : ‖riemannZeta s‖ ≤ 9 := by
        have hq := zeta_poly_bound_quarter (show -1 ≤ s.re by simp [s]; linarith) hs1_lb
        have hprod : ‖s * (s + 1) * (s + 2)‖ ≤ 24 := by
          rw [norm_mul, norm_mul]
          calc ‖s‖ * ‖s + 1‖ * ‖s + 2‖ ≤ 2 * 3 * 4 := by gcongr
            _ = 24 := by norm_num
        linarith
      exact (div_le_self (norm_nonneg _) (one_le_pow₀ (by linarith [mul_nonneg hΔ0.le (abs_nonneg t)]))).trans hz_bd
    rw [Real.norm_of_nonneg (intervalIntegral.integral_nonneg (by norm_num) fun t _ => hg_nn t),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 - 0)] at h1
    linarith
  have hexK : ∃ n : ℕ, 1 ≤ Δ0 * (2 : ℝ) ^ n := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (Δ0⁻¹) (by norm_num : (1 : ℝ) < 2)
    refine ⟨n, ?_⟩
    have := mul_lt_mul_of_pos_left hn hΔ0
    rw [mul_inv_cancel₀ hΔ0.ne'] at this
    exact this.le
  let K : ℕ := Nat.find hexK
  have hK1 : 1 ≤ Δ0 * (2 : ℝ) ^ K := Nat.find_spec hexK
  have hK2 : Δ0 * (2 : ℝ) ^ K < 2 := by
    rcases eq_or_ne K 0 with h0 | hne
    · rw [h0, pow_zero, mul_one]; linarith
    · have hprev := Nat.find_min hexK (m := K - 1) (by omega)
      push Not at hprev
      have hpow : (2 : ℝ) ^ K = 2 * (2 : ℝ) ^ (K - 1) := by
        conv_lhs => rw [show K = (K - 1) + 1 by omega, pow_succ]
        ring
      rw [hpow]; linarith
  have hK_log : Real.sqrt (K + 1 : ℝ) ≤ 2 * Real.sqrt (Real.log (2 + Δ0⁻¹)) := by
    have hsq : (K + 1 : ℝ) ≤ 4 * Real.log (2 + Δ0⁻¹) := by
      have h2K : (2 : ℝ) ^ K ≤ 2 * Δ0⁻¹ := by
        have := (mul_lt_mul_of_pos_left hK2 (inv_pos.mpr hΔ0))
        rw [← mul_assoc, inv_mul_cancel₀ hΔ0.ne', one_mul] at this; linarith
      have hl : (K : ℝ) * Real.log 2 ≤ Real.log (2 * Δ0⁻¹) := by
        rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h2K
      have h2d : Real.log (2 * Δ0⁻¹) ≤ Real.log 2 + Real.log (2 + Δ0⁻¹) := by
        rw [← Real.log_mul (by norm_num) (by positivity)]
        exact Real.log_le_log (by positivity) (by linarith)
      nlinarith
    have : Real.sqrt (K + 1 : ℝ) ≤ Real.sqrt (4 * Real.log (2 + Δ0⁻¹)) := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num] at this
  have hsum_bd : ∀ N : ℕ, ∑ k ∈ Finset.range N, (2 : ℝ) ^ k * Real.sqrt (k + 1 : ℝ) / (1 + Δ0 * (2 : ℝ) ^ k) ^ 4 ≤
      5 * Δ0⁻¹ * Real.sqrt (K + 1 : ℝ) := fun N => by
    have hlow_sum : ∑ k ∈ (Finset.range N).filter (· ≤ K), (2 : ℝ) ^ k * Real.sqrt (k + 1 : ℝ) / (1 + Δ0 * (2 : ℝ) ^ k) ^ 4 ≤
        4 * Δ0⁻¹ * Real.sqrt (K + 1 : ℝ) := by
      calc _ ≤ ∑ k ∈ Finset.range (K + 1), (2 : ℝ) ^ k * Real.sqrt (K + 1 : ℝ) :=
            (Finset.sum_le_sum fun k hk => by
              have hleK : k ≤ K := (Finset.mem_filter.mp hk).2
              refine (div_le_self (by positivity) (one_le_pow₀ (by linarith [mul_nonneg hΔ0.le (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) k)]))).trans ?_
              exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast Nat.succ_le_succ hleK)) (by positivity)).trans
              (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hk).2; omega))
                fun _ _ _ => by positivity)
        _ = (∑ k ∈ Finset.range (K + 1), (2 : ℝ) ^ k) * Real.sqrt (K + 1 : ℝ) := (Finset.sum_mul _ _ _).symm
        _ = ((2 : ℝ) ^ (K + 1) - 1) * Real.sqrt (K + 1 : ℝ) := by rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]; ring
        _ ≤ (4 * Δ0⁻¹) * Real.sqrt (K + 1 : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
            have h2K : (2 : ℝ) ^ K ≤ 2 * Δ0⁻¹ := by
              have := mul_lt_mul_of_pos_left hK2 (inv_pos.mpr hΔ0)
              rw [← mul_assoc, inv_mul_cancel₀ hΔ0.ne', one_mul] at this; linarith
            rw [pow_succ]; linarith
    have hhi_sum : ∑ k ∈ (Finset.range N).filter (K < ·), (2 : ℝ) ^ k * Real.sqrt (k + 1 : ℝ) / (1 + Δ0 * (2 : ℝ) ^ k) ^ 4 ≤
        Δ0⁻¹ * Real.sqrt (K + 1 : ℝ) := by
      let S := (Finset.range N).filter (K < ·)
      have hterm : ∀ k ∈ S, (2 : ℝ) ^ k * Real.sqrt (k + 1 : ℝ) / (1 + Δ0 * (2 : ℝ) ^ k) ^ 4 ≤
          Δ0⁻¹ * Real.sqrt (K + 1 : ℝ) * ((1 / 4 : ℝ) ^ (k - K)) := fun k hk => by
        set j : ℕ := k - K
        have hj : 1 ≤ j := by have := (Finset.mem_filter.mp hk).2; omega
        have hk_eq : k = K + j := by omega
        have hdj : (2 : ℝ) ^ j ≤ Δ0 * (2 : ℝ) ^ k := by
          rw [hk_eq, pow_add]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) j]
        have hsqrt : Real.sqrt (k + 1 : ℝ) ≤ Real.sqrt (K + 1 : ℝ) * (2 : ℝ) ^ j := by
          have h1j : (1 + j : ℝ) ≤ (2 : ℝ) ^ j := by
            clear * -; induction j with
            | zero => simp
            | succ m ih =>
              push_cast [pow_succ] at ih ⊢
              have : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
              linarith
          have hsq : (k + 1 : ℝ) ≤ (K + 1 : ℝ) * ((2 : ℝ) ^ j) ^ 2 := by
            have hk1 : (k + 1 : ℝ) ≤ (K + 1 : ℝ) * (1 + j : ℝ) := by
              rw [hk_eq]; push_cast; nlinarith
            calc (k + 1 : ℝ) ≤ (K + 1 : ℝ) * (1 + j : ℝ) := hk1
              _ ≤ (K + 1 : ℝ) * (2 : ℝ) ^ j := mul_le_mul_of_nonneg_left h1j (by positivity)
              _ ≤ (K + 1 : ℝ) * ((2 : ℝ) ^ j) ^ 2 := by
                  gcongr; exact le_self_pow₀ (one_le_pow₀ (by norm_num)) (by norm_num)
          exact (Real.sqrt_le_sqrt hsq).trans_eq (by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)])
        calc (2 : ℝ) ^ k * Real.sqrt (k + 1 : ℝ) / (1 + Δ0 * (2 : ℝ) ^ k) ^ 4
            ≤ (2 : ℝ) ^ k * Real.sqrt (k + 1 : ℝ) / (Δ0 * (2 : ℝ) ^ k) ^ 4 :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 4)
          _ = Δ0⁻¹ * Real.sqrt (k + 1 : ℝ) / (Δ0 * (2 : ℝ) ^ k) ^ 3 := by
              field_simp [hΔ0.ne', (pow_pos (by norm_num : (0 : ℝ) < 2) k).ne']
          _ ≤ Δ0⁻¹ * (Real.sqrt (K + 1 : ℝ) * (2 : ℝ) ^ j) / ((2 : ℝ) ^ j) ^ 3 := by
              refine div_le_div₀ (by positivity) (by gcongr) (by positivity) (pow_le_pow_left₀ (by positivity) hdj 3)
          _ = Δ0⁻¹ * Real.sqrt (K + 1 : ℝ) * ((1 / 4 : ℝ) ^ j) := by
              have hp2 : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
              have h4 : (1 / 4 : ℝ) ^ j = (((2 : ℝ) ^ j) ^ 2)⁻¹ := by
                rw [one_div, inv_pow, ← pow_mul, mul_comm j 2, pow_mul]; norm_num
              rw [h4]; field_simp [hp2.ne']
      calc ∑ k ∈ S, _ ≤ ∑ k ∈ S, Δ0⁻¹ * Real.sqrt (K + 1 : ℝ) * ((1 / 4 : ℝ) ^ (k - K)) := Finset.sum_le_sum hterm
        _ = Δ0⁻¹ * Real.sqrt (K + 1 : ℝ) * ∑ k ∈ S, (1 / 4 : ℝ) ^ (k - K) := (Finset.mul_sum _ _ _).symm
        _ ≤ Δ0⁻¹ * Real.sqrt (K + 1 : ℝ) * ∑ j ∈ Finset.range N, (1 / 4 : ℝ) ^ (j + 1) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have himg : ∑ k ∈ S, (1 / 4 : ℝ) ^ (k - K) = ∑ j ∈ S.image (fun k => k - K - 1), (1 / 4 : ℝ) ^ (j + 1) := by
              rw [Finset.sum_image (by
                intro a ha b hb h
                have ha' := (Finset.mem_filter.mp ha).2
                have hb' := (Finset.mem_filter.mp hb).2
                dsimp only at h; omega)]
              refine Finset.sum_congr rfl fun k hk => by
                have := (Finset.mem_filter.mp hk).2; congr 1; omega
            rw [himg]
            exact Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => by
              rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
              simp only [S, Finset.mem_filter, Finset.mem_range] at hk; exact Finset.mem_range.mpr (by omega))
              fun _ _ _ => by positivity
        _ ≤ Δ0⁻¹ * Real.sqrt (K + 1 : ℝ) * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hle : ∑ j ∈ Finset.range N, (1 / 4 : ℝ) ^ (j + 1) = (1 / 4 : ℝ) * ∑ j ∈ Finset.range N, (1 / 4 : ℝ) ^ j := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
            rw [hle, geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
            have hgeo : ((1 / 4 : ℝ) ^ N - 1) / (1 / 4 - 1) = (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ N) := by ring
            rw [hgeo]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) N]
        _ = _ := mul_one _
    have hsplit := Finset.sum_filter_add_sum_filter_not (s := Finset.range N) (p := (· ≤ K))
      (f := fun k => (2 : ℝ) ^ k * Real.sqrt (k + 1 : ℝ) / (1 + Δ0 * (2 : ℝ) ^ k) ^ 4)
    simp only [not_le] at hsplit
    linarith
  have hpos_bd : ∀ N : ℕ, ∫ t in (0 : ℝ)..((2 : ℝ) ^ N), g t ≤ 10 ^ 6 * Δ0⁻¹ * Real.sqrt (Real.log (2 + Δ0⁻¹)) := fun N => by
    have hsplit : ∫ t in (0 : ℝ)..((2 : ℝ) ^ N), g t =
        (∫ t in (0 : ℝ)..1, g t) + ∑ k ∈ Finset.range N, ∫ t in ((2 : ℝ) ^ k)..((2 : ℝ) ^ (k + 1)), g t := by
      induction N with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ← add_assoc, ← ih]
        exact (intervalIntegral.integral_add_adjacent_intervals (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)).symm
    rw [hsplit]
    have heq : ∑ k ∈ Finset.range N, 4 * 10 ^ 4 * (2 : ℝ) ^ k * Real.sqrt (k + 1 : ℝ) / (1 + Δ0 * (2 : ℝ) ^ k) ^ 4 =
        4 * 10 ^ 4 * ∑ k ∈ Finset.range N, (2 : ℝ) ^ k * Real.sqrt (k + 1 : ℝ) / (1 + Δ0 * (2 : ℝ) ^ k) ^ 4 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    have hs : ∑ k ∈ Finset.range N, ∫ t in ((2 : ℝ) ^ k)..((2 : ℝ) ^ (k + 1)), g t ≤
        4 * 10 ^ 4 * (5 * Δ0⁻¹ * Real.sqrt (K + 1 : ℝ)) := by
      refine (Finset.sum_le_sum fun k _ => hdyadic k).trans ?_
      rw [heq]; exact mul_le_mul_of_nonneg_left (hsum_bd N) (by positivity)
    have hK_mul := mul_le_mul_of_nonneg_left hK_log (show 0 ≤ 2 * 10 ^ 5 * Δ0⁻¹ by positivity)
    have h4inv : (4 : ℝ) ≤ Δ0⁻¹ := by rw [le_inv_comm₀ (by norm_num) hΔ0]; linarith
    have hsq1 : (1 : ℝ) ≤ Real.sqrt (Real.log (2 + Δ0⁻¹)) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hlog_ge1
    have hprod1 : 4 ≤ Δ0⁻¹ * Real.sqrt (Real.log (2 + Δ0⁻¹)) := by
      have := mul_le_mul h4inv hsq1 (by norm_num) (by positivity); linarith
    linarith
  have hIOI_int : IntegrableOn g (Set.Ioi 0) volume :=
    integrableOn_Ioi_of_intervalIntegral_norm_bounded (10 ^ 6 * Δ0⁻¹ * Real.sqrt (Real.log (2 + Δ0⁻¹))) 0
      (fun N : ℕ => hg_cont.integrableOn_Ioc)
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
      (Filter.Eventually.of_forall fun N => by
        rw [show ∫ t in (0 : ℝ)..((2 : ℝ) ^ N), ‖g t‖ = ∫ t in (0 : ℝ)..((2 : ℝ) ^ N), g t from
          intervalIntegral.integral_congr fun t _ => Real.norm_of_nonneg (hg_nn t)]
        exact hpos_bd N)
  have hIoi_le : ∫ t in Set.Ioi (0 : ℝ), g t ≤ 10 ^ 6 * Δ0⁻¹ * Real.sqrt (Real.log (2 + Δ0⁻¹)) :=
    le_of_tendsto (MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hIOI_int
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))) (Filter.Eventually.of_forall hpos_bd)
  have hneg_eq : ∀ t : ℝ, g (-t) = g t := fun t => by
    dsimp only [g]; rw [abs_neg, norm_zeta_conj_eq]
  have htot_int : Integrable g volume := by
    have hneg : IntegrableOn g (Set.Iio 0) volume := by
      have h1 := hIOI_int.comp_neg
      have hset : (fun x : ℝ => -x) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by ext x; simp
      rw [← hset]
      exact h1.congr_fun (fun t _ => hneg_eq t) (measurable_neg measurableSet_Ioi)
    rw [← MeasureTheory.integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    exact (hneg.congr_set_ae Iio_ae_eq_Iic.symm).union hIOI_int
  have htot_eq : ∫ t : ℝ, g t = 2 * ∫ t in Set.Ioi (0 : ℝ), g t := by
    have hsp := MeasureTheory.setIntegral_union (s := Set.Iic (0 : ℝ)) (t := Set.Ioi (0 : ℝ))
      (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi htot_int.integrableOn hIOI_int
    rw [Set.Iic_union_Ioi, MeasureTheory.setIntegral_univ] at hsp
    have hneg_val : ∫ t in Set.Iic (0 : ℝ), g t = ∫ t in Set.Ioi (0 : ℝ), g t := by
      have h := integral_comp_neg_Ioi (0 : ℝ) g
      simpa [hneg_eq] using h.symm
    rw [hneg_val] at hsp; linarith
  rw [htot_eq]; linarith

lemma boxcar4_zeta_L1_tail_bound {σ Δ0 T : ℝ} (hσ0 : 1 / 2 ≤ σ) (hσ1 : σ ≤ 3 / 4)
    (hΔ0 : 0 < Δ0) (hΔ1 : Δ0 ≤ 1 / 4) (hT : 2 ≤ T) :
    ∫ t in {t : ℝ | T ≤ |t|}, ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ / (1 + Δ0 * |t|) ^ 4 ≤
      2 * 10 ^ 6 * Δ0⁻¹ * Real.sqrt (Real.log (2 + T)) / (Δ0 * T) ^ 3 := by
  let g : ℝ → ℝ := fun t => ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ / (1 + Δ0 * |t|) ^ 4
  have hg_nn : ∀ t, 0 ≤ g t := fun t => div_nonneg (norm_nonneg _) (by positivity)
  have hζ_cont : Continuous (fun t : ℝ => riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (differentiableAt_riemannZeta (fun h => by have := congrArg Complex.re h; simp at this; linarith)).continuousAt.comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
  have hg_cont : Continuous g :=
    hζ_cont.norm.div ((continuous_const.add (continuous_const.mul continuous_abs)).pow 4)
      fun t => pow_ne_zero 4 (by positivity)
  have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogT : (0.69 : ℝ) ≤ Real.log (2 + T) := hlog2.trans (Real.log_le_log (by norm_num) (by linarith))
  have hexK : ∃ n : ℕ, T < (2 : ℝ) ^ (n + 1) := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt T (by norm_num : (1 : ℝ) < 2)
    exact ⟨n, hn.trans (by rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) n])⟩
  let K0 : ℕ := Nat.find hexK
  have hK0_hi : T < (2 : ℝ) ^ (K0 + 1) := Nat.find_spec hexK
  have hK0_lo : (2 : ℝ) ^ K0 ≤ T := by
    rcases eq_or_ne K0 0 with h0 | hne
    · rw [h0, pow_zero]; linarith
    · have hprev := Nat.find_min hexK (m := K0 - 1) (by omega)
      push Not at hprev
      rwa [show K0 - 1 + 1 = K0 by omega] at hprev
  have hK0_log : Real.sqrt (K0 + 1 : ℝ) ≤ 2 * Real.sqrt (Real.log (2 + T)) := by
    have hl : (K0 : ℝ) * Real.log 2 ≤ Real.log (2 + T) := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) (by linarith)
    have hsq : (K0 + 1 : ℝ) ≤ 4 * Real.log (2 + T) := by nlinarith
    have := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num] at this
  have hpos_bd : ∀ N : ℕ, ∫ t in ((2 : ℝ) ^ K0)..((2 : ℝ) ^ (K0 + N)), g t ≤
      10 ^ 6 * Δ0⁻¹ * Real.sqrt (Real.log (2 + T)) / (Δ0 * T) ^ 3 := fun N => by
    have hsplit : ∫ t in ((2 : ℝ) ^ K0)..((2 : ℝ) ^ (K0 + N)), g t =
        ∑ j ∈ Finset.range N, ∫ t in ((2 : ℝ) ^ (K0 + j))..((2 : ℝ) ^ (K0 + j + 1)), g t := by
      induction N with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ← ih, show K0 + (m + 1) = K0 + m + 1 by omega]
        exact (intervalIntegral.integral_add_adjacent_intervals (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)).symm
    rw [hsplit]
    have hterm : ∀ j : ℕ, ∫ t in ((2 : ℝ) ^ (K0 + j))..((2 : ℝ) ^ (K0 + j + 1)), g t ≤
        4 * 10 ^ 4 * 8 * Δ0⁻¹ * Real.sqrt (K0 + 1 : ℝ) / (Δ0 * T) ^ 3 * (1 / 4 : ℝ) ^ j := fun j => by
      have hd := boxcar4_dyadic_le hσ0 hσ1 hΔ0 (K0 + j)
      have h2kj : (T / 2) * (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (K0 + j) := by
        have hK0_half : T / 2 ≤ (2 : ℝ) ^ K0 := by rw [pow_succ] at hK0_hi; linarith
        rw [pow_add]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) j]
      have h1j : (1 + j : ℝ) ≤ (2 : ℝ) ^ j := by
        clear * -; induction j with
        | zero => simp
        | succ m ih => push_cast [pow_succ] at ih ⊢; have : (1:ℝ) ≤ (2:ℝ)^m := one_le_pow₀ (by norm_num); linarith
      have hsqrt : Real.sqrt ((K0 + j : ℕ) + 1 : ℝ) ≤ Real.sqrt (K0 + 1 : ℝ) * (2 : ℝ) ^ j := by
        have hsq : ((K0 + j : ℕ) + 1 : ℝ) ≤ (K0 + 1 : ℝ) * ((2 : ℝ) ^ j) ^ 2 := by
          have hk1 : ((K0 + j : ℕ) + 1 : ℝ) ≤ (K0 + 1 : ℝ) * (1 + j : ℝ) := by push_cast; nlinarith
          calc _ ≤ (K0 + 1 : ℝ) * (1 + j : ℝ) := hk1
            _ ≤ (K0 + 1 : ℝ) * (2 : ℝ) ^ j := mul_le_mul_of_nonneg_left h1j (by positivity)
            _ ≤ (K0 + 1 : ℝ) * ((2 : ℝ) ^ j) ^ 2 := by gcongr; exact le_self_pow₀ (one_le_pow₀ (by norm_num)) (by norm_num)
        exact (Real.sqrt_le_sqrt hsq).trans_eq (by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)])
      have hden : (Δ0 * (T / 2) * (2 : ℝ) ^ j) ^ 3 ≤ (Δ0 * (2 : ℝ) ^ (K0 + j)) ^ 3 :=
        pow_le_pow_left₀ (by positivity) (by nlinarith) 3
      calc _ ≤ 4 * 10 ^ 4 * (2 : ℝ) ^ (K0 + j) * Real.sqrt ((K0 + j : ℕ) + 1 : ℝ) / (Δ0 * (2 : ℝ) ^ (K0 + j)) ^ 4 :=
            hd.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 4))
        _ = 4 * 10 ^ 4 * Δ0⁻¹ * Real.sqrt ((K0 + j : ℕ) + 1 : ℝ) / (Δ0 * (2 : ℝ) ^ (K0 + j)) ^ 3 := by
            field_simp [hΔ0.ne', (pow_pos (by norm_num : (0 : ℝ) < 2) (K0 + j)).ne']
        _ ≤ 4 * 10 ^ 4 * Δ0⁻¹ * (Real.sqrt (K0 + 1 : ℝ) * (2 : ℝ) ^ j) / (Δ0 * (T / 2) * (2 : ℝ) ^ j) ^ 3 :=
            div_le_div₀ (by positivity) (by gcongr) (by positivity) hden
        _ = 4 * 10 ^ 4 * 8 * Δ0⁻¹ * Real.sqrt (K0 + 1 : ℝ) / (Δ0 * T) ^ 3 * (1 / 4 : ℝ) ^ j := by
            have hp2 : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
            have h4 : (1 / 4 : ℝ) ^ j = (((2 : ℝ) ^ j) ^ 2)⁻¹ := by
              rw [one_div, inv_pow, ← pow_mul, mul_comm j 2, pow_mul]; norm_num
            rw [h4]; field_simp [hΔ0.ne', (show T ≠ 0 by linarith), hp2.ne']; ring
    have hgeom : ∑ j ∈ Finset.range N, (1 / 4 : ℝ) ^ j ≤ 4 / 3 := by
      rw [geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
      have : ((1 / 4 : ℝ) ^ N - 1) / (1 / 4 - 1) = (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ N) := by ring
      rw [this]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) N]
    calc _ ≤ ∑ j ∈ Finset.range N, 4 * 10 ^ 4 * 8 * Δ0⁻¹ * Real.sqrt (K0 + 1 : ℝ) / (Δ0 * T) ^ 3 * (1 / 4 : ℝ) ^ j :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = 4 * 10 ^ 4 * 8 * Δ0⁻¹ * Real.sqrt (K0 + 1 : ℝ) / (Δ0 * T) ^ 3 * ∑ j ∈ Finset.range N, (1 / 4 : ℝ) ^ j :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 4 * 10 ^ 4 * 8 * Δ0⁻¹ * Real.sqrt (K0 + 1 : ℝ) / (Δ0 * T) ^ 3 * (4 / 3) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ ≤ 4 * 10 ^ 4 * 8 * Δ0⁻¹ * (2 * Real.sqrt (Real.log (2 + T))) / (Δ0 * T) ^ 3 * (4 / 3) := by gcongr
      _ ≤ 10 ^ 6 * Δ0⁻¹ * Real.sqrt (Real.log (2 + T)) / (Δ0 * T) ^ 3 := by
          have hpos : 0 ≤ Δ0⁻¹ * Real.sqrt (Real.log (2 + T)) / (Δ0 * T) ^ 3 := by positivity
          have : 4 * 10 ^ 4 * 8 * Δ0⁻¹ * (2 * Real.sqrt (Real.log (2 + T))) / (Δ0 * T) ^ 3 * (4 / 3) =
              (4 * 10 ^ 4 * 8 * 2 * (4 / 3)) * (Δ0⁻¹ * Real.sqrt (Real.log (2 + T)) / (Δ0 * T) ^ 3) := by ring
          rw [this, show 10 ^ 6 * Δ0⁻¹ * Real.sqrt (Real.log (2 + T)) / (Δ0 * T) ^ 3 =
            10 ^ 6 * (Δ0⁻¹ * Real.sqrt (Real.log (2 + T)) / (Δ0 * T) ^ 3) by ring]
          exact mul_le_mul_of_nonneg_right (by norm_num) hpos
  have htend : Tendsto (fun N : ℕ => (2 : ℝ) ^ (K0 + N)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp (tendsto_add_atTop_nat K0 |>.congr fun n => Nat.add_comm n K0)
  have hIOI_int : IntegrableOn g (Set.Ioi ((2 : ℝ) ^ K0)) volume :=
    integrableOn_Ioi_of_intervalIntegral_norm_bounded
      (10 ^ 6 * Δ0⁻¹ * Real.sqrt (Real.log (2 + T)) / (Δ0 * T) ^ 3) ((2 : ℝ) ^ K0)
      (fun N : ℕ => hg_cont.integrableOn_Ioc) htend
      (Filter.Eventually.of_forall fun N => by
        rw [show ∫ t in ((2 : ℝ) ^ K0)..((2 : ℝ) ^ (K0 + N)), ‖g t‖ = ∫ t in ((2 : ℝ) ^ K0)..((2 : ℝ) ^ (K0 + N)), g t from
          intervalIntegral.integral_congr fun t _ => Real.norm_of_nonneg (hg_nn t)]
        exact hpos_bd N)
  have hIoi_K0 : ∫ t in Set.Ioi ((2 : ℝ) ^ K0), g t ≤ 10 ^ 6 * Δ0⁻¹ * Real.sqrt (Real.log (2 + T)) / (Δ0 * T) ^ 3 :=
    le_of_tendsto (MeasureTheory.intervalIntegral_tendsto_integral_Ioi ((2 : ℝ) ^ K0) hIOI_int htend)
      (Filter.Eventually.of_forall hpos_bd)
  have hIci_T_int : IntegrableOn g (Set.Ici T) volume :=
    (hIOI_int.mono_set (fun t ht => lt_of_le_of_lt hK0_lo (Set.mem_Ioi.mp ht))).congr_set_ae Ioi_ae_eq_Ici.symm
  have hIci_T_le : ∫ t in Set.Ici T, g t ≤ 10 ^ 6 * Δ0⁻¹ * Real.sqrt (Real.log (2 + T)) / (Δ0 * T) ^ 3 := by
    rw [← MeasureTheory.setIntegral_congr_set Ioi_ae_eq_Ici]
    exact (setIntegral_mono_set hIOI_int (Filter.Eventually.of_forall hg_nn)
      (Filter.Eventually.of_forall fun t ht => lt_of_le_of_lt hK0_lo (Set.mem_Ioi.mp ht))).trans hIoi_K0
  have hneg_eq : ∀ t : ℝ, g (-t) = g t := fun t => by
    dsimp only [g]; rw [abs_neg, norm_zeta_conj_eq]
  have hIic_int : IntegrableOn g (Set.Iic (-T)) volume := by
    have h1 := (hIci_T_int.mono_set Ioi_subset_Ici_self).comp_neg
    have hset : (fun x : ℝ => -x) ⁻¹' Set.Ioi T = Set.Iio (-T) := by ext x; simp
    have h2 : IntegrableOn g (Set.Iio (-T)) volume := by
      rw [← hset]; exact h1.congr_fun (fun t _ => hneg_eq t) (measurable_neg measurableSet_Ioi)
    exact h2.congr_set_ae Iio_ae_eq_Iic.symm
  have hset_eq : {t : ℝ | T ≤ |t|} = Set.Iic (-T) ∪ Set.Ici T := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iic, Set.mem_Ici, le_abs]; constructor
    · rintro (h | h); exact Or.inr h; exact Or.inl (by linarith)
    · rintro (h | h); exact Or.inr (by linarith); exact Or.inl h
  have hdisj : Disjoint (Set.Iic (-T)) (Set.Ici T) :=
    Set.disjoint_left.mpr fun t h1 h2 => by linarith [Set.mem_Iic.mp h1, Set.mem_Ici.mp h2]
  rw [hset_eq, MeasureTheory.setIntegral_union hdisj measurableSet_Ici hIic_int hIci_T_int]
  have hneg_val : ∫ t in Set.Iic (-T), g t = ∫ t in Set.Ici T, g t := by
    rw [← MeasureTheory.setIntegral_congr_set Ioi_ae_eq_Ici]
    have h := integral_comp_neg_Ioi T g
    simpa [hneg_eq] using h.symm
  rw [hneg_val]; exact (add_le_add hIci_T_le hIci_T_le).trans_eq (by ring)

end BH04
end

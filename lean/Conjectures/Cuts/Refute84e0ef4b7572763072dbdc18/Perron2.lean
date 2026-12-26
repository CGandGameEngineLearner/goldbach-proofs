import Mathlib
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.Perron

noncomputable section
namespace BH04
open Complex MeasureTheory Filter Topology Set
open scoped Classical

set_option maxHeartbeats 1200000 in
lemma vertical_shift_rect {f : ℂ → ℂ} {σ1 σ2 : ℝ} (hσ : σ1 < σ2) (z0 r : ℂ)
    (hz1 : σ1 < z0.re) (hz2 : z0.re < σ2)
    (hdiff : ∀ z : ℂ, σ1 ≤ z.re → z.re ≤ σ2 → z ≠ z0 → DifferentiableAt ℂ f z)
    (hres : ContinuousAt (fun z => f z - r / (z - z0)) z0)
    {C T0 : ℝ} (hC : 0 ≤ C) (hT0 : |z0.im| + 1 ≤ T0)
    (hdec : ∀ z : ℂ, σ1 ≤ z.re → z.re ≤ σ2 → T0 ≤ |z.im| → ‖f z‖ ≤ C / z.im ^ 2) :
    Integrable (fun t : ℝ => f (σ1 + t * Complex.I)) ∧
    Integrable (fun t : ℝ => f (σ2 + t * Complex.I)) ∧
    (∫ t : ℝ, f (σ2 + t * Complex.I)) - (∫ t : ℝ, f (σ1 + t * Complex.I)) = 2 * Real.pi * r := by
  have hint_line : ∀ σ : ℝ, σ1 ≤ σ → σ ≤ σ2 → σ ≠ z0.re →
      Integrable (fun t : ℝ => f (σ + t * Complex.I)) := by
    intro σ h1 h2 hne
    have hcont : Continuous (fun t : ℝ => f (σ + t * Complex.I)) := by
      rw [continuous_iff_continuousAt]; intro t
      have hz_ne : (σ : ℂ) + (t : ℂ) * Complex.I ≠ z0 := fun h0 =>
        hne (by have := congrArg Complex.re h0; simpa using this)
      exact (hdiff _ (by simp [h1]) (by simp [h2]) hz_ne).continuousAt.comp
        (f := fun y : ℝ => (σ : ℂ) + (y : ℂ) * Complex.I)
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
    have hT0p : 1 ≤ T0 := by linarith [abs_nonneg z0.im]
    have hbd_tail : IntegrableOn (fun t : ℝ => C / t ^ 2) {t : ℝ | T0 ≤ |t|} := by
      have hi1 : IntegrableOn (fun t : ℝ => C / t ^ 2) (Set.Ioi T0) volume := by
        have h0 : IntegrableOn (fun t : ℝ => t ^ (-(2 : ℝ))) (Set.Ioi T0) volume :=
          integrableOn_Ioi_rpow_of_lt (by norm_num) (by linarith)
        have h1 : IntegrableOn (fun t : ℝ => C * t ^ (-(2 : ℝ))) (Set.Ioi T0) volume := h0.const_mul C
        refine h1.congr_fun (fun t ht => ?_) measurableSet_Ioi
        have htp : 0 < t := lt_trans (by linarith) ht
        dsimp only; rw [Real.rpow_neg htp.le, div_eq_mul_inv]; norm_cast
      have hset : {t : ℝ | T0 ≤ |t|} = Set.Iic (-T0) ∪ Set.Ici T0 := by
        ext t; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iic, Set.mem_Ici, le_abs]
        constructor <;> intro h
        · rcases h with h | h <;> [exact Or.inr h; exact Or.inl (by linarith)]
        · rcases h with h | h <;> [exact Or.inr (by linarith); exact Or.inl h]
      rw [hset]
      refine IntegrableOn.union ?_ (hi1.congr_set_ae Ioi_ae_eq_Ici.symm)
      have hneg := (hi1.congr_set_ae Ioi_ae_eq_Ici.symm).comp_neg
      simpa [Set.preimage, neg_sq] using hneg
    have hbd_mid : IntegrableOn (fun t : ℝ => ‖f (σ + t * Complex.I)‖) (Set.Icc (-T0) T0) :=
      hcont.norm.continuousOn.integrableOn_Icc
    have hcomp : IntegrableOn (fun t : ℝ => f (σ + t * Complex.I)) (Set.Icc (-T0) T0) ∧
        IntegrableOn (fun t : ℝ => f (σ + t * Complex.I)) {t : ℝ | T0 ≤ |t|} := by
      refine ⟨hcont.continuousOn.integrableOn_Icc, ?_⟩
      refine hbd_tail.mono' hcont.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (measurableSet_le measurable_const measurable_abs)] with t ht
      simpa using hdec ((σ : ℂ) + (t : ℂ) * Complex.I) (by simp [h1]) (by simp [h2]) (by simpa using ht)
    have hunion : Set.univ = Set.Icc (-T0) T0 ∪ {t : ℝ | T0 ≤ |t|} := by
      ext t; simp only [Set.mem_univ, Set.mem_union, Set.mem_Icc, Set.mem_setOf_eq, true_iff]
      by_cases h : |t| ≤ T0
      · left; exact abs_le.mp h
      · right; linarith
    rw [← integrableOn_univ, hunion]
    exact hcomp.1.union hcomp.2
  have hi1 := hint_line σ1 le_rfl hσ.le hz1.ne
  have hi2 := hint_line σ2 hσ.le le_rfl hz2.ne'
  refine ⟨hi1, hi2, ?_⟩
  let g : ℂ → ℂ := fun w => f (w + z0)
  have hrect : ∀ R : ℝ, T0 + 1 ≤ R →
      (∫ x in (σ1 - z0.re)..(σ2 - z0.re), g (x + (-R - z0.im) * Complex.I)) -
      (∫ x in (σ1 - z0.re)..(σ2 - z0.re), g (x + (R - z0.im) * Complex.I)) +
      Complex.I * (∫ y in (-R - z0.im)..(R - z0.im), g ((σ2 - z0.re) + y * Complex.I)) -
      Complex.I * (∫ y in (-R - z0.im)..(R - z0.im), g ((σ1 - z0.re) + y * Complex.I)) =
      2 * Real.pi * Complex.I * r := by
    intro R hR
    have hR_pos : 0 < R := by linarith [abs_nonneg z0.im]
    have hrr := rect_residue_at_zero (f := g) (a := σ1 - z0.re) (b := σ2 - z0.re)
      (c := -R - z0.im) (d := R - z0.im)
      (by linarith) (by linarith)
      (by linarith [neg_le_abs z0.im, le_abs_self z0.im])
      (by linarith [neg_le_abs z0.im, le_abs_self z0.im]) r
      (fun w hw hne => by
        simp only [Complex.mem_reProdIm, Set.uIcc_of_le (by linarith : σ1 - z0.re ≤ σ2 - z0.re)] at hw
        have hlin : DifferentiableAt ℂ (fun u : ℂ => u + z0) w := differentiableAt_id.add_const z0
        have hwne : w + z0 ≠ z0 := fun h => hne (by linear_combination h)
        exact (hdiff (w + z0) (by simp; linarith [hw.1.1]) (by simp; linarith [hw.1.2]) hwne).comp w hlin)
      (by
        have h_lin : Continuous (fun w : ℂ => w + z0) := continuous_id.add continuous_const
        have hrc : ContinuousAt (fun w : ℂ => f (w + z0) - r / (w + z0 - z0)) 0 :=
          ContinuousAt.comp (g := fun u => f u - r / (u - z0)) (f := fun w => w + z0)
            (by simpa using hres) (h_lin.continuousAt (x := 0))
        simpa [g, add_sub_cancel_right] using hrc)
    simpa only [Complex.ofReal_sub, Complex.ofReal_neg] using hrr
  have hlim_v : ∀ σ : ℝ, Integrable (fun t : ℝ => f (σ + t * Complex.I)) →
      Tendsto (fun R : ℝ => ∫ y in (-R - z0.im)..(R - z0.im), g ((σ - z0.re) + y * Complex.I))
        atTop (𝓝 (∫ t : ℝ, f (σ + t * Complex.I))) := by
    intro σ hi
    have hcongr : ∀ R : ℝ,
        (∫ y in (-R - z0.im)..(R - z0.im), g ((σ - z0.re) + y * Complex.I)) =
        ∫ t in (-R)..R, f (σ + t * Complex.I) := fun R => by
      have hs := intervalIntegral.integral_comp_add_right
        (fun t : ℝ => f ((σ : ℂ) + (t : ℂ) * Complex.I)) z0.im (a := -R - z0.im) (b := R - z0.im)
      simp only [sub_add_cancel] at hs
      rw [← hs]
      refine intervalIntegral.integral_congr fun y _ => ?_
      dsimp only [g]; congr 1; apply Complex.ext <;> simp
    simp_rw [hcongr]
    exact MeasureTheory.intervalIntegral_tendsto_integral hi
      tendsto_neg_atTop_atBot tendsto_id
  have hlim_h : ∀ sgn : ℝ, |sgn| = 1 →
      Tendsto (fun R : ℝ => ∫ x in (σ1 - z0.re)..(σ2 - z0.re), g (x + (sgn * R - z0.im) * Complex.I))
        atTop (𝓝 0) := by
    intro sgn hsgn
    refine squeeze_zero_norm' (a := fun R : ℝ => (σ2 - σ1) * (C / R ^ 2)) ?_ ?_
    · filter_upwards [eventually_ge_atTop (T0 + 1)] with R hR
      have hR_pos : 0 < R := by linarith [abs_nonneg z0.im]
      calc ‖∫ x in (σ1 - z0.re)..(σ2 - z0.re), g (x + (sgn * R - z0.im) * Complex.I)‖
          ≤ (C / R ^ 2) * |(σ2 - z0.re) - (σ1 - z0.re)| := by
            refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
            rw [Set.uIoc_of_le (by linarith)] at hx
            have hre1 : σ1 ≤ ((x : ℂ) + ((sgn * R - z0.im : ℝ) : ℂ) * Complex.I + z0).re := by
              simp; linarith [hx.1]
            have hre2 : ((x : ℂ) + ((sgn * R - z0.im : ℝ) : ℂ) * Complex.I + z0).re ≤ σ2 := by
              simp; linarith [hx.2]
            have him : ((x : ℂ) + ((sgn * R - z0.im : ℝ) : ℂ) * Complex.I + z0).im = sgn * R := by simp
            have h := hdec _ hre1 hre2 (by rw [him, abs_mul, hsgn, one_mul, abs_of_pos hR_pos]; linarith)
            rw [him, mul_pow, show sgn ^ 2 = 1 by rw [← sq_abs, hsgn, one_pow], one_mul] at h
            dsimp only [g]
            convert h using 3; push_cast; ring
        _ = (σ2 - σ1) * (C / R ^ 2) := by
            rw [show (σ2 - z0.re) - (σ1 - z0.re) = σ2 - σ1 by ring, abs_of_pos (by linarith)]; ring
    · have h0 : Tendsto (fun R : ℝ => (R ^ 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
      have h1 := h0.const_mul ((σ2 - σ1) * C)
      rw [mul_zero] at h1
      exact h1.congr fun R => by ring
  have hlhs_lim : Tendsto (fun R : ℝ =>
      (∫ x in (σ1 - z0.re)..(σ2 - z0.re), g (x + (-R - z0.im) * Complex.I)) -
      (∫ x in (σ1 - z0.re)..(σ2 - z0.re), g (x + (R - z0.im) * Complex.I)) +
      Complex.I * (∫ y in (-R - z0.im)..(R - z0.im), g ((σ2 - z0.re) + y * Complex.I)) -
      Complex.I * (∫ y in (-R - z0.im)..(R - z0.im), g ((σ1 - z0.re) + y * Complex.I)))
      atTop (𝓝 (Complex.I * ((∫ t : ℝ, f (σ2 + t * Complex.I)) - (∫ t : ℝ, f (σ1 + t * Complex.I))))) := by
    have hbot := hlim_h (-1) (by norm_num); simp only [neg_one_mul, Complex.ofReal_neg, Complex.ofReal_one] at hbot
    have htop := hlim_h 1 (by norm_num); simp only [one_mul, Complex.ofReal_one] at htop
    have := ((hbot.sub htop).add ((hlim_v σ2 hi2).const_mul Complex.I)).sub
      ((hlim_v σ1 hi1).const_mul Complex.I)
    convert this using 1; ring
  have hconst_lim : Tendsto (fun R : ℝ =>
      (∫ x in (σ1 - z0.re)..(σ2 - z0.re), g (x + (-R - z0.im) * Complex.I)) -
      (∫ x in (σ1 - z0.re)..(σ2 - z0.re), g (x + (R - z0.im) * Complex.I)) +
      Complex.I * (∫ y in (-R - z0.im)..(R - z0.im), g ((σ2 - z0.re) + y * Complex.I)) -
      Complex.I * (∫ y in (-R - z0.im)..(R - z0.im), g ((σ1 - z0.re) + y * Complex.I)))
      atTop (𝓝 (2 * Real.pi * Complex.I * r)) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop (T0 + 1)] with R hR; exact (hrect R hR).symm)
  have heq := tendsto_nhds_unique hlhs_lim hconst_lim
  exact mul_left_cancel₀ Complex.I_ne_zero (by linear_combination heq)

lemma vertical_shift_holo {f : ℂ → ℂ} {σ1 σ2 : ℝ} (hσ : σ1 < σ2)
    (hdiff : ∀ z : ℂ, σ1 ≤ z.re → z.re ≤ σ2 → DifferentiableAt ℂ f z)
    {C T0 : ℝ} (hC : 0 ≤ C) (hT0 : 1 ≤ T0)
    (hdec : ∀ z : ℂ, σ1 ≤ z.re → z.re ≤ σ2 → T0 ≤ |z.im| → ‖f z‖ ≤ C / z.im ^ 2) :
    Integrable (fun t : ℝ => f (σ1 + t * Complex.I)) ∧
    Integrable (fun t : ℝ => f (σ2 + t * Complex.I)) ∧
    (∫ t : ℝ, f (σ2 + t * Complex.I)) = (∫ t : ℝ, f (σ1 + t * Complex.I)) := by
  let z0 : ℂ := ((σ1 + σ2) / 2 : ℝ)
  have hres : ContinuousAt (fun z => f z - 0 / (z - z0)) z0 := by
    simpa using (hdiff z0 (by simp [z0]; linarith) (by simp [z0]; linarith)).continuousAt
  have h := vertical_shift_rect hσ z0 0 (by simp [z0]; linarith) (by simp [z0]; linarith)
    (fun z h1 h2 _ => hdiff z h1 h2) hres hC (by simp [z0]; linarith) hdec
  exact ⟨h.1, h.2.1, sub_eq_zero.mp (by simpa using h.2.2)⟩

private lemma exp_sub_taylor_tendsto_zero (w : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun z : ℂ =>
      (Complex.exp (z * (w : ℂ)) - ∑ j ∈ Finset.range k, (z * (w : ℂ)) ^ j / (j.factorial : ℂ)) / z ^ k)
      (𝓝[≠] 0) (𝓝 ((w : ℂ) ^ k / (k.factorial : ℂ))) := by
  have h1 : ∀ z : ℂ, ‖z * (w : ℂ)‖ ≤ 1 →
      ‖Complex.exp (z * (w : ℂ)) - ∑ j ∈ Finset.range (k + 1), (z * (w : ℂ)) ^ j / (j.factorial : ℂ)‖ ≤
      ‖z * (w : ℂ)‖ ^ (k + 1) * ((k + 2 : ℝ) / ((k + 1).factorial * (k + 1) : ℝ)) := fun z hz => by
    have hb := Complex.exp_bound hz (by omega : 0 < k + 1)
    have hcoeff : ((k + 1 : ℕ).succ : ℝ) * (((k + 1).factorial : ℝ) * ((k + 1 : ℕ) : ℝ))⁻¹ =
        (k + 2 : ℝ) / ((k + 1).factorial * (k + 1) : ℝ) := by
      rw [← div_eq_mul_inv]; push_cast; ring
    rw [← hcoeff]
    refine hb.trans_eq ?_; push_cast; ring
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let K : ℝ := |w| ^ (k + 1) * ((k + 2 : ℝ) / ((k + 1).factorial * (k + 1) : ℝ)) + 1
  have hK : 0 < K := by unfold K; positivity
  refine ⟨min (1 / (|w| + 1)) (ε / K), by positivity, fun z hz0 hzd => ?_⟩
  rw [dist_zero_right] at hzd
  have hzw : ‖z * (w : ℂ)‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1' : ‖z‖ < 1 / (|w| + 1) := lt_of_lt_of_le hzd (min_le_left _ _)
    have := (lt_div_iff₀ (show 0 < |w| + 1 by positivity)).mp h1'
    nlinarith [norm_nonneg z, abs_nonneg w]
  have heq_s : (Complex.exp (z * (w : ℂ)) - ∑ j ∈ Finset.range k, (z * (w : ℂ)) ^ j / (j.factorial : ℂ)) / z ^ k -
      (w : ℂ) ^ k / (k.factorial : ℂ) =
      (Complex.exp (z * (w : ℂ)) - ∑ j ∈ Finset.range (k + 1), (z * (w : ℂ)) ^ j / (j.factorial : ℂ)) / z ^ k := by
    rw [Finset.sum_range_succ, mul_pow]
    have hp : z ^ k ≠ 0 := pow_ne_zero k hz0
    field_simp; ring
  rw [dist_eq_norm, heq_s, norm_div, norm_pow]
  have hb := h1 z hzw
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow] at hb
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hle : ‖z‖ ^ (k + 1) * |w| ^ (k + 1) * ((k + 2 : ℝ) / ((k + 1).factorial * (k + 1) : ℝ)) / ‖z‖ ^ k =
      ‖z‖ * (|w| ^ (k + 1) * ((k + 2 : ℝ) / ((k + 1).factorial * (k + 1) : ℝ))) := by
    rw [pow_succ]; field_simp
  calc _ ≤ ‖z‖ * (|w| ^ (k + 1) * ((k + 2 : ℝ) / ((k + 1).factorial * (k + 1) : ℝ))) := by
        rw [← hle]; exact div_le_div_of_nonneg_right hb (by positivity)
    _ ≤ ‖z‖ * K := by gcongr; unfold K; linarith
    _ < ε := by
        have := (lt_div_iff₀ hK).mp (lt_of_lt_of_le hzd (min_le_right _ _)); linarith

private lemma integrable_exp_div_pow {c u : ℝ} (hc : 0 < c) {k : ℕ} (hk : 2 ≤ k) :
    Integrable (fun t : ℝ =>
      Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ)) / ((c : ℂ) + (t : ℂ) * Complex.I) ^ k) := by
  have hcont : Continuous (fun t : ℝ =>
      Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ)) / ((c : ℂ) + (t : ℂ) * Complex.I) ^ k) :=
    Continuous.div (by fun_prop) (by fun_prop) fun t h0 => by
      have := congrArg Complex.re (eq_zero_of_pow_eq_zero h0); simp at this; linarith
  have hi1 : IntegrableOn (fun t : ℝ => Real.exp (c * u) / t ^ 2) (Set.Ioi 1) volume := by
    have h0 : IntegrableOn (fun t : ℝ => t ^ (-(2 : ℝ))) (Set.Ioi 1) volume :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
    have h1 : IntegrableOn (fun t : ℝ => Real.exp (c * u) * t ^ (-(2 : ℝ))) (Set.Ioi 1) volume :=
      h0.const_mul (Real.exp (c * u))
    refine h1.congr_fun (fun t ht => ?_) measurableSet_Ioi
    have htp : 0 < t := lt_trans zero_lt_one ht
    dsimp only; rw [Real.rpow_neg htp.le, div_eq_mul_inv]; norm_cast
  have hset : {t : ℝ | (1 : ℝ) ≤ |t|} = Set.Iic (-1) ∪ Set.Ici 1 := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iic, Set.mem_Ici, le_abs]
    constructor <;> intro h
    · rcases h with h | h <;> [exact Or.inr h; exact Or.inl (by linarith)]
    · rcases h with h | h <;> [exact Or.inr (by linarith); exact Or.inl h]
  have hbd : IntegrableOn (fun t : ℝ => Real.exp (c * u) / t ^ 2) {t : ℝ | (1 : ℝ) ≤ |t|} volume := by
    rw [hset]
    refine IntegrableOn.union ?_ (hi1.congr_set_ae Ioi_ae_eq_Ici.symm)
    simpa [Set.preimage, neg_sq] using (hi1.congr_set_ae Ioi_ae_eq_Ici.symm).comp_neg
  rw [← integrableOn_univ, show (Set.univ : Set ℝ) = Set.Icc (-1) 1 ∪ {t : ℝ | (1 : ℝ) ≤ |t|} by
    ext t; simp only [Set.mem_univ, Set.mem_union, Set.mem_Icc, Set.mem_ofPred_eq, true_iff]
    by_cases h : |t| ≤ 1 <;> [exact Or.inl (abs_le.mp h); exact Or.inr (by linarith)]]
  refine hcont.continuousOn.integrableOn_Icc.union (hbd.mono' hcont.aestronglyMeasurable ?_)
  filter_upwards [ae_restrict_mem (measurableSet_le measurable_const measurable_abs)] with t ht
  rw [norm_div, Complex.norm_exp, norm_pow]
  have hre : (((c : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ)).re = c * u := by simp
  rw [hre]
  have hden : |t| ≤ ‖(c : ℂ) + (t : ℂ) * Complex.I‖ := by
    simpa [Complex.add_im] using Complex.abs_im_le_norm ((c : ℂ) + (t : ℂ) * Complex.I)
  have ht1 : (1 : ℝ) ≤ |t| := ht
  have ht2 : 0 < t ^ 2 := by rw [← sq_abs]; positivity
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le ht2
    ((sq_abs t).symm.trans_le ((pow_le_pow_right₀ ht1 hk).trans
      (pow_le_pow_left₀ (by linarith) hden k)))

private lemma iint_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    have hs : IntervalIntegrable (fun x => ∑ j ∈ s, f j x) volume a b := by
      clear ih hi
      induction s using Finset.induction_on with
      | empty => simpa using intervalIntegrable_const (c := (0 : ℂ))
      | @insert j t hj iht =>
        simp_rw [Finset.sum_insert hj]
        exact (hf j (Finset.mem_insert_of_mem (Finset.mem_insert_self j t))).add
          (iht fun u hu => hf u (by
            rcases Finset.mem_insert.mp hu with rfl | hu'
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu')))
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s)) hs,
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

private lemma iint_finset_integrable {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  induction s using Finset.induction_on with
  | empty => simpa using intervalIntegrable_const (c := (0 : ℂ))
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

set_option maxHeartbeats 3000000 in
lemma vertical_int_exp_div_pow {c w : ℝ} (hc : 0 < c) {k : ℕ} (hk : 2 ≤ k) :
    ∫ t : ℝ, Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) * (w : ℂ)) / ((c : ℂ) + (t : ℂ) * Complex.I) ^ k =
      ((2 * Real.pi / ((k - 1).factorial : ℝ) * (if 0 < w then w ^ (k - 1) else 0) : ℝ) : ℂ) := by
  let f : ℂ → ℂ := fun z => Complex.exp (z * (w : ℂ)) / z ^ k
  have hdec_line : ∀ σ : ℝ, ∀ t : ℝ, 1 ≤ |t| → ‖f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      Real.exp (σ * w) / t ^ 2 := fun σ t ht => by
    dsimp only [f]; rw [norm_div, Complex.norm_exp, norm_pow]
    have hre : (((σ : ℂ) + (t : ℂ) * Complex.I) * (w : ℂ)).re = σ * w := by simp
    rw [hre]
    have hden : |t| ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ := by
      simpa [Complex.add_im] using Complex.abs_im_le_norm ((σ : ℂ) + (t : ℂ) * Complex.I)
    have ht2 : 0 < t ^ 2 := by rw [← sq_abs]; positivity
    have hpow : t ^ 2 ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ ^ k := by
      calc t ^ 2 = |t| ^ 2 := (sq_abs t).symm
        _ ≤ |t| ^ k := pow_le_pow_right₀ ht hk
        _ ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ ^ k := pow_le_pow_left₀ (by linarith) hden k
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le ht2 hpow
  have hint_c : Integrable (fun t : ℝ => f ((c : ℂ) + (t : ℂ) * Complex.I)) :=
    integrable_exp_div_pow hc hk
  by_cases hw : 0 < w
  · rw [if_pos hw]
    let r : ℂ := (w : ℂ) ^ (k - 1) / ((k - 1).factorial : ℂ)
    let Q : ℂ → ℂ := fun z =>
      if z = 0 then (w : ℂ) ^ k / (k.factorial : ℂ)
      else (Complex.exp (z * (w : ℂ)) - ∑ j ∈ Finset.range k, (z * (w : ℂ)) ^ j / (j.factorial : ℂ)) / z ^ k
    let P_rem : ℂ → ℂ := fun z => Q z + r / z
    have hP_eq : ∀ z : ℂ, z ≠ 0 →
        f z = P_rem z + ∑ j ∈ Finset.range (k - 1),
          ((w : ℂ) ^ j / (j.factorial : ℂ)) * (1 / z ^ (k - j)) := by
      intro z hz
      have hk_eq : k = (k - 1) + 1 := by omega
      have hsum_split : (∑ j ∈ Finset.range k, (z * (w : ℂ)) ^ j / (j.factorial : ℂ)) / z ^ k =
          r / z + ∑ j ∈ Finset.range (k - 1),
            ((w : ℂ) ^ j / (j.factorial : ℂ)) * (1 / z ^ (k - j)) := by
        conv_lhs => rw [hk_eq, Finset.sum_range_succ, ← hk_eq]
        rw [add_div, add_comm]
        congr 1
        · dsimp only [r]
          have hpow : z ^ k = z ^ (k - 1) * z := by conv_lhs => rw [hk_eq, pow_succ]
          have hpn : z ^ (k - 1) ≠ 0 := pow_ne_zero _ hz
          rw [mul_pow, hpow]; field_simp
        · rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjlt : j < k - 1 := Finset.mem_range.mp hj
          have hpow : z ^ k = z ^ j * z ^ (k - j) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
          have hpj : z ^ j ≠ 0 := pow_ne_zero _ hz
          rw [mul_pow, hpow]; field_simp
      dsimp only [f, P_rem, Q]; rw [ite_eq_right hz]
      calc Complex.exp (z * (w : ℂ)) / z ^ k
          = (Complex.exp (z * (w : ℂ)) - ∑ j ∈ Finset.range k, (z * (w : ℂ)) ^ j / (j.factorial : ℂ)) / z ^ k +
            (∑ j ∈ Finset.range k, (z * (w : ℂ)) ^ j / (j.factorial : ℂ)) / z ^ k := by ring
        _ = (Complex.exp (z * (w : ℂ)) - ∑ j ∈ Finset.range k, (z * (w : ℂ)) ^ j / (j.factorial : ℂ)) / z ^ k +
            (r / z + ∑ j ∈ Finset.range (k - 1), ((w : ℂ) ^ j / (j.factorial : ℂ)) * (1 / z ^ (k - j))) := by
            rw [hsum_split]
        _ = _ := by ring
    have hpol : ∀ m : ℕ, 2 ≤ m → ∀ R : ℝ, c < R →
        (∫ x in (-R)..c, (1 : ℂ) / ((x : ℂ) + (-R : ℝ) * Complex.I) ^ m) -
        (∫ x in (-R)..c, (1 : ℂ) / ((x : ℂ) + (R : ℝ) * Complex.I) ^ m) +
        Complex.I * (∫ y in (-R)..R, (1 : ℂ) / ((c : ℂ) + (y : ℂ) * Complex.I) ^ m) -
        Complex.I * (∫ y in (-R)..R, (1 : ℂ) / ((-R : ℝ) + (y : ℂ) * Complex.I) ^ m) = 0 := by
      intro m hm R hR
      let F : ℂ → ℂ := fun u => -((u ^ (m - 1))⁻¹ / (((m - 1 : ℕ) : ℂ)))
      have hd_ant : ∀ z : ℂ, z ≠ 0 → HasDerivAt F (1 / z ^ m) z := fun z hz => by
        have hm0 : ((m - 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : m - 1 ≠ 0)
        have hd1 : HasDerivAt (fun u : ℂ => u ^ (m - 1)) (((m - 1 : ℕ) : ℂ) * z ^ (m - 2)) z := by
          simpa [show m - 1 - 1 = m - 2 by omega] using hasDerivAt_pow (m - 1) z
        refine ((hd1.inv (pow_ne_zero _ hz)).div_const (((m - 1 : ℕ) : ℂ))).neg.congr_deriv ?_
        have h1 : z ^ m = z ^ (m - 2) * z ^ 2 := by rw [← pow_add]; congr 1; omega
        have h2 : z ^ (m - 1) = z ^ (m - 2) * z := by rw [← pow_succ]; congr 1; omega
        have hzm2 : z ^ (m - 2) ≠ 0 := pow_ne_zero _ hz
        rw [h1, h2]; field_simp [hm0, hzm2, hz]
      have hseg_h : ∀ y : ℝ, y ≠ 0 →
          ∫ x in (-R)..c, (1 : ℂ) / ((x : ℂ) + (y : ℂ) * Complex.I) ^ m =
          F ((c : ℂ) + (y : ℂ) * Complex.I) - F ((-R : ℝ) + (y : ℂ) * Complex.I) := fun y hy =>
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun x : ℝ => F ((x : ℂ) + (y : ℂ) * Complex.I))
          (f' := fun x : ℝ => (1 : ℂ) / ((x : ℂ) + (y : ℂ) * Complex.I) ^ m)
          (fun x _ => by
            have hne : (x : ℂ) + (y : ℂ) * Complex.I ≠ 0 := fun h0 => hy (by
              have := congrArg Complex.im h0; simpa [Complex.add_im] using this)
            have hlin : HasDerivAt (fun u : ℝ => (u : ℂ) + (y : ℂ) * Complex.I) 1 x := by
              simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * Complex.I)
            have hcomp := (hd_ant _ hne).scomp x hlin
            rw [one_smul] at hcomp; exact hcomp)
          (ContinuousOn.intervalIntegrable fun x _ => (continuousAt_const.div
            (((Complex.continuous_ofReal.add continuous_const).pow m).continuousAt)
            (pow_ne_zero m (fun h0 => hy (by
              have := congrArg Complex.im h0; simpa [Complex.add_im] using this)))).continuousWithinAt)
      have hseg_v : ∀ x : ℝ, x ≠ 0 →
          Complex.I * (∫ y in (-R)..R, (1 : ℂ) / ((x : ℂ) + (y : ℂ) * Complex.I) ^ m) =
          F ((x : ℂ) + (R : ℂ) * Complex.I) - F ((x : ℂ) + (-R : ℝ) * Complex.I) := fun x hx => by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun y : ℝ => F ((x : ℂ) + (y : ℂ) * Complex.I))
          (f' := fun y : ℝ => Complex.I * ((1 : ℂ) / ((x : ℂ) + (y : ℂ) * Complex.I) ^ m))
          (fun y _ => by
            have hne : (x : ℂ) + (y : ℂ) * Complex.I ≠ 0 := fun h0 => hx (by
              have := congrArg Complex.re h0; simpa [Complex.add_re] using this)
            have hlin : HasDerivAt (fun v : ℝ => (x : ℂ) + (v : ℂ) * Complex.I) Complex.I y := by
              simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I |>.const_add (x : ℂ)
            have hcomp := (hd_ant _ hne).scomp y hlin
            rw [show Complex.I • ((1 : ℂ) / ((x : ℂ) + (y : ℂ) * Complex.I) ^ m) =
              Complex.I * ((1 : ℂ) / ((x : ℂ) + (y : ℂ) * Complex.I) ^ m) by simp [smul_eq_mul]] at hcomp
            exact hcomp)
          (ContinuousOn.intervalIntegrable fun y _ => (continuousAt_const.mul (continuousAt_const.div
            (((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).pow m).continuousAt)
            (pow_ne_zero m (fun h0 => hx (by
              have := congrArg Complex.re h0; simpa [Complex.add_re] using this))))).continuousWithinAt)
      rw [hseg_h (-R) (by linarith), hseg_h R (by linarith), hseg_v c hc.ne', hseg_v (-R) (by linarith)]
      ring
    have hrect_val : ∀ R : ℝ, c + 1 ≤ R →
        (∫ x in (-R)..c, f (x + (-R) * Complex.I)) -
        (∫ x in (-R)..c, f (x + R * Complex.I)) +
        Complex.I * (∫ y in (-R)..R, f (c + y * Complex.I)) -
        Complex.I * (∫ y in (-R)..R, f ((-R) + y * Complex.I)) =
        2 * Real.pi * Complex.I * r := by
      intro R hR
      have hres_P : ContinuousAt (fun z => P_rem z - r / z) 0 := by
        have hfun : (fun z => P_rem z - r / z) = Q := by ext z; simp [P_rem]
        rw [hfun, ContinuousAt, show Q 0 = (w : ℂ) ^ k / (k.factorial : ℂ) from if_pos rfl]
        have hlim := exp_sub_taylor_tendsto_zero w (show 1 ≤ k by omega)
        refine Metric.tendsto_nhds.mpr fun ε hε => ?_
        rcases Metric.tendsto_nhdsWithin_nhds.mp hlim ε hε with ⟨δ, hδ, hδ'⟩
        filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hδ] with z hz
        by_cases hz0 : z = 0
        · subst hz0; simp [Q, hε]
        · simp only [Q, if_neg hz0]; exact hδ' hz0 (Metric.mem_ball.mp hz)
      have hP_rect := rect_residue_at_zero (f := P_rem) (a := -R) (b := c) (c := -R) (d := R)
        (by linarith) hc (by linarith) (by linarith) r
        (fun z _ hz => by
          have heq : P_rem =ᶠ[𝓝 z] fun u =>
              (Complex.exp (u * (w : ℂ)) - ∑ j ∈ Finset.range k, (u * (w : ℂ)) ^ j / (j.factorial : ℂ)) / u ^ k + r / u := by
            filter_upwards [eventually_ne_nhds hz] with u hu; simp [P_rem, Q, if_neg hu]
          refine DifferentiableAt.congr_of_eventuallyEq ?_ heq
          refine DifferentiableAt.add ?_ (differentiableAt_const r |>.div differentiableAt_id hz)
          refine DifferentiableAt.div ?_ (differentiableAt_pow k : DifferentiableAt ℂ (fun u : ℂ => u ^ k) _) (pow_ne_zero k hz)
          exact (differentiableAt_id.mul_const _).cexp.sub
            (DifferentiableAt.fun_sum fun j _ => ((differentiableAt_id.mul_const _).pow j).div_const _))
        hres_P
      have hside_h : ∀ y : ℝ, y ≠ 0 →
          (∫ x in (-R)..c, f ((x : ℂ) + (y : ℂ) * Complex.I)) =
          (∫ x in (-R)..c, P_rem ((x : ℂ) + (y : ℂ) * Complex.I)) +
          ∑ j ∈ Finset.range (k - 1), ((w : ℂ) ^ j / (j.factorial : ℂ)) *
            (∫ x in (-R)..c, (1 : ℂ) / ((x : ℂ) + (y : ℂ) * Complex.I) ^ (k - j)) := fun y hy => by
        have hcP : ContinuousOn (fun x : ℝ => P_rem ((x : ℂ) + (y : ℂ) * Complex.I)) (Set.uIcc (-R) c) :=
          fun x _ => by
            have hne : (x : ℂ) + (y : ℂ) * Complex.I ≠ 0 := fun h0 => hy (by have := congrArg Complex.im h0; simpa using this)
            have heq : P_rem =ᶠ[𝓝 ((x : ℂ) + (y : ℂ) * Complex.I)] fun u =>
                (Complex.exp (u * (w : ℂ)) - ∑ j ∈ Finset.range k, (u * (w : ℂ)) ^ j / (j.factorial : ℂ)) / u ^ k + r / u := by
              filter_upwards [eventually_ne_nhds hne] with u hu; simp [P_rem, Q, if_neg hu]
            have hdiff : DifferentiableAt ℂ P_rem ((x : ℂ) + (y : ℂ) * Complex.I) :=
              ((DifferentiableAt.div ((differentiableAt_id.mul_const _).cexp.sub
                (DifferentiableAt.fun_sum fun j _ => ((differentiableAt_id.mul_const _).pow j).div_const _))
                (differentiableAt_pow k : DifferentiableAt ℂ (fun u : ℂ => u ^ k) _) (pow_ne_zero k hne)).add
                (differentiableAt_const r |>.div differentiableAt_id hne)).congr_of_eventuallyEq heq
            exact (hdiff.continuousAt.comp (f := fun u : ℝ => (u : ℂ) + (y : ℂ) * Complex.I)
              (Complex.continuous_ofReal.add continuous_const).continuousAt).continuousWithinAt
        have hcS : ∀ j ∈ Finset.range (k - 1),
            IntervalIntegrable (fun x : ℝ => ((w : ℂ) ^ j / (j.factorial : ℂ)) *
              (1 / ((x : ℂ) + (y : ℂ) * Complex.I) ^ (k - j))) volume (-R) c := fun j _ =>
          ContinuousOn.intervalIntegrable fun x _ =>
            (continuousAt_const.mul (continuousAt_const.div
              (((Complex.continuous_ofReal.add continuous_const).pow (k - j)).continuousAt)
              (pow_ne_zero _ (fun h0 => hy (by have := congrArg Complex.im h0; simpa using this))))).continuousWithinAt
        have hcSum := iint_finset_integrable (Finset.range (k - 1))
          (fun j x => ((w : ℂ) ^ j / (j.factorial : ℂ)) * (1 / ((x : ℂ) + (y : ℂ) * Complex.I) ^ (k - j)))
          (-R) c hcS
        rw [intervalIntegral.integral_congr (fun x _ => hP_eq _ (fun h0 => hy (by have := congrArg Complex.im h0; simpa using this))),
          intervalIntegral.integral_add hcP.intervalIntegrable hcSum]
        congr 1
        rw [iint_finset_sum (Finset.range (k - 1)) _ (-R) c hcS]
        exact Finset.sum_congr rfl fun j _ => intervalIntegral.integral_const_mul _ _
      have hside_v : ∀ x : ℝ, x ≠ 0 →
          (∫ y in (-R)..R, f ((x : ℂ) + (y : ℂ) * Complex.I)) =
          (∫ y in (-R)..R, P_rem ((x : ℂ) + (y : ℂ) * Complex.I)) +
          ∑ j ∈ Finset.range (k - 1), ((w : ℂ) ^ j / (j.factorial : ℂ)) *
            (∫ y in (-R)..R, (1 : ℂ) / ((x : ℂ) + (y : ℂ) * Complex.I) ^ (k - j)) := fun x hx => by
        have hcP : ContinuousOn (fun y : ℝ => P_rem ((x : ℂ) + (y : ℂ) * Complex.I)) (Set.uIcc (-R) R) :=
          fun y _ => by
            have hne : (x : ℂ) + (y : ℂ) * Complex.I ≠ 0 := fun h0 => hx (by have := congrArg Complex.re h0; simpa using this)
            have heq : P_rem =ᶠ[𝓝 ((x : ℂ) + (y : ℂ) * Complex.I)] fun u =>
                (Complex.exp (u * (w : ℂ)) - ∑ j ∈ Finset.range k, (u * (w : ℂ)) ^ j / (j.factorial : ℂ)) / u ^ k + r / u := by
              filter_upwards [eventually_ne_nhds hne] with u hu; simp [P_rem, Q, ite_eq_right hu]
            have hdiff : DifferentiableAt ℂ P_rem ((x : ℂ) + (y : ℂ) * Complex.I) :=
              ((DifferentiableAt.div ((differentiableAt_id.mul_const _).cexp.sub
                (DifferentiableAt.fun_sum fun j _ => ((differentiableAt_id.mul_const _).pow j).div_const _))
                (differentiableAt_pow k : DifferentiableAt ℂ (fun u : ℂ => u ^ k) _) (pow_ne_zero k hne)).add
                (differentiableAt_const r |>.div differentiableAt_id hne)).congr_of_eventuallyEq heq
            exact (hdiff.continuousAt.comp (f := fun v : ℝ => (x : ℂ) + (v : ℂ) * Complex.I)
              (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt).continuousWithinAt
        have hcS : ∀ j ∈ Finset.range (k - 1),
            IntervalIntegrable (fun y : ℝ => ((w : ℂ) ^ j / (j.factorial : ℂ)) *
              (1 / ((x : ℂ) + (y : ℂ) * Complex.I) ^ (k - j))) volume (-R) R := fun j _ =>
          ContinuousOn.intervalIntegrable fun y _ =>
            (continuousAt_const.mul (continuousAt_const.div
              (((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).pow (k - j)).continuousAt)
              (pow_ne_zero _ (fun h0 => hx (by have := congrArg Complex.re h0; simpa using this))))).continuousWithinAt
        have hcSum := iint_finset_integrable (Finset.range (k - 1))
          (fun j y => ((w : ℂ) ^ j / (j.factorial : ℂ)) * (1 / ((x : ℂ) + (y : ℂ) * Complex.I) ^ (k - j)))
          (-R) R hcS
        rw [intervalIntegral.integral_congr (fun y _ => hP_eq _ (fun h0 => hx (by have := congrArg Complex.re h0; simpa using this))),
          intervalIntegral.integral_add hcP.intervalIntegrable hcSum]
        congr 1
        rw [iint_finset_sum (Finset.range (k - 1)) _ (-R) R hcS]
        exact Finset.sum_congr rfl fun j _ => intervalIntegral.integral_const_mul _ _
      have hs1 := hside_h (-R) (by linarith)
      have hs2 := hside_h R (by linarith)
      have hs3 := hside_v c hc.ne'
      have hs4 := hside_v (-R) (by linarith)
      simp only [Complex.ofReal_neg] at hs1 hs2 hs3 hs4 hP_rect hpol ⊢
      rw [hs1, hs2, hs3, hs4]
      have hsum0 : (∑ j ∈ Finset.range (k - 1), ((w : ℂ) ^ j / (j.factorial : ℂ)) *
            ((∫ x in (-R)..c, (1 : ℂ) / ((x : ℂ) + -(R : ℂ) * Complex.I) ^ (k - j)) -
             (∫ x in (-R)..c, (1 : ℂ) / ((x : ℂ) + (R : ℂ) * Complex.I) ^ (k - j)) +
             Complex.I * (∫ y in (-R)..R, (1 : ℂ) / ((c : ℂ) + (y : ℂ) * Complex.I) ^ (k - j)) -
             Complex.I * (∫ y in (-R)..R, (1 : ℂ) / (-(R : ℂ) + (y : ℂ) * Complex.I) ^ (k - j)))) = 0 :=
        Finset.sum_eq_zero fun j hj => by
          rw [hpol (k - j) (by have := Finset.mem_range.mp hj; omega) R (by linarith), mul_zero]
      have hrearr :
          ((∫ x in (-R)..c, P_rem ((x : ℂ) + -(R : ℂ) * Complex.I)) +
            ∑ j ∈ Finset.range (k - 1), ((w : ℂ) ^ j / (j.factorial : ℂ)) * (∫ x in (-R)..c, (1 : ℂ) / ((x : ℂ) + -(R : ℂ) * Complex.I) ^ (k - j))) -
          ((∫ x in (-R)..c, P_rem ((x : ℂ) + (R : ℂ) * Complex.I)) +
            ∑ j ∈ Finset.range (k - 1), ((w : ℂ) ^ j / (j.factorial : ℂ)) * (∫ x in (-R)..c, (1 : ℂ) / ((x : ℂ) + (R : ℂ) * Complex.I) ^ (k - j))) +
          Complex.I * ((∫ y in (-R)..R, P_rem ((c : ℂ) + (y : ℂ) * Complex.I)) +
            ∑ j ∈ Finset.range (k - 1), ((w : ℂ) ^ j / (j.factorial : ℂ)) * (∫ y in (-R)..R, (1 : ℂ) / ((c : ℂ) + (y : ℂ) * Complex.I) ^ (k - j))) -
          Complex.I * ((∫ y in (-R)..R, P_rem (-(R : ℂ) + (y : ℂ) * Complex.I)) +
            ∑ j ∈ Finset.range (k - 1), ((w : ℂ) ^ j / (j.factorial : ℂ)) * (∫ y in (-R)..R, (1 : ℂ) / (-(R : ℂ) + (y : ℂ) * Complex.I) ^ (k - j))) =
          ((∫ x in (-R)..c, P_rem ((x : ℂ) + -(R : ℂ) * Complex.I)) -
            (∫ x in (-R)..c, P_rem ((x : ℂ) + (R : ℂ) * Complex.I)) +
            Complex.I * (∫ y in (-R)..R, P_rem ((c : ℂ) + (y : ℂ) * Complex.I)) -
            Complex.I * (∫ y in (-R)..R, P_rem (-(R : ℂ) + (y : ℂ) * Complex.I))) +
          (∑ j ∈ Finset.range (k - 1), ((w : ℂ) ^ j / (j.factorial : ℂ)) *
            ((∫ x in (-R)..c, (1 : ℂ) / ((x : ℂ) + -(R : ℂ) * Complex.I) ^ (k - j)) -
             (∫ x in (-R)..c, (1 : ℂ) / ((x : ℂ) + (R : ℂ) * Complex.I) ^ (k - j)) +
             Complex.I * (∫ y in (-R)..R, (1 : ℂ) / ((c : ℂ) + (y : ℂ) * Complex.I) ^ (k - j)) -
             Complex.I * (∫ y in (-R)..R, (1 : ℂ) / (-(R : ℂ) + (y : ℂ) * Complex.I) ^ (k - j)))) := by
        have hS : (∑ j ∈ Finset.range (k - 1), ((w : ℂ) ^ j / (j.factorial : ℂ)) *
              ((∫ x in (-R)..c, (1 : ℂ) / ((x : ℂ) + -(R : ℂ) * Complex.I) ^ (k - j)) -
               (∫ x in (-R)..c, (1 : ℂ) / ((x : ℂ) + (R : ℂ) * Complex.I) ^ (k - j)) +
               Complex.I * (∫ y in (-R)..R, (1 : ℂ) / ((c : ℂ) + (y : ℂ) * Complex.I) ^ (k - j)) -
               Complex.I * (∫ y in (-R)..R, (1 : ℂ) / (-(R : ℂ) + (y : ℂ) * Complex.I) ^ (k - j)))) =
            (∑ j ∈ Finset.range (k - 1), ((w : ℂ) ^ j / (j.factorial : ℂ)) * (∫ x in (-R)..c, (1 : ℂ) / ((x : ℂ) + -(R : ℂ) * Complex.I) ^ (k - j))) -
            (∑ j ∈ Finset.range (k - 1), ((w : ℂ) ^ j / (j.factorial : ℂ)) * (∫ x in (-R)..c, (1 : ℂ) / ((x : ℂ) + (R : ℂ) * Complex.I) ^ (k - j))) +
            Complex.I * (∑ j ∈ Finset.range (k - 1), ((w : ℂ) ^ j / (j.factorial : ℂ)) * (∫ y in (-R)..R, (1 : ℂ) / ((c : ℂ) + (y : ℂ) * Complex.I) ^ (k - j))) -
            Complex.I * (∑ j ∈ Finset.range (k - 1), ((w : ℂ) ^ j / (j.factorial : ℂ)) * (∫ y in (-R)..R, (1 : ℂ) / (-(R : ℂ) + (y : ℂ) * Complex.I) ^ (k - j))) := by
          simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [hS]; ring
      rw [hrearr, hP_rect, hsum0, add_zero]
    have hlim_l : Tendsto (fun R : ℝ => ∫ y in (-R)..R, f ((-R) + y * Complex.I)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun R : ℝ => 2 * Real.exp (-R * w)) ?_ ?_
      · filter_upwards [eventually_ge_atTop (max (c + 1) 1)] with R hR
        have hR1 : 1 ≤ R := (le_max_right _ _).trans hR
        calc ‖∫ y in (-R)..R, f ((-R) + y * Complex.I)‖
            ≤ (Real.exp (-R * w) / R ^ 2) * |R - (-R)| := by
              refine intervalIntegral.norm_integral_le_of_norm_le_const fun y _ => ?_
              dsimp only [f]; rw [norm_div, Complex.norm_exp, norm_pow]
              have hre : ((-R : ℝ) : ℂ).re = -R := by simp
              have hre2 : ((((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I) * (w : ℂ)).re = -R * w := by simp
              simp only [Complex.ofReal_neg] at hre2; rw [hre2]
              have hden : R ≤ ‖((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I‖ := by
                have := Complex.abs_re_le_norm (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)
                simp [abs_of_pos (by linarith : 0 < R)] at this; exact this
              have hpow : R ^ 2 ≤ ‖((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I‖ ^ k :=
                (pow_le_pow_right₀ hR1 hk).trans (pow_le_pow_left₀ (by linarith) hden k)
              exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hpow
          _ = 2 * Real.exp (-R * w) / R := by rw [show R - (-R) = 2 * R by ring, abs_of_pos (by linarith)]; field_simp
          _ ≤ 2 * Real.exp (-R * w) := div_le_self (by positivity) hR1
      · have h0 : Tendsto (fun R : ℝ => Real.exp (-(w * R))) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr (tendsto_id.const_mul_atTop hw))
        simpa [mul_comm, neg_mul] using h0.const_mul 2
    have hlim_h : ∀ sgn : ℝ, |sgn| = 1 →
        Tendsto (fun R : ℝ => ∫ x in (-R)..c, f (x + (sgn * R) * Complex.I)) atTop (𝓝 0) := fun sgn hsgn => by
      refine squeeze_zero_norm' (a := fun R : ℝ => (1 + |c|) * Real.exp (c * w) / R) ?_ ?_
      · filter_upwards [eventually_ge_atTop (max (c + 1) 1)] with R hR
        have hRc : c + 1 ≤ R := (le_max_left _ _).trans hR
        have hR1 : 1 ≤ R := (le_max_right _ _).trans hR
        have hbound_x : ∀ x ∈ Set.uIoc (-R) c,
            ‖f ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I)‖ ≤ Real.exp (c * w) / R ^ 2 := fun x hx => by
          rw [Set.uIoc_of_le (by linarith)] at hx
          have h1 := hdec_line x (sgn * R) (by rw [abs_mul, hsgn, one_mul, abs_of_pos (by linarith)]; exact hR1)
          have hexp : Real.exp (x * w) ≤ Real.exp (c * w) := Real.exp_le_exp.mpr (by nlinarith [hx.2])
          have hsq : (sgn * R) ^ 2 = R ^ 2 := by rw [mul_pow, ← sq_abs, hsgn, one_pow, one_mul]
          rw [hsq] at h1
          exact h1.trans (div_le_div_of_nonneg_right hexp (by positivity))
        calc ‖∫ x in (-R)..c, f (x + (sgn * R) * Complex.I)‖
            ≤ (Real.exp (c * w) / R ^ 2) * |c - (-R)| :=
              intervalIntegral.norm_integral_le_of_norm_le_const (fun x hx => by
                simpa [Complex.ofReal_mul] using hbound_x x hx)
          _ ≤ (Real.exp (c * w) / R ^ 2) * ((1 + |c|) * R) := by
              rw [abs_of_pos (by linarith)]
              gcongr; nlinarith [le_abs_self c, abs_nonneg c]
          _ = (1 + |c|) * Real.exp (c * w) / R := by field_simp
      · have h0 := tendsto_inv_atTop_zero.const_mul ((1 + |c|) * Real.exp (c * w))
        rw [mul_zero] at h0
        exact h0.congr fun R => (div_eq_mul_inv _ _).symm
    have hlim_c := MeasureTheory.intervalIntegral_tendsto_integral hint_c tendsto_neg_atTop_atBot tendsto_id
    have hlhs : Tendsto (fun R : ℝ =>
        (∫ x in (-R)..c, f (x + (-R) * Complex.I)) -
        (∫ x in (-R)..c, f (x + R * Complex.I)) +
        Complex.I * (∫ y in (-R)..R, f (c + y * Complex.I)) -
        Complex.I * (∫ y in (-R)..R, f ((-R) + y * Complex.I)))
        atTop (𝓝 (Complex.I * ∫ t : ℝ, f (c + t * Complex.I))) := by
      have hb : Tendsto (fun R : ℝ => ∫ x in (-R)..c, f (x + (-R) * Complex.I)) atTop (𝓝 0) :=
        by simpa [neg_one_mul, Complex.ofReal_neg] using hlim_h (-1) (by norm_num)
      have ht : Tendsto (fun R : ℝ => ∫ x in (-R)..c, f (x + R * Complex.I)) atTop (𝓝 0) :=
        by simpa [one_mul] using hlim_h 1 (by norm_num)
      have h1 := ((hb.sub ht).add (hlim_c.const_mul Complex.I)).sub (hlim_l.const_mul Complex.I)
      have hlim_eq : ((0 : ℂ) - 0 + Complex.I * ∫ t : ℝ, f (c + t * Complex.I)) - Complex.I * 0 =
          Complex.I * ∫ t : ℝ, f (c + t * Complex.I) := by ring
      rwa [hlim_eq] at h1
    have hconst : Tendsto (fun R : ℝ =>
        (∫ x in (-R)..c, f (x + (-R) * Complex.I)) -
        (∫ x in (-R)..c, f (x + R * Complex.I)) +
        Complex.I * (∫ y in (-R)..R, f (c + y * Complex.I)) -
        Complex.I * (∫ y in (-R)..R, f ((-R) + y * Complex.I)))
        atTop (𝓝 (2 * Real.pi * Complex.I * (((w : ℂ) ^ (k - 1)) / ((k - 1).factorial : ℂ)))) :=
      tendsto_const_nhds.congr' (by filter_upwards [eventually_ge_atTop (c + 1)] with R hR; exact (hrect_val R hR).symm)
    have heq := tendsto_nhds_unique hlhs hconst
    exact mul_left_cancel₀ Complex.I_ne_zero (by push_cast; linear_combination heq)
  · rw [if_neg hw, mul_zero, Complex.ofReal_zero]
    push Not at hw
    have hrect : ∀ R : ℝ, c + 1 ≤ R →
        (∫ x in c..R, f (x + (-R) * Complex.I)) -
        (∫ x in c..R, f (x + R * Complex.I)) +
        Complex.I * (∫ y in (-R)..R, f (R + y * Complex.I)) -
        Complex.I * (∫ y in (-R)..R, f (c + y * Complex.I)) = 0 := fun R hR => by
      have h0 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
        ((c : ℂ) + (-R : ℝ) * Complex.I) ((R : ℂ) + (R : ℝ) * Complex.I)
        (fun z hz => by
          simp only [Set.uIcc_of_le (by linarith : c ≤ R), Set.uIcc_of_le (by linarith : -R ≤ R),
            Complex.mem_reProdIm, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
            mul_one, sub_self, add_zero] at hz
          have hne : z ≠ 0 := fun h0 => by have := congrArg Complex.re h0; simp at this; linarith [hz.1.1]
          exact (show DifferentiableAt ℂ f z from
            ((differentiableAt_id.mul_const _).cexp).div (differentiableAt_pow k) (pow_ne_zero k hne)).differentiableWithinAt)
      simp only [Complex.ofReal_neg, Complex.add_re, Complex.neg_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
        sub_self, add_zero, sub_zero, Complex.add_im, Complex.neg_im, Complex.mul_im,
        zero_add, neg_zero, smul_eq_mul] at h0
      linear_combination h0
    have hlim_edge_h : ∀ sgn : ℝ, |sgn| = 1 →
        Tendsto (fun R : ℝ => ∫ x in c..R, f (x + (sgn * R) * Complex.I)) atTop (𝓝 0) := fun sgn hsgn => by
      refine squeeze_zero_norm' (a := fun R : ℝ => Real.exp (c * w) / R) ?_
        (by
          have h0 := tendsto_inv_atTop_zero.const_mul (Real.exp (c * w))
          rw [mul_zero] at h0
          exact h0.congr fun R => (div_eq_mul_inv _ _).symm)
      filter_upwards [eventually_ge_atTop (max (c + 1) 1)] with R hR
      have hRc : c + 1 ≤ R := (le_max_left _ _).trans hR
      have hR1 : 1 ≤ R := (le_max_right _ _).trans hR
      have hbound_x : ∀ x ∈ Set.uIoc c R,
          ‖f ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I)‖ ≤ Real.exp (c * w) / R ^ 2 := fun x hx => by
        rw [Set.uIoc_of_le (by linarith)] at hx
        have h1 := hdec_line x (sgn * R) (by rw [abs_mul, hsgn, one_mul, abs_of_pos (by linarith)]; exact hR1)
        have hexp : Real.exp (x * w) ≤ Real.exp (c * w) := Real.exp_le_exp.mpr (by nlinarith [hx.1])
        have hsq : (sgn * R) ^ 2 = R ^ 2 := by rw [mul_pow, ← sq_abs, hsgn, one_pow, one_mul]
        rw [hsq] at h1
        exact h1.trans (div_le_div_of_nonneg_right hexp (by positivity))
      calc ‖∫ x in c..R, f (x + (sgn * R) * Complex.I)‖
          ≤ (Real.exp (c * w) / R ^ 2) * |R - c| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => by
              simpa [Complex.ofReal_mul] using hbound_x x hx
        _ ≤ (Real.exp (c * w) / R ^ 2) * R := by
            rw [abs_of_pos (by linarith)]
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = Real.exp (c * w) / R := by field_simp
    have hlim_edge_r : Tendsto (fun R : ℝ => ∫ y in (-R)..R, f (R + y * Complex.I)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun R : ℝ => 2 / R) ?_
        (by
          have h0 := tendsto_inv_atTop_zero.const_mul (2 : ℝ)
          rw [mul_zero] at h0
          exact h0.congr fun R => (div_eq_mul_inv _ _).symm)
      filter_upwards [eventually_ge_atTop (max (c + 1) 1)] with R hR
      have hR1 : 1 ≤ R := (le_max_right _ _).trans hR
      calc ‖∫ y in (-R)..R, f (R + y * Complex.I)‖
          ≤ (1 / R ^ 2) * |R - (-R)| := by
            refine intervalIntegral.norm_integral_le_of_norm_le_const fun y _ => ?_
            dsimp only [f]; rw [norm_div, Complex.norm_exp, norm_pow]
            have hre : ((R : ℂ) + (y : ℂ) * Complex.I).re = R := by simp
            have hre2 : (((R : ℂ) + (y : ℂ) * Complex.I) * (w : ℂ)).re = R * w := by simp
            rw [hre2]
            have hexp : Real.exp (R * w) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
            have hden : R ≤ ‖(R : ℂ) + (y : ℂ) * Complex.I‖ := by
              have := Complex.re_le_norm ((R : ℂ) + (y : ℂ) * Complex.I); rw [hre] at this; exact this
            have hpow : R ^ 2 ≤ ‖(R : ℂ) + (y : ℂ) * Complex.I‖ ^ k :=
              (pow_le_pow_right₀ hR1 hk).trans (pow_le_pow_left₀ (by linarith) hden k)
            exact div_le_div₀ (by norm_num) hexp (by positivity) hpow
        _ = 2 / R := by rw [show R - (-R) = 2 * R by ring, abs_of_pos (by linarith)]; field_simp
    have hlim_c := MeasureTheory.intervalIntegral_tendsto_integral hint_c tendsto_neg_atTop_atBot tendsto_id
    have hlhs : Tendsto (fun R : ℝ =>
        (∫ x in c..R, f (x + (-R) * Complex.I)) -
        (∫ x in c..R, f (x + R * Complex.I)) +
        Complex.I * (∫ y in (-R)..R, f (R + y * Complex.I)) -
        Complex.I * (∫ y in (-R)..R, f (c + y * Complex.I)))
        atTop (𝓝 (-(Complex.I * ∫ t : ℝ, f (c + t * Complex.I)))) := by
      have hb : Tendsto (fun R : ℝ => ∫ x in c..R, f (x + (-R) * Complex.I)) atTop (𝓝 0) :=
        by simpa [neg_one_mul, Complex.ofReal_neg] using hlim_edge_h (-1) (by norm_num)
      have ht : Tendsto (fun R : ℝ => ∫ x in c..R, f (x + R * Complex.I)) atTop (𝓝 0) :=
        by simpa [one_mul] using hlim_edge_h 1 (by norm_num)
      have h1 := ((hb.sub ht).add (hlim_edge_r.const_mul Complex.I)).sub (hlim_c.const_mul Complex.I)
      have hlim_eq : ((0 : ℂ) - 0 + Complex.I * 0) - Complex.I * ∫ t : ℝ, f (c + t * Complex.I) =
          -(Complex.I * ∫ t : ℝ, f (c + t * Complex.I)) := by ring
      rwa [hlim_eq] at h1
    have hconst : Tendsto (fun R : ℝ =>
        (∫ x in c..R, f (x + (-R) * Complex.I)) -
        (∫ x in c..R, f (x + R * Complex.I)) +
        Complex.I * (∫ y in (-R)..R, f (R + y * Complex.I)) -
        Complex.I * (∫ y in (-R)..R, f (c + y * Complex.I)))
        atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (by filter_upwards [eventually_ge_atTop (c + 1)] with R hR; exact (hrect R hR).symm)
    have heq := tendsto_nhds_unique hlhs hconst
    exact mul_left_cancel₀ Complex.I_ne_zero (by linear_combination -heq)

def posPow (k : ℕ) (w : ℝ) : ℝ := if 0 < w then w ^ k else 0

def step2 (Δ w : ℝ) : ℝ :=
  (posPow 2 (w + 2 * Δ) - 2 * posPow 2 w + posPow 2 (w - 2 * Δ)) / (8 * Δ ^ 2)

lemma step2_eq_zero_of_le {Δ w : ℝ} (hΔ : 0 < Δ) (hw : w ≤ -2 * Δ) : step2 Δ w = 0 := by
  unfold step2 posPow
  rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)]; norm_num

lemma step2_eq_one_of_ge {Δ w : ℝ} (hΔ : 0 < Δ) (hw : 2 * Δ ≤ w) : step2 Δ w = 1 := by
  unfold step2 posPow
  rw [if_pos (by linarith), if_pos (by linarith)]
  by_cases h0 : 0 < w - 2 * Δ
  · rw [if_pos h0]; field_simp; ring
  · have : w = 2 * Δ := by linarith
    subst this; rw [if_neg h0]; field_simp; ring

lemma step2_bounds {Δ : ℝ} (hΔ : 0 < Δ) (w : ℝ) : 0 ≤ step2 Δ w ∧ step2 Δ w ≤ 1 := by
  by_cases h1 : w ≤ -2 * Δ
  · rw [step2_eq_zero_of_le hΔ h1]; norm_num
  · by_cases h2 : 2 * Δ ≤ w
    · rw [step2_eq_one_of_ge hΔ h2]; norm_num
    · unfold step2 posPow
      rw [ite_eq_left (show 0 < w + 2 * Δ by linarith),
          ite_eq_right (show ¬(0 < w - 2 * Δ) by linarith)]
      by_cases h0 : 0 < w
      · rw [ite_eq_left h0]
        constructor <;> [exact div_nonneg (by nlinarith) (by positivity);
          exact (div_le_one (by positivity)).mpr (by nlinarith)]
      · rw [ite_eq_right h0]
        constructor <;> [exact div_nonneg (by nlinarith) (by positivity);
          exact (div_le_one (by positivity)).mpr (by nlinarith)]

lemma step2_eq_vertical_int {Δ c w : ℝ} (hΔ : 0 < Δ) (hc : 0 < c) :
    ((step2 Δ w : ℝ) : ℂ) = (1 / (2 * Real.pi)) *
      ∫ t : ℝ, ((B1 Δ ((c : ℂ) + (t : ℂ) * Complex.I)) ^ 2 / ((c : ℂ) + (t : ℂ) * Complex.I)) *
        Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) * (w : ℂ)) := by
  have hint : ∀ u : ℝ, Integrable (fun t : ℝ =>
      Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ)) / ((c : ℂ) + (t : ℂ) * Complex.I) ^ 3) :=
    fun _ => integrable_exp_div_pow hc (by norm_num)
  have hexp : ∀ t : ℝ,
      ((B1 Δ ((c : ℂ) + (t : ℂ) * Complex.I)) ^ 2 / ((c : ℂ) + (t : ℂ) * Complex.I)) *
        Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) * (w : ℂ)) =
      (1 / (4 * (Δ : ℂ) ^ 2)) * (
        Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) * ((w + 2 * Δ : ℝ) : ℂ)) / ((c : ℂ) + (t : ℂ) * Complex.I) ^ 3 -
        2 * (Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) * (w : ℂ)) / ((c : ℂ) + (t : ℂ) * Complex.I) ^ 3) +
        Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) * ((w - 2 * Δ : ℝ) : ℂ)) / ((c : ℂ) + (t : ℂ) * Complex.I) ^ 3) := fun t => by
    set z : ℂ := (c : ℂ) + (t : ℂ) * Complex.I
    have hz : z ≠ 0 := fun h0 => by have := congrArg Complex.re h0; simp [z] at this; linarith
    have hΔ0 : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ.ne'
    unfold B1; rw [if_neg hz]
    have h1 : Complex.exp ((Δ : ℂ) * z) * Complex.exp ((Δ : ℂ) * z) * Complex.exp (z * (w : ℂ)) =
        Complex.exp (z * ((w + 2 * Δ : ℝ) : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    have h2 : Complex.exp ((Δ : ℂ) * z) * Complex.exp (-(Δ : ℂ) * z) = 1 := by
      rw [← Complex.exp_add]; simp
    have h3 : Complex.exp (-(Δ : ℂ) * z) * Complex.exp (-(Δ : ℂ) * z) * Complex.exp (z * (w : ℂ)) =
        Complex.exp (z * ((w - 2 * Δ : ℝ) : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    calc ((Complex.exp ((Δ : ℂ) * z) - Complex.exp (-(Δ : ℂ) * z)) / (2 * (Δ : ℂ) * z)) ^ 2 / z * Complex.exp (z * (w : ℂ))
        = (Complex.exp ((Δ : ℂ) * z) * Complex.exp ((Δ : ℂ) * z) * Complex.exp (z * (w : ℂ)) -
           2 * (Complex.exp ((Δ : ℂ) * z) * Complex.exp (-(Δ : ℂ) * z)) * Complex.exp (z * (w : ℂ)) +
           Complex.exp (-(Δ : ℂ) * z) * Complex.exp (-(Δ : ℂ) * z) * Complex.exp (z * (w : ℂ))) / (4 * (Δ : ℂ) ^ 2 * z ^ 3) := by
          field_simp; ring
      _ = _ := by rw [h1, h2, h3]; field_simp
  simp_rw [hexp]
  have h1 := hint (w + 2 * Δ)
  have h2 := (hint w).const_mul (2 : ℂ)
  have h3 := hint (w - 2 * Δ)
  rw [integral_const_mul,
    show (∫ t : ℝ, (Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) * ((w + 2 * Δ : ℝ) : ℂ)) / ((c : ℂ) + (t : ℂ) * Complex.I) ^ 3 -
      2 * (Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) * (w : ℂ)) / ((c : ℂ) + (t : ℂ) * Complex.I) ^ 3) +
      Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) * ((w - 2 * Δ : ℝ) : ℂ)) / ((c : ℂ) + (t : ℂ) * Complex.I) ^ 3)) =
      (∫ t : ℝ, Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) * ((w + 2 * Δ : ℝ) : ℂ)) / ((c : ℂ) + (t : ℂ) * Complex.I) ^ 3) -
      2 * (∫ t : ℝ, Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) * (w : ℂ)) / ((c : ℂ) + (t : ℂ) * Complex.I) ^ 3) +
      (∫ t : ℝ, Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) * ((w - 2 * Δ : ℝ) : ℂ)) / ((c : ℂ) + (t : ℂ) * Complex.I) ^ 3) by
        have h12 := integral_sub h1 h2
        have h123 := integral_add (h1.sub h2) h3
        dsimp only [Pi.sub_apply, Pi.add_apply] at h123 h12
        rw [h123, h12, integral_const_mul],
    vertical_int_exp_div_pow hc (by norm_num : 2 ≤ 3),
    vertical_int_exp_div_pow hc (by norm_num : 2 ≤ 3),
    vertical_int_exp_div_pow hc (by norm_num : 2 ≤ 3)]
  unfold step2 posPow
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hΔ0 : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ.ne'
  push_cast; norm_num [Nat.factorial]; field_simp; ring

def boxcar4 (a w : ℝ) : ℝ :=
  (posPow 3 (w + 4 * a) - 4 * posPow 3 (w + 2 * a) + 6 * posPow 3 w -
   4 * posPow 3 (w - 2 * a) + posPow 3 (w - 4 * a)) / (6 * (2 * a) ^ 4)

set_option maxHeartbeats 1600000 in
lemma boxcar4_eq_vertical_int {a c w : ℝ} (ha : 0 < a) :
    ((boxcar4 a w : ℝ) : ℂ) = (1 / (2 * Real.pi)) *
      ∫ t : ℝ, (B1 a ((c : ℂ) + (t : ℂ) * Complex.I)) ^ 4 *
        Complex.exp (-((c : ℂ) + (t : ℂ) * Complex.I) * (w : ℂ)) := by
  have hpos : ∀ c' : ℝ, 0 < c' →
      ((boxcar4 a w : ℝ) : ℂ) = (1 / (2 * Real.pi)) *
        ∫ t : ℝ, (B1 a ((c' : ℂ) + (t : ℂ) * Complex.I)) ^ 4 *
          Complex.exp (((c' : ℂ) + (t : ℂ) * Complex.I) * (w : ℂ)) := by
    intro c' hc'
    have hint : ∀ u : ℝ, Integrable (fun t : ℝ =>
        Complex.exp (((c' : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ)) / ((c' : ℂ) + (t : ℂ) * Complex.I) ^ 4) :=
      fun _ => integrable_exp_div_pow hc' (by norm_num)
    have hexp : ∀ t : ℝ,
        (B1 a ((c' : ℂ) + (t : ℂ) * Complex.I)) ^ 4 *
          Complex.exp (((c' : ℂ) + (t : ℂ) * Complex.I) * (w : ℂ)) =
        (1 / (2 * (a : ℂ)) ^ 4) * (
          Complex.exp (((c' : ℂ) + (t : ℂ) * Complex.I) * ((w + 4 * a : ℝ) : ℂ)) / ((c' : ℂ) + (t : ℂ) * Complex.I) ^ 4 -
          4 * (Complex.exp (((c' : ℂ) + (t : ℂ) * Complex.I) * ((w + 2 * a : ℝ) : ℂ)) / ((c' : ℂ) + (t : ℂ) * Complex.I) ^ 4) +
          6 * (Complex.exp (((c' : ℂ) + (t : ℂ) * Complex.I) * (w : ℂ)) / ((c' : ℂ) + (t : ℂ) * Complex.I) ^ 4) -
          4 * (Complex.exp (((c' : ℂ) + (t : ℂ) * Complex.I) * ((w - 2 * a : ℝ) : ℂ)) / ((c' : ℂ) + (t : ℂ) * Complex.I) ^ 4) +
          Complex.exp (((c' : ℂ) + (t : ℂ) * Complex.I) * ((w - 4 * a : ℝ) : ℂ)) / ((c' : ℂ) + (t : ℂ) * Complex.I) ^ 4) := fun t => by
      set z : ℂ := (c' : ℂ) + (t : ℂ) * Complex.I
      have hz : z ≠ 0 := fun h0 => by have := congrArg Complex.re h0; simp [z] at this; linarith
      have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
      unfold B1; rw [if_neg hz]
      have hpow_e : ∀ n : ℤ, Complex.exp ((n : ℂ) * (a : ℂ) * z) * Complex.exp (z * (w : ℂ)) =
          Complex.exp (z * ((w + (n : ℝ) * a : ℝ) : ℂ)) := fun n => by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have he1 : (Complex.exp ((a : ℂ) * z) - Complex.exp (-(a : ℂ) * z)) ^ 4 =
          Complex.exp (((4 : ℤ) : ℂ) * (a : ℂ) * z) - 4 * Complex.exp (((2 : ℤ) : ℂ) * (a : ℂ) * z) +
          6 - 4 * Complex.exp (((-2 : ℤ) : ℂ) * (a : ℂ) * z) + Complex.exp (((-4 : ℤ) : ℂ) * (a : ℂ) * z) := by
        have hsq : ∀ (u v : ℂ), (u - v) ^ 4 = u ^ 4 - 4 * u ^ 3 * v + 6 * u ^ 2 * v ^ 2 - 4 * u * v ^ 3 + v ^ 4 :=
          fun u v => by ring
        rw [hsq]
        have h1 : Complex.exp ((a : ℂ) * z) ^ 4 = Complex.exp (4 * (a : ℂ) * z) := by
          rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
        have h2 : Complex.exp ((a : ℂ) * z) ^ 3 * Complex.exp (-(a : ℂ) * z) = Complex.exp (2 * (a : ℂ) * z) := by
          rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
        have h3 : Complex.exp ((a : ℂ) * z) ^ 2 * Complex.exp (-(a : ℂ) * z) ^ 2 = 1 := by
          rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
          convert Complex.exp_zero using 2; push_cast; ring
        have h4 : Complex.exp ((a : ℂ) * z) * Complex.exp (-(a : ℂ) * z) ^ 3 = Complex.exp (-2 * (a : ℂ) * z) := by
          rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
        have h5 : Complex.exp (-(a : ℂ) * z) ^ 4 = Complex.exp (-4 * (a : ℂ) * z) := by
          rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
        push_cast
        linear_combination h1 - 4 * h2 + 6 * h3 - 4 * h4 + h5
      rw [div_pow, mul_pow, he1]
      have p1 := hpow_e 4; have p2 := hpow_e 2; have p3 := hpow_e (-2); have p4 := hpow_e (-4)
      push_cast at p1 p2 p3 p4
      calc _ = (Complex.exp (4 * (a : ℂ) * z) * Complex.exp (z * (w : ℂ)) -
            4 * (Complex.exp (2 * (a : ℂ) * z) * Complex.exp (z * (w : ℂ))) +
            6 * Complex.exp (z * (w : ℂ)) -
            4 * (Complex.exp (-2 * (a : ℂ) * z) * Complex.exp (z * (w : ℂ))) +
            Complex.exp (-4 * (a : ℂ) * z) * Complex.exp (z * (w : ℂ))) / ((2 * (a : ℂ)) ^ 4 * z ^ 4) := by ring
        _ = _ := by
          rw [p1, p2, p3, p4]
          push_cast
          have e1 : (w : ℂ) + 4 * (a : ℂ) = (w : ℂ) + 4 * (a : ℂ) := rfl
          have e2 : (w : ℂ) + 2 * (a : ℂ) = (w : ℂ) + 2 * (a : ℂ) := rfl
          have e3 : (w : ℂ) + -(2 : ℂ) * (a : ℂ) = (w : ℂ) - 2 * (a : ℂ) := by ring
          have e4 : (w : ℂ) + -(4 : ℂ) * (a : ℂ) = (w : ℂ) - 4 * (a : ℂ) := by ring
          rw [e3, e4]
          field_simp
    simp_rw [hexp]
    have h1 := hint (w + 4 * a)
    have h2 := (hint (w + 2 * a)).const_mul (4 : ℂ)
    have h3 := (hint w).const_mul (6 : ℂ)
    have h4 := (hint (w - 2 * a)).const_mul (4 : ℂ)
    have h5 := hint (w - 4 * a)
    rw [integral_const_mul,
      show (∫ t : ℝ, (Complex.exp (((c' : ℂ) + (t : ℂ) * Complex.I) * ((w + 4 * a : ℝ) : ℂ)) / ((c' : ℂ) + (t : ℂ) * Complex.I) ^ 4 -
        4 * (Complex.exp (((c' : ℂ) + (t : ℂ) * Complex.I) * ((w + 2 * a : ℝ) : ℂ)) / ((c' : ℂ) + (t : ℂ) * Complex.I) ^ 4) +
        6 * (Complex.exp (((c' : ℂ) + (t : ℂ) * Complex.I) * (w : ℂ)) / ((c' : ℂ) + (t : ℂ) * Complex.I) ^ 4) -
        4 * (Complex.exp (((c' : ℂ) + (t : ℂ) * Complex.I) * ((w - 2 * a : ℝ) : ℂ)) / ((c' : ℂ) + (t : ℂ) * Complex.I) ^ 4) +
        Complex.exp (((c' : ℂ) + (t : ℂ) * Complex.I) * ((w - 4 * a : ℝ) : ℂ)) / ((c' : ℂ) + (t : ℂ) * Complex.I) ^ 4)) =
        (∫ t : ℝ, Complex.exp (((c' : ℂ) + (t : ℂ) * Complex.I) * ((w + 4 * a : ℝ) : ℂ)) / ((c' : ℂ) + (t : ℂ) * Complex.I) ^ 4) -
        4 * (∫ t : ℝ, Complex.exp (((c' : ℂ) + (t : ℂ) * Complex.I) * ((w + 2 * a : ℝ) : ℂ)) / ((c' : ℂ) + (t : ℂ) * Complex.I) ^ 4) +
        6 * (∫ t : ℝ, Complex.exp (((c' : ℂ) + (t : ℂ) * Complex.I) * (w : ℂ)) / ((c' : ℂ) + (t : ℂ) * Complex.I) ^ 4) -
        4 * (∫ t : ℝ, Complex.exp (((c' : ℂ) + (t : ℂ) * Complex.I) * ((w - 2 * a : ℝ) : ℂ)) / ((c' : ℂ) + (t : ℂ) * Complex.I) ^ 4) +
        (∫ t : ℝ, Complex.exp (((c' : ℂ) + (t : ℂ) * Complex.I) * ((w - 4 * a : ℝ) : ℂ)) / ((c' : ℂ) + (t : ℂ) * Complex.I) ^ 4) by
          have hs12 := integral_sub h1 h2
          have hs123 := integral_add (h1.sub h2) h3
          have hs1234 := integral_sub ((h1.sub h2).add h3) h4
          have hs12345 := integral_add (((h1.sub h2).add h3).sub h4) h5
          dsimp only [Pi.sub_apply, Pi.add_apply] at hs12 hs123 hs1234 hs12345
          rw [hs12345, hs1234, hs123, hs12, integral_const_mul, integral_const_mul, integral_const_mul],
      vertical_int_exp_div_pow hc' (by norm_num : 2 ≤ 4),
      vertical_int_exp_div_pow hc' (by norm_num : 2 ≤ 4),
      vertical_int_exp_div_pow hc' (by norm_num : 2 ≤ 4),
      vertical_int_exp_div_pow hc' (by norm_num : 2 ≤ 4),
      vertical_int_exp_div_pow hc' (by norm_num : 2 ≤ 4)]
    unfold boxcar4 posPow
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    push_cast; norm_num [Nat.factorial]; field_simp
  have hshift : ∫ t : ℝ, (B1 a ((c : ℂ) + (t : ℂ) * Complex.I)) ^ 4 *
        Complex.exp (-((c : ℂ) + (t : ℂ) * Complex.I) * (w : ℂ)) =
      ∫ t : ℝ, (B1 a ((1 : ℂ) + (t : ℂ) * Complex.I)) ^ 4 *
        Complex.exp (((1 : ℂ) + (t : ℂ) * Complex.I) * (w : ℂ)) := by
    have hneg : ∫ t : ℝ, (B1 a ((c : ℂ) + (t : ℂ) * Complex.I)) ^ 4 *
          Complex.exp (-((c : ℂ) + (t : ℂ) * Complex.I) * (w : ℂ)) =
        ∫ t : ℝ, (B1 a (((-c : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ 4 *
          Complex.exp ((((-c : ℝ) : ℂ) + (t : ℂ) * Complex.I) * (w : ℂ)) := by
      refine (MeasureTheory.integral_neg_eq_self (fun t : ℝ => (B1 a ((c : ℂ) + (t : ℂ) * Complex.I)) ^ 4 *
        Complex.exp (-((c : ℂ) + (t : ℂ) * Complex.I) * (w : ℂ))) volume).symm.trans ?_
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      have harg : -((c : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) = ((-c : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
        push_cast; ring
      dsimp only
      rw [← B1_neg a ((c : ℂ) + ((-t : ℝ) : ℂ) * Complex.I), harg]
    rw [hneg]
    let g : ℂ → ℂ := fun z => (B1 a z) ^ 4 * Complex.exp (z * (w : ℂ))
    have hdiff_g : ∀ z : ℂ, DifferentiableAt ℂ g z := fun z =>
      ((B1_analyticAt ha z).differentiableAt.pow 4).mul (differentiableAt_id.mul_const _).cexp
    have hdec_g : ∀ s1 s2 : ℝ, ∀ z : ℂ, s1 ≤ z.re → z.re ≤ s2 → 1 ≤ |z.im| →
        ‖g z‖ ≤ (2 * Real.exp (a * max |s1| |s2|) / a) ^ 4 * Real.exp (max |s1| |s2| * |w|) / z.im ^ 2 := by
      intro s1 s2 z h1 h2 ht
      have hre_abs : |z.re| ≤ max |s1| |s2| := abs_le.mpr
        ⟨by linarith [neg_le_abs s1, le_max_left |s1| |s2|],
         by linarith [le_abs_self s2, le_max_right |s1| |s2|]⟩
      have hb1 : ‖B1 a z‖ ≤ 2 * Real.exp (a * max |s1| |s2|) / (a * |z.im|) := by
        refine (norm_B1_le ha z).trans ?_
        have hden : a * |z.im| ≤ 1 + a * ‖z‖ := by nlinarith [Complex.abs_im_le_norm z]
        exact div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hre_abs ha.le)) (by norm_num))
          (by positivity) hden
      dsimp only [g]; rw [norm_mul, norm_pow, Complex.norm_exp]
      have hre_w : (z * (w : ℂ)).re ≤ max |s1| |s2| * |w| := by
        rw [show (z * (w : ℂ)).re = z.re * w by simp]
        calc z.re * w ≤ |z.re * w| := le_abs_self _
          _ = |z.re| * |w| := abs_mul _ _
          _ ≤ max |s1| |s2| * |w| := mul_le_mul_of_nonneg_right hre_abs (abs_nonneg w)
      have hpow4 : (2 * Real.exp (a * max |s1| |s2|) / (a * |z.im|)) ^ 4 ≤
          (2 * Real.exp (a * max |s1| |s2|) / a) ^ 4 / z.im ^ 2 := by
        rw [div_pow, div_pow, mul_pow a |z.im| 4,
          show |z.im| ^ 4 = z.im ^ 2 * z.im ^ 2 by
            rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs]; ring]
        have h1' : (1 : ℝ) ≤ z.im ^ 2 := by rw [← sq_abs]; nlinarith
        have hz2 : 0 < z.im ^ 2 := by linarith
        calc (2 * Real.exp (a * max |s1| |s2|)) ^ 4 / (a ^ 4 * (z.im ^ 2 * z.im ^ 2))
            = (2 * Real.exp (a * max |s1| |s2|)) ^ 4 / a ^ 4 / (z.im ^ 2 * z.im ^ 2) := by ring
          _ ≤ (2 * Real.exp (a * max |s1| |s2|)) ^ 4 / a ^ 4 / z.im ^ 2 :=
              div_le_div_of_nonneg_left (by positivity) hz2 (by nlinarith)
      calc ‖B1 a z‖ ^ 4 * Real.exp (z * (w : ℂ)).re
          ≤ ((2 * Real.exp (a * max |s1| |s2|) / a) ^ 4 / z.im ^ 2) * Real.exp (max |s1| |s2| * |w|) :=
            mul_le_mul ((pow_le_pow_left₀ (norm_nonneg _) hb1 4).trans hpow4)
              (Real.exp_le_exp.mpr hre_w) (Real.exp_pos _).le (by positivity)
        _ = (2 * Real.exp (a * max |s1| |s2|) / a) ^ 4 * Real.exp (max |s1| |s2| * |w|) / z.im ^ 2 := by ring
    by_cases hlt : -c < 1
    · let C0 : ℝ := (2 * Real.exp (a * max |-c| |(1 : ℝ)|) / a) ^ 4 * Real.exp (max |-c| |(1 : ℝ)| * |w|)
      have hsh := (vertical_shift_holo (f := g) hlt (fun z _ _ => hdiff_g z) (C := C0) (T0 := 1)
        (by positivity) le_rfl (hdec_g (-c) 1)).2.2
      change (∫ t : ℝ, g (((1 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
        ∫ t : ℝ, g (((-c : ℝ) : ℂ) + (t : ℂ) * Complex.I) at hsh
      rw [Complex.ofReal_one] at hsh
      exact hsh.symm
    · by_cases heq : -c = 1
      · rw [heq]; simp only [Complex.ofReal_one]
      · let C0 : ℝ := (2 * Real.exp (a * max |(1 : ℝ)| |-c|) / a) ^ 4 * Real.exp (max |(1 : ℝ)| |-c| * |w|)
        have hgt : 1 < -c := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
        have hsh := (vertical_shift_holo (f := g) hgt (fun z _ _ => hdiff_g z) (C := C0) (T0 := 1)
          (by positivity) le_rfl (hdec_g 1 (-c))).2.2
        change (∫ t : ℝ, g (((-c : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
          ∫ t : ℝ, g (((1 : ℝ) : ℂ) + (t : ℂ) * Complex.I) at hsh
        rw [Complex.ofReal_one] at hsh
        exact hsh
  rw [hshift]
  exact hpos 1 one_pos

lemma step2_mono {Δ : ℝ} (hΔ : 0 < Δ) {w1 w2 : ℝ} (h : w1 ≤ w2) :
    step2 Δ w1 ≤ step2 Δ w2 := by
  have hpiece : ∀ w : ℝ, step2 Δ w =
      if w ≤ -2 * Δ then 0
      else if w ≤ 0 then (w + 2 * Δ) ^ 2 / (8 * Δ ^ 2)
      else if w ≤ 2 * Δ then 1 - (2 * Δ - w) ^ 2 / (8 * Δ ^ 2)
      else 1 := fun w => by
    by_cases h1 : w ≤ -2 * Δ
    · rw [if_pos h1, step2_eq_zero_of_le hΔ h1]
    · rw [if_neg h1]
      by_cases h2 : w ≤ 0
      · rw [if_pos h2]; unfold step2 posPow
        rw [if_pos (by linarith), if_neg (by linarith), if_neg (by linarith)]; ring
      · rw [if_neg h2]
        by_cases h3 : w ≤ 2 * Δ
        · rw [if_pos h3]; unfold step2 posPow
          rw [if_pos (by linarith), if_pos (by linarith), if_neg (by linarith)]
          field_simp; ring
        · rw [if_neg h3, step2_eq_one_of_ge hΔ (by linarith)]
  rw [hpiece w1, hpiece w2]
  have hd : 0 < 8 * Δ ^ 2 := by positivity
  by_cases a1 : w1 ≤ -2 * Δ
  · by_cases b1 : w2 ≤ -2 * Δ
    · rw [if_pos a1, if_pos b1]
    · by_cases b2 : w2 ≤ 0
      · rw [if_pos a1, if_neg b1, if_pos b2]; exact div_nonneg (sq_nonneg _) hd.le
      · by_cases b3 : w2 ≤ 2 * Δ
        · rw [if_pos a1, if_neg b1, if_neg b2, if_pos b3]
          have : (2 * Δ - w2) ^ 2 ≤ 8 * Δ ^ 2 := by nlinarith
          linarith [(div_le_one hd).mpr this]
        · rw [if_pos a1, if_neg b1, if_neg b2, if_neg b3]; norm_num
  · by_cases a2 : w1 ≤ 0
    · by_cases b1 : w2 ≤ -2 * Δ
      · linarith
      · by_cases b2 : w2 ≤ 0
        · rw [if_neg a1, if_pos a2, if_neg b1, if_pos b2]; exact div_le_div_of_nonneg_right (by nlinarith) hd.le
        · by_cases b3 : w2 ≤ 2 * Δ
          · rw [if_neg a1, if_pos a2, if_neg b1, if_neg b2, if_pos b3]
            have hA : (w1 + 2 * Δ) ^ 2 / (8 * Δ ^ 2) ≤ 1 / 2 := by rw [div_le_iff₀ hd]; nlinarith
            have hB : (2 * Δ - w2) ^ 2 / (8 * Δ ^ 2) ≤ 1 / 2 := by rw [div_le_iff₀ hd]; nlinarith
            linarith
          · rw [if_neg a1, if_pos a2, if_neg b1, if_neg b2, if_neg b3]; exact (div_le_one hd).mpr (by nlinarith)
    · by_cases a3 : w1 ≤ 2 * Δ
      · by_cases b1 : w2 ≤ -2 * Δ
        · linarith
        · by_cases b2 : w2 ≤ 0
          · linarith
          · by_cases b3 : w2 ≤ 2 * Δ
            · rw [if_neg a1, if_neg a2, if_pos a3, if_neg b1, if_neg b2, if_pos b3]
              have hsq : (2 * Δ - w2) ^ 2 ≤ (2 * Δ - w1) ^ 2 := by nlinarith
              linarith [div_le_div_of_nonneg_right hsq hd.le]
            · rw [if_neg a1, if_neg a2, if_pos a3, if_neg b1, if_neg b2, if_neg b3]
              linarith [div_nonneg (sq_nonneg (2 * Δ - w1)) hd.le]
      · rw [if_neg a1, if_neg a2, if_neg a3, if_neg (show ¬(w2 ≤ -2 * Δ) by linarith),
          if_neg (show ¬(w2 ≤ 0) by linarith), if_neg (show ¬(w2 ≤ 2 * Δ) by linarith)]

lemma boxcar4_eq_zero_of_le {a w : ℝ} (ha : 0 < a) (hw : w ≤ -4 * a) : boxcar4 a w = 0 := by
  unfold boxcar4 posPow
  rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith),
    if_neg (by linarith), if_neg (by linarith)]
  norm_num

lemma boxcar4_eq_zero_of_ge {a w : ℝ} (ha : 0 < a) (hw : 4 * a ≤ w) : boxcar4 a w = 0 := by
  unfold boxcar4 posPow
  rw [if_pos (by linarith), if_pos (by linarith), if_pos (by linarith), if_pos (by linarith)]
  by_cases h0 : 0 < w - 4 * a
  · rw [if_pos h0]; ring
  · have : w = 4 * a := by linarith
    subst this; rw [if_neg h0]; ring

lemma boxcar4_even {a : ℝ} (w : ℝ) : boxcar4 a (-w) = boxcar4 a w := by
  have hp : ∀ x : ℝ, posPow 3 (-x) = -x ^ 3 + posPow 3 x := fun x => by
    unfold posPow
    by_cases h0 : x = 0
    · subst h0; simp
    · by_cases hx : 0 < x
      · rw [if_neg (by linarith), if_pos hx]; ring
      · rw [if_pos (by push_neg at hx; exact neg_pos.mpr (lt_of_le_of_ne hx h0)), if_neg hx]; ring
  unfold boxcar4
  rw [show -w + 4 * a = -(w - 4 * a) by ring,
      show -w + 2 * a = -(w - 2 * a) by ring,
      show -w - 2 * a = -(w + 2 * a) by ring,
      show -w - 4 * a = -(w + 4 * a) by ring,
      hp, hp, hp, hp, hp]
  ring

private lemma boxcar4_nonneg_piecewise {a w : ℝ} (ha : 0 < a) (hw : 0 ≤ w) :
    boxcar4 a w =
      if w ≤ 2 * a then (4 - 6 * (w / (2 * a)) ^ 2 + 3 * (w / (2 * a)) ^ 3) / (12 * a)
      else if w ≤ 4 * a then (4 * a - w) ^ 3 / (6 * (2 * a) ^ 4)
      else 0 := by
  have ha0 : a ≠ 0 := ha.ne'
  by_cases h1 : w ≤ 2 * a
  · rw [ite_eq_left h1]; unfold boxcar4 posPow
    rw [ite_eq_left (show 0 < w + 4 * a by linarith),
        ite_eq_left (show 0 < w + 2 * a by linarith),
        ite_eq_right (show ¬(0 < w - 2 * a) by linarith),
        ite_eq_right (show ¬(0 < w - 4 * a) by linarith)]
    by_cases h0 : 0 < w
    · rw [ite_eq_left h0]; field_simp; ring
    · have : w = 0 := by linarith
      subst this; rw [ite_eq_right h0]; field_simp; ring
  · rw [if_neg h1]
    by_cases h2 : w ≤ 4 * a
    · rw [if_pos h2]; unfold boxcar4 posPow
      rw [if_pos (by linarith), if_pos (by linarith), if_pos (by linarith),
        if_pos (by linarith), if_neg (by linarith)]
      ring
    · rw [if_neg h2, boxcar4_eq_zero_of_ge ha (by linarith)]

lemma boxcar4_nonneg {a : ℝ} (ha : 0 < a) (w : ℝ) : 0 ≤ boxcar4 a w := by
  have hnn : ∀ u : ℝ, 0 ≤ u → 0 ≤ boxcar4 a u := fun u hu => by
    rw [boxcar4_nonneg_piecewise ha hu]
    split_ifs with h1 h2
    · set t := u / (2 * a)
      have ht0 : 0 ≤ t := div_nonneg hu (by positivity)
      have ht1 : t ≤ 1 := (div_le_one (by positivity)).mpr h1
      exact div_nonneg (by nlinarith [sq_nonneg (1 - t)]) (by positivity)
    · exact div_nonneg (pow_nonneg (by linarith) 3) (by positivity)
    · exact le_rfl
  by_cases hw : 0 ≤ w
  · exact hnn w hw
  · rw [← boxcar4_even w]; exact hnn (-w) (by linarith)

lemma boxcar4_anti_nonneg {a : ℝ} (ha : 0 < a) {w1 w2 : ℝ} (h1 : 0 ≤ w1) (h2 : w1 ≤ w2) :
    boxcar4 a w2 ≤ boxcar4 a w1 := by
  have hle1 : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 2 * a → boxcar4 a v ≤ boxcar4 a u := fun u v hu huv hv => by
    rw [boxcar4_nonneg_piecewise ha hu, boxcar4_nonneg_piecewise ha (by linarith),
      ite_eq_left (show v ≤ 2 * a from hv), ite_eq_left (show u ≤ 2 * a by linarith)]
    set t1 := u / (2 * a); set t2 := v / (2 * a)
    have ht1 : 0 ≤ t1 := div_nonneg hu (by positivity)
    have ht12 : t1 ≤ t2 := div_le_div_of_nonneg_right huv (by positivity)
    have ht2 : t2 ≤ 1 := (div_le_one (by positivity)).mpr hv
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hfac : (4 - 6 * t1 ^ 2 + 3 * t1 ^ 3) - (4 - 6 * t2 ^ 2 + 3 * t2 ^ 3) =
        (t2 - t1) * (3 * (t1 + t2) * (2 - t1 - t2) + 3 * t1 * t2) := by ring
    have hnn : 0 ≤ (t2 - t1) * (3 * (t1 + t2) * (2 - t1 - t2) + 3 * t1 * t2) :=
      mul_nonneg (by linarith) (by nlinarith)
    linarith
  have hle2 : ∀ u v : ℝ, 2 * a ≤ u → u ≤ v → v ≤ 4 * a → boxcar4 a v ≤ boxcar4 a u := fun u v hu huv hv => by
    by_cases heq : u = 2 * a
    · subst heq
      rw [boxcar4_nonneg_piecewise ha (by linarith), boxcar4_nonneg_piecewise ha (by linarith),
        if_pos le_rfl]
      by_cases hv2 : v ≤ 2 * a
      · have : v = 2 * a := by linarith
        subst this; rw [if_pos le_rfl]
      · rw [if_neg hv2, if_pos hv]
        have hval : (4 - 6 * (2 * a / (2 * a)) ^ 2 + 3 * (2 * a / (2 * a)) ^ 3) / (12 * a) =
            (4 * a - 2 * a) ^ 3 / (6 * (2 * a) ^ 4) := by field_simp; ring
        rw [hval]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) 3) (by positivity)
    · rw [boxcar4_nonneg_piecewise ha (by linarith), boxcar4_nonneg_piecewise ha (by linarith),
        ite_eq_right (show ¬(v ≤ 2 * a) by push Not; exact lt_of_le_of_ne hu (Ne.symm heq) |>.trans_le huv),
        ite_eq_left (show v ≤ 4 * a from hv),
        ite_eq_right (show ¬(u ≤ 2 * a) by push Not; exact lt_of_le_of_ne hu (Ne.symm heq)),
        ite_eq_left (show u ≤ 4 * a by linarith)]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) 3) (by positivity)
  by_cases ha1 : w2 ≤ 2 * a
  · exact hle1 w1 w2 h1 h2 ha1
  · by_cases ha2 : 4 * a ≤ w2
    · rw [boxcar4_eq_zero_of_ge ha ha2]; exact boxcar4_nonneg ha w1
    · by_cases hb1 : w1 ≤ 2 * a
      · exact (hle2 (2 * a) w2 le_rfl (by linarith) (by linarith)).trans (hle1 w1 (2 * a) h1 hb1 le_rfl)
      · exact hle2 w1 w2 (by linarith) h2 (by linarith)

lemma boxcar4_le {a : ℝ} (ha : 0 < a) (w : ℝ) : boxcar4 a w ≤ 1 / (2 * a) := by
  have h0 : boxcar4 a 0 = 1 / (3 * a) := by
    rw [boxcar4_nonneg_piecewise ha le_rfl, if_pos (by linarith)]; simp; field_simp; ring
  have hle0 : boxcar4 a w ≤ boxcar4 a 0 := by
    by_cases hw : 0 ≤ w
    · exact boxcar4_anti_nonneg ha le_rfl hw
    · rw [← boxcar4_even w]; exact boxcar4_anti_nonneg ha le_rfl (by linarith)
  refine hle0.trans (h0.le.trans ?_)
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)

lemma boxcar4_continuous (a : ℝ) : Continuous (boxcar4 a) := by
  have hp : Continuous (posPow 3) := by
    have heq : posPow 3 = fun w : ℝ => (max w 0) ^ 3 := by
      ext w; unfold posPow; split_ifs with h
      · rw [max_eq_left h.le]
      · push_neg at h; rw [max_eq_right h]; norm_num
    rw [heq]; fun_prop
  unfold boxcar4
  exact ((((hp.comp (continuous_id.add continuous_const)).sub
    (continuous_const.mul (hp.comp (continuous_id.add continuous_const)))).add
    (continuous_const.mul hp)).sub
    (continuous_const.mul (hp.comp (continuous_id.sub continuous_const)))).add
    (hp.comp (continuous_id.sub continuous_const)) |>.div_const _

lemma boxcar4_lip {a : ℝ} (ha : 0 < a) (w1 w2 : ℝ) :
    |boxcar4 a w1 - boxcar4 a w2| ≤ |w1 - w2| / (2 * a ^ 2) := by
  have hnonneg : ∀ u v : ℝ, 0 ≤ u → u ≤ v → boxcar4 a u - boxcar4 a v ≤ (v - u) / (2 * a ^ 2) := by
    have hp1 : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 2 * a →
        boxcar4 a u - boxcar4 a v ≤ (v - u) / (2 * a ^ 2) := fun u v hu huv hv => by
      rw [boxcar4_nonneg_piecewise ha hu, boxcar4_nonneg_piecewise ha (by linarith),
        if_pos (by linarith), if_pos hv]
      set t1 := u / (2 * a); set t2 := v / (2 * a)
      have ht1 : 0 ≤ t1 := div_nonneg hu (by positivity)
      have ht12 : t1 ≤ t2 := div_le_div_of_nonneg_right huv (by positivity)
      have ht2 : t2 ≤ 1 := (div_le_one (by positivity)).mpr hv
      have hsub : (4 - 6 * t1 ^ 2 + 3 * t1 ^ 3) - (4 - 6 * t2 ^ 2 + 3 * t2 ^ 3) =
          (t2 - t1) * (3 * (t1 + t2) * (2 - t1 - t2) + 3 * t1 * t2) := by ring
      have hbound : 3 * (t1 + t2) * (2 - t1 - t2) + 3 * t1 * t2 ≤ 6 := by nlinarith [sq_nonneg (t1 + t2 - 1)]
      calc _ = ((4 - 6 * t1 ^ 2 + 3 * t1 ^ 3) - (4 - 6 * t2 ^ 2 + 3 * t2 ^ 3)) / (12 * a) := by ring
        _ = (t2 - t1) * (3 * (t1 + t2) * (2 - t1 - t2) + 3 * t1 * t2) / (12 * a) := by rw [hsub]
        _ ≤ (t2 - t1) * 6 / (12 * a) := by gcongr
        _ = (v - u) / (4 * a ^ 2) := by simp only [t1, t2]; field_simp; ring
        _ ≤ (v - u) / (2 * a ^ 2) := div_le_div_of_nonneg_left (by linarith) (by positivity) (by nlinarith)
    have hp2 : ∀ u v : ℝ, 2 * a ≤ u → u ≤ v → v ≤ 4 * a →
        boxcar4 a u - boxcar4 a v ≤ (v - u) / (2 * a ^ 2) := fun u v hu huv hv => by
      have hval_u : boxcar4 a u = (4 * a - u) ^ 3 / (6 * (2 * a) ^ 4) := by
        rw [boxcar4_nonneg_piecewise ha (by linarith)]
        by_cases heq : u = 2 * a
        · subst heq; rw [if_pos le_rfl]; field_simp; ring
        · rw [if_neg (by push_neg; exact lt_of_le_of_ne hu (Ne.symm heq)), if_pos (by linarith)]
      have hval_v : boxcar4 a v = (4 * a - v) ^ 3 / (6 * (2 * a) ^ 4) := by
        rw [boxcar4_nonneg_piecewise ha (by linarith)]
        by_cases heq : v = 2 * a
        · subst heq; rw [if_pos le_rfl]; field_simp; ring
        · rw [if_neg (by push_neg; exact lt_of_le_of_ne (by linarith) (Ne.symm heq)), if_pos hv]
      rw [hval_u, hval_v]
      set x := 4 * a - v; set y := 4 * a - u
      have hx0 : 0 ≤ x := by linarith
      have hxy : x ≤ y := by linarith
      have hy2 : y ≤ 2 * a := by linarith
      have hcube : y ^ 3 - x ^ 3 ≤ 3 * y ^ 2 * (y - x) := by nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (sq_nonneg (y - x))]
      have hbd : 3 * y ^ 2 * (y - x) ≤ 3 * (2 * a) ^ 2 * (v - u) := by
        have : y ^ 2 ≤ (2 * a) ^ 2 := by nlinarith
        have : y - x = v - u := by simp [x, y]
        nlinarith
      calc y ^ 3 / (6 * (2 * a) ^ 4) - x ^ 3 / (6 * (2 * a) ^ 4)
          = (y ^ 3 - x ^ 3) / (6 * (2 * a) ^ 4) := (sub_div _ _ _).symm
        _ ≤ (3 * (2 * a) ^ 2 * (v - u)) / (6 * (2 * a) ^ 4) :=
            div_le_div_of_nonneg_right (hcube.trans hbd) (by positivity)
        _ = (v - u) / (8 * a ^ 2) := by field_simp; ring
        _ ≤ (v - u) / (2 * a ^ 2) := div_le_div_of_nonneg_left (by linarith) (by positivity) (by nlinarith)
    intro u v hu huv
    by_cases hv1 : v ≤ 2 * a
    · exact hp1 u v hu huv hv1
    · by_cases hv2 : 4 * a ≤ v
      · rw [boxcar4_eq_zero_of_ge ha hv2]
        by_cases hu2 : 4 * a ≤ u
        · rw [boxcar4_eq_zero_of_ge ha hu2, sub_self]; exact div_nonneg (by linarith) (by positivity)
        · have hsub : boxcar4 a u = boxcar4 a u - boxcar4 a (4 * a) := by
            rw [boxcar4_eq_zero_of_ge ha le_rfl, sub_zero]
          rw [sub_zero, hsub]
          by_cases hu1 : u ≤ 2 * a
          · calc boxcar4 a u - boxcar4 a (4 * a)
                = (boxcar4 a u - boxcar4 a (2 * a)) + (boxcar4 a (2 * a) - boxcar4 a (4 * a)) := by ring
              _ ≤ (2 * a - u) / (2 * a ^ 2) + (4 * a - 2 * a) / (2 * a ^ 2) :=
                  by exact add_le_add (hp1 u (2 * a) hu hu1 le_rfl) (hp2 (2 * a) (4 * a) le_rfl (by linarith) le_rfl)
              _ = (4 * a - u) / (2 * a ^ 2) := by ring
              _ ≤ (v - u) / (2 * a ^ 2) := div_le_div_of_nonneg_right (by linarith) (by positivity)
          · exact (hp2 u (4 * a) (by linarith) (by linarith) le_rfl).trans
              (div_le_div_of_nonneg_right (by linarith) (by positivity))
      · by_cases hu1 : u ≤ 2 * a
        · calc boxcar4 a u - boxcar4 a v
              = (boxcar4 a u - boxcar4 a (2 * a)) + (boxcar4 a (2 * a) - boxcar4 a v) := by ring
            _ ≤ (2 * a - u) / (2 * a ^ 2) + (v - 2 * a) / (2 * a ^ 2) :=
                by exact add_le_add (hp1 u (2 * a) hu hu1 le_rfl) (hp2 (2 * a) v le_rfl (by linarith) (by linarith))
            _ = (v - u) / (2 * a ^ 2) := by ring
        · exact hp2 u v (by linarith) huv (by linarith)
  have h1 := abs_sub_abs_le_abs_sub w1 w2
  have heq : |boxcar4 a w1 - boxcar4 a w2| = |boxcar4 a (|w1|) - boxcar4 a (|w2|)| := by
    have ha1 : boxcar4 a |w1| = boxcar4 a w1 := by
      rcases le_or_gt 0 w1 with h | h <;> [rw [abs_of_nonneg h]; rw [abs_of_neg h, boxcar4_even]]
    have ha2 : boxcar4 a |w2| = boxcar4 a w2 := by
      rcases le_or_gt 0 w2 with h | h <;> [rw [abs_of_nonneg h]; rw [abs_of_neg h, boxcar4_even]]
    rw [ha1, ha2]
  rw [heq]
  rcases le_total |w1| |w2| with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (boxcar4_anti_nonneg ha (abs_nonneg w1) h))]
    refine (hnonneg |w1| |w2| (abs_nonneg w1) h).trans ?_
    exact div_le_div_of_nonneg_right (by linarith [abs_sub_abs_le_abs_sub w2 w1, abs_sub_comm w2 w1]) (by positivity)
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (boxcar4_anti_nonneg ha (abs_nonneg w2) h))]
    exact (hnonneg |w2| |w1| (abs_nonneg w2) h).trans
      (div_le_div_of_nonneg_right (by linarith [abs_sub_abs_le_abs_sub w1 w2]) (by positivity))

set_option maxHeartbeats 1200000 in
lemma boxcar4_integral_exp {a : ℝ} (ha : 0 < a) (z : ℂ) :
    ∫ w : ℝ, ((boxcar4 a w : ℝ) : ℂ) * Complex.exp (z * (w : ℂ)) = (B1 a z) ^ 4 := by
  have hsupp : Function.support (fun w : ℝ => ((boxcar4 a w : ℝ) : ℂ) * Complex.exp (z * (w : ℂ))) ⊆
      Set.Ioc (-4 * a) (4 * a) := fun w hw => by
    simp only [Function.mem_support, mul_ne_zero_iff, Complex.ofReal_ne_zero] at hw
    by_contra hnot
    simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hnot
    rcases hnot with h1 | h2
    · exact hw.1 (boxcar4_eq_zero_of_le ha h1)
    · exact hw.1 (boxcar4_eq_zero_of_ge ha h2.le)
  have hred : ∫ w : ℝ, ((boxcar4 a w : ℝ) : ℂ) * Complex.exp (z * (w : ℂ)) =
      ∫ w in (-4 * a)..(4 * a), ((boxcar4 a w : ℝ) : ℂ) * Complex.exp (z * (w : ℂ)) := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => by
      simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hw
      rcases hw with h1 | h2
      · simp [boxcar4_eq_zero_of_le ha h1]
      · simp [boxcar4_eq_zero_of_ge ha h2.le]).symm
  rw [hred]
  have hp_cont : Continuous (fun w : ℝ => ((posPow 3 w : ℝ) : ℂ)) := by
    have heq : posPow 3 = fun w : ℝ => (max w 0) ^ 3 := by
      ext w; unfold posPow; split_ifs with h
      · rw [max_eq_left h.le]
      · push_neg at h; rw [max_eq_right h]; norm_num
    rw [heq]; fun_prop
  have hi_p : ∀ c : ℝ, IntervalIntegrable (fun w : ℝ =>
      ((posPow 3 (w - c) : ℝ) : ℂ) * Complex.exp (z * (w : ℂ))) volume (-4 * a) (4 * a) := fun c =>
    ((hp_cont.comp (continuous_id.sub continuous_const)).mul (by fun_prop)).intervalIntegrable _ _
  have hsplit_int : ∫ w in (-4 * a)..(4 * a), ((boxcar4 a w : ℝ) : ℂ) * Complex.exp (z * (w : ℂ)) =
      (1 / (6 * (2 * (a : ℂ)) ^ 4)) * (
        (∫ w in (-4 * a)..(4 * a), ((posPow 3 (w - (-4 * a)) : ℝ) : ℂ) * Complex.exp (z * (w : ℂ))) -
        4 * (∫ w in (-4 * a)..(4 * a), ((posPow 3 (w - (-2 * a)) : ℝ) : ℂ) * Complex.exp (z * (w : ℂ))) +
        6 * (∫ w in (-4 * a)..(4 * a), ((posPow 3 (w - 0) : ℝ) : ℂ) * Complex.exp (z * (w : ℂ))) -
        4 * (∫ w in (-4 * a)..(4 * a), ((posPow 3 (w - 2 * a) : ℝ) : ℂ) * Complex.exp (z * (w : ℂ))) +
        (∫ w in (-4 * a)..(4 * a), ((posPow 3 (w - 4 * a) : ℝ) : ℂ) * Complex.exp (z * (w : ℂ)))) := by
    rw [show (fun w : ℝ => ((boxcar4 a w : ℝ) : ℂ) * Complex.exp (z * (w : ℂ))) = fun w =>
        (1 / (6 * (2 * (a : ℂ)) ^ 4)) * (
          ((posPow 3 (w - (-4 * a)) : ℝ) : ℂ) * Complex.exp (z * (w : ℂ)) -
          4 * (((posPow 3 (w - (-2 * a)) : ℝ) : ℂ) * Complex.exp (z * (w : ℂ))) +
          6 * (((posPow 3 (w - 0) : ℝ) : ℂ) * Complex.exp (z * (w : ℂ))) -
          4 * (((posPow 3 (w - 2 * a) : ℝ) : ℂ) * Complex.exp (z * (w : ℂ))) +
          ((posPow 3 (w - 4 * a) : ℝ) : ℂ) * Complex.exp (z * (w : ℂ))) by
      ext w; unfold boxcar4
      simp only [sub_zero]; push_cast; ring]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add ((((hi_p _).sub ((hi_p _).const_mul 4)).add ((hi_p _).const_mul 6)).sub ((hi_p _).const_mul 4)) (hi_p _),
      intervalIntegral.integral_sub (((hi_p _).sub ((hi_p _).const_mul 4)).add ((hi_p _).const_mul 6)) ((hi_p _).const_mul 4),
      intervalIntegral.integral_add ((hi_p _).sub ((hi_p _).const_mul 4)) ((hi_p _).const_mul 6),
      intervalIntegral.integral_sub (hi_p _) ((hi_p _).const_mul 4),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  rw [hsplit_int]
  by_cases hz : z = 0
  · subst hz; rw [B1_zero, one_pow]
    have hpos_int : ∀ c : ℝ, -4 * a ≤ c → c ≤ 4 * a →
        ∫ w in (-4 * a)..(4 * a), ((posPow 3 (w - c) : ℝ) : ℂ) * Complex.exp (0 * (w : ℂ)) =
        (((4 * a - c) ^ 4 / 4 : ℝ) : ℂ) := fun c hcl hcr => by
      simp only [zero_mul, Complex.exp_zero, mul_one]
      have hc_int : Continuous (fun w : ℝ => ((posPow 3 (w - c) : ℝ) : ℂ)) :=
        hp_cont.comp (continuous_id.sub continuous_const)
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hc_int.intervalIntegrable (-4 * a) c) (hc_int.intervalIntegrable c (4 * a))]
      have h0 : ∫ w in (-4 * a)..c, ((posPow 3 (w - c) : ℝ) : ℂ) = 0 := by
        have hz_eq : ∫ w in (-4 * a)..c, ((posPow 3 (w - c) : ℝ) : ℂ) = ∫ _w in (-4 * a)..c, (0 : ℂ) :=
          intervalIntegral.integral_congr fun w hw => by
            rw [Set.uIcc_of_le hcl] at hw; unfold posPow; simp [show ¬(0 < w - c) by linarith [hw.2]]
        rw [hz_eq, intervalIntegral.integral_zero]
      have h1 : ∫ w in c..(4 * a), ((posPow 3 (w - c) : ℝ) : ℂ) = (((4 * a - c) ^ 4 / 4 : ℝ) : ℂ) := by
        have hcongr : ∫ w in c..(4 * a), ((posPow 3 (w - c) : ℝ) : ℂ) =
            ∫ w in c..(4 * a), ((w - c : ℝ) : ℂ) ^ 3 :=
          intervalIntegral.integral_congr fun w hw => by
            rw [Set.uIcc_of_le hcr] at hw; unfold posPow
            by_cases he : w = c
            · subst he; simp
            · rw [ite_eq_left (by linarith [lt_of_le_of_ne hw.1 (Ne.symm he)])]; push_cast; rfl
        rw [hcongr]
        have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := c) (b := 4 * a)
          (f := fun w : ℝ => ((w - c : ℝ) : ℂ) ^ 4 / 4) (f' := fun w : ℝ => ((w - c : ℝ) : ℂ) ^ 3)
          (fun w _ => by
            have hlin : HasDerivAt (fun u : ℝ => ((u - c : ℝ) : ℂ)) 1 w := by
              simpa using (Complex.ofRealCLM.hasDerivAt (x := w)).sub_const (c : ℂ)
            exact ((hlin.pow 4).div_const 4).congr_deriv (by push_cast; ring))
          ((Continuous.pow (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)) 3).intervalIntegrable _ _)
        rw [hd]; simp
      rw [h0, h1, zero_add]
    rw [hpos_int (-4 * a) le_rfl (by linarith), hpos_int (-2 * a) (by linarith) (by linarith),
      hpos_int 0 (by linarith) (by linarith), hpos_int (2 * a) (by linarith) (by linarith),
      hpos_int (4 * a) (by linarith) le_rfl]
    have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    push_cast; field_simp; ring
  · have hpos_int : ∀ c : ℝ, -4 * a ≤ c → c ≤ 4 * a →
        ∫ w in (-4 * a)..(4 * a), ((posPow 3 (w - c) : ℝ) : ℂ) * Complex.exp (z * (w : ℂ)) =
        (((4 * a - c : ℝ) : ℂ) ^ 3 / z - 3 * ((4 * a - c : ℝ) : ℂ) ^ 2 / z ^ 2 +
          6 * ((4 * a - c : ℝ) : ℂ) / z ^ 3 - 6 / z ^ 4) * Complex.exp (z * (4 * a : ℂ)) +
        6 / z ^ 4 * Complex.exp (z * (c : ℂ)) := fun c hcl hcr => by
      have hc_int : Continuous (fun w : ℝ => ((posPow 3 (w - c) : ℝ) : ℂ) * Complex.exp (z * (w : ℂ))) :=
        (hp_cont.comp (continuous_id.sub continuous_const)).mul (by fun_prop)
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hc_int.intervalIntegrable (-4 * a) c) (hc_int.intervalIntegrable c (4 * a))]
      have h0 : ∫ w in (-4 * a)..c, ((posPow 3 (w - c) : ℝ) : ℂ) * Complex.exp (z * (w : ℂ)) = 0 := by
        have hz_eq : ∫ w in (-4 * a)..c, ((posPow 3 (w - c) : ℝ) : ℂ) * Complex.exp (z * (w : ℂ)) =
            ∫ _w in (-4 * a)..c, (0 : ℂ) :=
          intervalIntegral.integral_congr fun w hw => by
            rw [Set.uIcc_of_le hcl] at hw; unfold posPow; simp [show ¬(0 < w - c) by linarith [hw.2]]
        rw [hz_eq, intervalIntegral.integral_zero]
      let F : ℝ → ℂ := fun w =>
        (((w - c : ℝ) : ℂ) ^ 3 / z - 3 * ((w - c : ℝ) : ℂ) ^ 2 / z ^ 2 +
          6 * ((w - c : ℝ) : ℂ) / z ^ 3 - 6 / z ^ 4) * Complex.exp (z * (w : ℂ))
      have h1 : ∫ w in c..(4 * a), ((posPow 3 (w - c) : ℝ) : ℂ) * Complex.exp (z * (w : ℂ)) =
          F (4 * a) - F c := by
        have hcongr : ∫ w in c..(4 * a), ((posPow 3 (w - c) : ℝ) : ℂ) * Complex.exp (z * (w : ℂ)) =
            ∫ w in c..(4 * a), ((w - c : ℝ) : ℂ) ^ 3 * Complex.exp (z * (w : ℂ)) :=
          intervalIntegral.integral_congr fun w hw => by
            rw [Set.uIcc_of_le hcr] at hw; unfold posPow
            by_cases he : w = c
            · subst he; simp
            · rw [ite_eq_left (by linarith [lt_of_le_of_ne hw.1 (Ne.symm he)])]; push_cast; rfl
        rw [hcongr]
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := F) (f' := fun w : ℝ => ((w - c : ℝ) : ℂ) ^ 3 * Complex.exp (z * (w : ℂ)))
          (fun w _ => by
            have hlin : HasDerivAt (fun u : ℝ => ((u - c : ℝ) : ℂ)) 1 w := by
              simpa using (Complex.ofRealCLM.hasDerivAt (x := w)).sub_const (c : ℂ)
            have hpoly : HasDerivAt (fun u : ℝ => ((u - c : ℝ) : ℂ) ^ 3 / z -
                3 * ((u - c : ℝ) : ℂ) ^ 2 / z ^ 2 + 6 * ((u - c : ℝ) : ℂ) / z ^ 3 - 6 / z ^ 4)
                (3 * ((w - c : ℝ) : ℂ) ^ 2 / z - 6 * ((w - c : ℝ) : ℂ) / z ^ 2 + 6 / z ^ 3) w := by
              have d3 := (hlin.pow 3).div_const z
              have d2 := ((hlin.pow 2).const_mul (3 : ℂ)).div_const (z ^ 2)
              have d1 := (hlin.const_mul (6 : ℂ)).div_const (z ^ 3)
              exact (((d3.sub d2).add d1).sub (hasDerivAt_const w _)).congr_deriv (by push_cast; ring)
            have hexp : HasDerivAt (fun u : ℝ => Complex.exp (z * (u : ℂ)))
                (z * Complex.exp (z * (w : ℂ))) w := by
              have hl : HasDerivAt (fun u : ℝ => z * (u : ℂ)) z w := by
                simpa using (Complex.ofRealCLM.hasDerivAt (x := w)).const_mul z
              exact (hl.cexp).congr_deriv (by ring)
            exact (hpoly.mul hexp).congr_deriv (by field_simp; ring))
          ((Continuous.mul (Continuous.pow (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)) 3)
            (by fun_prop)).intervalIntegrable _ _)
      rw [h0, h1, zero_add]; dsimp only [F]; simp
    rw [hpos_int (-4 * a) le_rfl (by linarith), hpos_int (-2 * a) (by linarith) (by linarith),
      hpos_int 0 (by linarith) (by linarith), hpos_int (2 * a) (by linarith) (by linarith),
      hpos_int (4 * a) (by linarith) le_rfl]
    unfold B1; rw [if_neg hz]
    have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    have he1 : Complex.exp (z * (-4 * (a : ℂ))) = Complex.exp (-(a : ℂ) * z) ^ 4 := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have he2 : Complex.exp (z * (-2 * (a : ℂ))) = Complex.exp ((a : ℂ) * z) * Complex.exp (-(a : ℂ) * z) ^ 3 := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
    have he3 : (1 : ℂ) = Complex.exp ((a : ℂ) * z) ^ 2 * Complex.exp (-(a : ℂ) * z) ^ 2 := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
      symm; convert Complex.exp_zero using 2; push_cast; ring
    have he4 : Complex.exp (z * (2 * (a : ℂ))) = Complex.exp ((a : ℂ) * z) ^ 3 * Complex.exp (-(a : ℂ) * z) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
    have he5 : Complex.exp (z * (4 * (a : ℂ))) = Complex.exp ((a : ℂ) * z) ^ 4 := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_zero, Complex.ofReal_ofNat,
      mul_zero, Complex.exp_zero, mul_one]
    rw [he1, he2, he4, he5]
    have hcomb : Complex.exp (-(a : ℂ) * z) ^ 4 - 4 * (Complex.exp ((a : ℂ) * z) * Complex.exp (-(a : ℂ) * z) ^ 3) +
        6 - 4 * (Complex.exp ((a : ℂ) * z) ^ 3 * Complex.exp (-(a : ℂ) * z)) + Complex.exp ((a : ℂ) * z) ^ 4 =
        (Complex.exp ((a : ℂ) * z) - Complex.exp (-(a : ℂ) * z)) ^ 4 := by
      linear_combination 6 * he3
    rw [show (4 * a - (-4 * a) : ℝ) = 8 * a by ring,
        show (4 * a - (-2 * a) : ℝ) = 6 * a by ring,
        show (4 * a - 0 : ℝ) = 4 * a by ring,
        show (4 * a - 2 * a : ℝ) = 2 * a by ring,
        show (4 * a - 4 * a : ℝ) = 0 by ring]
    push_cast
    field_simp [ha0, hz]
    simp only [neg_mul] at hcomb ⊢
    linear_combination 6 * hcomb

end BH04
end

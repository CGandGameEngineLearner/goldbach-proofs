import Mathlib

theorem Conjectures.Goldbach.RoughS0Wall25HolderBoxcarOptimalityCore : (by
  classical
  exact
    (∀ (W : ℝ → ℝ), Continuous W →
      |∫ t in (0 : ℝ)..1, W t * W (1 - t)| ≤ ∫ t in (0 : ℝ)..1, (W t) ^ 2 ∧
      ((∀ t : ℝ, W (1 - t) = W t) →
        (∫ t in (0 : ℝ)..1, W t * W (1 - t)) = ∫ t in (0 : ℝ)..1, (W t) ^ 2)) ∧
    (∀ (S : Finset ℕ) (w f : ℕ → ℝ) (p : ℝ),
      (∀ i ∈ S, 0 ≤ w i) → (∀ i ∈ S, 0 ≤ f i) →
      0 < ∑ i ∈ S, w i → (∑ i ∈ S, w i) ≤ 1 → 1 ≤ p →
      (∑ i ∈ S, w i * f i) ≤ (∑ i ∈ S, w i * (f i) ^ p) ^ (1 / p)) ∧
    (∀ (θ Sg L p : ℝ), 0 < θ → θ ≤ 1 / 2 → 0 < Sg → 0 < L → 1 < p → p ≤ 2 →
      let q : ℝ := p / (p - 1);
      2 ≤ q ∧ L / (2 * Sg) ≤ (1 - θ) * L / Sg ∧
      (L / (2 * Sg)) ^ q ≤ ((1 - θ) * L / Sg) ^ q ∧
      (1 / 4 : ℝ) ≤ (1 - θ) ^ 2)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro W hW
    have hW1 : Continuous (fun t : ℝ => W (1 - t)) := hW.comp (continuous_const.sub continuous_id)
    have hprod_int : IntervalIntegrable (fun t : ℝ => W t * W (1 - t)) MeasureTheory.volume 0 1 :=
      (hW.mul hW1).intervalIntegrable 0 1
    have hsq_int : IntervalIntegrable (fun t : ℝ => (W t) ^ 2) MeasureTheory.volume 0 1 :=
      (hW.pow 2).intervalIntegrable 0 1
    have hsq1_int : IntervalIntegrable (fun t : ℝ => (W (1 - t)) ^ 2) MeasureTheory.volume 0 1 :=
      (hW1.pow 2).intervalIntegrable 0 1
    have hsym_sq : ∫ t in (0 : ℝ)..1, (W (1 - t)) ^ 2 = ∫ t in (0 : ℝ)..1, (W t) ^ 2 := by
      have h := intervalIntegral.integral_comp_sub_left (fun t : ℝ => (W t) ^ 2) (1 : ℝ) (a := 0) (b := 1)
      simpa only [sub_self, sub_zero] using h
    have hadd_sq : ∫ t in (0 : ℝ)..1, ((W t) ^ 2 + (W (1 - t)) ^ 2) =
        2 * ∫ t in (0 : ℝ)..1, (W t) ^ 2 := by
      rw [intervalIntegral.integral_add hsq_int hsq1_int, hsym_sq]
      ring
    have hup : 2 * (∫ t in (0 : ℝ)..1, W t * W (1 - t)) ≤ 2 * ∫ t in (0 : ℝ)..1, (W t) ^ 2 := by
      rw [← intervalIntegral.integral_const_mul, ← hadd_sq]
      apply intervalIntegral.integral_mono_on (by norm_num) (hprod_int.const_mul 2) (hsq_int.add hsq1_int)
      intro t _
      change 2 * (W t * W (1 - t)) ≤ (W t) ^ 2 + (W (1 - t)) ^ 2
      nlinarith [sq_nonneg (W t - W (1 - t))]
    have hlo : -(2 * ∫ t in (0 : ℝ)..1, (W t) ^ 2) ≤ 2 * (∫ t in (0 : ℝ)..1, W t * W (1 - t)) := by
      have hneg : 2 * (∫ t in (0 : ℝ)..1, -(W t * W (1 - t))) ≤ 2 * ∫ t in (0 : ℝ)..1, (W t) ^ 2 := by
        rw [← intervalIntegral.integral_const_mul, ← hadd_sq]
        apply intervalIntegral.integral_mono_on (by norm_num) (hprod_int.neg.const_mul 2) (hsq_int.add hsq1_int)
        intro t _
        change 2 * -(W t * W (1 - t)) ≤ (W t) ^ 2 + (W (1 - t)) ^ 2
        nlinarith [sq_nonneg (W t + W (1 - t))]
      rw [intervalIntegral.integral_neg] at hneg
      linarith
    refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
    intro hsym
    simp_rw [hsym, ← sq]
  · intro S w f p hw hf hμ_pos hμ_le hp
    set μ : ℝ := ∑ i ∈ S, w i
    have hp_pos : 0 < p := by linarith
    have hp_ne : p ≠ 0 := ne_of_gt hp_pos
    have hμ_ne : μ ≠ 0 := ne_of_gt hμ_pos
    have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ p) := convexOn_rpow hp
    have hwt_nn : ∀ i ∈ S, 0 ≤ w i / μ := fun i hi => div_nonneg (hw i hi) (le_of_lt hμ_pos)
    have hwt_sum : ∑ i ∈ S, w i / μ = 1 := by
      rw [← Finset.sum_div]
      exact div_self hμ_ne
    have hjen := hconv.map_sum_le hwt_nn hwt_sum (fun i hi => hf i hi)
    simp only [smul_eq_mul] at hjen
    have hL : (∑ i ∈ S, w i / μ * f i) = (∑ i ∈ S, w i * f i) / μ := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hR : (∑ i ∈ S, w i / μ * (f i) ^ p) = (∑ i ∈ S, w i * (f i) ^ p) / μ := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hL, hR] at hjen
    have hsum_wf_nn : 0 ≤ ∑ i ∈ S, w i * f i :=
      Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi) (hf i hi))
    have hsum_wfp_nn : 0 ≤ ∑ i ∈ S, w i * (f i) ^ p :=
      Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi) (Real.rpow_nonneg (hf i hi) p))
    have hpow_le : (∑ i ∈ S, w i * f i) ^ p ≤ ∑ i ∈ S, w i * (f i) ^ p := by
      rw [Real.div_rpow hsum_wf_nn (le_of_lt hμ_pos) p] at hjen
      have hμp_pos : 0 < μ ^ p := Real.rpow_pos_of_pos hμ_pos p
      have hμp_le : μ ^ p ≤ μ := by
        calc μ ^ p ≤ μ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hμ_pos hμ_le hp
          _ = μ := Real.rpow_one μ
      have hmul := (div_le_div_iff₀ hμp_pos hμ_pos).mp hjen
      have hstep : (∑ i ∈ S, w i * f i) ^ p * μ ≤ (∑ i ∈ S, w i * (f i) ^ p) * μ := by
        calc (∑ i ∈ S, w i * f i) ^ p * μ
            ≤ (∑ i ∈ S, w i * (f i) ^ p) * μ ^ p := hmul
          _ ≤ (∑ i ∈ S, w i * (f i) ^ p) * μ := mul_le_mul_of_nonneg_left hμp_le hsum_wfp_nn
      exact le_of_mul_le_mul_right hstep hμ_pos
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hsum_wf_nn p) hpow_le (by positivity : 0 ≤ 1 / p)
    have hcancel : ((∑ i ∈ S, w i * f i) ^ p) ^ (1 / p) = ∑ i ∈ S, w i * f i := by
      rw [one_div]
      exact Real.rpow_rpow_inv hsum_wf_nn hp_ne
    rwa [hcancel] at hrpow
  · intro θ Sg L p hθ1 hθ2 hSg hL hp1 hp2
    have hq_ge2 : 2 ≤ p / (p - 1) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    have hratio_le : L / (2 * Sg) ≤ (1 - θ) * L / Sg := by
      rw [show L / (2 * Sg) = ((1 / 2 : ℝ) * L) / Sg by ring]
      apply div_le_div_of_nonneg_right _ (le_of_lt hSg)
      nlinarith
    have hpow_le : (L / (2 * Sg)) ^ (p / (p - 1)) ≤ ((1 - θ) * L / Sg) ^ (p / (p - 1)) :=
      Real.rpow_le_rpow (by positivity) hratio_le (by linarith)
    have hsq_ge : (1 / 4 : ℝ) ≤ (1 - θ) ^ 2 := by nlinarith
    exact ⟨hq_ge2, hratio_le, hpow_le, hsq_ge⟩

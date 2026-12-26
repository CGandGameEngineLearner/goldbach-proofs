import Mathlib
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.ZetaMoment2

noncomputable section
namespace BH04
open Complex MeasureTheory Filter Topology Set Finset
open scoped Classical

private lemma norm_zeta_strip_01 {σ t : ℝ} (hσ0 : 1 / 2 ≤ σ) (hσ1 : σ ≤ 3 / 4) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 9 := by
  set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hs1_lb : 1 / 4 ≤ ‖s - 1‖ := by
    have := Complex.abs_re_le_norm (s - 1)
    rw [show (s - 1).re = σ - 1 by simp [s], abs_of_neg (by linarith)] at this; linarith
  have hns : ‖s‖ ≤ 2 := (Complex.norm_le_abs_re_add_abs_im s).trans (by
    simp [s, abs_of_pos (by linarith : 0 < σ), abs_of_nonneg ht0]; linarith)
  have hns1 : ‖s + 1‖ ≤ 3 := (norm_add_le s 1).trans (by rw [norm_one]; linarith)
  have hns2 : ‖s + 2‖ ≤ 4 := (norm_add_le s 2).trans (by rw [Complex.norm_ofNat]; linarith)
  have hq := zeta_poly_bound_quarter (show -1 ≤ s.re by simp [s]; linarith) hs1_lb
  have hprod : ‖s * (s + 1) * (s + 2)‖ ≤ 24 := by
    rw [norm_mul, norm_mul]
    calc ‖s‖ * ‖s + 1‖ * ‖s + 2‖ ≤ 2 * 3 * 4 := by gcongr
      _ = 24 := by norm_num
  linarith

private lemma zeta_L1_dyadic {σ : ℝ} (hσ0 : 1 / 2 ≤ σ) (hσ1 : σ ≤ 3 / 4) (k : ℕ) :
    ∫ t in ((2 : ℝ) ^ k)..((2 : ℝ) ^ (k + 1)),
      ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      4 * 10 ^ 4 * (2 : ℝ) ^ k * Real.sqrt (k + 1 : ℝ) := by
  have hζ_cont : Continuous (fun t : ℝ => riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (differentiableAt_riemannZeta (fun h => by have := congrArg Complex.re h; simp at this; linarith)).continuousAt.comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
  set U : ℝ := (2 : ℝ) ^ k
  have hU1 : 1 ≤ U := one_le_pow₀ (by norm_num)
  have hU_pos : 0 < U := by linarith
  have h2U : (2 : ℝ) ^ (k + 1) = 2 * U := by dsimp only [U]; ring
  rw [h2U]
  let f : ℝ → ℝ := fun t => ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖
  let avg : ℝ := (∫ t in U..(2 * U), f t) / U
  have hnn : 0 ≤ ∫ t in U..(2 * U), (f t - avg) ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
  have hf1 : IntervalIntegrable f volume U (2 * U) := hζ_cont.norm.intervalIntegrable _ _
  have hf2 : IntervalIntegrable (fun t => f t ^ 2) volume U (2 * U) := (hζ_cont.norm.pow 2).intervalIntegrable _ _
  have hexp : ∫ t in U..(2 * U), (f t - avg) ^ 2 =
      (∫ t in U..(2 * U), f t ^ 2) - 2 * avg * (∫ t in U..(2 * U), f t) + avg ^ 2 * U := by
    have hrew : (fun t => (f t - avg) ^ 2) = fun t => (f t ^ 2 - 2 * avg * f t) + avg ^ 2 := by ext t; ring
    rw [hrew, intervalIntegral.integral_add (hf2.sub (hf1.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub hf2 (hf1.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hexp] at hnn
  have hmul := mul_le_mul_of_nonneg_left hnn hU_pos.le
  dsimp only [avg] at hmul
  field_simp [hU_pos.ne'] at hmul
  have hcs : (∫ t in U..(2 * U), f t) ^ 2 ≤ U * ∫ t in U..(2 * U), f t ^ 2 := by
    have heq2 : U * 2 = 2 * U := by ring
    rw [heq2] at hmul; linarith
  have hzm := zeta_second_moment_dyadic hσ0 hσ1 hU1
  have hlog_eq : Real.log (2 * U) ≤ (k + 1 : ℝ) := by
    rw [← h2U, Real.log_pow]; push_cast; nlinarith [Real.log_two_lt_d9]
  have hsq : (∫ t in U..(2 * U), f t) ^ 2 ≤ (4 * 10 ^ 4 * U * Real.sqrt (k + 1 : ℝ)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    calc _ ≤ U * (10 ^ 9 * U * Real.log (2 * U)) := hcs.trans (mul_le_mul_of_nonneg_left hzm hU_pos.le)
      _ ≤ U * (10 ^ 9 * U * (k + 1 : ℝ)) := by gcongr
      _ ≤ (4 * 10 ^ 4) ^ 2 * U ^ 2 * (k + 1 : ℝ) := by nlinarith [sq_nonneg U]
  exact le_of_sq_le_sq hsq (by positivity)

private lemma zeta_even_integrable_and_bound {g : ℝ → ℝ} {B : ℝ}
    (hg_nn : ∀ t, 0 ≤ g t) (hg_cont : Continuous g) (hg_even : ∀ t, g (-t) = g t)
    (_hB_nn : 0 ≤ B)
    (hpos : ∀ N : ℕ, ∫ t in (0 : ℝ)..((2 : ℝ) ^ N), g t ≤ B) :
    Integrable g volume ∧ ∫ t : ℝ, g t ≤ 2 * B := by
  have htend : Tendsto (fun N : ℕ => (2 : ℝ) ^ N) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  have hIOI_int : IntegrableOn g (Set.Ioi 0) volume :=
    integrableOn_Ioi_of_intervalIntegral_norm_bounded B 0 (fun _ => hg_cont.integrableOn_Ioc) htend
      (Filter.Eventually.of_forall fun N => by
        rw [show ∫ t in (0 : ℝ)..((2 : ℝ) ^ N), ‖g t‖ = ∫ t in (0 : ℝ)..((2 : ℝ) ^ N), g t from
          intervalIntegral.integral_congr fun t _ => Real.norm_of_nonneg (hg_nn t)]
        exact hpos N)
  have hIoi_le : ∫ t in Set.Ioi (0 : ℝ), g t ≤ B :=
    le_of_tendsto (MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hIOI_int htend) (Filter.Eventually.of_forall hpos)
  have hIic_int : IntegrableOn g (Set.Iic 0) volume := by
    have h1 := hIOI_int.comp_neg
    have hset : (fun x : ℝ => -x) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by ext x; simp
    have h2 : IntegrableOn g (Set.Iio (0 : ℝ)) volume := by
      rw [← hset]; exact h1.congr_fun (fun t _ => hg_even t) (measurable_neg measurableSet_Ioi)
    exact h2.congr_set_ae Iio_ae_eq_Iic.symm
  have htot_int : Integrable g volume := by
    rw [← MeasureTheory.integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    exact hIic_int.union hIOI_int
  have htot_eq : ∫ t : ℝ, g t = 2 * ∫ t in Set.Ioi (0 : ℝ), g t := by
    have hsp := MeasureTheory.setIntegral_union (s := Set.Iic (0 : ℝ)) (t := Set.Ioi (0 : ℝ))
      (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hIic_int hIOI_int
    rw [Set.Iic_union_Ioi, MeasureTheory.setIntegral_univ] at hsp
    have hneg_val : ∫ t in Set.Iic (0 : ℝ), g t = ∫ t in Set.Ioi (0 : ℝ), g t := by
      simpa [hg_even] using (integral_comp_neg_Ioi (0 : ℝ) g).symm
    rw [hneg_val] at hsp; linarith
  exact ⟨htot_int, by rw [htot_eq]; linarith⟩

private lemma geom_quarter_le (N : ℕ) : ∑ j ∈ Finset.range N, (1 / 4 : ℝ) ^ j ≤ 4 / 3 := by
  rw [geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
  have : ((1 / 4 : ℝ) ^ N - 1) / (1 / 4 - 1) = (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ N) := by ring
  rw [this]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) N]

private lemma one_add_nat_le_two_pow (j : ℕ) : (1 + j : ℝ) ≤ (2 : ℝ) ^ j := by
  induction j with
  | zero => simp
  | succ m ih => push_cast [pow_succ] at ih ⊢; have : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num); linarith

lemma boxcar4_zeta_L1_int_bound {σ Δ0 : ℝ} (hσ0 : 1 / 2 ≤ σ) (hσ1 : σ ≤ 3 / 4)
    (hΔ0 : 0 < Δ0) (hΔ1 : Δ0 ≤ 1 / 4) :
    Integrable (fun t : ℝ => ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ / (1 + Δ0 * |t|) ^ 4) volume ∧
    ∫ t : ℝ, ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ / (1 + Δ0 * |t|) ^ 4 ≤
      2 * 10 ^ 6 * Δ0⁻¹ * Real.sqrt (Real.log (2 + Δ0⁻¹)) := by
  let g : ℝ → ℝ := fun t => ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ / (1 + Δ0 * |t|) ^ 4
  have hg_nn : ∀ t, 0 ≤ g t := fun t => div_nonneg (norm_nonneg _) (by positivity)
  have hζ_cont : Continuous (fun t : ℝ => riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (differentiableAt_riemannZeta (fun h => by have := congrArg Complex.re h; simp at this; linarith)).continuousAt.comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
  have hg_cont : Continuous g :=
    hζ_cont.norm.div ((continuous_const.add (continuous_const.mul continuous_abs)).pow 4)
      fun t => pow_ne_zero 4 (by positivity)
  have hg_even : ∀ t, g (-t) = g t := fun t => by
    dsimp only [g]; rw [abs_neg]
    congr 1
    have hconj : (starRingEnd ℂ) ((σ : ℂ) + (t : ℂ) * Complex.I) = (σ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I := by
      simp [Complex.conj_ofReal]
    rw [← hconj, riemannZeta_conj, Complex.norm_conj]
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (2 + Δ0⁻¹) := by
    have h4 : (4 : ℝ) ≤ Δ0⁻¹ := by rw [le_inv_comm₀ (by norm_num) hΔ0]; linarith
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h01 : ∫ t in (0 : ℝ)..1, g t ≤ 9 := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (f := g) (C := 9) fun t ht => by
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      rw [Real.norm_of_nonneg (hg_nn t)]
      exact (div_le_self (norm_nonneg _) (one_le_pow₀ (by linarith [mul_nonneg hΔ0.le (abs_nonneg t)]))).trans
        (norm_zeta_strip_01 hσ0 hσ1 ht.1.le ht.2)
    rw [Real.norm_of_nonneg (intervalIntegral.integral_nonneg (by norm_num) fun t _ => hg_nn t),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 - 0)] at h1; linarith
  have hexK : ∃ n : ℕ, 1 ≤ Δ0 * (2 : ℝ) ^ n := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt Δ0⁻¹ (by norm_num : (1 : ℝ) < 2)
    exact ⟨n, by have := mul_lt_mul_of_pos_left hn hΔ0; rw [mul_inv_cancel₀ hΔ0.ne'] at this; exact this.le⟩
  let K : ℕ := Nat.find hexK
  have hK1 : 1 ≤ Δ0 * (2 : ℝ) ^ K := Nat.find_spec hexK
  have hK2 : Δ0 * (2 : ℝ) ^ K < 2 := by
    rcases eq_or_ne K 0 with h0 | hne
    · rw [h0, pow_zero, mul_one]; linarith
    · have hprev := Nat.find_min hexK (m := K - 1) (by omega); push Not at hprev
      have hpow : (2 : ℝ) ^ K = 2 * (2 : ℝ) ^ (K - 1) := by
        conv_lhs => rw [show K = (K - 1) + 1 by omega, pow_succ]
        ring
      rw [hpow]; linarith
  have hK_log : Real.sqrt (K + 1 : ℝ) ≤ 2 * Real.sqrt (Real.log (2 + Δ0⁻¹)) := by
    have h2K : (2 : ℝ) ^ K ≤ 2 * Δ0⁻¹ := by
      have := mul_lt_mul_of_pos_left hK2 (inv_pos.mpr hΔ0)
      rw [← mul_assoc, inv_mul_cancel₀ hΔ0.ne', one_mul] at this; linarith
    have hl : (K : ℝ) * Real.log 2 ≤ Real.log 2 + Real.log (2 + Δ0⁻¹) := by
      have h1 : (K : ℝ) * Real.log 2 ≤ Real.log (2 * Δ0⁻¹) := by
        rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h2K
      rw [Real.log_mul (by norm_num) (by positivity)] at h1
      linarith [Real.log_le_log (inv_pos.mpr hΔ0) (by linarith : Δ0⁻¹ ≤ 2 + Δ0⁻¹)]
    have hsq : (K + 1 : ℝ) ≤ 4 * Real.log (2 + Δ0⁻¹) := by nlinarith
    have := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num] at this
  have hpos := zeta_even_integrable_and_bound hg_nn hg_cont hg_even (B := 10 ^ 6 * Δ0⁻¹ * Real.sqrt (Real.log (2 + Δ0⁻¹))) (by positivity) fun N => by
    have hsplit : ∫ t in (0 : ℝ)..((2 : ℝ) ^ N), g t =
        (∫ t in (0 : ℝ)..1, g t) + ∑ k ∈ Finset.range N, ∫ t in ((2 : ℝ) ^ k)..((2 : ℝ) ^ (k + 1)), g t := by
      induction N with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ← add_assoc, ← ih]
        exact (intervalIntegral.integral_add_adjacent_intervals (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)).symm
    have hdy : ∀ k : ℕ, ∫ t in ((2 : ℝ) ^ k)..((2 : ℝ) ^ (k + 1)), g t ≤
        4 * 10 ^ 4 * ((2 : ℝ) ^ k * Real.sqrt (k + 1 : ℝ) / (1 + Δ0 * (2 : ℝ) ^ k) ^ 4) := fun k => by
      have hpt : ∫ t in ((2 : ℝ) ^ k)..((2 : ℝ) ^ (k + 1)), g t ≤
          (1 / (1 + Δ0 * (2 : ℝ) ^ k) ^ 4) * ∫ t in ((2 : ℝ) ^ k)..((2 : ℝ) ^ (k + 1)), ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on (by rw [pow_succ]; linarith [pow_pos (by norm_num : (0:ℝ) < 2) k])
          (hg_cont.intervalIntegrable _ _) ((hζ_cont.norm.const_mul _).intervalIntegrable _ _) fun t ht => ?_
        dsimp only [g]; rw [one_div_mul_eq_div]
        exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
          (pow_le_pow_left₀ (by positivity) (by rw [abs_of_pos (lt_of_lt_of_le (by positivity) ht.1)]; nlinarith [ht.1]) 4)
      exact (hpt.trans (mul_le_mul_of_nonneg_left (zeta_L1_dyadic hσ0 hσ1 k) (by positivity))).trans_eq (by ring)
    have hlow : ∑ k ∈ (Finset.range N).filter (· ≤ K), (2 : ℝ) ^ k * Real.sqrt (k + 1 : ℝ) / (1 + Δ0 * (2 : ℝ) ^ k) ^ 4 ≤
        4 * Δ0⁻¹ * Real.sqrt (K + 1 : ℝ) := by
      have h1 : ∀ k ∈ (Finset.range N).filter (· ≤ K),
          (2 : ℝ) ^ k * Real.sqrt (k + 1 : ℝ) / (1 + Δ0 * (2 : ℝ) ^ k) ^ 4 ≤
          (2 : ℝ) ^ k * Real.sqrt (K + 1 : ℝ) := fun k hk =>
        (div_le_self (by positivity) (one_le_pow₀ (by linarith [mul_nonneg hΔ0.le (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) k)]))).trans
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast Nat.succ_le_succ (Finset.mem_filter.mp hk).2)) (by positivity))
      have hs : ∑ k ∈ (Finset.range N).filter (· ≤ K), (2 : ℝ) ^ k ≤ 2 * (2 : ℝ) ^ K := by
        calc _ ≤ ∑ k ∈ Finset.range (K + 1), (2 : ℝ) ^ k :=
              Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hk).2; omega)) fun _ _ _ => by positivity
          _ = (2 : ℝ) ^ (K + 1) - 1 := by rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]; ring
          _ ≤ 2 * (2 : ℝ) ^ K := by rw [pow_succ]; linarith
      have h2K : (2 : ℝ) ^ K ≤ 2 * Δ0⁻¹ := by
        have := mul_lt_mul_of_pos_left hK2 (inv_pos.mpr hΔ0)
        rw [← mul_assoc, inv_mul_cancel₀ hΔ0.ne', one_mul] at this; linarith
      calc _ ≤ ∑ k ∈ (Finset.range N).filter (· ≤ K), (2 : ℝ) ^ k * Real.sqrt (K + 1 : ℝ) := Finset.sum_le_sum h1
        _ = (∑ k ∈ (Finset.range N).filter (· ≤ K), (2 : ℝ) ^ k) * Real.sqrt (K + 1 : ℝ) := (Finset.sum_mul _ _ _).symm
        _ ≤ (4 * Δ0⁻¹) * Real.sqrt (K + 1 : ℝ) := mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
        _ = _ := by ring
    have hhigh : ∑ k ∈ (Finset.range N).filter (K < ·), (2 : ℝ) ^ k * Real.sqrt (k + 1 : ℝ) / (1 + Δ0 * (2 : ℝ) ^ k) ^ 4 ≤
        Δ0⁻¹ * Real.sqrt (K + 1 : ℝ) := by
      have hterm : ∀ k ∈ (Finset.range N).filter (K < ·),
          (2 : ℝ) ^ k * Real.sqrt (k + 1 : ℝ) / (1 + Δ0 * (2 : ℝ) ^ k) ^ 4 ≤
          Δ0⁻¹ * Real.sqrt (K + 1 : ℝ) * (1 / 4 : ℝ) ^ (k - K) := fun k hk => by
        set j : ℕ := k - K
        have hkeq : k = K + j := by have := (Finset.mem_filter.mp hk).2; omega
        have hdj : (2 : ℝ) ^ j ≤ Δ0 * (2 : ℝ) ^ k := by rw [hkeq, pow_add]; nlinarith [pow_pos (by norm_num : (0:ℝ) < 2) j]
        have hsq : (k + 1 : ℝ) ≤ (K + 1 : ℝ) * ((2 : ℝ) ^ j) ^ 2 := by
          have hk1 : (k + 1 : ℝ) ≤ (K + 1 : ℝ) * (1 + j : ℝ) := by rw [hkeq]; push_cast; nlinarith
          calc (k + 1 : ℝ) ≤ (K + 1 : ℝ) * (1 + j : ℝ) := hk1
            _ ≤ (K + 1 : ℝ) * (2 : ℝ) ^ j := mul_le_mul_of_nonneg_left (one_add_nat_le_two_pow j) (by positivity)
            _ ≤ (K + 1 : ℝ) * ((2 : ℝ) ^ j) ^ 2 := by gcongr; exact le_self_pow₀ (one_le_pow₀ (by norm_num)) (by norm_num)
        have hsqrt : Real.sqrt (k + 1 : ℝ) ≤ Real.sqrt (K + 1 : ℝ) * (2 : ℝ) ^ j :=
          (Real.sqrt_le_sqrt hsq).trans_eq (by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)])
        calc _ ≤ (2 : ℝ) ^ k * Real.sqrt (k + 1 : ℝ) / (Δ0 * (2 : ℝ) ^ k) ^ 4 :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 4)
          _ = Δ0⁻¹ * Real.sqrt (k + 1 : ℝ) / (Δ0 * (2 : ℝ) ^ k) ^ 3 := by
              field_simp [hΔ0.ne', (pow_pos (by norm_num : (0:ℝ) < 2) k).ne']
          _ ≤ Δ0⁻¹ * (Real.sqrt (K + 1 : ℝ) * (2 : ℝ) ^ j) / ((2 : ℝ) ^ j) ^ 3 :=
              div_le_div₀ (by positivity) (by gcongr) (by positivity) (pow_le_pow_left₀ (by positivity) hdj 3)
          _ = Δ0⁻¹ * Real.sqrt (K + 1 : ℝ) * (1 / 4 : ℝ) ^ j := by
              have h4 : (1 / 4 : ℝ) ^ j = (((2 : ℝ) ^ j) ^ 2)⁻¹ := by
                rw [one_div, inv_pow, ← pow_mul, mul_comm j 2, pow_mul]; norm_num
              rw [h4]; field_simp [(pow_pos (by norm_num : (0:ℝ) < 2) j).ne']
      calc _ ≤ Δ0⁻¹ * Real.sqrt (K + 1 : ℝ) * ∑ k ∈ (Finset.range N).filter (K < ·), (1 / 4 : ℝ) ^ (k - K) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
        _ ≤ Δ0⁻¹ * Real.sqrt (K + 1 : ℝ) * ∑ j ∈ Finset.range N, (1 / 4 : ℝ) ^ (j + 1) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have himg : ∑ k ∈ (Finset.range N).filter (K < ·), (1 / 4 : ℝ) ^ (k - K) =
                ∑ j ∈ ((Finset.range N).filter (K < ·)).image (fun k => k - K - 1), (1 / 4 : ℝ) ^ (j + 1) := by
              rw [Finset.sum_image fun a ha b hb h => by
                have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega]
              exact Finset.sum_congr rfl fun k hk => by have := (Finset.mem_filter.mp hk).2; congr 1; omega
            rw [himg]
            exact Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => by
              rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
              have ⟨hk1, hk2⟩ := Finset.mem_filter.mp hk; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hk1; omega))
              fun _ _ _ => by positivity
        _ ≤ Δ0⁻¹ * Real.sqrt (K + 1 : ℝ) * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hle : ∑ j ∈ Finset.range N, (1 / 4 : ℝ) ^ (j + 1) = (1 / 4 : ℝ) * ∑ j ∈ Finset.range N, (1 / 4 : ℝ) ^ j := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
            linarith [geom_quarter_le N]
        _ = _ := mul_one _
    have hsum_sp := Finset.sum_filter_add_sum_filter_not (s := Finset.range N) (p := (· ≤ K))
      (f := fun k => (2 : ℝ) ^ k * Real.sqrt (k + 1 : ℝ) / (1 + Δ0 * (2 : ℝ) ^ k) ^ 4)
    simp only [not_le] at hsum_sp
    have hsum_bd : ∑ k ∈ Finset.range N, ∫ t in ((2 : ℝ) ^ k)..((2 : ℝ) ^ (k + 1)), g t ≤
        2 * 10 ^ 5 * Δ0⁻¹ * Real.sqrt (K + 1 : ℝ) := by
      refine (Finset.sum_le_sum fun k _ => hdy k).trans ?_
      rw [← Finset.mul_sum]; linarith
    have h4inv : (4 : ℝ) ≤ Δ0⁻¹ := by rw [le_inv_comm₀ (by norm_num) hΔ0]; linarith
    have hsq1 : (1 : ℝ) ≤ Real.sqrt (Real.log (2 + Δ0⁻¹)) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hlog_ge1
    have hprod1 : 4 ≤ Δ0⁻¹ * Real.sqrt (Real.log (2 + Δ0⁻¹)) := by nlinarith
    have hK_mul := mul_le_mul_of_nonneg_left hK_log (show 0 ≤ 2 * 10 ^ 5 * Δ0⁻¹ by positivity)
    rw [hsplit]; linarith
  exact ⟨hpos.1, hpos.2.trans_eq (by ring)⟩

lemma step2_zeta_L1_int_bound {σ Δ0 : ℝ} (hσ0 : 1 / 2 ≤ σ) (hσ1 : σ ≤ 3 / 4)
    (hΔ0 : 0 < Δ0) (hΔ1 : Δ0 ≤ 1 / 4) :
    Integrable (fun t : ℝ => ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ / ((1 + Δ0 * |t|) ^ 2 * (1 + |t|))) volume ∧
    ∫ t : ℝ, ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ / ((1 + Δ0 * |t|) ^ 2 * (1 + |t|)) ≤
      2 * 10 ^ 6 * (Real.log (2 + Δ0⁻¹)) ^ 2 := by
  let g : ℝ → ℝ := fun t => ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ / ((1 + Δ0 * |t|) ^ 2 * (1 + |t|))
  have hg_nn : ∀ t, 0 ≤ g t := fun t => div_nonneg (norm_nonneg _) (by positivity)
  have hζ_cont : Continuous (fun t : ℝ => riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (differentiableAt_riemannZeta (fun h => by have := congrArg Complex.re h; simp at this; linarith)).continuousAt.comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
  have hg_cont : Continuous g :=
    hζ_cont.norm.div (((continuous_const.add (continuous_const.mul continuous_abs)).pow 2).mul (continuous_const.add continuous_abs))
      fun t => mul_ne_zero (pow_ne_zero 2 (by positivity)) (by linarith [abs_nonneg t])
  have hg_even : ∀ t, g (-t) = g t := fun t => by
    dsimp only [g]; rw [abs_neg]
    congr 1
    have hconj : (starRingEnd ℂ) ((σ : ℂ) + (t : ℂ) * Complex.I) = (σ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I := by
      simp [Complex.conj_ofReal]
    rw [← hconj, riemannZeta_conj, Complex.norm_conj]
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (2 + Δ0⁻¹) := by
    have h4 : (4 : ℝ) ≤ Δ0⁻¹ := by rw [le_inv_comm₀ (by norm_num) hΔ0]; linarith
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h01 : ∫ t in (0 : ℝ)..1, g t ≤ 9 := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (f := g) (C := 9) fun t ht => by
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      rw [Real.norm_of_nonneg (hg_nn t)]
      have hden : 1 ≤ (1 + Δ0 * |t|) ^ 2 * (1 + |t|) :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith [mul_nonneg hΔ0.le (abs_nonneg t)])) (by linarith [abs_nonneg t])
      exact (div_le_self (norm_nonneg _) hden).trans (norm_zeta_strip_01 hσ0 hσ1 ht.1.le ht.2)
    rw [Real.norm_of_nonneg (intervalIntegral.integral_nonneg (by norm_num) fun t _ => hg_nn t),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 - 0)] at h1; linarith
  have hexK : ∃ n : ℕ, 1 ≤ Δ0 * (2 : ℝ) ^ n := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt Δ0⁻¹ (by norm_num : (1 : ℝ) < 2)
    exact ⟨n, by have := mul_lt_mul_of_pos_left hn hΔ0; rw [mul_inv_cancel₀ hΔ0.ne'] at this; exact this.le⟩
  let K : ℕ := Nat.find hexK
  have hK1 : 1 ≤ Δ0 * (2 : ℝ) ^ K := Nat.find_spec hexK
  have hK2 : Δ0 * (2 : ℝ) ^ K < 2 := by
    rcases eq_or_ne K 0 with h0 | hne
    · rw [h0, pow_zero, mul_one]; linarith
    · have hprev := Nat.find_min hexK (m := K - 1) (by omega); push Not at hprev
      have hpow : (2 : ℝ) ^ K = 2 * (2 : ℝ) ^ (K - 1) := by
        conv_lhs => rw [show K = (K - 1) + 1 by omega, pow_succ]
        ring
      rw [hpow]; linarith
  have hK_le : (K + 1 : ℝ) ≤ 2.8 * Real.log (2 + Δ0⁻¹) := by
    have hlog6 : (1.5 : ℝ) ≤ Real.log (2 + Δ0⁻¹) := by
      have h4 : (4 : ℝ) ≤ Δ0⁻¹ := by
        rw [le_inv_comm₀ (by norm_num) hΔ0]; norm_num; exact hΔ1
      have h6 : Real.exp 3 ≤ (2 + Δ0⁻¹) ^ 2 := by
        calc Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
          _ ≤ 3 ^ 3 := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) 3
          _ ≤ 6 ^ 2 := by norm_num
          _ ≤ (2 + Δ0⁻¹) ^ 2 := by nlinarith
      have hl6 := Real.log_le_log (Real.exp_pos 3) h6
      rw [Real.log_exp, Real.log_pow, Nat.cast_ofNat] at hl6; linarith
    have h2K : (2 : ℝ) ^ K ≤ 2 * Δ0⁻¹ := by
      have := mul_lt_mul_of_pos_left hK2 (inv_pos.mpr hΔ0)
      rw [← mul_assoc, inv_mul_cancel₀ hΔ0.ne', one_mul] at this; linarith
    have hl : (K : ℝ) * Real.log 2 ≤ Real.log 2 + Real.log (2 + Δ0⁻¹) := by
      have h1 : (K : ℝ) * Real.log 2 ≤ Real.log (2 * Δ0⁻¹) := by
        rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h2K
      rw [Real.log_mul (by norm_num) (by positivity)] at h1
      linarith [Real.log_le_log (inv_pos.mpr hΔ0) (by linarith : Δ0⁻¹ ≤ 2 + Δ0⁻¹)]
    nlinarith
  have hpos := zeta_even_integrable_and_bound hg_nn hg_cont hg_even (B := 10 ^ 6 * (Real.log (2 + Δ0⁻¹)) ^ 2) (by positivity) fun N => by
    have hsplit : ∫ t in (0 : ℝ)..((2 : ℝ) ^ N), g t =
        (∫ t in (0 : ℝ)..1, g t) + ∑ k ∈ Finset.range N, ∫ t in ((2 : ℝ) ^ k)..((2 : ℝ) ^ (k + 1)), g t := by
      induction N with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ← add_assoc, ← ih]
        exact (intervalIntegral.integral_add_adjacent_intervals (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)).symm
    have hdy : ∀ k : ℕ, ∫ t in ((2 : ℝ) ^ k)..((2 : ℝ) ^ (k + 1)), g t ≤
        4 * 10 ^ 4 * (Real.sqrt (k + 1 : ℝ) / (1 + Δ0 * (2 : ℝ) ^ k) ^ 2) := fun k => by
      have hpt : ∫ t in ((2 : ℝ) ^ k)..((2 : ℝ) ^ (k + 1)), g t ≤
          (1 / ((1 + Δ0 * (2 : ℝ) ^ k) ^ 2 * (2 : ℝ) ^ k)) * ∫ t in ((2 : ℝ) ^ k)..((2 : ℝ) ^ (k + 1)), ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on (by rw [pow_succ]; linarith [pow_pos (by norm_num : (0:ℝ) < 2) k])
          (hg_cont.intervalIntegrable _ _) ((hζ_cont.norm.const_mul _).intervalIntegrable _ _) fun t ht => ?_
        dsimp only [g]; rw [one_div_mul_eq_div]
        refine div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) ?_
        rw [abs_of_pos (lt_of_lt_of_le (by positivity) ht.1)]
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by nlinarith [ht.1]) 2) (by linarith [ht.1]) (by positivity) (by positivity)
      exact (hpt.trans (mul_le_mul_of_nonneg_left (zeta_L1_dyadic hσ0 hσ1 k) (by positivity))).trans_eq
        (by field_simp [(pow_pos (by norm_num : (0:ℝ) < 2) k).ne'])
    have hlow : ∑ k ∈ (Finset.range N).filter (· ≤ K), Real.sqrt (k + 1 : ℝ) / (1 + Δ0 * (2 : ℝ) ^ k) ^ 2 ≤
        (K + 1 : ℝ) ^ 2 := by
      have h1 : ∀ k ∈ (Finset.range N).filter (· ≤ K),
          Real.sqrt (k + 1 : ℝ) / (1 + Δ0 * (2 : ℝ) ^ k) ^ 2 ≤ (K + 1 : ℝ) := fun k hk => by
        have hsq : Real.sqrt (k + 1 : ℝ) ≤ (K + 1 : ℝ) := by
          have hkK : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hk).2
          have h1 : Real.sqrt (k + 1 : ℝ) ≤ Real.sqrt (K + 1 : ℝ) := Real.sqrt_le_sqrt (by linarith)
          have h2 : Real.sqrt (K + 1 : ℝ) ≤ K + 1 := by
            nlinarith [Real.sqrt_nonneg (K + 1 : ℝ), Real.sq_sqrt (show (0:ℝ) ≤ K + 1 by positivity)]
          exact h1.trans h2
        exact (div_le_self (Real.sqrt_nonneg _) (one_le_pow₀ (by linarith [mul_nonneg hΔ0.le (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) k)]))).trans hsq
      calc _ ≤ ∑ _k ∈ (Finset.range N).filter (· ≤ K), (K + 1 : ℝ) := Finset.sum_le_sum h1
        _ = (((Finset.range N).filter (· ≤ K)).card : ℝ) * (K + 1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (K + 1 : ℝ) * (K + 1 : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hc : ((Finset.range N).filter (· ≤ K)).card ≤ (Finset.range (K + 1)).card :=
              Finset.card_le_card fun k hk => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hk).2; omega)
            rw [Finset.card_range] at hc; exact_mod_cast hc
        _ = (K + 1 : ℝ) ^ 2 := by ring
    have hhigh : ∑ k ∈ (Finset.range N).filter (K < ·), Real.sqrt (k + 1 : ℝ) / (1 + Δ0 * (2 : ℝ) ^ k) ^ 2 ≤
        Real.sqrt (K + 1 : ℝ) * (4 / 3) := by
      have hterm : ∀ k ∈ (Finset.range N).filter (K < ·),
          Real.sqrt (k + 1 : ℝ) / (1 + Δ0 * (2 : ℝ) ^ k) ^ 2 ≤
          Real.sqrt (K + 1 : ℝ) * (1 / 2 : ℝ) ^ (k - K) := fun k hk => by
        set j : ℕ := k - K
        have hkeq : k = K + j := by have := (Finset.mem_filter.mp hk).2; omega
        have hdj : (2 : ℝ) ^ j ≤ Δ0 * (2 : ℝ) ^ k := by rw [hkeq, pow_add]; nlinarith [pow_pos (by norm_num : (0:ℝ) < 2) j]
        have hsq : (k + 1 : ℝ) ≤ (K + 1 : ℝ) * ((2 : ℝ) ^ j) ^ 2 := by
          have hk1 : (k + 1 : ℝ) ≤ (K + 1 : ℝ) * (1 + j : ℝ) := by rw [hkeq]; push_cast; nlinarith
          calc (k + 1 : ℝ) ≤ (K + 1 : ℝ) * (1 + j : ℝ) := hk1
            _ ≤ (K + 1 : ℝ) * (2 : ℝ) ^ j := mul_le_mul_of_nonneg_left (one_add_nat_le_two_pow j) (by positivity)
            _ ≤ (K + 1 : ℝ) * ((2 : ℝ) ^ j) ^ 2 := by gcongr; exact le_self_pow₀ (one_le_pow₀ (by norm_num)) (by norm_num)
        have hsqrt : Real.sqrt (k + 1 : ℝ) ≤ Real.sqrt (K + 1 : ℝ) * (2 : ℝ) ^ j :=
          (Real.sqrt_le_sqrt hsq).trans_eq (by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)])
        calc _ ≤ Real.sqrt (k + 1 : ℝ) / (Δ0 * (2 : ℝ) ^ k) ^ 2 :=
              div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 2)
          _ ≤ Real.sqrt (K + 1 : ℝ) * (2 : ℝ) ^ j / ((2 : ℝ) ^ j) ^ 2 :=
              div_le_div₀ (by positivity) (by gcongr) (by positivity) (pow_le_pow_left₀ (by positivity) hdj 2)
          _ = Real.sqrt (K + 1 : ℝ) * (1 / 2 : ℝ) ^ j := by
              rw [one_div, inv_pow]; field_simp [(pow_pos (by norm_num : (0:ℝ) < 2) j).ne']
      calc _ ≤ Real.sqrt (K + 1 : ℝ) * ∑ k ∈ (Finset.range N).filter (K < ·), (1 / 2 : ℝ) ^ (k - K) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
        _ ≤ Real.sqrt (K + 1 : ℝ) * ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ (j + 1) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
            have himg : ∑ k ∈ (Finset.range N).filter (K < ·), (1 / 2 : ℝ) ^ (k - K) =
                ∑ j ∈ ((Finset.range N).filter (K < ·)).image (fun k => k - K - 1), (1 / 2 : ℝ) ^ (j + 1) := by
              rw [Finset.sum_image fun a ha b hb h => by
                have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega]
              exact Finset.sum_congr rfl fun k hk => by have := (Finset.mem_filter.mp hk).2; congr 1; omega
            rw [himg]
            exact Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => by
              rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
              have ⟨hk1, hk2⟩ := Finset.mem_filter.mp hk; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hk1; omega))
              fun _ _ _ => by positivity
        _ ≤ Real.sqrt (K + 1 : ℝ) * (4 / 3) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
            have hle : ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ (j + 1) = (1 / 2 : ℝ) * ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ j := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
            rw [hle, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
            have : ((1 / 2 : ℝ) ^ N - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ N) := by ring
            rw [this]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) N]
    have hsum_sp := Finset.sum_filter_add_sum_filter_not (s := Finset.range N) (p := (· ≤ K))
      (f := fun k => Real.sqrt (k + 1 : ℝ) / (1 + Δ0 * (2 : ℝ) ^ k) ^ 2)
    simp only [not_le] at hsum_sp
    have hsq_le : Real.sqrt (K + 1 : ℝ) ≤ (K + 1 : ℝ) ^ 2 := by
      have h1 : (1 : ℝ) ≤ (K + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) K]
      have h2 : Real.sqrt (K + 1 : ℝ) ≤ K + 1 := by
        nlinarith [Real.sqrt_nonneg (K + 1 : ℝ), Real.sq_sqrt (show (0:ℝ) ≤ K + 1 by positivity)]
      nlinarith
    have hsum_bd : ∑ k ∈ Finset.range N, ∫ t in ((2 : ℝ) ^ k)..((2 : ℝ) ^ (k + 1)), g t ≤
        4 * 10 ^ 4 * (3 * (K + 1 : ℝ) ^ 2) := by
      refine (Finset.sum_le_sum fun k _ => hdy k).trans ?_
      rw [← Finset.mul_sum]
      have : ∑ k ∈ Finset.range N, Real.sqrt (k + 1 : ℝ) / (1 + Δ0 * (2 : ℝ) ^ k) ^ 2 ≤ 3 * (K + 1 : ℝ) ^ 2 := by
        have hnn : 0 ≤ (K + 1 : ℝ) ^ 2 := by positivity
        linarith [hlow, hhigh, hsum_sp, hsq_le]
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have hK2_le : (K + 1 : ℝ) ^ 2 ≤ 8 * (Real.log (2 + Δ0⁻¹)) ^ 2 := by nlinarith
    have hlog2_ge1 : (1 : ℝ) ≤ (Real.log (2 + Δ0⁻¹)) ^ 2 := by nlinarith
    rw [hsplit]
    have h4 : 4 * 10 ^ 4 * (3 * (K + 1 : ℝ) ^ 2) ≤ 4 * 10 ^ 4 * (3 * (8 * (Real.log (2 + Δ0⁻¹)) ^ 2)) := by gcongr
    have hK_nn : 0 ≤ Real.log (2 + Δ0⁻¹) ^ 2 := by positivity
    have h01' : ∫ t in (0 : ℝ)..1, g t ≤ 4 * 10 ^ 4 := by linarith [h01]
    have h01'' : ∫ t in (0 : ℝ)..1, g t ≤ 4 * 10 ^ 4 * Real.log (2 + Δ0⁻¹) ^ 2 :=
      h01'.trans (le_mul_of_one_le_right (by norm_num) hlog2_ge1)
    have hcomb : (∫ t in (0 : ℝ)..1, g t) + ∑ k ∈ Finset.range N, ∫ t in ((2 : ℝ) ^ k)..((2 : ℝ) ^ (k + 1)), g t ≤
        (4 * 10 ^ 4 + 4 * 10 ^ 4 * 3 * 8) * Real.log (2 + Δ0⁻¹) ^ 2 := by
      linarith [h01'', hsum_bd, h4]
    exact hcomb.trans (mul_le_mul_of_nonneg_right (by norm_num) hK_nn)
  exact ⟨hpos.1, hpos.2.trans_eq (by ring)⟩

lemma step2_zeta_L1_tail_int_bound {σ Δ0 T : ℝ} (hσ0 : 1 / 2 ≤ σ) (hσ1 : σ ≤ 3 / 4)
    (hΔ0 : 0 < Δ0) (hΔ1 : Δ0 ≤ 1 / 4) (hT : 2 ≤ T) :
    IntegrableOn (fun t : ℝ => ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ / ((1 + Δ0 * |t|) ^ 2 * |t|)) {t : ℝ | T ≤ |t|} volume ∧
    ∫ t in {t : ℝ | T ≤ |t|}, ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ / ((1 + Δ0 * |t|) ^ 2 * |t|) ≤
      2 * 10 ^ 6 * Real.sqrt (Real.log (2 + T)) / (Δ0 * T) ^ 2 := by
  let g : ℝ → ℝ := fun t => ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ / ((1 + Δ0 * |t|) ^ 2 * |t|)
  have hg_nn : ∀ t, 0 ≤ g t := fun t => div_nonneg (norm_nonneg _) (by positivity)
  have hζ_cont : Continuous (fun t : ℝ => riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (differentiableAt_riemannZeta (fun h => by have := congrArg Complex.re h; simp at this; linarith)).continuousAt.comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
  have hg_cont_pos : ContinuousOn g (Set.Ici 1) :=
    hζ_cont.continuousOn.norm.div
      (((continuous_const.add (continuous_const.mul continuous_abs)).pow 2).mul continuous_abs).continuousOn
      fun t ht => mul_ne_zero (pow_ne_zero 2 (by positivity)) (by have h1 : 1 ≤ t := ht; rw [abs_of_pos (by linarith)]; linarith)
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
    · have hprev := Nat.find_min hexK (m := K0 - 1) (by omega); push Not at hprev
      rwa [show K0 - 1 + 1 = K0 by omega] at hprev
  have hK0_log : Real.sqrt (K0 + 1 : ℝ) ≤ 2 * Real.sqrt (Real.log (2 + T)) := by
    have hl : (K0 : ℝ) * Real.log 2 ≤ Real.log (2 + T) := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) (by linarith)
    have hsq : (K0 + 1 : ℝ) ≤ 4 * Real.log (2 + T) := by nlinarith
    have := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num] at this
  have hpos_bd : ∀ N : ℕ, ∫ t in ((2 : ℝ) ^ K0)..((2 : ℝ) ^ (K0 + N)), g t ≤
      10 ^ 6 * Real.sqrt (Real.log (2 + T)) / (Δ0 * T) ^ 2 := fun N => by
    have hsplit : ∫ t in ((2 : ℝ) ^ K0)..((2 : ℝ) ^ (K0 + N)), g t =
        ∑ j ∈ Finset.range N, ∫ t in ((2 : ℝ) ^ (K0 + j))..((2 : ℝ) ^ (K0 + j + 1)), g t := by
      induction N with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ← ih, show K0 + (m + 1) = K0 + m + 1 by omega]
        exact (intervalIntegral.integral_add_adjacent_intervals
          ((hg_cont_pos.mono fun t ht => by
            rw [Set.uIcc_of_le (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : K0 ≤ K0 + m))] at ht
            exact (one_le_pow₀ (by norm_num)).trans ht.1).intervalIntegrable)
          ((hg_cont_pos.mono fun t ht => by
            rw [Set.uIcc_of_le (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : K0 + m ≤ K0 + m + 1))] at ht
            exact (one_le_pow₀ (by norm_num)).trans ht.1).intervalIntegrable)).symm
    rw [hsplit]
    have hterm : ∀ j : ℕ, ∫ t in ((2 : ℝ) ^ (K0 + j))..((2 : ℝ) ^ (K0 + j + 1)), g t ≤
        4 * 10 ^ 4 * 4 * Real.sqrt (K0 + 1 : ℝ) / (Δ0 * T) ^ 2 * (1 / 2 : ℝ) ^ j := fun j => by
      have hU1 : (1 : ℝ) ≤ (2 : ℝ) ^ (K0 + j) := one_le_pow₀ (by norm_num)
      have hpt : ∫ t in ((2 : ℝ) ^ (K0 + j))..((2 : ℝ) ^ (K0 + j + 1)), g t ≤
          (1 / ((Δ0 * (2 : ℝ) ^ (K0 + j)) ^ 2 * (2 : ℝ) ^ (K0 + j))) *
            ∫ t in ((2 : ℝ) ^ (K0 + j))..((2 : ℝ) ^ (K0 + j + 1)), ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on (by rw [pow_succ]; linarith)
          ((hg_cont_pos.mono fun t ht => by
            rw [Set.uIcc_of_le (by rw [pow_succ]; linarith)] at ht; exact hU1.trans ht.1).intervalIntegrable)
          ((hζ_cont.norm.const_mul _).intervalIntegrable _ _) fun t ht => ?_
        dsimp only [g]; rw [one_div_mul_eq_div]
        refine div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) ?_
        rw [abs_of_pos (lt_of_lt_of_le (by positivity) ht.1)]
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by nlinarith [ht.1]) 2) ht.1 (by positivity) (by positivity)
      have h2kj : (T / 2) * (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (K0 + j) := by
        have hK0_half : T / 2 ≤ (2 : ℝ) ^ K0 := by rw [pow_succ] at hK0_hi; linarith
        rw [pow_add]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) j]
      have hsqrt : Real.sqrt ((K0 + j : ℕ) + 1 : ℝ) ≤ Real.sqrt (K0 + 1 : ℝ) * (2 : ℝ) ^ j := by
        have hsq : ((K0 + j : ℕ) + 1 : ℝ) ≤ (K0 + 1 : ℝ) * ((2 : ℝ) ^ j) ^ 2 := by
          have hk1 : ((K0 + j : ℕ) + 1 : ℝ) ≤ (K0 + 1 : ℝ) * (1 + j : ℝ) := by push_cast; nlinarith
          calc ((K0 + j : ℕ) + 1 : ℝ) ≤ (K0 + 1 : ℝ) * (1 + j : ℝ) := hk1
            _ ≤ (K0 + 1 : ℝ) * (2 : ℝ) ^ j := mul_le_mul_of_nonneg_left (one_add_nat_le_two_pow j) (by positivity)
            _ ≤ (K0 + 1 : ℝ) * ((2 : ℝ) ^ j) ^ 2 := by gcongr; exact le_self_pow₀ (one_le_pow₀ (by norm_num)) (by norm_num)
        exact (Real.sqrt_le_sqrt hsq).trans_eq (by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)])
      have hden : (Δ0 * (T / 2) * (2 : ℝ) ^ j) ^ 2 ≤ (Δ0 * (2 : ℝ) ^ (K0 + j)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by nlinarith) 2
      calc _ ≤ (1 / ((Δ0 * (2 : ℝ) ^ (K0 + j)) ^ 2 * (2 : ℝ) ^ (K0 + j))) *
              (4 * 10 ^ 4 * (2 : ℝ) ^ (K0 + j) * Real.sqrt ((K0 + j : ℕ) + 1 : ℝ)) :=
            hpt.trans (mul_le_mul_of_nonneg_left (zeta_L1_dyadic hσ0 hσ1 (K0 + j)) (by positivity))
        _ = 4 * 10 ^ 4 * Real.sqrt ((K0 + j : ℕ) + 1 : ℝ) / (Δ0 * (2 : ℝ) ^ (K0 + j)) ^ 2 := by
            field_simp [(pow_pos (by norm_num : (0 : ℝ) < 2) (K0 + j)).ne']
        _ ≤ 4 * 10 ^ 4 * (Real.sqrt (K0 + 1 : ℝ) * (2 : ℝ) ^ j) / (Δ0 * (T / 2) * (2 : ℝ) ^ j) ^ 2 :=
            div_le_div₀ (by positivity) (by gcongr) (by positivity) hden
        _ = 4 * 10 ^ 4 * 4 * Real.sqrt (K0 + 1 : ℝ) / (Δ0 * T) ^ 2 * (1 / 2 : ℝ) ^ j := by
            rw [one_div, inv_pow]; field_simp [hΔ0.ne', (show T ≠ 0 by linarith), (pow_pos (by norm_num : (0 : ℝ) < 2) j).ne']; ring
    have hgeom : ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ j ≤ 2 := by
      rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      have : ((1 / 2 : ℝ) ^ N - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ N) := by ring
      rw [this]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) N]
    calc _ ≤ 4 * 10 ^ 4 * 4 * Real.sqrt (K0 + 1 : ℝ) / (Δ0 * T) ^ 2 * ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ j := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => hterm j
      _ ≤ 4 * 10 ^ 4 * 4 * (2 * Real.sqrt (Real.log (2 + T))) / (Δ0 * T) ^ 2 * 2 := by gcongr
      _ ≤ 10 ^ 6 * Real.sqrt (Real.log (2 + T)) / (Δ0 * T) ^ 2 := by
          have hnn : 0 ≤ Real.sqrt (Real.log (2 + T)) / (Δ0 * T) ^ 2 := by positivity
          have : 4 * 10 ^ 4 * 4 * (2 * Real.sqrt (Real.log (2 + T))) / (Δ0 * T) ^ 2 * 2 =
              (4 * 10 ^ 4 * 4 * 4) * (Real.sqrt (Real.log (2 + T)) / (Δ0 * T) ^ 2) := by ring
          rw [this, show 10 ^ 6 * Real.sqrt (Real.log (2 + T)) / (Δ0 * T) ^ 2 =
            10 ^ 6 * (Real.sqrt (Real.log (2 + T)) / (Δ0 * T) ^ 2) by ring]
          exact mul_le_mul_of_nonneg_right (by norm_num) hnn
  have htend : Tendsto (fun N : ℕ => (2 : ℝ) ^ (K0 + N)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
      ((tendsto_add_atTop_nat K0).congr fun n => Nat.add_comm n K0)
  have hIOI_int : IntegrableOn g (Set.Ioi ((2 : ℝ) ^ K0)) volume :=
    integrableOn_Ioi_of_intervalIntegral_norm_bounded (10 ^ 6 * Real.sqrt (Real.log (2 + T)) / (Δ0 * T) ^ 2)
      ((2 : ℝ) ^ K0)
      (fun N : ℕ => (hg_cont_pos.mono (fun (t : ℝ) (ht : t ∈ Set.Icc ((2 : ℝ) ^ K0) ((2 : ℝ) ^ (K0 + N))) =>
        (one_le_pow₀ (by norm_num)).trans ht.1)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      htend
      (Filter.Eventually.of_forall fun N => by
        rw [show ∫ t in ((2 : ℝ) ^ K0)..((2 : ℝ) ^ (K0 + N)), ‖g t‖ = ∫ t in ((2 : ℝ) ^ K0)..((2 : ℝ) ^ (K0 + N)), g t from
          intervalIntegral.integral_congr fun t _ => Real.norm_of_nonneg (hg_nn t)]
        exact hpos_bd N)
  have hIoi_K0 : ∫ t in Set.Ioi ((2 : ℝ) ^ K0), g t ≤ 10 ^ 6 * Real.sqrt (Real.log (2 + T)) / (Δ0 * T) ^ 2 :=
    le_of_tendsto (MeasureTheory.intervalIntegral_tendsto_integral_Ioi ((2 : ℝ) ^ K0) hIOI_int htend)
      (Filter.Eventually.of_forall hpos_bd)
  have hIci_T_int : IntegrableOn g (Set.Ici T) volume :=
    (hIOI_int.mono_set fun t ht => lt_of_le_of_lt hK0_lo (Set.mem_Ioi.mp ht)).congr_set_ae Ioi_ae_eq_Ici.symm
  have hIci_T_le : ∫ t in Set.Ici T, g t ≤ 10 ^ 6 * Real.sqrt (Real.log (2 + T)) / (Δ0 * T) ^ 2 := by
    rw [← MeasureTheory.setIntegral_congr_set Ioi_ae_eq_Ici]
    exact (setIntegral_mono_set hIOI_int (Filter.Eventually.of_forall hg_nn)
      (Filter.Eventually.of_forall fun t ht => lt_of_le_of_lt hK0_lo (Set.mem_Ioi.mp ht))).trans hIoi_K0
  have hneg_eq : ∀ t : ℝ, g (-t) = g t := fun t => by
    dsimp only [g]; rw [abs_neg]; congr 1
    have hc : ((σ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) = starRingEnd ℂ ((σ : ℂ) + (t : ℂ) * Complex.I) := by
      simp
    rw [hc, riemannZeta_conj, Complex.norm_conj]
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
  refine ⟨by rw [hset_eq]; exact hIic_int.union hIci_T_int, ?_⟩
  rw [hset_eq, MeasureTheory.setIntegral_union hdisj measurableSet_Ici hIic_int hIci_T_int]
  have hneg_val : ∫ t in Set.Iic (-T), g t = ∫ t in Set.Ici T, g t := by
    rw [← MeasureTheory.setIntegral_congr_set Ioi_ae_eq_Ici]
    simpa [hneg_eq] using (integral_comp_neg_Ioi T g).symm
  rw [hneg_val]; exact (add_le_add hIci_T_le hIci_T_le).trans_eq (by ring)

lemma boxcar4_zeta_L1_tail_int_bound {σ Δ0 T : ℝ} (hσ0 : 1 / 2 ≤ σ) (hσ1 : σ ≤ 3 / 4)
    (hΔ0 : 0 < Δ0) (hΔ1 : Δ0 ≤ 1 / 4) (hT : 2 ≤ T) :
    IntegrableOn (fun t : ℝ => ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ / (1 + Δ0 * |t|) ^ 4) {t : ℝ | T ≤ |t|} volume ∧
    ∫ t in {t : ℝ | T ≤ |t|}, ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ / (1 + Δ0 * |t|) ^ 4 ≤
      2 * 10 ^ 6 * Δ0⁻¹ * Real.sqrt (Real.log (2 + T)) / (Δ0 * T) ^ 3 :=
  ⟨(boxcar4_zeta_L1_int_bound hσ0 hσ1 hΔ0 hΔ1).1.integrableOn,
    boxcar4_zeta_L1_tail_bound hσ0 hσ1 hΔ0 hΔ1 hT⟩

end BH04
end

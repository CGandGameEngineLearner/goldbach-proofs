import Conjectures.Goldbach.F8Direct.GmZcGroup02

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.BacklundZetaBoundary
section
open Complex MeasureTheory Set Filter
open scoped Topology

namespace TernaryGoldbach.RSBounds.BacklundZetaBoundary

theorem zeta_norm_le_real_axis {s : ℂ} (hs : 1 < s.re) :
    ‖riemannZeta s‖ ≤ ‖riemannZeta (s.re : ℂ)‖ := by
  rw [zeta_eq_tsum_one_div_nat_cpow hs, CenterNumerics.norm_zeta_eq_tsum_rpow hs]
  have hsum := Complex.summable_one_div_nat_cpow.mpr hs
  calc
    _ ≤ ∑' n : ℕ, ‖1 / (n : ℂ) ^ s‖ := norm_tsum_le_tsum_norm hsum.norm
    _ = ∑' n : ℕ, (n : ℝ) ^ (-s.re) := by
      congr 1
      funext n
      rw [one_div, ← Complex.cpow_neg,
        Complex.norm_natCast_cpow_of_re_ne_zero _ (by simp; linarith), Complex.neg_re]

theorem zeta_norm_le_three {s : ℂ} (hs : 3 / 2 ≤ s.re) : ‖riemannZeta s‖ ≤ 3 := by
  have hs1 : 1 < s.re := by linarith
  have hh := CenterNumerics.zeta_tail_upper hs1 (N := 1) (by norm_num)
  norm_num [CenterNumerics.rpowSum] at hh
  have hden : (0 : ℝ) < s.re - 1 := by linarith
  have hdiv : 1 / (s.re - 1) ≤ 2 := by
    apply (div_le_iff₀ hden).mpr
    linarith
  simp only [one_div] at hdiv
  exact (zeta_norm_le_real_axis hs1).trans (by linarith)

theorem nat_cpow_tendsto_zero {a : ℂ} (ha : a.re < 0) :
    Tendsto (fun n : ℕ => (n : ℂ) ^ a) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [Complex.norm_natCast_cpow_of_re_ne_zero _ ha.ne]
  simpa only [neg_neg, Function.comp_def] using
    (tendsto_rpow_neg_atTop (by linarith : 0 < -a.re)).comp
      tendsto_natCast_atTop_atTop

theorem zeta_second_order_remainder {s : ℂ} (hs : 0 < s.re) (hs_one : s ≠ 1)
    {N : ℕ} (hN : 1 ≤ N) :
    ‖riemannZeta s - (∑ k ∈ Finset.range N, (k : ℂ) ^ (-s))
        - (N : ℂ) ^ (-s) / 2
        - (N : ℂ) ^ (1 - s) / (s - 1)
        - s * (N : ℂ) ^ (-s - 1) / 12‖ ≤
      (1 / 12 : ℝ) * ∫ x in Ioi (N : ℝ),
        ‖s * (s + 1) * (x : ℂ) ^ (-s - 2)‖ := by
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hs0 : -s ≠ 0 := by
    intro he
    have := congrArg Complex.re he
    simp only [Complex.neg_re, Complex.zero_re] at this
    linarith
  have hs1 : -s - 1 ≠ 0 := by
    intro he
    have := congrArg Complex.re he
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re, Complex.zero_re] at this
    linarith
  have hf (x : ℝ) (hx : (N : ℝ) ≤ x) :
      HasDerivAt (fun y : ℝ => (y : ℂ) ^ (-s))
        (-s * (x : ℂ) ^ (-s - 1)) x :=
    hasDerivAt_ofReal_cpow_const (hN0.trans_le hx).ne' hs0
  have hg (x : ℝ) (hx : (N : ℝ) ≤ x) :
      HasDerivAt (fun y : ℝ => -s * (y : ℂ) ^ (-s - 1))
        (s * (s + 1) * (x : ℂ) ^ (-s - 2)) x := by
    convert (hasDerivAt_ofReal_cpow_const (hN0.trans_le hx).ne' hs1).const_mul (-s)
      using 1
    rw [show -s - 1 - 1 = -s - 2 by ring]
    ring
  have hc : ContinuousOn (fun x : ℝ => s * (s + 1) * (x : ℂ) ^ (-s - 2))
      (Ici (N : ℝ)) := by
    intro x hx
    exact (continuousAt_const.mul (Complex.continuousAt_ofReal_cpow_const _ _
      (Or.inr (hN0.trans_le hx).ne'))).continuousWithinAt
  have hf0 := nat_cpow_tendsto_zero (a := -s) (by simp; linarith)
  have hg0 := (nat_cpow_tendsto_zero (a := -s - 1) (by simp; linarith)).const_mul (-s)
  simp only [mul_zero] at hg0
  have hhi := (integrableOn_Ioi_cpow_of_lt (a := -s - 2) (by simp; linarith)
    hN0).const_mul (s * (s + 1))
  have hh := BacklundEulerMaclaurin.regularized_infinite_error_le N hf hg hc
    (BacklundZetaRegularization.regularized_sum_tendsto hs hs_one hN) hf0 hg0 hhi
  push_cast at hh
  refine Eq.trans_le ?_ hh
  refine congrArg (fun z : ℂ => ‖z‖) ?_
  ring

theorem zeta_second_order_remainder_explicit_of_pos {s : ℂ} (hs : 0 < s.re)
    (hs_one : s ≠ 1)
    {N : ℕ} (hN : 1 ≤ N) :
    ‖riemannZeta s - (∑ k ∈ Finset.range N, (k : ℂ) ^ (-s))
        - (N : ℂ) ^ (-s) / 2 - (N : ℂ) ^ (1 - s) / (s - 1)
        - s * (N : ℂ) ^ (-s - 1) / 12‖ ≤
      ‖s * (s + 1)‖ / (12 * (s.re + 1)) * (N : ℝ) ^ (-s.re - 1) := by
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hIH : (∫ x in Ioi (N : ℝ), ‖s * (s + 1) * (x : ℂ) ^ (-s - 2)‖) =
      ‖s * (s + 1)‖ * ((N : ℝ) ^ (-s.re - 1) / (s.re + 1)) := by
    calc
      _ = ∫ x in Ioi (N : ℝ), ‖s * (s + 1)‖ * x ^ (-s.re - 2) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        dsimp only
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hN0.trans hx)]
        simp
      _ = ‖s * (s + 1)‖ * ((N : ℝ) ^ (-s.re - 1) / (s.re + 1)) := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hN0]
        congr 1
        rw [show -s.re - 2 + 1 = -s.re - 1 by ring,
          show -s.re - 1 = -(s.re + 1) by ring, div_neg, neg_div, neg_neg]
  have hh := zeta_second_order_remainder hs hs_one hN
  rw [hIH] at hh
  convert hh using 1
  field_simp

theorem zeta_second_order_remainder_explicit {s : ℂ} (hs : 1 < s.re)
    {N : ℕ} (hN : 1 ≤ N) :
    ‖riemannZeta s - (∑ k ∈ Finset.range N, (k : ℂ) ^ (-s))
        - (N : ℂ) ^ (-s) / 2 - (N : ℂ) ^ (1 - s) / (s - 1)
        - s * (N : ℂ) ^ (-s - 1) / 12‖ ≤
      ‖s * (s + 1)‖ / (12 * (s.re + 1)) * (N : ℝ) ^ (-s.re - 1) :=
  zeta_second_order_remainder_explicit_of_pos (by linarith)
    (by intro he; simp [he] at hs) hN

theorem partial_sum_norm_le_harmonic {s : ℂ} (hs : 1 ≤ s.re) (n : ℕ) :
    ‖∑ k ∈ Finset.range (n + 1), (k : ℂ) ^ (-s)‖ ≤ (harmonic n : ℚ) := by
  have hs0 : -s ≠ 0 := by
    intro he
    have := congrArg Complex.re he
    simp at this
    linarith
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, Complex.zero_cpow hs0, add_zero]
  calc
    _ ≤ ∑ k ∈ Finset.range n, ‖((k + 1 : ℕ) : ℂ) ^ (-s)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range n, (1 : ℝ) / (k + 1) := by
      apply Finset.sum_le_sum
      intro k hk
      rw [Complex.norm_natCast_cpow_of_pos (Nat.succ_pos k), Complex.neg_re]
      have hk1 : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast (Nat.succ_pos k)
      have hh := Real.rpow_le_rpow_of_exponent_le hk1 (show -s.re ≤ -1 by linarith)
      simpa only [Real.rpow_neg_one, Nat.cast_add, Nat.cast_one, Nat.cast_succ, one_div] using hh
    _ = (harmonic n : ℚ) := by simp [harmonic, Rat.cast_sum, one_div]

theorem zeta_norm_le_euler_maclaurin {s : ℂ} (hs : 1 < s.re) (n : ℕ) :
    ‖riemannZeta s‖ ≤ (harmonic n : ℚ) + ((n + 1 : ℕ) : ℝ) ^ (-s.re) / 2
      + ((n + 1 : ℕ) : ℝ) ^ (1 - s.re) / ‖s - 1‖
      + ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) / 12
      + ‖s * (s + 1)‖ / (12 * (s.re + 1)) * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) := by
  let N : ℕ := n + 1
  let P : ℂ := ∑ k ∈ Finset.range N, (k : ℂ) ^ (-s)
  let a : ℂ := (N : ℂ) ^ (-s) / 2
  let b : ℂ := (N : ℂ) ^ (1 - s) / (s - 1)
  let c : ℂ := s * (N : ℂ) ^ (-s - 1) / 12
  let R : ℂ := riemannZeta s - P - a - b - c
  have hN0 : 0 < N := Nat.succ_pos n
  have hR := zeta_second_order_remainder_explicit hs (N := N) (by omega)
  have hP := partial_sum_norm_le_harmonic hs.le n
  have ha : ‖a‖ = (N : ℝ) ^ (-s.re) / 2 := by
    simp [a, norm_div, Complex.norm_natCast_cpow_of_pos hN0]
  have hb : ‖b‖ = (N : ℝ) ^ (1 - s.re) / ‖s - 1‖ := by
    simp [b, norm_div, Complex.norm_natCast_cpow_of_pos hN0]
  have hc : ‖c‖ = ‖s‖ * (N : ℝ) ^ (-s.re - 1) / 12 := by
    simp [c, norm_div, norm_mul, Complex.norm_natCast_cpow_of_pos hN0]
  have htri : ‖riemannZeta s‖ ≤ ‖P‖ + ‖a‖ + ‖b‖ + ‖c‖ + ‖R‖ := by
    calc
      _ = ‖P + a + b + c + R‖ := by congr 1; dsimp [R]; ring
      _ ≤ ‖P + a + b + c‖ + ‖R‖ := norm_add_le _ _
      _ ≤ (‖P + a + b‖ + ‖c‖) + ‖R‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ((‖P + a‖ + ‖b‖) + ‖c‖) + ‖R‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ((‖P‖ + ‖a‖ + ‖b‖) + ‖c‖) + ‖R‖ := by gcongr; exact norm_add_le _ _
  rw [ha, hb, hc] at htri
  exact htri.trans (by dsimp [R, P, a, b, c, N] at *; linarith)

theorem harmonic_half_endpoint_le (n : ℕ) :
    (harmonic n : ℚ) + 1 / (2 * ((n + 1 : ℕ) : ℝ)) ≤
      Real.log ((n + 1 : ℕ) : ℝ) + Real.eulerMascheroniConstant := by
  have hh := (TernaryGoldbach.Prelim.RamPf.harm_bounds
    (n := n + 1) (by omega)).2
  rw [harmonic_succ] at hh
  push_cast at hh ⊢
  have hden : (n : ℝ) + 1 ≠ 0 := by positivity
  have he : ((n : ℝ) + 1)⁻¹ = 2 * (1 / (2 * ((n : ℝ) + 1))) := by
    field_simp
  rw [he] at hh
  linarith

theorem zeta_norm_le_log_cutoff {s : ℂ} (hs : 1 < s.re) (ht : 0 < s.im) (n : ℕ) :
    ‖riemannZeta s‖ ≤ Real.log ((n + 1 : ℕ) : ℝ) + Real.eulerMascheroniConstant
      + 1 / s.im + ‖s‖ / (12 * (((n + 1 : ℕ) : ℝ) ^ 2))
      + ‖s * (s + 1)‖ / (24 * (((n + 1 : ℕ) : ℝ) ^ 2)) := by
  let N : ℝ := ((n + 1 : ℕ) : ℝ)
  have hN1 : 1 ≤ N := by dsimp [N]; exact_mod_cast Nat.succ_pos n
  have hN0 : 0 < N := by linarith
  have hp1 : N ^ (-s.re) ≤ 1 / N := by
    have hh := Real.rpow_le_rpow_of_exponent_le hN1 (show -s.re ≤ -1 by linarith)
    simpa only [Real.rpow_neg_one, one_div] using hh
  have hp0 : N ^ (1 - s.re) ≤ 1 := by
    have hh := Real.rpow_le_rpow_of_exponent_le hN1 (show 1 - s.re ≤ 0 by linarith)
    simpa only [Real.rpow_zero] using hh
  have hp2 : N ^ (-s.re - 1) ≤ 1 / N ^ 2 := by
    have hh := Real.rpow_le_rpow_of_exponent_le hN1 (show -s.re - 1 ≤ -2 by linarith)
    simpa only [Real.rpow_neg hN0.le, Real.rpow_two, one_div] using hh
  have hden : s.im ≤ ‖s - 1‖ := by
    simpa using (le_abs_self (s - 1).im).trans (Complex.abs_im_le_norm (s - 1))
  have hden0 : 0 < ‖s - 1‖ := ht.trans_le hden
  have hb : N ^ (1 - s.re) / ‖s - 1‖ ≤ 1 / s.im := by
    exact (div_le_div_of_nonneg_right hp0 hden0.le).trans
      (one_div_le_one_div_of_le ht hden)
  have hc : ‖s‖ * N ^ (-s.re - 1) / 12 ≤ ‖s‖ / (12 * N ^ 2) := by
    calc
      _ ≤ ‖s‖ * (1 / N ^ 2) / 12 := by gcongr
      _ = _ := by ring
  have hd0 : ‖s * (s + 1)‖ / (12 * (s.re + 1)) ≤ ‖s * (s + 1)‖ / 24 := by
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) (by linarith)
  have hd : ‖s * (s + 1)‖ / (12 * (s.re + 1)) * N ^ (-s.re - 1) ≤
      ‖s * (s + 1)‖ / (24 * N ^ 2) := by
    calc
      _ ≤ (‖s * (s + 1)‖ / 24) * (1 / N ^ 2) :=
        mul_le_mul hd0 hp2 (Real.rpow_nonneg hN0.le _) (by positivity)
      _ = _ := by ring
  have ha : (harmonic n : ℚ) + N ^ (-s.re) / 2 ≤
      Real.log N + Real.eulerMascheroniConstant := by
    calc
      _ ≤ (harmonic n : ℚ) + (1 / N) / 2 := by gcongr
      _ = (harmonic n : ℚ) + 1 / (2 * N) := by ring
      _ ≤ _ := harmonic_half_endpoint_le n
  have hz := zeta_norm_le_euler_maclaurin hs n
  change ‖riemannZeta s‖ ≤ _ at hz
  change ‖riemannZeta s‖ ≤ Real.log N + Real.eulerMascheroniConstant +
    1 / s.im + ‖s‖ / (12 * N ^ 2) + ‖s * (s + 1)‖ / (24 * N ^ 2)
  dsimp only [N] at ha hb hc hd
  linarith

theorem norm_height_bounds {s : ℂ} (hs0 : 1 ≤ s.re) (hs1 : s.re ≤ 3 / 2)
    (ht : 50 ≤ s.im) :
    ‖s‖ ≤ 1.001 * s.im ∧ ‖s * (s + 1)‖ ≤ 1.004 * s.im ^ 2 := by
  have ht0 : 0 ≤ s.im := by linarith
  have ht2 : 2500 ≤ s.im ^ 2 := by nlinarith
  have hs2 : s.re ^ 2 ≤ 9 / 4 := by nlinarith
  have hs3 : (s.re + 1) ^ 2 ≤ 25 / 4 := by nlinarith
  have hn1 := Complex.sq_norm_sub_sq_im s
  have hn2 := Complex.sq_norm_sub_sq_im (s + 1)
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero] at hn2
  have h1 : ‖s‖ ≤ 1.001 * s.im := by nlinarith [norm_nonneg s]
  have h2 : ‖s + 1‖ ≤ 1.002 * s.im := by nlinarith [norm_nonneg (s + 1)]
  refine ⟨h1, ?_⟩
  rw [norm_mul]
  have hp := mul_le_mul h1 h2 (norm_nonneg (s + 1)) (by positivity)
  nlinarith

theorem zeta_norm_le_log_sub_of_le_three_halves {s : ℂ}
    (hs : 1 < s.re) (hs1 : s.re ≤ 3 / 2) (ht : 50 ≤ s.im) :
    ‖riemannZeta s‖ ≤ Real.log s.im - 0.048 := by
  let n : ℕ := ⌊s.im / 3⌋₊
  let N : ℝ := ((n + 1 : ℕ) : ℝ)
  have ht0 : 0 < s.im := by linarith
  have hNlo : s.im / 3 ≤ N := by
    dsimp [N, n]
    simpa only [Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one (s.im / 3)).le
  have hNhi : N ≤ s.im / 3 + 1 := by
    dsimp [N, n]
    push_cast
    have hh := Nat.floor_le (show (0 : ℝ) ≤ s.im / 3 by positivity)
    linarith
  have hN0 : 0 < N := by linarith
  have hN2 : s.im ^ 2 ≤ 9 * N ^ 2 := by
    have hh := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ s.im / 3) hNlo 2
    nlinarith
  have hlog : Real.log N ≤ Real.log s.im - Real.log 3 + 3 / s.im := by
    have he : s.im / 3 + 1 = (s.im / 3) * (1 + 3 / s.im) := by field_simp
    calc
      _ ≤ Real.log (s.im / 3 + 1) := Real.log_le_log hN0 hNhi
      _ = Real.log s.im - Real.log 3 + Real.log (1 + 3 / s.im) := by
        rw [he, Real.log_mul (by positivity) (by positivity), Real.log_div ht0.ne' (by norm_num)]
      _ ≤ Real.log s.im - Real.log 3 + 3 / s.im := by
        have hh := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 3 / s.im)
        linarith
  obtain ⟨h1, h2⟩ := norm_height_bounds hs.le hs1 ht
  have hc : ‖s‖ / (12 * N ^ 2) ≤ 0.75075 / s.im := by
    apply (div_le_div_iff₀ (by positivity) ht0).mpr
    have hh := mul_le_mul_of_nonneg_right h1 ht0.le
    nlinarith
  have hd : ‖s * (s + 1)‖ / (24 * N ^ 2) ≤ 0.3765 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  have hcorr : (4 + 0.75075) / s.im ≤ 0.095015 := by
    apply (div_le_iff₀ ht0).mpr
    nlinarith
  have hγ : Real.eulerMascheroniConstant ≤ 0.578 := by
    exact MertensGamma.gamma_under
  have hlog3 : 1.098 ≤ Real.log 3 := by linarith [Real.log_three_gt_d9]
  have hz := zeta_norm_le_log_cutoff hs ht0 n
  change ‖riemannZeta s‖ ≤ Real.log N + Real.eulerMascheroniConstant +
    1 / s.im + ‖s‖ / (12 * N ^ 2) + ‖s * (s + 1)‖ / (24 * N ^ 2) at hz
  have he : 3 / s.im + 1 / s.im + 0.75075 / s.im = (4 + 0.75075) / s.im := by ring
  linarith

theorem zeta_norm_le_log_sub_on_one {s : ℂ} (hs : s.re = 1) (ht : 50 ≤ s.im) :
    ‖riemannZeta s‖ ≤ Real.log s.im - 0.048 := by
  let δ : ℕ → ℝ := fun n => (1 / ((n : ℝ) + 1)) / 2
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa only [zero_div, δ] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 2
  have hδpos (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hδle (n : ℕ) : δ n ≤ 1 / 2 := by
    have hh := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
      (by have := Nat.cast_nonneg (α := ℝ) n; linarith : (1 : ℝ) ≤ (n : ℝ) + 1)
    dsimp [δ]
    norm_num at hh
    simp only [one_div]
    linarith
  have hzseq : Tendsto (fun n : ℕ => s + (δ n : ℂ)) atTop (𝓝 s) := by
    simpa using (Complex.continuous_ofReal.tendsto 0 |>.comp hδ).const_add s
  have hsne : s ≠ 1 := by
    intro he
    have := congrArg Complex.im he
    simp at this
    linarith
  have hζlim := ((differentiableAt_riemannZeta hsne).continuousAt.tendsto.comp hzseq).norm
  apply le_of_tendsto hζlim
  filter_upwards with n
  have hh := zeta_norm_le_log_sub_of_le_three_halves (s := s + (δ n : ℂ))
    (by simp [hs]; exact hδpos n) (by simp [hs]; linarith [hδle n]) (by simpa using ht)
  simpa using hh

theorem zeta_norm_le_log_sub {s : ℂ} (hs : 1 ≤ s.re) (ht : 50 ≤ s.im) :
    ‖riemannZeta s‖ ≤ Real.log s.im - 0.048 := by
  rcases eq_or_lt_of_le hs with he | hs'
  · exact zeta_norm_le_log_sub_on_one he.symm ht
  by_cases hs1 : s.re ≤ 3 / 2
  · exact zeta_norm_le_log_sub_of_le_three_halves hs' hs1 ht
  have hz := zeta_norm_le_three (le_of_not_ge hs1)
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 27)
    (by linarith : (27 : ℝ) ≤ s.im)
  have he : Real.log (27 : ℝ) = 3 * Real.log 3 := by
    rw [show (27 : ℝ) = 3 ^ (3 : ℕ) by norm_num, Real.log_pow]
    norm_num
  rw [he] at hlog
  linarith [Real.log_three_gt_d9]

end TernaryGoldbach.RSBounds.BacklundZetaBoundary
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.BacklundGammaModulusAbsorption
section
namespace TernaryGoldbach.RSBounds.BacklundGammaModulus

theorem log_le_half {t : ℝ} (ht : 0 < t) : Real.log t ≤ t / 2 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < t / 2 by positivity)
  rw [Real.log_div ht.ne' (by norm_num)] at h
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

theorem exp_mul_log_saving_lt {t : ℝ} (ht : 50 ≤ t) :
    Real.exp (5 / (2 * t ^ 2)) * (Real.log t - 6 / 125) < Real.log t := by
  have ht0 : 0 < t := by linarith
  have ht2 : 0 < t ^ 2 := by positivity
  have hl0 : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  have hq : 5 / (2 * t ^ 2) * Real.log t < 6 / 125 := by
    have h := mul_le_mul_of_nonneg_left (log_le_half ht0)
      (by positivity : 0 ≤ 5 / (2 * t ^ 2))
    have he : 5 / (2 * t ^ 2) * (t / 2) = 5 / (4 * t) := by
      field_simp
      ring
    rw [he] at h
    have hb : 5 / (4 * t) < 6 / 125 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact h.trans_lt hb
  have hexp := Real.add_one_le_exp (-(5 / (2 * t ^ 2)))
  have hprod := mul_le_mul_of_nonneg_right hexp hl0
  have hs : Real.log t - 6 / 125 <
      Real.exp (-(5 / (2 * t ^ 2))) * Real.log t := by
    nlinarith
  have hm := mul_lt_mul_of_pos_left hs (Real.exp_pos (5 / (2 * t ^ 2)))
  have he : Real.exp (5 / (2 * t ^ 2)) *
      (Real.exp (-(5 / (2 * t ^ 2))) * Real.log t) = Real.log t := by
    rw [← mul_assoc, ← Real.exp_add]
    simp
  rwa [he] at hm

end TernaryGoldbach.RSBounds.BacklundGammaModulus
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.BacklundLeftZetaBoundary
section
open Complex Real

namespace TernaryGoldbach.RSBounds.BacklundLeftZetaBoundary

theorem norm_zeta_left_strip_lt {σ t : ℝ}
    (hσ : -(1 / 2 : ℝ) ≤ σ) (hσ' : σ ≤ 0) (ht : 50 ≤ t) :
    ‖riemannZeta ((σ : ℂ) + t * I)‖ <
      (t / (2 * Real.pi)) ^ (1 / 2 - σ) * Real.log t := by
  have ht0 : 0 < t := by linarith
  have hζ : ‖riemannZeta (((1 - σ : ℝ) : ℂ) + t * I)‖ ≤ Real.log t - 6 / 125 := by
    have h := BacklundZetaBoundary.zeta_norm_le_log_sub
      (s := (((1 - σ : ℝ) : ℂ) + t * I))
      (by simp; linarith) (by simpa using ht)
    convert h using 1
    norm_num
  have hP : 0 < (t / (2 * Real.pi)) ^ (1 / 2 - σ) :=
    Real.rpow_pos_of_pos (by positivity) _
  calc
    _ ≤ (t / (2 * Real.pi)) ^ (1 / 2 - σ) * Real.exp (5 / (2 * t ^ 2)) *
        ‖riemannZeta (((1 - σ : ℝ) : ℂ) + t * I)‖ :=
      BacklundFunctionalMultiplier.norm_zeta_reflected_strip_le hσ (by linarith) ht
    _ ≤ (t / (2 * Real.pi)) ^ (1 / 2 - σ) * Real.exp (5 / (2 * t ^ 2)) *
        (Real.log t - 6 / 125) :=
      mul_le_mul_of_nonneg_left hζ (by positivity)
    _ = (t / (2 * Real.pi)) ^ (1 / 2 - σ) *
        (Real.exp (5 / (2 * t ^ 2)) * (Real.log t - 6 / 125)) := by ring
    _ < _ := mul_lt_mul_of_pos_left
      (BacklundGammaModulus.exp_mul_log_saving_lt ht) hP

end TernaryGoldbach.RSBounds.BacklundLeftZetaBoundary
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.BacklundCircleMajorantGeometry
section
open Complex Real Set

namespace TernaryGoldbach.RSBounds.BacklundCircleMajorant

theorem height_bounds {T t : ℝ} (hT : 100 ≤ T) (ht : T - radius ≤ t) :
    50 ≤ t := by
  dsimp [radius] at ht
  linarith

theorem log_height_pos {T : ℝ} (hT : 100 ≤ T) : 0 < Real.log (T + radius) :=
  Real.log_pos (by dsimp [radius]; linarith)

theorem heightLog_nonneg {T : ℝ} (hT : 100 ≤ T) : 0 ≤ heightLog T := by
  have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 3)
    (show (3 : ℝ) ≤ T + radius by dsimp [radius]; linarith)
  exact Real.log_nonneg (by linarith [Real.log_three_gt_d9])

theorem powerLog_nonneg {T : ℝ} (hT : 100 ≤ T) : 0 ≤ powerLog T := by
  apply Real.log_nonneg
  rw [le_div_iff₀ (by positivity : 0 < 2 * Real.pi)]
  dsimp [radius]
  nlinarith [Real.pi_lt_four]

theorem strip_den_pos {T : ℝ} (hT : 100 ≤ T) : 0 < (T - radius) ^ 2 - 4 := by
  have hl : 50 ≤ T - radius := height_bounds hT le_rfl
  nlinarith

theorem stripLog_nonneg {T : ℝ} (hT : 100 ≤ T) : 0 ≤ stripLog T := by
  apply Real.log_nonneg
  rw [le_div_iff₀ (strip_den_pos hT)]
  linarith

theorem scalar_nonneg {H L V σ : ℝ} (hH : 0 ≤ H) (hL : 0 ≤ L) (hV : 0 ≤ V) :
    0 ≤ scalar H L V σ := by
  unfold scalar
  split_ifs with hσ hstrip
  · exact BacklundRightArc.logZeta_nonneg (by linarith)
  · positivity
  · positivity

theorem majorant_nonneg {T : ℝ} (hT : 100 ≤ T) (z : ℂ) : 0 ≤ majorant T z :=
  scalar_nonneg (heightLog_nonneg hT) (powerLog_nonneg hT) (stripLog_nonneg hT)

theorem exp_heightLog {T : ℝ} (hT : 100 ≤ T) :
    Real.exp (heightLog T) = Real.log (T + radius) := Real.exp_log (log_height_pos hT)

theorem exp_stripLog {T : ℝ} (hT : 100 ≤ T) :
    Real.exp (stripLog T) = (T - radius) ^ 2 / ((T - radius) ^ 2 - 4) := by
  have hl : 0 < T - radius := by have := height_bounds hT (t := T - radius) le_rfl; linarith
  apply Real.exp_log
  exact div_pos (sq_pos_of_pos hl) (strip_den_pos hT)

theorem exp_height_power {T e : ℝ} (hT : 100 ≤ T) :
    Real.exp (heightLog T + e * powerLog T) =
      Real.log (T + radius) * ((T + radius) / (2 * Real.pi)) ^ e := by
  have hupper : 0 < T + radius := by dsimp [radius]; linarith
  have hbase : 0 < (T + radius) / (2 * Real.pi) := by positivity
  rw [Real.exp_add, exp_heightLog hT, Real.rpow_def_of_pos hbase]
  congr 2
  unfold powerLog
  ring

theorem exp_height_power_strip {T e : ℝ} (hT : 100 ≤ T) :
    Real.exp (heightLog T + e * powerLog T + stripLog T) =
      Real.log (T + radius) * ((T + radius) / (2 * Real.pi)) ^ e *
        ((T - radius) ^ 2 / ((T - radius) ^ 2 - 4)) := by
  rw [Real.exp_add, exp_height_power hT, exp_stripLog hT]

theorem scalar_right {H L V σ : ℝ} (hσ : 5 / 4 ≤ σ) :
    scalar H L V σ = Real.log ‖riemannZeta (σ : ℂ)‖ := by simp [scalar, hσ]

theorem scalar_one {H L V σ : ℝ} (hσ : 1 ≤ σ) (hσ' : σ < 5 / 4) :
    scalar H L V σ = H := by
  simp [scalar, not_le.mpr hσ', max_eq_right (by linarith : 1 - σ ≤ 0),
    max_eq_right (by linarith : -σ ≤ 0), not_lt.mpr hσ]

theorem scalar_middle {H L V σ : ℝ} (hσ : 0 ≤ σ) (hσ' : σ < 1) :
    scalar H L V σ = H + ((1 - σ) / 2) * L + V := by
  simp [scalar, show ¬5 / 4 ≤ σ by linarith, hσ, hσ',
    max_eq_left (by linarith : 0 ≤ 1 - σ)]
  ring

theorem scalar_left {H L V σ : ℝ} (hσ : σ < 0) :
    scalar H L V σ = H + (1 / 2 - σ) * L := by
  simp [scalar, show ¬5 / 4 ≤ σ by linarith, not_le.mpr hσ,
    max_eq_left (by linarith : 0 ≤ 1 - σ), max_eq_left (by linarith : 0 ≤ -σ)]
  ring

theorem power_log_mono {T t e : ℝ} (hT : 100 ≤ T)
    (ht0 : T - radius ≤ t) (ht1 : t ≤ T + radius) (he : 0 ≤ e) :
    (t / (2 * Real.pi)) ^ e * Real.log t ≤
      ((T + radius) / (2 * Real.pi)) ^ e * Real.log (T + radius) := by
  have ht50 := height_bounds hT ht0
  have hT0 : 0 < T := by linarith
  have hupper : 0 < T + radius := by dsimp [radius]; linarith
  have hbase : 0 ≤ t / (2 * Real.pi) := by positivity
  apply mul_le_mul
  · exact Real.rpow_le_rpow hbase (div_le_div_of_nonneg_right ht1 (by positivity)) he
  · exact Real.log_le_log (by linarith) ht1
  · exact Real.log_nonneg (by linarith)
  · positivity

theorem strip_ratio_antitone {T t : ℝ} (hT : 100 ≤ T) (ht : T - radius ≤ t) :
    t ^ 2 / (t ^ 2 - 4) ≤ (T - radius) ^ 2 / ((T - radius) ^ 2 - 4) := by
  have hl := height_bounds hT (t := T - radius) le_rfl
  have ht50 := height_bounds hT ht
  have hd : 0 < t ^ 2 - 4 := by nlinarith
  have hs : (T - radius) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by linarith) ht 2
  rw [div_le_div_iff₀ hd (strip_den_pos hT)]
  nlinarith

theorem sphere_coordinates {z : ℂ}
    (hz : z ∈ Metric.sphere (5 / 4 : ℂ) radius) :
    -(1 / 2 : ℝ) ≤ z.re ∧ |z.im| ≤ radius := by
  have hn : ‖z - (5 / 4 : ℂ)‖ = radius := by
    simpa only [Metric.mem_sphere, dist_eq_norm] using hz
  have hr := Complex.abs_re_le_norm (z - (5 / 4 : ℂ))
  have hi := Complex.abs_im_le_norm (z - (5 / 4 : ℂ))
  rw [hn] at hr hi
  norm_num [Complex.sub_re, Complex.sub_im] at hr hi
  refine ⟨?_, hi⟩
  have hlo := (abs_le.mp hr).1
  dsimp [radius] at hlo
  linarith

theorem sphere_heights {T : ℝ} {z : ℂ}
    (hz : z ∈ Metric.sphere (5 / 4 : ℂ) radius) :
    (T - radius ≤ T + z.im ∧ T + z.im ≤ T + radius) ∧
      (T - radius ≤ T - z.im ∧ T - z.im ≤ T + radius) := by
  rcases abs_le.mp (sphere_coordinates hz).2 with ⟨hlo, hhi⟩
  constructor <;> constructor <;> linarith

end TernaryGoldbach.RSBounds.BacklundCircleMajorant
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.BacklundHalfStrip
section
open Complex Real Set Filter Metric
open scoped Topology

namespace TernaryGoldbach.RSBounds.BacklundHalfStrip

private theorem gaussian_top_tendsto {ε : ℝ} (hε : 0 < ε) (C : ℝ) :
    Tendsto (fun t : ℝ => Real.exp (ε * (1 - t ^ 2)) * (C * t ^ 2))
      atTop (𝓝 0) := by
  have hp : Tendsto (fun t : ℝ => ε * t ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).const_mul_atTop hε
  have hh := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hp).const_mul
    (C * Real.exp ε / ε)
  convert hh using 1
  · funext t
    simp only [Function.comp_apply, pow_one]
    rw [show ε * (1 - t ^ 2) = ε + -(ε * t ^ 2) by ring, Real.exp_add]
    field_simp
  · ring

theorem norm_le_one {f : ℂ → ℂ} {a : ℝ} (ha : 1 ≤ a)
    (hd : DiffContOnCl ℂ f (Ioo (0 : ℝ) 1 ×ℂ Ioi a))
    (hleft : ∀ z : ℂ, z.re = 0 → a ≤ z.im → ‖f z‖ ≤ 1)
    (hright : ∀ z : ℂ, z.re = 1 → a ≤ z.im → ‖f z‖ ≤ 1)
    (hbottom : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → z.im = a → ‖f z‖ ≤ 1)
    (hgrowth : ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ,
      0 ≤ z.re → z.re ≤ 1 → a ≤ z.im → ‖f z‖ ≤ C * z.im ^ 2)
    {z : ℂ} (hz0 : 0 ≤ z.re) (hz1 : z.re ≤ 1) (hza : a ≤ z.im) :
    ‖f z‖ ≤ 1 := by
  obtain ⟨C, hC, hgrowth⟩ := hgrowth
  suffices h : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ‖Complex.exp ((ε : ℂ) * z ^ 2) * f z‖ ≤ 1 by
    apply le_of_tendsto _ h
    convert (((Complex.continuous_ofReal.mul continuous_const).cexp.mul
      continuous_const).norm.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds using 1 <;> simp
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε0 : 0 < ε := hε
  let g : ℂ → ℂ := fun w => Complex.exp ((ε : ℂ) * w ^ 2) * f w
  have he (w : ℂ) : ‖g w‖ =
      Real.exp (ε * (w.re ^ 2 - w.im ^ 2)) * ‖f w‖ := by
    simp only [g, norm_mul, Complex.norm_exp]
    congr 2
    simp [pow_two]
  obtain ⟨R, hRz, hRa, hR⟩ : ∃ R : ℝ, z.im < R ∧ a < R ∧
      Real.exp (ε * (1 - R ^ 2)) * (C * R ^ 2) ≤ 1 := by
    have hevent := (gaussian_top_tendsto hε0 C).eventually
      (ge_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    exact ((eventually_gt_atTop z.im).and
      ((eventually_gt_atTop a).and hevent)).exists
  have hgd : DiffContOnCl ℂ g (Ioo (0 : ℝ) 1 ×ℂ Ioo a R) := by
    have hgexp : Differentiable ℂ (fun w : ℂ => Complex.exp ((ε : ℂ) * w ^ 2)) :=
      ((differentiable_id.pow 2).const_mul _).cexp
    simpa only [smul_eq_mul] using (hgexp.diffContOnCl.smul hd).mono
      (fun w (hw : w ∈ Ioo (0 : ℝ) 1 ×ℂ Ioo a R) => (⟨hw.1, hw.2.1⟩ : w ∈ Ioo (0 : ℝ) 1 ×ℂ Ioi a))
  have hweight (w : ℂ) (hw0 : 0 ≤ w.re) (hw1 : w.re ≤ 1) (hwa : a ≤ w.im) :
      Real.exp (ε * (w.re ^ 2 - w.im ^ 2)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    apply mul_nonpos_of_nonneg_of_nonpos hε0.le
    have hr2 : w.re ^ 2 ≤ 1 := pow_le_one₀ hw0 hw1
    nlinarith
  apply Complex.norm_le_of_forall_mem_frontier_norm_le
    ((isBounded_Ioo (0 : ℝ) 1).reProdIm (isBounded_Ioo a R)) hgd
  · intro w hw
    rw [frontier_reProdIm, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1),
      closure_Ioo hRa.ne, frontier_Ioo (by norm_num : (0 : ℝ) < 1),
      frontier_Ioo hRa] at hw
    simp only [mem_union, mem_reProdIm, mem_insert_iff, mem_singleton_iff] at hw
    rcases hw with ⟨⟨hw0, hw1⟩, hwa | hwR⟩ | ⟨hw0 | hw1, ⟨hwa, _⟩⟩
    · rw [he]
      exact mul_le_one₀ (hweight w hw0 hw1 hwa.ge) (norm_nonneg _)
        (hbottom w hw0 hw1 hwa)
    · rw [he, hwR]
      have hr2 : w.re ^ 2 ≤ 1 := pow_le_one₀ hw0 hw1
      calc
        _ ≤ Real.exp (ε * (1 - R ^ 2)) * (C * R ^ 2) := by
          apply mul_le_mul
          · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hε0.le)
          · simpa [hwR] using hgrowth w hw0 hw1 (by linarith)
          · exact norm_nonneg _
          · positivity
        _ ≤ 1 := hR
    · rw [he]
      exact mul_le_one₀ (hweight w hw0.ge (by linarith) hwa) (norm_nonneg _)
        (hleft w hw0 hwa)
    · rw [he]
      exact mul_le_one₀ (hweight w (by linarith) hw1.le hwa) (norm_nonneg _)
        (hright w hw1 hwa)
  · rw [closure_reProdIm, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1), closure_Ioo hRa.ne]
    exact ⟨⟨hz0, hz1⟩, ⟨hza, hRz.le⟩⟩

end TernaryGoldbach.RSBounds.BacklundHalfStrip
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.BacklundStripNormalizer
section
open Complex Real MeasureTheory Set
open scoped Topology

namespace TernaryGoldbach.RSBounds.BacklundStripNormalizer

noncomputable def exponent (s : ℂ) : ℂ :=
  (s - 1) / 2 * Complex.log (-s * I / (2 * Real.pi)) - s / 2

noncomputable def normalizedZeta (s : ℂ) : ℂ :=
  riemannZeta s * Complex.exp (exponent s) / Complex.log (-s * I)

theorem arg_eq_arctan_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    z.arg = Real.arctan (z.im / z.re) := by
  rw [← Complex.tan_arg]
  exact (Real.arctan_tan
    (Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hz))
    (Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hz))).symm

theorem arctan_cubic_lower {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 3 ≤ Real.arctan x := by
  have hf : Continuous (fun u : ℝ => 1 - u ^ 2) := by fun_prop
  have hg : Continuous (fun u : ℝ => 1 / (1 + u ^ 2)) := by
    have h1 : ∀ u : ℝ, 1 + u ^ 2 ≠ 0 := fun u => by positivity
    have h2 : Continuous (fun u : ℝ => 1 + u ^ 2) := by fun_prop
    exact Continuous.div (f := fun _ : ℝ => (1 : ℝ)) (g := fun u : ℝ => 1 + u ^ 2)
      continuous_const h2 h1
  have hi := intervalIntegral.integral_mono_on (μ := volume) hx
    (hf.intervalIntegrable 0 x) (hg.intervalIntegrable 0 x)
    (fun u _ => by
      apply (le_div_iff₀ (by positivity : (0 : ℝ) < 1 + u ^ 2)).mpr
      nlinarith [sq_nonneg (u ^ 2)])
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
    ((show Continuous (fun u : ℝ => u ^ 2) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const, integral_pow, integral_one_div_one_add_sq] at hi
  norm_num at hi ⊢
  exact hi

noncomputable def correctionExponent (σ t : ℝ) : ℝ :=
  (σ - 1) / 4 * Real.log (1 + (σ / t) ^ 2) +
    t / 2 * Real.arctan (σ / t) - σ / 2

theorem correctionExponent_nonpos {σ t : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (ht : 0 < t) : correctionExponent σ t ≤ 0 := by
  have hlog : 0 ≤ Real.log (1 + (σ / t) ^ 2) :=
    Real.log_nonneg (by nlinarith [sq_nonneg (σ / t)])
  have ha := Real.arctan_le_self (div_nonneg hσ0 ht.le)
  have hm := mul_le_mul_of_nonneg_left ha (show 0 ≤ t / 2 by positivity)
  have he : t / 2 * (σ / t) = σ / 2 := by field_simp
  rw [he] at hm
  unfold correctionExponent
  have hn : (σ - 1) / 4 * Real.log (1 + (σ / t) ^ 2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) hlog
  linarith

theorem correctionExponent_lower {σ t : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (ht : 0 < t) : -(1 / t ^ 2) ≤ correctionExponent σ t := by
  have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
  have hu : 0 ≤ σ / t := div_nonneg hσ0 ht.le
  have hl : Real.log (1 + (σ / t) ^ 2) ≤ (σ / t) ^ 2 := by
    simpa using Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + (σ / t) ^ 2)
  have ha := arctan_cubic_lower hu
  have hm := mul_le_mul_of_nonneg_left ha (show 0 ≤ t / 2 by positivity)
  have hml := mul_le_mul_of_nonpos_left hl (show (σ - 1) / 4 ≤ 0 by linarith)
  have hs2 : σ ^ 2 ≤ 1 := pow_le_one₀ hσ0 hσ1
  have hs3 : σ ^ 3 ≤ 1 := pow_le_one₀ hσ0 hσ1
  have he : (σ - 1) / 4 * (σ / t) ^ 2 +
      t / 2 * (σ / t - (σ / t) ^ 3 / 3) - σ / 2 =
      (σ ^ 3 / 12 - σ ^ 2 / 4) / t ^ 2 := by
    field_simp
    ring
  have hlo : (σ ^ 3 / 12 - σ ^ 2 / 4) / t ^ 2 ≤ correctionExponent σ t := by
    rw [← he]
    unfold correctionExponent
    linarith
  refine le_trans ?_ hlo
  rw [← neg_div, div_le_div_iff_of_pos_right ht2]
  nlinarith [pow_nonneg hσ0 3]

noncomputable def logModulus (σ t : ℝ) : ℝ :=
  Real.sqrt ((Real.log t + Real.log (1 + (σ / t) ^ 2) / 2) ^ 2 +
    (Real.arctan (σ / t)) ^ 2)

noncomputable def correction (σ t : ℝ) : ℝ :=
  Real.exp (correctionExponent σ t) * Real.log t / logModulus σ t

theorem log_le_logModulus {σ t : ℝ} (ht : 1 ≤ t) :
    Real.log t ≤ logModulus σ t := by
  have ht0 : 0 < t := by linarith
  have hL : 0 ≤ Real.log t := Real.log_nonneg ht
  have hl : 0 ≤ Real.log (1 + (σ / t) ^ 2) := Real.log_nonneg (by nlinarith [sq_nonneg (σ / t)])
  unfold logModulus
  apply (Real.le_sqrt (by positivity) (by positivity)).mpr
  nlinarith [sq_nonneg (Real.arctan (σ / t))]

theorem correction_le_one {σ t : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (ht : 1 < t) : correction σ t ≤ 1 := by
  have hL : 0 < Real.log t := Real.log_pos ht
  have hD := log_le_logModulus (σ := σ) ht.le
  have he : Real.exp (correctionExponent σ t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (correctionExponent_nonpos hσ0 hσ1 (by linarith))
  unfold correction
  apply (div_le_one (hL.trans_le hD)).mpr
  exact (mul_le_of_le_one_left hL.le he).trans hD

theorem one_le_log_of_three_le {t : ℝ} (ht : 3 ≤ t) : 1 ≤ Real.log t := by
  have h := Real.log_le_log (by norm_num : (0 : ℝ) < 3) ht
  linarith [Real.log_three_gt_d9]

theorem logModulus_upper {σ t : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (ht : 3 ≤ t) : logModulus σ t ≤ Real.log t + 1 / t ^ 2 := by
  have ht0 : 0 < t := by linarith
  have hL := one_le_log_of_three_le ht
  have hd : 0 ≤ 1 / t ^ 2 := by positivity
  have hu2 : (σ / t) ^ 2 ≤ 1 / t ^ 2 := by
    rw [div_pow]
    exact div_le_div_of_nonneg_right (pow_le_one₀ hσ0 hσ1) (sq_nonneg t)
  have hl0 : 0 ≤ Real.log (1 + (σ / t) ^ 2) :=
    Real.log_nonneg (by nlinarith [sq_nonneg (σ / t)])
  have hl1 : Real.log (1 + (σ / t) ^ 2) ≤ 1 / t ^ 2 := by
    have h := Real.log_le_sub_one_of_pos
      (by positivity : (0 : ℝ) < 1 + (σ / t) ^ 2)
    linarith
  have ha0 : 0 ≤ Real.arctan (σ / t) := Real.arctan_nonneg.mpr (by positivity)
  have ha1 : Real.arctan (σ / t) ≤ 1 / t :=
    (Real.arctan_le_self (by positivity)).trans
      (div_le_div_of_nonneg_right hσ1 ht0.le)
  have ha2 : Real.arctan (σ / t) ^ 2 ≤ 1 / t ^ 2 := by
    have hsq : Real.arctan (σ / t) ^ 2 ≤ (1 / t) ^ 2 := by nlinarith
    simpa [div_pow] using hsq
  have hlsq : (Real.log t + Real.log (1 + (σ / t) ^ 2) / 2) ^ 2 ≤
      (Real.log t + (1 / t ^ 2) / 2) ^ 2 := by gcongr
  unfold logModulus
  apply Real.sqrt_le_iff.mpr
  constructor
  · linarith
  · have hm := mul_nonneg (sub_nonneg.mpr hL) hd
    nlinarith

theorem correction_lower {σ t : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (ht : 3 ≤ t) : 1 - 4 / t ^ 2 ≤ correction σ t := by
  have ht0 : 0 < t := by linarith
  have hL := one_le_log_of_three_le ht
  have hD := log_le_logModulus (σ := σ) (by linarith : 1 ≤ t)
  have hDpos : 0 < logModulus σ t := by linarith
  have hd : 0 ≤ 1 / t ^ 2 := by positivity
  have hdsmall : 1 / t ^ 2 ≤ 1 / 9 := by
    apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 9)
    nlinarith
  have hcoef : 0 ≤ 1 - 4 / t ^ 2 := by
    rw [show 4 / t ^ 2 = 4 * (1 / t ^ 2) by ring]
    linarith
  have hDupper : logModulus σ t ≤ Real.log t * (1 + 1 / t ^ 2) := by
    refine (logModulus_upper hσ0 hσ1 ht).trans ?_
    have hm := mul_nonneg (sub_nonneg.mpr hL) hd
    nlinarith
  have he : 1 - 1 / t ^ 2 ≤ Real.exp (correctionExponent σ t) := by
    have he0 := correctionExponent_lower hσ0 hσ1 ht0
    have he1 := Real.add_one_le_exp (correctionExponent σ t)
    linarith
  unfold correction
  apply (le_div_iff₀ hDpos).mpr
  calc
    _ ≤ (1 - 4 / t ^ 2) * (Real.log t * (1 + 1 / t ^ 2)) :=
      mul_le_mul_of_nonneg_left hDupper hcoef
    _ ≤ (1 - 1 / t ^ 2) * Real.log t := by
      have h1 := mul_nonneg (show 0 ≤ Real.log t by linarith) hd
      have h2 := mul_nonneg (show 0 ≤ Real.log t by linarith) (sq_nonneg (1 / t ^ 2))
      linear_combination 2 * h1 + 4 * h2
    _ ≤ Real.exp (correctionExponent σ t) * Real.log t :=
      mul_le_mul_of_nonneg_right he (by linarith)

theorem log_norm_horizontal {σ t : ℝ} (ht : 0 < t) :
    Real.log ‖(t : ℂ) - σ * I‖ =
      Real.log t + Real.log (1 + (σ / t) ^ 2) / 2 := by
  have hq : 0 < 1 + (σ / t) ^ 2 := by positivity
  have hn : ‖(t : ℂ) - σ * I‖ = t * Real.sqrt (1 + (σ / t) ^ 2) := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt hq.le, Complex.sq_norm, Complex.normSq_apply]
    simp
    field_simp
  rw [hn, Real.log_mul ht.ne' (Real.sqrt_pos.mpr hq).ne', Real.log_sqrt hq.le]

theorem log_horizontal {σ t : ℝ} (ht : 0 < t) :
    Complex.log ((t : ℂ) - σ * I) =
      ((Real.log t + Real.log (1 + (σ / t) ^ 2) / 2 : ℝ) : ℂ) -
        (Real.arctan (σ / t) : ℂ) * I := by
  apply Complex.ext
  · simpa [Complex.log_re] using log_norm_horizontal (σ := σ) ht
  · rw [Complex.log_im, arg_eq_arctan_of_re_pos (by simpa using ht)]
    simp [neg_div, Real.arctan_neg]

theorem norm_log_horizontal {σ t : ℝ} (ht : 0 < t) :
    ‖Complex.log ((t : ℂ) - σ * I)‖ = logModulus σ t := by
  rw [log_horizontal ht, Complex.norm_def]
  simp [logModulus, Complex.normSq_apply, pow_two]

theorem analyticAt_normalizedZeta {s : ℂ} (hs : 1 < s.im) :
    AnalyticAt ℂ normalizedZeta s := by
  have ht : 0 < s.im := by linarith
  have hp : s ≠ 1 := by
    intro he
    have hh := congrArg Complex.im he
    simp at hh
    linarith
  have hw : -s * I ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    simpa using ht
  have hw' : -s * I / (2 * Real.pi) ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    rw [show (2 : ℂ) * Real.pi = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.div_ofReal_re]
    simpa using div_pos ht (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos)
  have hnorm : 1 < ‖-s * I‖ := by
    have h := Complex.re_le_norm (-s * I)
    have hr : (-s * I).re = s.im := by simp
    rw [hr] at h
    linarith
  have hn : Complex.log (-s * I) ≠ 0 := by
    intro he
    have h := congrArg Complex.re he
    rw [Complex.log_re, Complex.zero_re] at h
    have hp := Real.log_pos hnorm
    linarith
  have hd : AnalyticAt ℂ (fun z : ℂ => Complex.log (-z * I)) s :=
    (analyticAt_id.neg.mul analyticAt_const).clog hw
  have hc : AnalyticAt ℂ (fun z : ℂ => Complex.log (-z * I / (2 * Real.pi))) s :=
    ((analyticAt_id.neg.mul analyticAt_const).div_const).clog hw'
  have he : AnalyticAt ℂ exponent s := by
    unfold exponent
    exact (((analyticAt_id.sub analyticAt_const).div_const).mul hc).sub
      analyticAt_id.div_const
  have hz : AnalyticAt ℂ riemannZeta s := analyticOn_riemannZeta s (by simpa using hp)
  exact (hz.mul he.cexp).div hd hn

theorem exponent_re_horizontal {σ t : ℝ} (ht : 0 < t) :
    (exponent ((σ : ℂ) + t * I)).re =
      (σ - 1) / 2 * Real.log (t / (2 * Real.pi)) + correctionExponent σ t := by
  have hp : 0 < 2 * Real.pi := by positivity
  have hw : (t : ℂ) - σ * I ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp at hh
    exact ht.ne' hh
  have hrot : -((σ : ℂ) + t * I) * I = (t : ℂ) - σ * I := by
    ring_nf
    simp
  have hdiv : ((t : ℂ) - σ * I) / (2 * Real.pi) =
      ((t : ℂ) - σ * I) * (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by
    push_cast
    rfl
  have hl : Complex.log (((t : ℂ) - σ * I) / (2 * Real.pi)) =
      -(Real.log (2 * Real.pi) : ℂ) +
      ((Real.log t + Real.log (1 + (σ / t) ^ 2) / 2 : ℝ) : ℂ) -
        (Real.arctan (σ / t) : ℂ) * I := by
    rw [hdiv, Complex.log_mul_ofReal _ (inv_pos.mpr hp) _ hw,
      Real.log_inv, log_horizontal ht]
    push_cast
    ring
  unfold exponent
  rw [hrot, hl, Real.log_div ht.ne' hp.ne']
  simp [correctionExponent, Complex.mul_re, Complex.mul_im, div_ofNat_re, div_ofNat_im]
  ring

theorem norm_normalizedZeta_horizontal {σ t : ℝ} (ht : 1 < t) :
    ‖normalizedZeta ((σ : ℂ) + t * I)‖ =
      (t / (2 * Real.pi)) ^ ((σ - 1) / 2) *
        ‖riemannZeta ((σ : ℂ) + t * I)‖ / Real.log t * correction σ t := by
  have ht0 : 0 < t := by linarith
  have hp : 0 < t / (2 * Real.pi) := by positivity
  have hlog : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  have hD : logModulus σ t ≠ 0 := ne_of_gt
    ((Real.log_pos ht).trans_le (log_le_logModulus ht.le))
  have hrot : -((σ : ℂ) + t * I) * I = (t : ℂ) - σ * I := by
    ring_nf
    simp
  rw [normalizedZeta, norm_div, norm_mul, Complex.norm_exp,
    exponent_re_horizontal ht0, Real.exp_add, hrot, norm_log_horizontal ht0]
  rw [Real.rpow_def_of_pos hp]
  unfold correction
  field_simp

theorem zeta_norm_le_of_normalized_le {σ t : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (ht : 3 ≤ t) (hφ : ‖normalizedZeta ((σ : ℂ) + t * I)‖ ≤ 1) :
    ‖riemannZeta ((σ : ℂ) + t * I)‖ ≤
      t ^ 2 / (t ^ 2 - 4) * (t / (2 * Real.pi)) ^ ((1 - σ) / 2) * Real.log t := by
  have ht0 : 0 < t := by linarith
  have ht2 : 0 < t ^ 2 - 4 := by nlinarith
  have hp : 0 < t / (2 * Real.pi) := by positivity
  have hL : 0 < Real.log t := Real.log_pos (by linarith)
  have hA : 0 < (t / (2 * Real.pi)) ^ ((σ - 1) / 2) := Real.rpow_pos_of_pos hp _
  have hq0 : 0 < 1 - 4 / t ^ 2 := by
    apply sub_pos.mpr
    apply (div_lt_one (sq_pos_of_pos ht0)).mpr
    nlinarith
  have hq := correction_lower hσ0 hσ1 ht
  rw [norm_normalizedZeta_horizontal (by linarith : 1 < t)] at hφ
  have hprod : (t / (2 * Real.pi)) ^ ((σ - 1) / 2) *
      ‖riemannZeta ((σ : ℂ) + t * I)‖ / Real.log t * (1 - 4 / t ^ 2) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hq (by positivity)).trans hφ
  have hab : (t / (2 * Real.pi)) ^ ((σ - 1) / 2) *
      (t / (2 * Real.pi)) ^ ((1 - σ) / 2) = 1 := by
    rw [← Real.rpow_add hp, show (σ - 1) / 2 + (1 - σ) / 2 = 0 by ring,
      Real.rpow_zero]
  have htarget : (t / (2 * Real.pi)) ^ ((σ - 1) / 2) *
      (t ^ 2 / (t ^ 2 - 4) * (t / (2 * Real.pi)) ^ ((1 - σ) / 2) * Real.log t) /
        Real.log t * (1 - 4 / t ^ 2) = 1 := by
    have he : 1 - 4 / t ^ 2 = (t ^ 2 - 4) / t ^ 2 := by field_simp
    rw [he]
    field_simp
    nlinarith [hab]
  have hm : 0 < (t / (2 * Real.pi)) ^ ((σ - 1) / 2) / Real.log t *
      (1 - 4 / t ^ 2) := by positivity
  apply (mul_le_mul_iff_right₀ hm).mp
  convert hprod.trans_eq htarget.symm using 1 <;> ring

end TernaryGoldbach.RSBounds.BacklundStripNormalizer
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.BacklundBottomCertificates
section
open Complex Real Finset

namespace TernaryGoldbach.RSBounds.BacklundBottomCertificates
open TernaryGoldbach.Prelim.LogWalk

def logLo : ℕ → ℕ
  | 0 => 0
  | n + 1 => if n = 0 then 0 else logLo n + incrLo n

def logHi : ℕ → ℕ
  | 0 => 0
  | n + 1 => if n = 0 then 0 else logHi n + incrHi n

theorem log_bounds (n : ℕ) (hn : 1 ≤ n) :
    (logLo n : ℝ) ≤ 10 ^ 30 * Real.log n ∧
      10 ^ 30 * Real.log n ≤ (logHi n : ℝ) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn0 : n = 0
    · subst n
      simp [logLo, logHi]
    · have hn1 : 1 ≤ n := by omega
      obtain ⟨hl, hu⟩ := ih hn1
      obtain ⟨hil, hiu⟩ := incr_bounds hn1
      have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hlog : Real.log (n + 1 : ℕ) = Real.log n + Real.log (1 + (n : ℝ)⁻¹) := by
        rw [← Real.log_mul hnR.ne' (by positivity)]
        congr 1
        push_cast
        field_simp
      simp only [Nat.cast_add, Nat.cast_one] at hlog
      simp only [logLo, logHi, if_neg hn0, Nat.cast_add, Nat.cast_one]
      rw [hlog]
      constructor <;> linarith

def piLo : ℚ := 314159265358979323846 / 10 ^ 20
def piHi : ℚ := 314159265358979323847 / 10 ^ 20

def angleCheck (n m : ℕ) (q : ℚ) : Bool := decide
  (-(1 / 100000 : ℚ) ≤ 50 * (logLo n : ℚ) / 10 ^ 30 - q - m * piHi / 2 ∧
    50 * (logHi n : ℚ) / 10 ^ 30 - q - m * piLo / 2 ≤ 1 / 100000)

theorem angleCheck_sound {n m : ℕ} {q : ℚ} (hn : 1 ≤ n)
    (hc : angleCheck n m q = true) :
    |50 * Real.log n - ((q : ℝ) + m * Real.pi / 2)| ≤ 1 / 100000 := by
  have hc' : -(1 / 100000 : ℚ) ≤ 50 * (logLo n : ℚ) / 10 ^ 30 - q - m * piHi / 2 ∧
      50 * (logHi n : ℚ) / 10 ^ 30 - q - m * piLo / 2 ≤ 1 / 100000 :=
    of_decide_eq_true hc
  have hlo := Rat.cast_mono (K := ℝ) hc'.1
  have hhi := Rat.cast_mono (K := ℝ) hc'.2
  push_cast at hlo hhi
  obtain ⟨hl, hu⟩ := log_bounds n hn
  have hpiL : (piLo : ℝ) ≤ Real.pi := by
    norm_num [piLo]
    linarith [Real.pi_gt_d20]
  have hpiU : Real.pi ≤ (piHi : ℝ) := by
    norm_num [piHi]
    linarith [Real.pi_lt_d20]
  have hm0 : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have hml := mul_le_mul_of_nonneg_left hpiL hm0
  have hmu := mul_le_mul_of_nonneg_left hpiU hm0
  rw [abs_le]
  constructor <;> linarith

noncomputable def taylor (x : ℝ) : ℂ :=
  ∑ k ∈ Finset.range 8, ((x : ℂ) * I) ^ k / k.factorial

def cosPoly (x : ℚ) : ℚ := 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720
def sinPoly (x : ℚ) : ℚ := x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040

theorem taylor_eq (q : ℚ) :
    taylor (q : ℝ) = (cosPoly q : ℂ) + (sinPoly q : ℂ) * I := by
  unfold taylor cosPoly sinPoly
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  push_cast
  ring_nf
  simp
  ring

theorem exp_taylor_bound {x : ℝ} (hx : |x| ≤ 1) :
    ‖Complex.exp ((x : ℂ) * I) - taylor x‖ ≤ 1 / 30000 := by
  have hnorm : ‖(x : ℂ) * I‖ ≤ 1 := by simpa using hx
  have h := Complex.exp_bound hnorm (by norm_num : (0 : ℕ) < 8)
  have hp : |x| ^ 8 ≤ 1 := pow_le_one₀ (abs_nonneg _) hx
  norm_num [Nat.factorial] at h
  unfold taylor
  nlinarith

def cosRot (q : ℚ) (m : ℕ) : ℚ :=
  if m % 4 = 0 then cosPoly q else if m % 4 = 1 then -sinPoly q
  else if m % 4 = 2 then -cosPoly q else sinPoly q

def sinRot (q : ℚ) (m : ℕ) : ℚ :=
  if m % 4 = 0 then sinPoly q else if m % 4 = 1 then cosPoly q
  else if m % 4 = 2 then -sinPoly q else -cosPoly q

theorem taylor_mul_I_pow (q : ℚ) (m : ℕ) :
    taylor (q : ℝ) * I ^ m = (cosRot q m : ℂ) + (sinRot q m : ℂ) * I := by
  rw [taylor_eq, Complex.I_pow_eq_pow_mod]
  have hm : m % 4 < 4 := Nat.mod_lt m (by decide)
  interval_cases h : m % 4 <;> simp [cosRot, sinRot, h] <;> ring_nf <;> simp <;> ring

theorem rotated_taylor_bound {q : ℚ} (hq : |(q : ℝ)| ≤ 1) (m : ℕ) :
    ‖Complex.exp (((q : ℝ) + m * Real.pi / 2 : ℝ) * I) -
      ((cosRot q m : ℂ) + (sinRot q m : ℂ) * I)‖ ≤ 1 / 30000 := by
  rw [← taylor_mul_I_pow]
  have he : Complex.exp (((q : ℝ) + m * Real.pi / 2 : ℝ) * I) =
      Complex.exp ((q : ℂ) * I) * I ^ m := by
    push_cast
    rw [show ((q : ℂ) + m * Real.pi / 2) * I =
      (q : ℂ) * I + (m : ℂ) * (Real.pi / 2 * I) by ring,
      Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_div_two_mul_I]
  rw [he, ← sub_mul, norm_mul, norm_pow, Complex.norm_I, one_pow, mul_one]
  exact exp_taylor_bound hq

theorem trig_approx {n m : ℕ} {q : ℚ} (hn : 1 ≤ n)
    (hc : angleCheck n m q = true) (hq : |(q : ℝ)| ≤ 1) :
    |Real.cos (50 * Real.log n) - (cosRot q m : ℝ)| ≤ 1 / 10000 ∧
      |Real.sin (50 * Real.log n) - (sinRot q m : ℝ)| ≤ 1 / 10000 := by
  have ha := angleCheck_sound hn hc
  have ht := rotated_taylor_bound hq m
  have hr := (Complex.abs_re_le_norm _).trans ht
  have hi := (Complex.abs_im_le_norm _).trans ht
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_I_re, Complex.ratCast_re,
    Complex.ratCast_im, neg_zero, add_zero, Complex.exp_ofReal_mul_I_re] at hr
  simp only [Complex.sub_im, Complex.add_im, Complex.mul_I_im, Complex.ratCast_re,
    Complex.ratCast_im, zero_add, Complex.exp_ofReal_mul_I_im] at hi
  have hcr := (Real.abs_cos_sub_cos_le (50 * Real.log n)
    ((q : ℝ) + m * Real.pi / 2)).trans ha
  have hsi := (Real.abs_sin_sub_sin_le (50 * Real.log n)
    ((q : ℝ) + m * Real.pi / 2)).trans ha
  constructor
  · have h := abs_add_le (Real.cos (50 * Real.log n) -
      Real.cos ((q : ℝ) + m * Real.pi / 2))
      (Real.cos ((q : ℝ) + m * Real.pi / 2) - (cosRot q m : ℝ))
    rw [sub_add_sub_cancel] at h
    linarith
  · have h := abs_add_le (Real.sin (50 * Real.log n) -
      Real.sin ((q : ℝ) + m * Real.pi / 2))
      (Real.sin ((q : ℝ) + m * Real.pi / 2) - (sinRot q m : ℝ))
    rw [sub_add_sub_cancel] at h
    linarith

end TernaryGoldbach.RSBounds.BacklundBottomCertificates
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.BacklundBottomData
section
namespace TernaryGoldbach.RSBounds.BacklundBottomCertificates

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
def quarterTurns : ℕ → ℕ
  | 1 => 0
  | 2 => 22
  | 3 => 35
  | 4 => 44
  | 5 => 51
  | 6 => 57
  | 7 => 62
  | 8 => 66
  | 9 => 70
  | 10 => 73
  | 11 => 76
  | 12 => 79
  | 13 => 82
  | 14 => 84
  | 15 => 86
  | 16 => 88
  | 17 => 90
  | 18 => 92
  | 19 => 94
  | 20 => 95
  | _ => 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
def reducedAngle : ℕ → ℚ
  | 1 => 0
  | 2 => (312 / 3125)
  | 3 => (-47257 / 1000000)
  | 4 => (624 / 3125)
  | 5 => (361283 / 1000000)
  | 6 => (52583 / 1000000)
  | 7 => (-18773 / 200000)
  | 8 => (936 / 3125)
  | 9 => (-47257 / 500000)
  | 10 => (461123 / 1000000)
  | 11 => (514243 / 1000000)
  | 12 => (152423 / 1000000)
  | 13 => (-557831 / 1000000)
  | 14 => (239 / 40000)
  | 15 => (157013 / 500000)
  | 16 => (399359 / 1000000)
  | 17 => (144499 / 500000)
  | 18 => (2663 / 500000)
  | 19 => (-216453 / 500000)
  | 20 => (560963 / 1000000)
  | _ => 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
def amplitudeNumerator : ℕ → ℕ
  | 1 => 1000000
  | 2 => 707107
  | 3 => 577351
  | 4 => 500000
  | 5 => 447214
  | 6 => 408249
  | 7 => 377965
  | 8 => 353554
  | 9 => 333334
  | 10 => 316228
  | 11 => 301512
  | 12 => 288676
  | 13 => 277351
  | 14 => 267262
  | 15 => 258199
  | 16 => 250000
  | 17 => 242536
  | 18 => 235703
  | 19 => 229416
  | 20 => 223607
  | _ => 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
def rowCheck (n : ℕ) : Bool :=
  angleCheck n (quarterTurns n) (reducedAngle n) &&
    decide (|reducedAngle n| ≤ 1 ∧ 10 ^ 12 ≤ (amplitudeNumerator n) ^ 2 * n)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem all_rows_checked : (List.range' 1 20).all rowCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
def amplitudeLo (n : ℕ) : ℚ := 1 / n
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
def amplitudeHi (n : ℕ) : ℚ := (amplitudeNumerator n : ℚ) / 10 ^ 6

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
def realLo (n : ℕ) : ℚ := min
  (amplitudeLo n * (cosRot (reducedAngle n) (quarterTurns n) - 1 / 10000))
  (amplitudeHi n * (cosRot (reducedAngle n) (quarterTurns n) - 1 / 10000))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
def realHi (n : ℕ) : ℚ := max
  (amplitudeLo n * (cosRot (reducedAngle n) (quarterTurns n) + 1 / 10000))
  (amplitudeHi n * (cosRot (reducedAngle n) (quarterTurns n) + 1 / 10000))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
def sineLo (n : ℕ) : ℚ := min
  (amplitudeLo n * (sinRot (reducedAngle n) (quarterTurns n) - 1 / 10000))
  (amplitudeHi n * (sinRot (reducedAngle n) (quarterTurns n) - 1 / 10000))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
def sineHi (n : ℕ) : ℚ := max
  (amplitudeLo n * (sinRot (reducedAngle n) (quarterTurns n) + 1 / 10000))
  (amplitudeHi n * (sinRot (reducedAngle n) (quarterTurns n) + 1 / 10000))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
def weight (n : ℕ) : ℚ := if n = 20 then 1 / 2 else 1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem aggregate_checked :
    -(127 / 100 : ℚ) ≤ ∑ n ∈ Finset.Icc 1 20, weight n * realLo n ∧
    (∑ n ∈ Finset.Icc 1 20, weight n * realHi n) ≤ 159 / 100 ∧
    -(125 / 100 : ℚ) ≤ ∑ n ∈ Finset.Icc 1 20, weight n * sineLo n ∧
    (∑ n ∈ Finset.Icc 1 20, weight n * sineHi n) ≤ 125 / 100 := by decide +kernel

end TernaryGoldbach.RSBounds.BacklundBottomCertificates
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.BacklundBottomFiniteSum
section
open Complex Real Finset

namespace TernaryGoldbach.RSBounds.BacklundBottomCertificates

theorem row_checked {n : ℕ} (hn : n ∈ Finset.Icc 1 20) : rowCheck n = true := by
  obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
  have hm : n ∈ List.range' 1 20 := by
    rw [List.mem_range']
    exact ⟨n - 1, by omega, by omega⟩
  exact List.all_eq_true.mp all_rows_checked n hm

theorem amplitude_bounds {n : ℕ} (hn : n ∈ Finset.Icc 1 20)
    {σ : ℝ} (hσ0 : 1 / 2 ≤ σ) (hσ1 : σ ≤ 1) :
    (amplitudeLo n : ℝ) ≤ (n : ℝ) ^ (-σ) ∧
      (n : ℝ) ^ (-σ) ≤ (amplitudeHi n : ℝ) := by
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hn0 : 0 < n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hc := row_checked hn
  simp only [rowCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  have hc' := hc.2
  have hu := CenterNumerics.root_upper (n := n) (p := 1) (k := 2)
    (D := 10 ^ 6) (b := amplitudeNumerator n) hn0 (by norm_num) (by norm_num)
    (by norm_num; exact hc'.2)
  constructor
  · have hh := Real.rpow_le_rpow_of_exponent_le hnR (show (-1 : ℝ) ≤ -σ by linarith)
    simpa [amplitudeLo, Real.rpow_neg_one, one_div] using hh
  · have hh := Real.rpow_le_rpow_of_exponent_le hnR (show -σ ≤ -(1 / 2 : ℝ) by linarith)
    apply hh.trans
    norm_num [amplitudeHi] at hu ⊢
    exact hu

theorem interval_product_bounds {A B C D x y : ℝ}
    (hx0 : 0 ≤ x) (hxl : A ≤ x) (hxu : x ≤ B) (hyl : C ≤ y) (hyu : y ≤ D) :
    min (A * C) (B * C) ≤ x * y ∧ x * y ≤ max (A * D) (B * D) := by
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_left hyl hx0)
    by_cases hC : 0 ≤ C
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hxl hC)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hxu (le_of_not_ge hC))
  · apply le_trans (mul_le_mul_of_nonneg_left hyu hx0)
    by_cases hD : 0 ≤ D
    · exact (mul_le_mul_of_nonneg_right hxu hD).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_right hxl (le_of_not_ge hD)).trans (le_max_left _ _)

theorem power_components {n : ℕ} (hn : 1 ≤ n) (σ : ℝ) :
    ((n : ℂ) ^ (-((σ : ℂ) + 50 * I))).re =
      (n : ℝ) ^ (-σ) * Real.cos (50 * Real.log n) ∧
    ((n : ℂ) ^ (-((σ : ℂ) + 50 * I))).im =
      -((n : ℝ) ^ (-σ) * Real.sin (50 * Real.log n)) := by
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
  have hl : Complex.log (n : ℂ) = (Real.log n : ℂ) := by
    simpa using (Complex.ofReal_log hnR.le).symm
  have he : Complex.log (n : ℂ) * (-((σ : ℂ) + 50 * I)) =
      ((-σ * Real.log n : ℝ) : ℂ) + ((-(50 * Real.log n) : ℝ) : ℂ) * I := by
    rw [hl]
    push_cast
    ring
  have hp : (n : ℂ) ^ (-((σ : ℂ) + 50 * I)) =
      Complex.exp (((-σ * Real.log n : ℝ) : ℂ) + ((-(50 * Real.log n) : ℝ) : ℂ) * I) := by
    rw [Complex.cpow_def_of_ne_zero hnC, he]
  have hlr : (Complex.log (n : ℂ)).re = Real.log n := by rw [hl]; rfl
  have hli : (Complex.log (n : ℂ)).im = 0 := by rw [hl]; rfl
  constructor <;> rw [hp] <;>
    simp [Complex.exp_re, Complex.exp_im, Real.rpow_def_of_pos hnR, hlr, hli, mul_comm]

theorem term_rectangle {n : ℕ} (hn : n ∈ Finset.Icc 1 20)
    {σ : ℝ} (hσ0 : 1 / 2 ≤ σ) (hσ1 : σ ≤ 1) :
    (realLo n : ℝ) ≤ ((n : ℂ) ^ (-((σ : ℂ) + 50 * I))).re ∧
      ((n : ℂ) ^ (-((σ : ℂ) + 50 * I))).re ≤ (realHi n : ℝ) ∧
    (sineLo n : ℝ) ≤ -((n : ℂ) ^ (-((σ : ℂ) + 50 * I))).im ∧
      -((n : ℂ) ^ (-((σ : ℂ) + 50 * I))).im ≤ (sineHi n : ℝ) := by
  have hn1 := (Finset.mem_Icc.mp hn).1
  have hc := row_checked hn
  simp only [rowCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  have hq : |(reducedAngle n : ℝ)| ≤ 1 := by
    exact_mod_cast hc.2.1
  obtain ⟨hcos, hsin⟩ := trig_approx hn1 hc.1 hq
  rw [abs_le] at hcos hsin
  obtain ⟨ha, hb⟩ := amplitude_bounds hn hσ0 hσ1
  have hnn := Real.rpow_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (-σ)
  have hR := interval_product_bounds hnn ha hb
    (show (cosRot (reducedAngle n) (quarterTurns n) : ℝ) - 1 / 10000 ≤
      Real.cos (50 * Real.log n) by linarith)
    (show Real.cos (50 * Real.log n) ≤
      (cosRot (reducedAngle n) (quarterTurns n) : ℝ) + 1 / 10000 by linarith)
  have hI := interval_product_bounds hnn ha hb
    (show (sinRot (reducedAngle n) (quarterTurns n) : ℝ) - 1 / 10000 ≤
      Real.sin (50 * Real.log n) by linarith)
    (show Real.sin (50 * Real.log n) ≤
      (sinRot (reducedAngle n) (quarterTurns n) : ℝ) + 1 / 10000 by linarith)
  obtain ⟨hr, hi⟩ := power_components hn1 σ
  rw [hr, hi, neg_neg]
  exact ⟨by simpa [realLo] using hR.1, by simpa [realHi] using hR.2,
    by simpa [sineLo] using hI.1, by simpa [sineHi] using hI.2⟩

noncomputable def finitePart (σ : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 20, (weight n : ℂ) * (n : ℂ) ^ (-((σ : ℂ) + 50 * I))

theorem finitePart_rectangle {σ : ℝ} (hσ0 : 1 / 2 ≤ σ) (hσ1 : σ ≤ 1) :
    -(127 / 100 : ℝ) ≤ (finitePart σ).re ∧ (finitePart σ).re ≤ 159 / 100 ∧
      -(125 / 100 : ℝ) ≤ -(finitePart σ).im ∧ -(finitePart σ).im ≤ 125 / 100 := by
  have hw (n : ℕ) : 0 ≤ (weight n : ℝ) := by unfold weight; split_ifs <;> norm_num
  have h1 : (∑ n ∈ Finset.Icc 1 20, (weight n : ℝ) * (realLo n : ℝ)) ≤ (finitePart σ).re := by
    simp only [finitePart, Complex.re_sum, Complex.mul_re, Complex.ratCast_re,
      Complex.ratCast_im, zero_mul, sub_zero]
    exact Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_left
      (term_rectangle hn hσ0 hσ1).1 (hw n)
  have h2 : (finitePart σ).re ≤ ∑ n ∈ Finset.Icc 1 20, (weight n : ℝ) * (realHi n : ℝ) := by
    simp only [finitePart, Complex.re_sum, Complex.mul_re, Complex.ratCast_re,
      Complex.ratCast_im, zero_mul, sub_zero]
    exact Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_left
      (term_rectangle hn hσ0 hσ1).2.1 (hw n)
  have h3 : (∑ n ∈ Finset.Icc 1 20, (weight n : ℝ) * (sineLo n : ℝ)) ≤ -(finitePart σ).im := by
    simp only [finitePart, Complex.im_sum, Complex.mul_im, Complex.ratCast_re,
      Complex.ratCast_im, zero_mul, add_zero, ← Finset.sum_neg_distrib, ← mul_neg]
    exact Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_left
      (term_rectangle hn hσ0 hσ1).2.2.1 (hw n)
  have h4 : -(finitePart σ).im ≤ ∑ n ∈ Finset.Icc 1 20, (weight n : ℝ) * (sineHi n : ℝ) := by
    simp only [finitePart, Complex.im_sum, Complex.mul_im, Complex.ratCast_re,
      Complex.ratCast_im, zero_mul, add_zero, ← Finset.sum_neg_distrib, ← mul_neg]
    exact Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_left
      (term_rectangle hn hσ0 hσ1).2.2.2 (hw n)
  have ha : -(127 / 100 : ℝ) ≤ ∑ n ∈ Finset.Icc 1 20, (weight n : ℝ) * (realLo n : ℝ) := by
    have hh := Rat.cast_mono (K := ℝ) aggregate_checked.1
    push_cast at hh
    exact hh
  have hb : (∑ n ∈ Finset.Icc 1 20, (weight n : ℝ) * (realHi n : ℝ)) ≤ 159 / 100 := by
    have hh := Rat.cast_mono (K := ℝ) aggregate_checked.2.1
    push_cast at hh
    exact hh
  have hc : -(125 / 100 : ℝ) ≤ ∑ n ∈ Finset.Icc 1 20, (weight n : ℝ) * (sineLo n : ℝ) := by
    have hh := Rat.cast_mono (K := ℝ) aggregate_checked.2.2.1
    push_cast at hh
    exact hh
  have hd : (∑ n ∈ Finset.Icc 1 20, (weight n : ℝ) * (sineHi n : ℝ)) ≤ 125 / 100 := by
    have hh := Rat.cast_mono (K := ℝ) aggregate_checked.2.2.2
    push_cast at hh
    exact hh
  exact ⟨ha.trans h1, h2.trans hb, hc.trans h3, h4.trans hd⟩

theorem finitePart_norm_le {σ : ℝ} (hσ0 : 1 / 2 ≤ σ) (hσ1 : σ ≤ 1) :
    ‖finitePart σ‖ ≤ 2.03 := by
  obtain ⟨hlr, hur, hli, hui⟩ := finitePart_rectangle hσ0 hσ1
  have hr : (finitePart σ).re ^ 2 ≤ (1.59 : ℝ) ^ 2 := by nlinarith
  have hi : (finitePart σ).im ^ 2 ≤ (1.25 : ℝ) ^ 2 := by nlinarith
  have hn := Complex.sq_norm_sub_sq_im (finitePart σ)
  nlinarith [norm_nonneg (finitePart σ)]

theorem finitePart_eq (σ : ℝ) :
    finitePart σ = (∑ n ∈ Finset.range 20, (n : ℂ) ^ (-((σ : ℂ) + 50 * I))) +
      (20 : ℂ) ^ (-((σ : ℂ) + 50 * I)) / 2 := by
  have hs0 : -((σ : ℂ) + 50 * I) ≠ 0 := by
    intro he
    have hh := congrArg Complex.im he
    norm_num at hh
  have hsets : Finset.Icc (1 : ℕ) 20 = insert 20 (Finset.Icc 1 19) := by ext n; simp; omega
  have hsets' : Finset.Icc (1 : ℕ) 19 = Finset.Ico 1 20 := by ext n; simp; omega
  have hsum : (∑ n ∈ Finset.Icc 1 19, (weight n : ℂ) *
      (n : ℂ) ^ (-((σ : ℂ) + 50 * I))) =
      ∑ n ∈ Finset.Icc (1 : ℕ) 19, (n : ℂ) ^ (-((σ : ℂ) + 50 * I)) := by
    apply Finset.sum_congr rfl
    intro n hn
    have hn20 : n ≠ 20 := by have := (Finset.mem_Icc.mp hn).2; omega
    simp [weight, hn20]
  rw [finitePart, hsets, Finset.sum_insert (by decide), hsum, hsets',
    Finset.sum_Ico_eq_sub _ (by decide)]
  simp only [Finset.sum_range_one, Nat.cast_zero, Complex.zero_cpow hs0, sub_zero]
  norm_num [weight, Finset.sum_range_one, hs0]
  ring

theorem zeta_bottom_bound {σ : ℝ} (hσ0 : 1 / 2 ≤ σ) (hσ1 : σ ≤ 1) :
    ‖riemannZeta ((σ : ℂ) + 50 * I)‖ ≤ 3.75 := by
  let s : ℂ := (σ : ℂ) + 50 * I
  have hsr : s.re = σ := by simp [s]
  have hsi : s.im = 50 := by simp [s]
  have hs0 : 0 < s.re := by rw [hsr]; linarith
  have hs1 : s ≠ 1 := by intro he; have := congrArg Complex.im he; simp [hsi] at this
  have hn1 : ‖s‖ ≤ 50.01 := by
    have hh := Complex.sq_norm_sub_sq_im s
    rw [hsr, hsi] at hh
    nlinarith [norm_nonneg s]
  have hn2 : ‖s + 1‖ ≤ 50.04 := by
    have hh := Complex.sq_norm_sub_sq_im (s + 1)
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
      hsr, hsi, add_zero] at hh
    nlinarith [norm_nonneg (s + 1)]
  have hp : ‖s * (s + 1)‖ ≤ 50.01 * 50.04 := by
    rw [norm_mul]
    exact mul_le_mul hn1 hn2 (norm_nonneg _) (by norm_num)
  have ha : (20 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 0.223607 := by
    have hh := (amplitude_bounds (n := 20) (by decide)
      (σ := 1 / 2) (by norm_num) (by norm_num)).2
    norm_num [amplitudeHi, amplitudeNumerator] at hh ⊢
    exact hh
  have hpow : (20 : ℝ) ^ (-σ - 1) ≤ 0.01118035 := by
    have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 20)
      (show -σ - 1 ≤ -(1 / 2 : ℝ) + -1 by linarith)
    rw [Real.rpow_add (by norm_num), Real.rpow_neg_one] at hh
    nlinarith
  have hmainpow : (20 : ℝ) ^ (1 - σ) ≤ 4.473 := by
    have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 20)
      (show 1 - σ ≤ (1 / 2 : ℝ) by linarith)
    rw [← Real.sqrt_eq_rpow] at hh
    exact hh.trans ((Real.sqrt_le_left (by norm_num)).mpr (by norm_num))
  have hd : (50 : ℝ) ≤ ‖s - 1‖ := by
    simpa [hsi] using Complex.abs_im_le_norm (s - 1)
  let a : ℂ := (20 : ℂ) ^ (1 - s) / (s - 1)
  let b : ℂ := s * (20 : ℂ) ^ (-s - 1) / 12
  have hpowNorm (z : ℂ) : ‖(20 : ℂ) ^ z‖ = (20 : ℝ) ^ z.re := by
    simpa using Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 20) z
  have hna : ‖a‖ ≤ 0.08946 := by
    have he : ‖a‖ = (20 : ℝ) ^ (1 - σ) / ‖s - 1‖ := by
      simp [a, norm_div, hpowNorm, hsr]
    rw [he]
    apply (div_le_iff₀ (by linarith : 0 < ‖s - 1‖)).mpr
    nlinarith
  have hnb : ‖b‖ ≤ 0.047 := by
    have he : ‖b‖ = ‖s‖ * (20 : ℝ) ^ (-σ - 1) / 12 := by
      simp [b, norm_div, norm_mul, hpowNorm, hsr]
    rw [he]
    have hh := mul_le_mul hn1 hpow
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 20) _) (by norm_num)
    linarith
  have hcoef : ‖s * (s + 1)‖ / (12 * (σ + 1)) ≤ (50.01 * 50.04 : ℝ) / 18 := by
    apply (div_le_div_iff₀ (by linarith : 0 < 12 * (σ + 1)) (by norm_num)).mpr
    nlinarith
  have htail : ‖s * (s + 1)‖ / (12 * (σ + 1)) * (20 : ℝ) ^ (-σ - 1) ≤ 1.555 := by
    calc
      _ ≤ ((50.01 * 50.04 : ℝ) / 18) * 0.01118035 := mul_le_mul hcoef hpow
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 20) _) (by norm_num)
      _ ≤ _ := by norm_num
  let R : ℂ := riemannZeta s - finitePart σ - a - b
  have hR : ‖R‖ ≤ 1.555 := by
    have hh := BacklundZetaBoundary.zeta_second_order_remainder_explicit_of_pos
      hs0 hs1 (N := 20) (by decide)
    norm_num only [Nat.cast_ofNat] at hh
    rw [hsr] at hh
    have he : riemannZeta s - (∑ k ∈ Finset.range 20, (k : ℂ) ^ (-s)) -
        (20 : ℂ) ^ (-s) / 2 - (20 : ℂ) ^ (1 - s) / (s - 1) -
        s * (20 : ℂ) ^ (-s - 1) / 12 = R := by
      dsimp [R, a, b]
      rw [finitePart_eq]
      dsimp [s]
      ring
    rw [he] at hh
    exact hh.trans htail
  have hH := finitePart_norm_le hσ0 hσ1
  have htri : ‖riemannZeta s‖ ≤ ‖finitePart σ‖ + ‖a‖ + ‖b‖ + ‖R‖ := by
    calc
      _ = ‖finitePart σ + a + b + R‖ := by congr 1; dsimp [R]; ring
      _ ≤ ‖finitePart σ + a + b‖ + ‖R‖ := norm_add_le _ _
      _ ≤ ‖finitePart σ + a‖ + ‖b‖ + ‖R‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ‖finitePart σ‖ + ‖a‖ + ‖b‖ + ‖R‖ := by gcongr; exact norm_add_le _ _
  change ‖riemannZeta s‖ ≤ 3.75
  linarith

theorem norm_zeta_height_fifty_le {σ : ℝ} (hσ0 : 1 / 2 ≤ σ) (hσ1 : σ ≤ 1) :
    ‖riemannZeta ((σ : ℂ) + (50 : ℂ) * I)‖ ≤ 3.75 :=
  zeta_bottom_bound hσ0 hσ1

end TernaryGoldbach.RSBounds.BacklundBottomCertificates
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

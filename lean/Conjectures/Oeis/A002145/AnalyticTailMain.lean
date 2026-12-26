import Mathlib
import Conjectures.Oeis.A002145.AnalyticTailMinor

/- Major-arc main term, truncation tail, non-prime removal, and tail_mod4_from_1e18
   for OEIS A002145. Apache License 2.0. -/

noncomputable section
open Real Complex MeasureTheory Finset Filter ArithmeticFunction TernaryGoldbach GoldbachEnergy GoldbachSingular
open scoped ArithmeticFunction Topology Interval

namespace A002145Analytic

open A002145Poisson A002145PoissonData TernaryGoldbach.Explicit

private theorem exp_4144_half_ge : (996000000 : ℝ) ≤ Real.exp (41.44 / 2) :=
  exp_ge_pow_taylor _ 20 0.72 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem major_extra_le {N δ : ℝ} (hn : (10 : ℝ) ^ 18 ≤ N)
    {q₁ q₂ : ℕ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hrel : q₂ ≤ 4 * q₁)
    (hr : (q₁ : ℝ) ≤ Qmaj1 N) (hsz_hi : twistSz |δ| ≤ 130 * Real.log N) :
    ((Real.log q₁ / Real.log 2) * (1 + Real.log N) + Real.sqrt q₁ * (extraBudget q₁ N δ + (Real.log q₁ / Real.log 2) * (1 + Real.log N)) +
     ((Real.log q₂ / Real.log 2) * (1 + Real.log N) + Real.sqrt q₂ * (extraBudget q₂ N δ + (Real.log q₂ / Real.log 2) * (1 + Real.log N)))) / 2 ≤
    0.0001 * N / Real.log N := by
  have hN0 : 0 < N := by linarith
  have hL := log_1e18 hn
  have hL0 : 0 < Real.log N := by linarith
  have hq_le : ∀ q : ℕ, (q = q₁ ∨ q = q₂) → (q : ℝ) ≤ 24 * (Real.log N) ^ 2 := by
    have hq2l : (q₂ : ℝ) ≤ 24 * (Real.log N) ^ 2 := by
      have := (by exact_mod_cast hrel : (q₂ : ℝ) ≤ 4 * (q₁ : ℝ)); unfold Qmaj1 at hr; linarith
    intro q hq; rcases hq with rfl | rfl
    · unfold Qmaj1 at hr; linarith
    · exact hq2l
  have hl2 : (0.69 : ℝ) ≤ Real.log 2 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    exact exp_le_pow_taylor 0.69 0 0.69 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hl5 : (1.6 : ℝ) ≤ Real.log 5 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    exact exp_le_pow_taylor 1.6 1 0.6 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hL4 : 2 * 10 ^ 6 * (Real.log N) ^ 4 ≤ 0.0001 * N := by
    have hsc : (Real.log N) ^ 3 / Real.exp (Real.log N / 2) ≤ 41.44 ^ 3 / Real.exp (41.44 / 2) :=
      l3_exp_anti (by norm_num) hL
    have he : (996000000 : ℝ) ≤ Real.exp (41.44 / 2) := exp_4144_half_ge
    have h3 : (Real.log N) ^ 3 ≤ (41.44 ^ 3 / 996000000) * Real.exp (Real.log N / 2) := by
      have := (div_le_iff₀ (Real.exp_pos _)).mp (hsc.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) he)); linarith
    have h1 : Real.log N ≤ (41.44 ^ 3 / (996000000 * 41.44 ^ 2)) * Real.exp (Real.log N / 2) := by
      have h41 : 41.44 ^ 2 * Real.log N ≤ (Real.log N) ^ 3 := by
        have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hL 2) hL0.le
        rw [show Real.log N ^ 2 * Real.log N = Real.log N ^ 3 by ring] at this
        exact this
      linarith only [h41, h3]
    have hN_half : N = Real.exp (Real.log N / 2) * Real.exp (Real.log N / 2) := by
      rw [← Real.exp_add]; ring_nf; exact (Real.exp_log hN0).symm
    have hmul := mul_le_mul h3 h1 hL0.le (by positivity)
    have hc : (2 * 10 ^ 6 : ℝ) * (41.44 ^ 3 / 996000000) * (41.44 ^ 3 / (996000000 * 41.44 ^ 2)) ≤ 0.0001 := by norm_num
    calc 2 * 10 ^ 6 * (Real.log N) ^ 4 = (2 * 10 ^ 6) * ((Real.log N) ^ 3 * Real.log N) := by ring
      _ ≤ (2 * 10 ^ 6) * ((41.44 ^ 3 / 996000000 * Real.exp (Real.log N / 2)) *
            (41.44 ^ 3 / (996000000 * 41.44 ^ 2) * Real.exp (Real.log N / 2))) :=
          mul_le_mul_of_nonneg_left hmul (by norm_num)
      _ = ((2 * 10 ^ 6) * (41.44 ^ 3 / 996000000) * (41.44 ^ 3 / (996000000 * 41.44 ^ 2))) *
            (Real.exp (Real.log N / 2) * Real.exp (Real.log N / 2)) := by ring
      _ ≤ 0.0001 * (Real.exp (Real.log N / 2) * Real.exp (Real.log N / 2)) :=
          mul_le_mul_of_nonneg_right hc (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      _ = 0.0001 * N := by rw [← hN_half]
  have hlog24 : Real.log (24 : ℝ) ≤ 4 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    exact exp_ge_pow_taylor 4 4 0 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hlog7 : Real.log (7 : ℝ) ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    exact exp_ge_pow_taylor 2 2 0 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hlog10 : Real.log (10 : ℝ) ≤ 2.35 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    exact exp_ge_pow_taylor 2.35 2 0.35 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hns : ‖twistRate δ‖ = twistSz |δ| := by
    unfold twistSz; rw [← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
    simp only [twistRate, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_im, mul_zero, mul_one, sub_zero, Complex.sub_im, Complex.one_im,
      Complex.mul_im, add_zero, zero_sub, mul_neg, neg_mul, neg_neg]
    congr 1; rw [mul_pow, mul_pow, sq_abs]; ring
  have hterm_maj : ∀ q : ℕ, 0 < q → (q = q₁ ∨ q = q₂) →
      (Real.log q / Real.log 2) * (1 + Real.log N) +
        Real.sqrt q * (extraBudget q N δ + (Real.log q / Real.log 2) * (1 + Real.log N)) ≤
      0.0001 * N / Real.log N := by
    intro q hq hqc
    have hql := hq_le q hqc
    have hlogq : Real.log (q : ℝ) ≤ 2 * Real.log (Real.log N) + 4 := by
      refine (Real.log_le_log (by exact_mod_cast hq) hql).trans ?_
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      push_cast; linarith only [hlog24]
    have hlogq_L : Real.log (q : ℝ) ≤ 3 * Real.log N := by
      have := Real.log_le_sub_one_of_pos hL0; linarith only [hlogq, this, hL]
    have hDN_L : DN q ≤ 30 * Real.log N + 8 := (DN_le_10log hq).trans (by linarith only [hlogq_L])
    have hsq_q : Real.sqrt q ≤ 5 * Real.log N := by
      rw [Real.sqrt_le_iff]; constructor <;> [positivity; nlinarith [hql, hL] ]
    have hlog_tz : ‖Complex.log (N : ℂ) - Complex.log (twistRate δ)‖ ≤ 2 * Real.log N + 10 := by
      have h1 : ‖Complex.log (N : ℂ)‖ = Real.log N := by
        rw [← Complex.ofReal_log hN0.le, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hL0.le]
      have h2 : ‖Complex.log (twistRate δ)‖ ≤ Real.log (twistSz |δ|) + π := by
        have htri := Complex.norm_le_abs_re_add_abs_im (Complex.log (twistRate δ))
        rw [Complex.log_re, Complex.log_im, hns, abs_of_nonneg (Real.log_nonneg (hns ▸ (twist_norm_bounds δ).1))] at htri
        linarith only [htri, Complex.abs_arg_le_pi (twistRate δ)]
      have htz_N : twistSz |δ| ≤ 7 * N := by
        have := Real.log_le_sub_one_of_pos (div_pos hN0 (by norm_num : (0 : ℝ) < 100))
        rw [Real.log_div hN0.ne' (by norm_num)] at this
        have h100 : Real.log (100 : ℝ) ≤ 5 := by
          rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith only [hlog10]
        linarith only [hsz_hi, this, h100, hn]
      have hl_tz : Real.log (twistSz |δ|) ≤ Real.log N + 2 := by
        refine (Real.log_le_log (lt_of_lt_of_le zero_lt_one (hns ▸ (twist_norm_bounds δ).1)) htz_N).trans ?_
        rw [Real.log_mul (by norm_num) hN0.ne']; linarith only [hlog7]
      exact (norm_sub_le _ _).trans (by linarith only [h1, h2, hl_tz, Real.pi_lt_d6])
    have hcb_bd : contourBudget (DN q) N δ / (2 * π) ≤ 200000 * (Real.log N) ^ 2 := by
      unfold contourBudget leftCoeff
      have hg0 : 0 < gapAngle (twistRate δ) :=
        (one_div_pos.mpr (lt_of_lt_of_le zero_lt_one (twist_norm_bounds δ).1)).trans_le (inverse_norm_le_gap δ)
      have hgap : 1 / gapAngle (twistRate δ) ≤ twistSz |δ| := by
        rw [← hns]; exact (div_le_iff₀ hg0).mpr (by
          have h1 := inverse_norm_le_gap δ
          have hp : 0 < ‖twistRate δ‖ := lt_of_lt_of_le zero_lt_one (twist_norm_bounds δ).1
          rw [div_le_iff₀ hp] at h1; linarith only [h1])
      have hDN_nn : 0 ≤ DN q := by
        unfold DN; apply Real.log_nonneg; rw [le_div_iff₀ (by norm_num)]
        have hq1r : (1 : ℝ) ≤ q := by exact_mod_cast hq
        have hp9 : (1 : ℝ) ≤ (q : ℝ) ^ 9 := one_le_pow₀ hq1r
        have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp9 (by norm_num : (0 : ℝ) ≤ 512)) (by linarith only [hq1r] : (0 : ℝ) ≤ (q : ℝ) + 1)
        linarith only [h1, hq1r]
      have hfac : (2 / Real.log 2 + 4.8) * (2 * (DN q + 37) + 2.6) ≤ 600 * Real.log N := by
        have hlc : 2 / Real.log 2 + 4.8 ≤ 7.7 := by
          have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by norm_num) hl2; linarith only [this]
        have hm := mul_le_mul hlc (by linarith only [hDN_L] : 2 * (DN q + 37) + 2.6 ≤ 60 * Real.log N + 93) (by linarith only [hDN_nn]) (by norm_num)
        linarith only [hm, hL]
      have hrat : (Real.sqrt ‖twistRate δ‖ + Real.sqrt N) * N ^ (-(1 / 2) : ℝ) ≤ 2 := by
        rw [Real.rpow_neg hN0.le, ← Real.sqrt_eq_rpow, add_mul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hN0).ne', hns]
        have htzN : twistSz |δ| ≤ N := by
          have h1 := Real.log_le_sub_one_of_pos (div_pos hN0 (by norm_num : (0 : ℝ) < 1000))
          rw [Real.log_div hN0.ne' (by norm_num)] at h1
          have h1000 : Real.log (1000 : ℝ) ≤ 8 := by
            rw [show (1000 : ℝ) = 10 ^ 3 by norm_num, Real.log_pow]; push_cast; linarith only [hlog10]
          linarith only [hsz_hi, h1, h1000, hn]
        have hle1 : Real.sqrt (twistSz |δ|) * (Real.sqrt N)⁻¹ ≤ 1 := by
          rw [← div_eq_mul_inv, div_le_one (Real.sqrt_pos.mpr hN0)]; exact Real.sqrt_le_sqrt htzN
        linarith only [hle1]
      have hsq2p : Real.sqrt (2 * π) * 2 / (2 * π) ≤ 0.8 := by
        have hsp : 0 < Real.sqrt (2 * π) := Real.sqrt_pos.mpr (by linarith only [Real.pi_pos])
        have hsq : Real.sqrt (2 * π) * Real.sqrt (2 * π) = 2 * π := Real.mul_self_sqrt (by linarith only [Real.pi_pos])
        have heq : Real.sqrt (2 * π) * 2 / (2 * π) = 2 / Real.sqrt (2 * π) := by
          rw [div_eq_div_iff (by intro h; linarith only [Real.pi_pos, h]) hsp.ne']
          calc Real.sqrt (2 * π) * 2 * Real.sqrt (2 * π) = 2 * (Real.sqrt (2 * π) * Real.sqrt (2 * π)) := by ring
            _ = 2 * (2 * π) := by rw [hsq]
        rw [heq, div_le_iff₀ hsp]
        have : (2.5 : ℝ) ≤ Real.sqrt (2 * π) := by
          rw [Real.le_sqrt (by norm_num) (by linarith only [Real.pi_pos])]; linarith only [Real.pi_gt_d6]
        linarith only [this]
      have h1nn : 0 ≤ (2 / Real.log 2 + 4.8) * (2 * (DN q + 37) + 2.6) := by
        have hl2p : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
        exact mul_nonneg (by positivity) (by linarith only [hDN_nn])
      have h12 := mul_le_mul hfac hsq2p (by positivity) (by linarith only [hL])
      have h123 := mul_le_mul h12 hrat (by positivity) (by linarith only [hL])
      have h1234 := mul_le_mul h123 (hgap.trans hsz_hi) (by positivity) (by linarith only [hL])
      have heq_l : (2 / Real.log 2 + 4.8) * (2 * (DN q + 37) + 2.6) * Real.sqrt (2 * π) *
          (Real.sqrt ‖twistRate δ‖ + Real.sqrt N) * N ^ (-(1 / 2) : ℝ) * (2 / gapAngle (twistRate δ)) / (2 * π) =
          ((2 / Real.log 2 + 4.8) * (2 * (DN q + 37) + 2.6)) *
            (Real.sqrt (2 * π) * 2 / (2 * π)) *
            ((Real.sqrt ‖twistRate δ‖ + Real.sqrt N) * N ^ (-(1 / 2) : ℝ)) *
            (1 / gapAngle (twistRate δ)) := by ring
      rw [heq_l]
      have hnum : (600 * Real.log N) * 0.8 * 2 * (130 * Real.log N) = 124800 * (Real.log N) ^ 2 := by ring
      linarith only [h1234, hnum, sq_nonneg (Real.log N)]
    have hBP_L : Real.log (BP q 0 / 0.355) / Real.log 5 ≤ 25 * Real.log N := by
      have h1 : BP q 0 / 0.355 ≤ (10 : ℝ) ^ 17 * (q : ℝ) ^ 10 := by
        unfold BP; rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have hq1' : (1 : ℝ) ≤ q := by exact_mod_cast hq
        have hqp : (q : ℝ) ^ 9 * ((q : ℝ) + 1) ≤ 2 * (q : ℝ) ^ 10 := by nlinarith [pow_nonneg (by linarith only [hq1'] : (0 : ℝ) ≤ q) 9]
        have hc : 1400 * (|0| + 22) * (1.25 * (|0| + 11) : ℝ) ^ (10 : ℕ) / 0.355 * 2 ≤ (10 : ℝ) ^ 17 := by norm_num
        calc 1400 * (q : ℝ) ^ 9 * ((q : ℝ) + 1) * (|0| + 22) * (1.25 * (|0| + 11)) ^ (10 : ℕ) / 0.355
            = (1400 * (|0| + 22) * (1.25 * (|0| + 11) : ℝ) ^ (10 : ℕ) / 0.355) * ((q : ℝ) ^ 9 * ((q : ℝ) + 1)) := by ring
          _ ≤ (1400 * (|0| + 22) * (1.25 * (|0| + 11) : ℝ) ^ (10 : ℕ) / 0.355) * (2 * (q : ℝ) ^ 10) :=
              mul_le_mul_of_nonneg_left hqp (by norm_num)
          _ ≤ (10 : ℝ) ^ 17 * (q : ℝ) ^ 10 := by
              have := mul_le_mul_of_nonneg_right hc (pow_nonneg (by linarith only [hq1'] : (0 : ℝ) ≤ q) 10); linarith only [this]
      have hl1 := Real.log_le_log (by unfold BP; positivity) h1
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at hl1
      push_cast at hl1
      have hbl : Real.log (BP q 0 / 0.355) ≤ 40 + 30 * Real.log N := by linarith only [hl1, hlog10, hlogq_L]
      rw [div_le_iff₀ (Real.log_pos (by norm_num))]
      have h1' := mul_le_mul_of_nonneg_left hl5 (by linarith only [hL] : 0 ≤ 25 * Real.log N)
      linarith only [hbl, h1', hL]
    have hD_L : (Real.log q / Real.log 2) * (1 + Real.log N) ≤ 10 * (Real.log N) ^ 2 := by
      have hd : Real.log q / Real.log 2 ≤ 5 * Real.log N := by
        rw [div_le_iff₀ (Real.log_pos (by norm_num))]
        have := mul_le_mul_of_nonneg_left hl2 (by linarith only [hL] : 0 ≤ 5 * Real.log N)
        linarith only [hlogq_L, this, hL]
      have hm := mul_le_mul hd (by linarith only [hL] : 1 + Real.log N ≤ 2 * Real.log N) (by linarith only [hL]) (by linarith only [hL])
      linarith only [hm]
    have hmax : max 1 (q : ℝ) = (q : ℝ) := max_eq_right (by exact_mod_cast hq)
    have htot : (Real.log q / Real.log 2) * (1 + Real.log N) +
        Real.sqrt q * (extraBudget q N δ + (Real.log q / Real.log 2) * (1 + Real.log N)) ≤
        2 * 10 ^ 6 * (Real.log N) ^ 3 := by
      unfold extraBudget; rw [hmax]
      have hmBP := mul_le_mul hBP_L hlog_tz (norm_nonneg _) (by linarith only [hL])
      have hBP2 : (25 * Real.log N) * (2 * Real.log N + 10) ≤ 60 * (Real.log N) ^ 2 := by
        have := mul_le_mul_of_nonneg_right hL (by linarith only [hL] : 0 ≤ Real.log N); linarith only [this, hL]
      have hinner : Real.log (BP q 0 / 0.355) / Real.log 5 * ‖Complex.log (N : ℂ) - Complex.log (twistRate δ)‖ +
          contourBudget (DN q) N δ / (2 * π) + 7 + (3.0 * Real.log (q : ℝ) + 16.0) +
          (Real.log q / Real.log 2) * (1 + Real.log N) ≤ 250000 * (Real.log N) ^ 2 := by
        have := mul_le_mul_of_nonneg_right hL (by linarith only [hL] : 0 ≤ Real.log N)
        linarith only [hmBP, hBP2, hcb_bd, hlogq_L, hD_L, this, hL]
      have hsq_ge : 1 ≤ Real.sqrt q := by rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]; exact_mod_cast hq
      have hD_sq : (Real.log q / Real.log 2) * (1 + Real.log N) ≤ Real.sqrt q * (10 * (Real.log N) ^ 2) :=
        hD_L.trans (le_mul_of_one_le_left (by positivity) hsq_ge)
      have hadd := add_le_add hD_sq (mul_le_mul_of_nonneg_left hinner (Real.sqrt_nonneg q))
      have hpos3 : 0 ≤ (Real.log N) ^ 3 := pow_nonneg hL0.le 3
      have hstep : Real.sqrt q * (250010 * (Real.log N) ^ 2) ≤ 1300000 * (Real.log N) ^ 3 := by
        have hm := mul_le_mul_of_nonneg_right hsq_q (by positivity : 0 ≤ 250010 * (Real.log N) ^ 2)
        have hpow3' : 5 * Real.log N * (250010 * (Real.log N) ^ 2) = 1250050 * (Real.log N) ^ 3 := by ring
        linarith only [hm, hpow3', hpos3]
      have hadd2 : Real.sqrt q * (10 * (Real.log N) ^ 2) + Real.sqrt q * (250000 * (Real.log N) ^ 2) =
          Real.sqrt q * (250010 * (Real.log N) ^ 2) := by ring
      linarith only [hadd, hadd2, hstep, hpos3]
    exact htot.trans ((le_div_iff₀ hL0).mpr (by
      rw [show 2 * 10 ^ 6 * (Real.log N) ^ 3 * Real.log N = 2 * 10 ^ 6 * (Real.log N) ^ 4 by ring]
      exact hL4))
  linarith only [hterm_maj q₁ hq₁ (Or.inl rfl), hterm_maj q₂ hq₂ (Or.inr rfl)]

private theorem major_pair_avg_le {N δ : ℝ} (hn : (10 : ℝ) ^ 18 ≤ N)
    {q : ℕ} (hq : 0 < q) (hql : (q : ℝ) ≤ 24 * (Real.log N) ^ 2)
    (hsz_hi : twistSz |δ| ≤ 130 * Real.log N) (hinv_s : 1 / slowAng |δ| ≤ twistSz |δ|) :
    (Real.sqrt (2 * π) / Real.sqrt (twistSz |δ|)) *
      ((max ((2 / (slowAng |δ| * (163 / 250))) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / slowAng |δ| + 3) / (2 * π))))
            (((2 / slowAng |δ|) * (0.66 + (1 / 2) * Real.log ((1 / slowAng |δ| + 4) / (2 * π))) + π) / (163 / 250)) +
        max ((2 / (fastAng |δ| * (cf10Q : ℝ))) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / fastAng |δ| + 3) / (2 * π))))
            (((2 / fastAng |δ|) * (0.66 + (1 / 2) * Real.log ((1 / fastAng |δ| + 4) / (2 * π))) + π) / (cf10Q : ℝ))) / 2) ≤
    Real.sqrt (twistSz |δ|) * (10.3 * Real.log (Real.log N) + 45) := by
  have hL := log_1e18 hn
  have hL0 : 0 < Real.log N := by linarith
  have hsz1 : 1 ≤ twistSz |δ| := Real.le_sqrt_of_sq_le (by nlinarith)
  have hlog_s : Real.log ((q : ℝ) * (1 / slowAng |δ| + 3) / (2 * π)) ≤ 3 * Real.log (Real.log N) + 8 := by
    have hs_pos : 0 < slowAng |δ| := slowAng_pos |δ|
    have h1 : (q : ℝ) * (1 / slowAng |δ| + 3) / (2 * π) ≤ 24 * (Real.log N) ^ 2 * (133 * Real.log N) / 6 := by
      have h3 : 1 / slowAng |δ| + 3 ≤ 133 * Real.log N := by linarith only [hinv_s, hsz_hi, hL]
      have hnum := mul_le_mul hql h3 (by linarith only [div_pos zero_lt_one hs_pos]) (by positivity)
      exact div_le_div₀ (by positivity) hnum (by norm_num) (by linarith only [Real.pi_gt_d6])
    refine (Real.log_le_log (by positivity) h1).trans ?_
    rw [show 24 * (Real.log N) ^ 2 * (133 * Real.log N) / 6 = 532 * (Real.log N) ^ 3 by ring,
      Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have : Real.log (532 : ℝ) ≤ 8 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      exact exp_ge_pow_taylor 8 8 0 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    push_cast; linarith
  have hlog_zs : Real.log ((1 / slowAng |δ| + 4) / (2 * π)) ≤ Real.log (Real.log N) + 4 := by
    have hs_pos : 0 < slowAng |δ| := slowAng_pos |δ|
    have h2 : (1 / slowAng |δ| + 4) / (2 * π) ≤ 134 * Real.log N / 6 :=
      div_le_div₀ (by positivity) (by linarith only [hinv_s, hsz_hi, hL]) (by norm_num) (by linarith only [Real.pi_gt_d6])
    refine (Real.log_le_log (by positivity) h2).trans ?_
    rw [show 134 * Real.log N / 6 = (67 / 3) * Real.log N by ring,
      Real.log_mul (by norm_num) hL0.ne']
    have : Real.log (67 / 3 : ℝ) ≤ 4 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      exact exp_ge_pow_taylor 4 4 0 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  have hfa_lo : (1.57 : ℝ) ≤ fastAng |δ| := by
    unfold fastAng; linarith [Real.arctan_nonneg.mpr (by positivity : 0 ≤ 2 * π * |δ|), Real.pi_gt_d6]
  have hsa_hi : slowAng |δ| ≤ π / 2 := by
    unfold slowAng; linarith [Real.arctan_nonneg.mpr (by positivity : 0 ≤ 2 * π * |δ|)]
  have hfa_hi : fastAng |δ| ≤ π := by
    unfold fastAng; linarith [Real.arctan_lt_pi_div_two (2 * π * |δ|)]
  have hq1r : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hlog2_half : (-0.7 : ℝ) ≤ Real.log (1 / 2 : ℝ) := by
    rw [one_div, Real.log_inv]; linarith only [Real.log_two_lt_d9]
  have hlog_s_lo : 0 ≤ 0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / slowAng |δ| + 3) / (2 * π)) := by
    have hs_pos : 0 < slowAng |δ| := slowAng_pos |δ|
    have h1s : 0.6 ≤ 1 / slowAng |δ| := by
      rw [le_div_iff₀ hs_pos]
      have := mul_le_mul_of_nonneg_left hsa_hi (by norm_num : (0 : ℝ) ≤ 0.6)
      linarith only [this, Real.pi_lt_d6]
    have hlo : (1 / 2 : ℝ) ≤ (q : ℝ) * (1 / slowAng |δ| + 3) / (2 * π) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith only [Real.pi_pos])]
      have hm := mul_le_mul_of_nonneg_right hq1r (by linarith only [h1s] : (0 : ℝ) ≤ 1 / slowAng |δ| + 3)
      linarith only [hm, h1s, Real.pi_lt_d6]
    linarith only [hlog2_half, Real.log_le_log (by norm_num) hlo]
  have hlog_zs_lo : 0 ≤ 0.66 + (1 / 2) * Real.log ((1 / slowAng |δ| + 4) / (2 * π)) := by
    have hs_pos : 0 < slowAng |δ| := slowAng_pos |δ|
    have hlo : (1 / 2 : ℝ) ≤ (1 / slowAng |δ| + 4) / (2 * π) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith only [Real.pi_pos])]
      linarith only [div_pos zero_lt_one hs_pos, Real.pi_lt_d6]
    linarith only [hlog2_half, Real.log_le_log (by norm_num) hlo]
  have hsq2p : Real.sqrt (2 * π) ≤ 2.51 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [Real.pi_lt_d6]⟩
  have hlogL_nn : 0 ≤ Real.log (Real.log N) := Real.log_nonneg (by linarith)
  have hms : max ((2 / (slowAng |δ| * (163 / 250))) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / slowAng |δ| + 3) / (2 * π))))
      (((2 / slowAng |δ|) * (0.66 + (1 / 2) * Real.log ((1 / slowAng |δ| + 4) / (2 * π))) + π) / (163 / 250)) ≤
      twistSz |δ| * ((2 / (163 / 250)) * (0.66 + (1 / 2) * (3 * Real.log (Real.log N) + 8)) + π / (163 / 250)) := by
    refine max_le ?_ ?_
    · have h0 : 0 ≤ 0.66 + (1 / 2) * (3 * Real.log (Real.log N) + 8) := by linarith only [hlogL_nn]
      calc _ = (1 / slowAng |δ|) * (2 / (163 / 250)) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / slowAng |δ| + 3) / (2 * π))) := by ring
        _ ≤ twistSz |δ| * (2 / (163 / 250)) * (0.66 + (1 / 2) * (3 * Real.log (Real.log N) + 8)) := by
            gcongr
        _ ≤ _ := by
            have hpi := mul_nonneg (by linarith only [hsz1] : 0 ≤ twistSz |δ|) (by positivity : (0 : ℝ) ≤ π / (163 / 250))
            linarith only [hpi]
    · calc _ = (1 / slowAng |δ|) * (2 / (163 / 250)) * (0.66 + (1 / 2) * Real.log ((1 / slowAng |δ| + 4) / (2 * π))) + π / (163 / 250) := by ring
        _ ≤ twistSz |δ| * (2 / (163 / 250)) * (0.66 + (1 / 2) * (3 * Real.log (Real.log N) + 8)) + twistSz |δ| * (π / (163 / 250)) := by
            refine add_le_add ?_ (le_mul_of_one_le_left (by positivity) hsz1)
            gcongr
            linarith only [hlog_zs, hlogL_nn]
        _ = _ := by ring
  have hmf : max ((2 / (fastAng |δ| * (cf10Q : ℝ))) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / fastAng |δ| + 3) / (2 * π))))
      (((2 / fastAng |δ|) * (0.66 + (1 / 2) * Real.log ((1 / fastAng |δ| + 4) / (2 * π))) + π) / (cf10Q : ℝ)) ≤
      twistSz |δ| * (3.58 * (0.66 + (1 / 2) * (2 * Real.log (Real.log N) + 3)) + π / 0.362) := by
    have h1f : 2 / fastAng |δ| ≤ 1.28 := by rw [div_le_iff₀ (by linarith only [hfa_lo])]; linarith only [hfa_lo]
    have h1f' : 1 / fastAng |δ| ≤ 1 := by
      rw [show (1 : ℝ) / fastAng |δ| = (1 / 2) * (2 / fastAng |δ|) by ring]; linarith only [h1f]
    have hlog_f : Real.log ((q : ℝ) * (1 / fastAng |δ| + 3) / (2 * π)) ≤ 2 * Real.log (Real.log N) + 3 := by
      have h1 : (q : ℝ) * (1 / fastAng |δ| + 3) / (2 * π) ≤ 24 * (Real.log N) ^ 2 * 4 / 6 :=
        div_le_div₀ (by positivity) (mul_le_mul hql (by linarith only [h1f']) (by positivity) (by positivity))
          (by norm_num) (by linarith only [Real.pi_gt_d6])
      refine (Real.log_le_log (by positivity) h1).trans ?_
      rw [show 24 * (Real.log N) ^ 2 * 4 / 6 = 16 * (Real.log N) ^ 2 by ring,
        Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      have : Real.log (16 : ℝ) ≤ 3 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        exact exp_ge_pow_taylor 3 3 0 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      push_cast; linarith only [this]
    have hlog_zf : Real.log ((1 / fastAng |δ| + 4) / (2 * π)) ≤ 0 := by
      apply Real.log_nonpos (by positivity); rw [div_le_one (by linarith only [Real.pi_pos])]
      linarith only [h1f', Real.pi_gt_d6]
    have hcf_eq : (cf10Q : ℝ) = 181 / 500 := by unfold cf10Q; norm_num
    have hfc_lo : (0.56 : ℝ) ≤ fastAng |δ| * (cf10Q : ℝ) := by rw [hcf_eq]; linarith only [hfa_lo]
    have h0 : 0 ≤ 0.66 + (1 / 2) * (2 * Real.log (Real.log N) + 3) := by linarith only [hlogL_nn]
    have hpi_d : 0 < π / 0.362 := div_pos Real.pi_pos (by norm_num)
    have h2fc : 2 / (fastAng |δ| * (cf10Q : ℝ)) ≤ 3.58 := by
      have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by norm_num) hfc_lo; linarith only [this]
    refine max_le ?_ ?_
    · have h1f_lo : 0.3 ≤ 1 / fastAng |δ| := by
        rw [le_div_iff₀ (by linarith only [hfa_lo])]
        have := mul_le_mul_of_nonneg_left hfa_hi (by norm_num : (0 : ℝ) ≤ 0.3)
        linarith only [this, Real.pi_lt_d6]
      have hlog_f_lo : 0 ≤ 0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / fastAng |δ| + 3) / (2 * π)) := by
        have hlo : (1 / 2 : ℝ) ≤ (q : ℝ) * (1 / fastAng |δ| + 3) / (2 * π) := by
          rw [div_le_div_iff₀ (by norm_num) (by linarith only [Real.pi_pos])]
          have hm := mul_le_mul_of_nonneg_right hq1r (by linarith only [h1f_lo] : (0 : ℝ) ≤ 1 / fastAng |δ| + 3)
          linarith only [hm, h1f_lo, Real.pi_lt_d6]
        linarith only [hlog2_half, Real.log_le_log (by norm_num) hlo]
      have hm1 := mul_le_mul h2fc (by linarith only [hlog_f] : _ ≤ 0.66 + (1 / 2) * (2 * Real.log (Real.log N) + 3))
        hlog_f_lo (by norm_num)
      have hstep := le_mul_of_one_le_left (by linarith only [h0, hpi_d] : 0 ≤ 3.58 * (0.66 + (1 / 2) * (2 * Real.log (Real.log N) + 3)) + π / 0.362) hsz1
      linarith only [hm1, hstep, hpi_d]
    · have h1 : (2 / fastAng |δ|) * (0.66 + (1 / 2) * Real.log ((1 / fastAng |δ| + 4) / (2 * π))) ≤ 1.28 * 0.66 := by
        have hnn : 0 ≤ 2 / fastAng |δ| := by positivity
        have hm := mul_le_mul_of_nonneg_left (by linarith only [hlog_zf] : 0.66 + (1 / 2) * Real.log ((1 / fastAng |δ| + 4) / (2 * π)) ≤ 0.66) hnn
        linarith only [hm, h1f]
      have h2 : ((2 / fastAng |δ|) * (0.66 + (1 / 2) * Real.log ((1 / fastAng |δ| + 4) / (2 * π))) + π) / (cf10Q : ℝ) ≤
          3.58 * 0.66 + π / 0.362 := by
        rw [hcf_eq]
        have hsub : (1.28 * 0.66 + π) / (181 / 500 : ℝ) ≤ 3.58 * 0.66 + π / 0.362 := by
          rw [add_div, show π / (181 / 500 : ℝ) = π / 0.362 by norm_num]
          norm_num
        exact (div_le_div_of_nonneg_right (by linarith only [h1]) (by norm_num)).trans hsub
      have hstep := le_mul_of_one_le_left (by linarith only [h0, hpi_d] : 0 ≤ 3.58 * (0.66 + (1 / 2) * (2 * Real.log (Real.log N) + 3)) + π / 0.362) hsz1
      linarith only [h2, hstep, hlogL_nn]
  have havg : (max ((2 / (slowAng |δ| * (163 / 250))) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / slowAng |δ| + 3) / (2 * π))))
        (((2 / slowAng |δ|) * (0.66 + (1 / 2) * Real.log ((1 / slowAng |δ| + 4) / (2 * π))) + π) / (163 / 250)) +
      max ((2 / (fastAng |δ| * (cf10Q : ℝ))) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / fastAng |δ| + 3) / (2 * π))))
        (((2 / fastAng |δ|) * (0.66 + (1 / 2) * Real.log ((1 / fastAng |δ| + 4) / (2 * π))) + π) / (cf10Q : ℝ))) / 2 ≤
      twistSz |δ| * (4.1 * Real.log (Real.log N) + 17.9) := by
    have hcoef : ((2 / (163 / 250)) * (0.66 + (1 / 2) * (3 * Real.log (Real.log N) + 8)) + π / (163 / 250) +
        (3.58 * (0.66 + (1 / 2) * (2 * Real.log (Real.log N) + 3)) + π / 0.362)) / 2 ≤
        4.1 * Real.log (Real.log N) + 17.9 := by
      ring_nf; linarith only [Real.pi_lt_d6, hlogL_nn]
    have := mul_le_mul_of_nonneg_left hcoef (by linarith only [hsz1] : 0 ≤ twistSz |δ|)
    linarith only [hms, hmf, this]
  calc _ ≤ (Real.sqrt (2 * π) / Real.sqrt (twistSz |δ|)) * (twistSz |δ| * (4.1 * Real.log (Real.log N) + 17.9)) := by gcongr
    _ = Real.sqrt (twistSz |δ|) * (Real.sqrt (2 * π) * (4.1 * Real.log (Real.log N) + 17.9)) := by
        have hsp : 0 < Real.sqrt (twistSz |δ|) := Real.sqrt_pos.mpr (by linarith)
        have hsq : Real.sqrt (twistSz |δ|) * Real.sqrt (twistSz |δ|) = twistSz |δ| := Real.mul_self_sqrt (by linarith)
        have hdiv : twistSz |δ| / Real.sqrt (twistSz |δ|) = Real.sqrt (twistSz |δ|) :=
          (div_eq_iff hsp.ne').mpr hsq.symm
        calc (Real.sqrt (2 * π) / Real.sqrt (twistSz |δ|)) * (twistSz |δ| * (4.1 * Real.log (Real.log N) + 17.9))
            = (twistSz |δ| / Real.sqrt (twistSz |δ|)) * (Real.sqrt (2 * π) * (4.1 * Real.log (Real.log N) + 17.9)) := by ring
          _ = Real.sqrt (twistSz |δ|) * (Real.sqrt (2 * π) * (4.1 * Real.log (Real.log N) + 17.9)) := by rw [hdiv]
    _ ≤ Real.sqrt (twistSz |δ|) * (10.3 * Real.log (Real.log N) + 45) := by
        apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
        have := mul_le_mul_of_nonneg_right hsq2p (by linarith only [hlogL_nn] : 0 ≤ 4.1 * Real.log (Real.log N) + 17.9)
        linarith only [this, hlogL_nn]

private theorem le_five_mul_totient_2330 : ∀ n ∈ Finset.Icc 1 2330, n ≤ 5 * n.totient := by
  intro n hn
  have h1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hle : n ≤ 2330 := (Finset.mem_Icc.mp hn).2
  have hn0 : n ≠ 0 := by omega
  let S := n.primeFactors
  let P4 : Finset ℕ := {2, 3, 5, 7}
  let A := S ∩ P4
  let B := S \ P4
  have hAB_disj : Disjoint A B :=
    Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp hy).2 (Finset.mem_inter.mp hx).2
  have hAB_union : A ∪ B = S := by
    ext p; simp only [A, B, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hA_sub : A ⊆ P4 := Finset.inter_subset_right
  have hcard_sum : A.card + B.card = S.card := by
    rw [← Finset.card_union_of_disjoint hAB_disj, hAB_union]
  have hcard_P4 : P4.card = 4 := by decide
  have hcard_compl : (P4 \ A).card = 4 - A.card := by
    have := Finset.card_sdiff_add_card_eq_card hA_sub; omega
  have hB_ge11 : ∀ p ∈ B, 11 ≤ p := by
    intro p hp
    have hp_mem : p ∈ S := (Finset.mem_sdiff.mp hp).1
    have hp_not : p ∉ P4 := (Finset.mem_sdiff.mp hp).2
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    by_contra hlt
    have : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
      have hge := hprime.two_le
      by_cases h2 : p = 2; · exact Or.inl h2
      by_cases h3 : p = 3; · exact Or.inr (Or.inl h3)
      by_cases h5 : p = 5; · exact Or.inr (Or.inr (Or.inl h5))
      by_cases h7 : p = 7; · exact Or.inr (Or.inr (Or.inr h7))
      have : p = 4 ∨ p = 6 ∨ p = 8 ∨ p = 9 ∨ p = 10 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> exact absurd hprime (by decide)
    rcases this with rfl | rfl | rfl | rfl <;> exact hp_not (by decide)
  have hScard_le5 : S.card ≤ 5 := by
    by_contra hgt
    have hB_ge : 6 - A.card ≤ B.card := by omega
    have hprod_A : 2 * 3 * 5 * 7 ≤ (∏ p ∈ A, p) * 11 ^ (4 - A.card) := by
      have hP4_prod : ∏ p ∈ P4, p = 2 * 3 * 5 * 7 := by decide
      have hcompl_le : ∏ p ∈ P4 \ A, p ≤ 11 ^ (4 - A.card) := by
        calc ∏ p ∈ P4 \ A, p ≤ ∏ _p ∈ P4 \ A, 11 := Finset.prod_le_prod' fun p hp => by
              have := (Finset.mem_sdiff.mp hp).1
              have : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by simpa [P4] using this
              omega
          _ = 11 ^ (4 - A.card) := by rw [Finset.prod_const, hcard_compl]
      have hsplit : (∏ p ∈ P4 \ A, p) * (∏ p ∈ A, p) = ∏ p ∈ P4, p := Finset.prod_sdiff hA_sub
      calc 2 * 3 * 5 * 7 = (∏ p ∈ A, p) * (∏ p ∈ P4 \ A, p) := by rw [← hP4_prod, ← hsplit, mul_comm]
        _ ≤ (∏ p ∈ A, p) * 11 ^ (4 - A.card) := Nat.mul_le_mul_left _ hcompl_le
    have hprod_B : 11 ^ (6 - A.card) ≤ ∏ p ∈ B, p := by
      calc 11 ^ (6 - A.card) ≤ 11 ^ B.card := Nat.pow_le_pow_right (by norm_num) hB_ge
        _ = ∏ _p ∈ B, 11 := by rw [Finset.prod_const]
        _ ≤ ∏ p ∈ B, p := Finset.prod_le_prod' fun p hp => hB_ge11 p hp
    have hA_le4 : A.card ≤ 4 := by
      have := Finset.card_le_card hA_sub; omega
    have hpow_eq : 11 ^ (4 - A.card) * 121 = 11 ^ (6 - A.card) := by
      rw [show (121 : ℕ) = 11 ^ 2 by norm_num, ← pow_add]; congr 1; omega
    have hprod_S : 25410 ≤ ∏ p ∈ S, p := by
      rw [← hAB_union, Finset.prod_union hAB_disj]
      calc 25410 = (2 * 3 * 5 * 7) * 121 := by norm_num
        _ ≤ ((∏ p ∈ A, p) * 11 ^ (4 - A.card)) * 121 := Nat.mul_le_mul_right _ hprod_A
        _ = (∏ p ∈ A, p) * 11 ^ (6 - A.card) := by rw [mul_assoc, hpow_eq]
        _ ≤ (∏ p ∈ A, p) * (∏ p ∈ B, p) := Nat.mul_le_mul_left _ hprod_B
    have hle_n : ∏ p ∈ S, p ≤ n := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n)
    omega
  have hB_bound : 10 ^ B.card * (∏ p ∈ B, p) ≤ 11 ^ B.card * (∏ p ∈ B, (p - 1)) := by
    calc 10 ^ B.card * (∏ p ∈ B, p) = ∏ p ∈ B, (10 * p) := by rw [Finset.prod_mul_distrib, Finset.prod_const]
      _ ≤ ∏ p ∈ B, (11 * (p - 1)) := Finset.prod_le_prod' fun p hp => by
            have := hB_ge11 p hp; omega
      _ = 11 ^ B.card * (∏ p ∈ B, (p - 1)) := by rw [Finset.prod_mul_distrib, Finset.prod_const]
  have hB_pad : 10 ^ (5 - A.card) * (∏ p ∈ B, p) ≤ 11 ^ (5 - A.card) * (∏ p ∈ B, (p - 1)) := by
    have hrem : 5 - A.card = B.card + (5 - A.card - B.card) := by omega
    rw [hrem, pow_add, pow_add]
    calc 10 ^ B.card * 10 ^ (5 - A.card - B.card) * (∏ p ∈ B, p)
        = (10 ^ B.card * (∏ p ∈ B, p)) * 10 ^ (5 - A.card - B.card) := by ring
      _ ≤ (11 ^ B.card * (∏ p ∈ B, (p - 1))) * 11 ^ (5 - A.card - B.card) :=
          Nat.mul_le_mul hB_bound (Nat.pow_le_pow_left (by norm_num) _)
      _ = 11 ^ B.card * 11 ^ (5 - A.card - B.card) * (∏ p ∈ B, (p - 1)) := by ring
  have hA_bound : 48 * 11 ^ (4 - A.card) * (∏ p ∈ A, p) ≤ 210 * 10 ^ (4 - A.card) * (∏ p ∈ A, (p - 1)) := by
    have h48 : ∏ p ∈ P4, (p - 1) = 48 := by decide
    have h210 : ∏ p ∈ P4, p = 210 := by decide
    have hs1 := Finset.prod_sdiff hA_sub (f := fun p => p - 1)
    have hs2 := Finset.prod_sdiff hA_sub (f := fun p => p)
    have hcomp : 11 ^ (4 - A.card) * (∏ p ∈ P4 \ A, (p - 1)) ≤ 10 ^ (4 - A.card) * (∏ p ∈ P4 \ A, p) := by
      rw [← hcard_compl]
      calc 11 ^ (P4 \ A).card * (∏ p ∈ P4 \ A, (p - 1)) = ∏ p ∈ P4 \ A, (11 * (p - 1)) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const]
        _ ≤ ∏ p ∈ P4 \ A, (10 * p) := Finset.prod_le_prod' fun p hp => by
              have : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by simpa [P4] using (Finset.mem_sdiff.mp hp).1
              omega
        _ = 10 ^ (P4 \ A).card * (∏ p ∈ P4 \ A, p) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const]
    calc 48 * 11 ^ (4 - A.card) * (∏ p ∈ A, p)
        = (∏ p ∈ P4 \ A, (p - 1)) * (∏ p ∈ A, (p - 1)) * 11 ^ (4 - A.card) * (∏ p ∈ A, p) := by rw [← h48, hs1]
      _ = (11 ^ (4 - A.card) * (∏ p ∈ P4 \ A, (p - 1))) * ((∏ p ∈ A, p) * (∏ p ∈ A, (p - 1))) := by ring
      _ ≤ (10 ^ (4 - A.card) * (∏ p ∈ P4 \ A, p)) * ((∏ p ∈ A, p) * (∏ p ∈ A, (p - 1))) :=
          Nat.mul_le_mul_right _ hcomp
      _ = ((∏ p ∈ P4 \ A, p) * (∏ p ∈ A, p)) * 10 ^ (4 - A.card) * (∏ p ∈ A, (p - 1)) := by ring
      _ = 210 * 10 ^ (4 - A.card) * (∏ p ∈ A, (p - 1)) := by rw [hs2, h210]
  have hS_bound : ∏ p ∈ S, p ≤ 5 * ∏ p ∈ S, (p - 1) := by
    rw [← hAB_union, Finset.prod_union hAB_disj, Finset.prod_union hAB_disj]
    have hA_le4 : A.card ≤ 4 := by
      have := Finset.card_le_card hA_sub; omega
    have h5e : 5 - A.card = (4 - A.card) + 1 := by omega
    have hmul_pos : 0 < 48 * 10 ^ (5 - A.card) * 11 ^ (4 - A.card) := by positivity
    apply Nat.le_of_mul_le_mul_left _ hmul_pos
    calc 48 * 10 ^ (5 - A.card) * 11 ^ (4 - A.card) * ((∏ p ∈ A, p) * (∏ p ∈ B, p))
        = (48 * 11 ^ (4 - A.card) * (∏ p ∈ A, p)) * (10 ^ (5 - A.card) * (∏ p ∈ B, p)) := by ring
      _ ≤ (210 * 10 ^ (4 - A.card) * (∏ p ∈ A, (p - 1))) * (11 ^ (5 - A.card) * (∏ p ∈ B, (p - 1))) :=
          Nat.mul_le_mul hA_bound hB_pad
      _ = (2310 * 10 ^ (4 - A.card) * 11 ^ (4 - A.card)) * ((∏ p ∈ A, (p - 1)) * (∏ p ∈ B, (p - 1))) := by
          rw [h5e, pow_succ]; ring
      _ ≤ (2400 * 10 ^ (4 - A.card) * 11 ^ (4 - A.card)) * ((∏ p ∈ A, (p - 1)) * (∏ p ∈ B, (p - 1))) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num)))
      _ = 48 * 10 ^ (5 - A.card) * 11 ^ (4 - A.card) * (5 * ((∏ p ∈ A, (p - 1)) * (∏ p ∈ B, (p - 1)))) := by
          rw [h5e, pow_succ]; ring
  have hprod_pos : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp => Nat.pos_of_mem_primeFactors hp
  apply Nat.le_of_mul_le_mul_right _ hprod_pos
  calc n * (∏ p ∈ S, p) ≤ n * (5 * ∏ p ∈ S, (p - 1)) := Nat.mul_le_mul_left n hS_bound
    _ = 5 * (n * ∏ p ∈ S, (p - 1)) := by ring
    _ = 5 * (n.totient * ∏ p ∈ S, p) := by rw [Nat.totient_mul_prod_primeFactors]
    _ = 5 * n.totient * (∏ p ∈ S, p) := by ring

private theorem major_sq_prod_le {N δ : ℝ} (hn : (10 : ℝ) ^ 18 ≤ N)
    {q₁ : ℕ} (hq1 : 0 < q₁) (hr : (q₁ : ℝ) ≤ Qmaj1 N)
    (hsz_le : twistSz |δ| ≤ 1 + 40 * π * Real.log N / q₁.totient) :
    Real.sqrt q₁ * Real.sqrt (twistSz |δ|) ≤ 6 * Real.log N := by
  have hL := log_1e18 hn
  have hL0 : 0 < Real.log N := by linarith
  have hφ1 : (0 : ℝ) < q₁.totient := by exact_mod_cast Nat.totient_pos.mpr hq1
  rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
  have hprod_le : (q₁ : ℝ) * twistSz |δ| ≤ 36 * (Real.log N) ^ 2 := by
    have hqφ_small := le_five_mul_totient_2330
    calc (q₁ : ℝ) * twistSz |δ| ≤ (q₁ : ℝ) + 40 * π * Real.log N * ((q₁ : ℝ) / q₁.totient) := by
          have := mul_le_mul_of_nonneg_left hsz_le (Nat.cast_nonneg q₁)
          have heq : (q₁ : ℝ) * (1 + 40 * π * Real.log N / q₁.totient) =
              (q₁ : ℝ) + 40 * π * Real.log N * ((q₁ : ℝ) / q₁.totient) := by ring
          linarith only [this, heq]
      _ ≤ 6 * (Real.log N) ^ 2 + 40 * π * Real.log N * ((q₁ : ℝ) / q₁.totient) := by
          unfold Qmaj1 at hr; linarith only [hr]
      _ ≤ 36 * (Real.log N) ^ 2 := by
          have hqφ : 40 * π * ((q₁ : ℝ) / q₁.totient) ≤ 30 * Real.log N := by
            by_cases h2331 : 2331 ≤ q₁
            · have hp : (120 : ℝ) * q₁ < (q₁.totient : ℝ) ^ 2 := by exact_mod_cast phi_ratio q₁ h2331
              have h1 : ((q₁ : ℝ) / q₁.totient) ^ 2 ≤ (q₁ : ℝ) / 120 := by
                rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hφ1) (by norm_num)]
                have hm := mul_le_mul_of_nonneg_left hp.le (Nat.cast_nonneg q₁)
                linarith only [hm]
              have hq_sq : (q₁ : ℝ) / 120 ≤ (0.23 * Real.log N) ^ 2 := by
                unfold Qmaj1 at hr
                have hsq : (0.23 * Real.log N) ^ 2 = 0.0529 * (Real.log N) ^ 2 := by ring
                linarith only [hr, hsq, sq_nonneg (Real.log N)]
              have h2 : (q₁ : ℝ) / q₁.totient ≤ 0.23 * Real.log N :=
                le_of_sq_le_sq (h1.trans hq_sq) (by positivity)
              have hpi' := mul_le_mul_of_nonneg_right (by linarith only [Real.pi_lt_d6] : 40 * π ≤ 125.7)
                (by positivity : 0 ≤ (q₁ : ℝ) / q₁.totient)
              have h2' := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 125.7)
              linarith only [hpi', h2', hL0]
            · have h5n : q₁ ≤ 5 * q₁.totient := hqφ_small q₁ (Finset.mem_Icc.mpr ⟨hq1, by omega⟩)
              have h5 : (q₁ : ℝ) / q₁.totient ≤ 5 :=
                (div_le_iff₀ hφ1).mpr (by exact_mod_cast h5n)
              have hpi' := mul_le_mul_of_nonneg_right (by linarith only [Real.pi_lt_d6] : 40 * π ≤ 125.7)
                (by positivity : 0 ≤ (q₁ : ℝ) / q₁.totient)
              linarith only [hpi', h5, hL]
          have := mul_le_mul_of_nonneg_right hqφ hL0.le
          linarith only [this, sq_nonneg (Real.log N)]
  exact (Real.sqrt_le_sqrt hprod_le).trans_eq (by
    rw [show (36 : ℝ) * (Real.log N) ^ 2 = (6 * Real.log N) ^ 2 by ring, Real.sqrt_sq (by positivity)])

private theorem major_main_part_ratio {N : ℝ} (hn : (10 : ℝ) ^ 18 ≤ N) :
    9 * Real.log N * (10.3 * Real.log (Real.log N) + 45) * Real.sqrt N ≤ 0.0014 * N / Real.log N := by
  have hN0 : 0 < N := by linarith
  have hL := log_1e18 hn
  have hL0 : 0 < Real.log N := by linarith
  have hratio : 9 * (Real.log N) ^ 2 * (10.3 * Real.log (Real.log N) + 45) ≤ 0.0014 * Real.sqrt N := by
    have hsc : (Real.log N) ^ 3 / Real.exp (Real.log N / 2) ≤ 41.44 ^ 3 / Real.exp (41.44 / 2) :=
      l3_exp_anti (by norm_num) hL
    have he : (996000000 : ℝ) ≤ Real.exp (41.44 / 2) := exp_4144_half_ge
    have hsqrtN : Real.sqrt N = Real.exp (Real.log N / 2) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hN0]; congr 1; ring
    have hlogL : 10.3 * Real.log (Real.log N) + 45 ≤ 2.1 * Real.log N := by
      have hsub := Real.log_le_sub_one_of_pos (div_pos hL0 (by norm_num : (0 : ℝ) < 41.44))
      rw [Real.log_div hL0.ne' (by norm_num)] at hsub
      have h41 : Real.log (41.44 : ℝ) ≤ 3.73 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        exact exp_ge_pow_taylor 3.73 3 0.73 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h1 : 41.44 * (Real.log (Real.log N) - Real.log 41.44) ≤ Real.log N - 41.44 := by
        have hm := mul_le_mul_of_nonneg_left hsub (by norm_num : (0 : ℝ) ≤ 41.44)
        linarith only [hm, show 41.44 * (Real.log N / 41.44 - 1) = Real.log N - 41.44 by ring]
      linarith only [h1, h41, hL]
    rw [hsqrtN]
    have h3 : (Real.log N) ^ 3 ≤ (41.44 ^ 3 / 996000000) * Real.exp (Real.log N / 2) :=
      (div_le_iff₀ (Real.exp_pos _)).mp (hsc.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) he))
    have hm1 := mul_le_mul_of_nonneg_left hlogL (by positivity : 0 ≤ 9 * (Real.log N) ^ 2)
    have hc : (18.9 : ℝ) * (41.44 ^ 3 / 996000000) ≤ 0.0014 := by norm_num
    have hm2 := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 18.9)
    have hm3 := mul_le_mul_of_nonneg_right hc (Real.exp_pos (Real.log N / 2)).le
    have hpow : 9 * (Real.log N) ^ 2 * (2.1 * Real.log N) = 18.9 * (Real.log N) ^ 3 := by ring
    linarith only [hm1, hm2, hm3, hpow]
  have hmul := mul_le_mul_of_nonneg_right hratio (div_nonneg (Real.sqrt_nonneg N) hL0.le)
  rw [show 0.0014 * Real.sqrt N * (Real.sqrt N / Real.log N) = 0.0014 * N / Real.log N by
    have : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN0.le; field_simp [hL0.ne']; linarith] at hmul
  have heq : 9 * (Real.log N) ^ 2 * (10.3 * Real.log (Real.log N) + 45) * (Real.sqrt N / Real.log N) =
      9 * Real.log N * (10.3 * Real.log (Real.log N) + 45) * Real.sqrt N := by field_simp [hL0.ne']
  linarith only [heq, hmul]

private theorem major_pointwise_error (rh : RiemannHypothesis)
    (grh : ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d), χ.IsPrimitive →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2)
    {N α : ℝ} (hn : (10 : ℝ) ^ 18 ≤ N) (r : ℚ)
    (hr : (r.den : ℝ) ≤ Qmaj1 N) (hβ : |α - r| ≤ rad1 N r.den) :
    ‖wave1 N α - principalWave1 N r.den (r.num.emod r.den).toNat (α - r)‖ ≤ 0.0015 * N / Real.log N := by
  have hN0 : 0 < N := by linarith
  have hL := log_1e18 hn
  have hL0 : 0 < Real.log N := by linarith
  set q₁ := r.den
  set b₁ := (r.num.emod q₁).toNat
  set q₂ := shiftDen q₁ b₁
  set δ := N * (α - r)
  have hq1 : 0 < q₁ := r.pos
  have hb1_eq : (b₁ : ℤ) = r.num % (q₁ : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hq1.ne'))
  have hcop1 : Nat.Coprime b₁ q₁ := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have h1 : Nat.gcd b₁ q₁ = Int.gcd (b₁ : ℤ) (q₁ : ℤ) := rfl
    rw [hb1_eq, Int.gcd_emod] at h1
    exact h1.trans (by simpa [Int.gcd] using r.reduced)
  have hq2 : 0 < q₂ := shiftDen_pos hq1
  have hrel : q₂ ≤ 4 * q₁ := (shiftDen_bounds hq1 hcop1).2
  obtain ⟨angHi, hhi, hCs, _⟩ := major_pair_bound_zero (q := 1) (by decide)
  have hCf : (cf10Q : ℝ) ≤ poisCLo (31416 / 10000 : ℝ) := cf10_le_poisCLo
  have hsa : slowAng |δ| ≤ angHi := by
    unfold slowAng; linarith [Real.arctan_nonneg.mpr (by positivity : 0 ≤ 2 * π * |δ|), hhi]
  have hfa : fastAng |δ| ≤ (31416 / 10000 : ℝ) := by
    unfold fastAng; linarith [Real.arctan_lt_pi_div_two (2 * π * |δ|), Real.pi_lt_d6]
  have hφ1 : (0 : ℝ) < q₁.totient := by exact_mod_cast Nat.totient_pos.mpr hq1
  have hδ_bd : |δ| ≤ 20 * Real.log N / q₁.totient := by
    dsimp [δ]; rw [abs_mul, abs_of_pos hN0]
    exact (mul_le_mul_of_nonneg_left hβ hN0.le).trans_eq (by unfold rad1; field_simp [hN0.ne', hφ1.ne'])
  have hsz_le : twistSz |δ| ≤ 1 + 40 * π * Real.log N / q₁.totient := by
    have : twistSz |δ| ≤ 1 + 2 * π * |δ| := by
      unfold twistSz; rw [Real.sqrt_le_iff]; constructor <;> [positivity; nlinarith [Real.pi_pos, abs_nonneg δ] ]
    calc twistSz |δ| ≤ 1 + 2 * π * (20 * Real.log N / q₁.totient) := this.trans (by gcongr)
      _ = _ := by ring
  have hsq_prod : Real.sqrt q₁ * Real.sqrt (twistSz |δ|) ≤ 6 * Real.log N :=
    major_sq_prod_le hn hq1 hr hsz_le
  -- Uniform single-term bound using `1 / slowAng |δ| ≤ twistSz |δ|`!
  have hinv_s : 1 / slowAng |δ| ≤ twistSz |δ| := by
    by_cases hz : |δ| = 0
    · rw [hz]; simp [slowAng, twistSz]
      rw [div_le_one Real.pi_pos]; linarith only [Real.pi_gt_d6]
    · rw [one_div]; exact (inv_le_comm₀ (slowAng_pos |δ|) (show 0 < twistSz |δ| by unfold twistSz; positivity)).mpr
        (slowAng_ge_inv_twistSz (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hz)))
  have hsz_hi : twistSz |δ| ≤ 130 * Real.log N := by
    have h1φ : (1 : ℝ) ≤ q₁.totient := by exact_mod_cast Nat.totient_pos.mpr hq1
    have hdiv := div_le_self (by positivity : 0 ≤ 40 * π * Real.log N) h1φ
    have hpi := mul_le_mul_of_nonneg_right (by linarith only [Real.pi_lt_d6] : 40 * π ≤ 126) hL0.le
    linarith only [hsz_le, hdiv, hpi, hL]
  have hpair_at : ∀ q : ℕ, 0 < q → (q = q₁ ∨ q = q₂) →
      (Real.sqrt (2 * π) / Real.sqrt (twistSz |δ|)) *
        ((max ((2 / (slowAng |δ| * (163 / 250))) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / slowAng |δ| + 3) / (2 * π))))
              (((2 / slowAng |δ|) * (0.66 + (1 / 2) * Real.log ((1 / slowAng |δ| + 4) / (2 * π))) + π) / (163 / 250)) +
          max ((2 / (fastAng |δ| * (cf10Q : ℝ))) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / fastAng |δ| + 3) / (2 * π))))
              (((2 / fastAng |δ|) * (0.66 + (1 / 2) * Real.log ((1 / fastAng |δ| + 4) / (2 * π))) + π) / (cf10Q : ℝ))) / 2) ≤
      Real.sqrt (twistSz |δ|) * (10.3 * Real.log (Real.log N) + 45) := by
    intro q hq hqcases
    have hq_le : (q : ℝ) ≤ 24 * (Real.log N) ^ 2 := by
      have hq2l : (q₂ : ℝ) ≤ 24 * (Real.log N) ^ 2 := by
        have := (by exact_mod_cast hrel : (q₂ : ℝ) ≤ 4 * (q₁ : ℝ)); unfold Qmaj1 at hr; linarith
      rcases hqcases with rfl | rfl
      · unfold Qmaj1 at hr; linarith
      · exact hq2l
    exact major_pair_avg_le hn hq hq_le hsz_hi hinv_s
  have hw := wave_at_rat_pair rh grh (by linarith only [hn]) r α
    (by norm_num) (by unfold cf10Q; norm_num) hCs hCf hsa hfa
    (fun q => ⟨fun h => hpair_at q (h ▸ hq1) (Or.inl h), fun h => hpair_at q (h ▸ hq2) (Or.inr h)⟩)
  dsimp only at hw
  have hsq2 : Real.sqrt q₂ ≤ 2 * Real.sqrt q₁ :=
    (Real.sqrt_le_sqrt (by exact_mod_cast hrel : (q₂ : ℝ) ≤ 4 * (q₁ : ℝ))).trans_eq
      (by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num])
  have hmain_part : (Real.sqrt q₁ * (Real.sqrt N * (Real.sqrt (twistSz |δ|) * (10.3 * Real.log (Real.log N) + 45))) +
      Real.sqrt q₂ * (Real.sqrt N * (Real.sqrt (twistSz |δ|) * (10.3 * Real.log (Real.log N) + 45)))) / 2 ≤
      0.0014 * N / Real.log N := by
    have hlogL_nn : 0 ≤ Real.log (Real.log N) := Real.log_nonneg (by linarith only [hL])
    have h1 : Real.sqrt q₁ * Real.sqrt (twistSz |δ|) * (10.3 * Real.log (Real.log N) + 45) ≤
        6 * Real.log N * (10.3 * Real.log (Real.log N) + 45) :=
      mul_le_mul_of_nonneg_right hsq_prod (by linarith only [hlogL_nn])
    have hLfac := major_main_part_ratio hn
    have hsum_sq : (Real.sqrt q₁ + Real.sqrt q₂) / 2 ≤ 1.5 * Real.sqrt q₁ := by linarith only [hsq2, Real.sqrt_nonneg q₁]
    have hnn_f : 0 ≤ Real.sqrt N * (Real.sqrt (twistSz |δ|) * (10.3 * Real.log (Real.log N) + 45)) :=
      mul_nonneg (Real.sqrt_nonneg N) (mul_nonneg (Real.sqrt_nonneg _) (by linarith only [hlogL_nn]))
    have hst1 := mul_le_mul_of_nonneg_right hsum_sq hnn_f
    have hst2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1.5)) (Real.sqrt_nonneg N)
    linarith only [hst1, hst2, hLfac]
  have hex_part : ((Real.log q₁ / Real.log 2) * (1 + Real.log N) + Real.sqrt q₁ * (extraBudget q₁ N δ + (Real.log q₁ / Real.log 2) * (1 + Real.log N)) +
      ((Real.log q₂ / Real.log 2) * (1 + Real.log N) + Real.sqrt q₂ * (extraBudget q₂ N δ + (Real.log q₂ / Real.log 2) * (1 + Real.log N)))) / 2 ≤
      0.0001 * N / Real.log N :=
    major_extra_le hn hq1 hq2 hrel hr hsz_hi
  have hsum_rhs : (0.0014 : ℝ) * N / Real.log N + 0.0001 * N / Real.log N = 0.0015 * N / Real.log N := by ring
  linarith only [hw, hmain_part, hex_part, hsum_rhs]

private def localCube1 (N : ℝ) (q b : ℕ) (u : ℝ) : ℂ :=
  principalWave1 N q b u ^ 3 * e (-N * u)

private def translatedCube1 (N : ℝ) (q b : ℕ) (a x : ℝ) : ℂ :=
  principalWave1 N q b (x - a) ^ 3 * e (-(N * x))

private def restrictedModel1 (N : ℕ) : ℂ :=
  ∑ q ∈ Icc 1 ⌊Qmaj1 N⌋₊, centrePhase1 N q *
    ∫ u in Set.Ioc (-rad1 N q) (rad1 N q),
      ((1 / centralDen (1 / N) u ^ 3) * e (-N * u))

private theorem localCube1_eq (N : ℝ) (q b : ℕ) (u : ℝ) :
    localCube1 N q b u = ratAmp1 q b ^ 3 * ((1 / centralDen (1 / N) u ^ 3) * e (-N * u)) := by
  unfold localCube1 principalWave1
  ring

private theorem integrable_localCube1 {N : ℝ} (hN : 0 < N) (q b : ℕ) : Integrable (localCube1 N q b) := by
  have heq : localCube1 N q b = fun u => ratAmp1 q b ^ 3 * ((1 / centralDen (1 / N) u ^ 3) * e (-N * u)) := by
    ext u; rw [localCube1_eq]
  rw [heq]
  apply Integrable.const_mul
  exact (integrable_invDen (one_div_pos.mpr hN)).mul_bdd
    (continuous_e.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun u => (norm_e _).le)

private theorem integral_translatedCube1 (N : ℝ) (q b : ℕ) (a lo hi : ℝ) (hle : lo ≤ hi) :
    ∫ x in Set.Ioc (a + lo) (a + hi), translatedCube1 N q b a x =
    e (-(N * a)) * ∫ t in Set.Ioc lo hi, localCube1 N q b t := by
  have he : ∀ x : ℝ, translatedCube1 N q b a x = e (-(N * a)) * localCube1 N q b (x - a) := fun x => by
    unfold translatedCube1 localCube1
    rw [show (-(N * x) : ℝ) = -(N * a) + (-N * (x - a)) by ring, e_add]; ring
  rw [funext he, integral_const_mul]
  refine congrArg (e (-(N * a)) * ·) ?_
  have hlo : a + lo ≤ a + hi := by linarith only [hle]
  rw [← intervalIntegral.integral_of_le hlo, ← intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_comp_sub_right (fun t => localCube1 N q b t) a]
  simp only [add_sub_cancel_left]

private theorem major_atom_int_one {N : ℕ} (hN0 : (0 : ℝ) < N) {P : ℝ → ℂ}
    (hrad1_lt : rad1 N 1 < 1 / 2)
    (hP_eq : ∀ (r : ℚ) (x : ℝ), (r.den : ℝ) ≤ Qmaj1 N → |x - (r : ℝ)| ≤ rad1 N r.den →
      P x = principalWave1 N r.den ((r.num.emod r.den).toNat) (x - (r : ℝ)))
    (hQ1 : (1 : ℝ) ≤ Qmaj1 N) :
    ∫ x in (Set.Icc (0 : ℝ) (rad1 N 1) ∪ Set.Icc (1 - rad1 N 1) 1) ∩ Set.Ioc (0 : ℝ) 1,
        P x ^ 3 * e (-(N * x)) =
      e (-(N * ((0 : ℝ) / 1))) * ∫ t in Set.Ioc (-rad1 N 1) (rad1 N 1), localCube1 N 1 0 t := by
  have hr0 : 0 ≤ rad1 N 1 := by unfold rad1; positivity
  simp only [zero_div, mul_zero, neg_zero, e_zero, one_mul]
  have heq_set : (Set.Icc (0 : ℝ) (rad1 N 1) ∪ Set.Icc (1 - rad1 N 1) 1) ∩ Set.Ioc (0 : ℝ) 1 =ᵐ[volume]
      Set.Ioc 0 (rad1 N 1) ∪ Set.Ioc (1 - rad1 N 1) 1 := by
    have h1 : (Set.Icc (0 : ℝ) (rad1 N 1) ∩ Set.Ioc (0 : ℝ) 1) = Set.Ioc 0 (rad1 N 1) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioc]
      exact ⟨fun h => ⟨h.2.1, h.1.2⟩, fun h => ⟨⟨h.1.le, h.2⟩, h.1, by linarith [h.2, hrad1_lt]⟩⟩
    have h2 : (Set.Icc (1 - rad1 N 1) 1 ∩ Set.Ioc (0 : ℝ) 1) = Set.Icc (1 - rad1 N 1) 1 := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioc]
      exact ⟨fun h => h.1, fun h => ⟨h, by linarith [h.1, hrad1_lt], h.2⟩⟩
    rw [Set.union_inter_distrib_right, h1, h2]
    exact Filter.EventuallyEqSet.union
      (Filter.Eventually.of_forall fun _ => Iff.rfl)
      Ioc_ae_eq_Icc.symm
  have hdisj0 : Disjoint (Set.Ioc (0 : ℝ) (rad1 N 1)) (Set.Ioc (1 - rad1 N 1) 1) := by
    rw [Set.disjoint_left]; intro x hx hy; linarith [hx.2, hy.1]
  have hcon1 : Set.EqOn (fun x => P x ^ 3 * e (-(N * x))) (translatedCube1 N 1 0 0) (Set.Ioc 0 (rad1 N 1)) := by
    intro x hx; change P x ^ 3 * e (-(N * x)) = translatedCube1 N 1 0 0 x
    unfold translatedCube1
    rw [hP_eq 0 x (by simpa using hQ1) (by simpa [abs_of_pos hx.1] using hx.2)]
    have h0m : (Int.emod (0 : ℚ).num (0 : ℚ).den).toNat = 0 := by decide
    have h0d : (0 : ℚ).den = 1 := rfl
    have h0c : ((0 : ℚ) : ℝ) = 0 := rfl
    rw [h0m, h0d, h0c]
  have hcon2 : Set.EqOn (fun x => P x ^ 3 * e (-(N * x))) (translatedCube1 N 1 0 1) (Set.Ioc (1 - rad1 N 1) 1) := by
    intro x hx; change P x ^ 3 * e (-(N * x)) = translatedCube1 N 1 0 1 x
    unfold translatedCube1
    have hbd1 : |x - (1 : ℚ)| ≤ rad1 N (1 : ℚ).den := by
      rw [Rat.cast_one, abs_of_nonpos (by linarith [hx.2])]
      change -(x - 1) ≤ rad1 N 1; linarith [hx.1]
    rw [hP_eq 1 x (by simpa using hQ1) hbd1]
    have h1m : (Int.emod (1 : ℚ).num (1 : ℚ).den).toNat = 0 := by decide
    have h1d : (1 : ℚ).den = 1 := rfl
    have h1c : ((1 : ℚ) : ℝ) = 1 := rfl
    rw [h1m, h1d, h1c]
  have hint1 : IntegrableOn (translatedCube1 N 1 0 0) (Set.Ioc 0 (rad1 N 1)) := by
    have := (integrable_localCube1 hN0 1 0).comp_sub_right (0 : ℝ)
    exact (this.integrableOn.congr_fun (fun x _ => by unfold translatedCube1 localCube1; simp) measurableSet_Ioc)
  have hint2 : IntegrableOn (translatedCube1 N 1 0 1) (Set.Ioc (1 - rad1 N 1) 1) := by
    have := ((integrable_localCube1 hN0 1 0).comp_sub_right (1 : ℝ)).const_mul (e (-(N * (1 : ℝ))))
    exact (this.integrableOn.congr_fun (fun x _ => by unfold translatedCube1 localCube1; rw [show (-(N * x) : ℝ) = -(N * 1) + (-N * (x - 1)) by ring, e_add]; ring) measurableSet_Ioc)
  rw [setIntegral_congr_set heq_set, setIntegral_union hdisj0 measurableSet_Ioc
    (hint1.congr_fun hcon1.symm measurableSet_Ioc) (hint2.congr_fun hcon2.symm measurableSet_Ioc),
    setIntegral_congr_fun measurableSet_Ioc hcon1, setIntegral_congr_fun measurableSet_Ioc hcon2]
  have htr := integral_translatedCube1 N
  have hp0 := htr 1 0 0 0 (rad1 N 1) hr0
  have hp1 := htr 1 0 1 (-rad1 N 1) 0 (neg_nonpos.mpr hr0)
  simp only [zero_add, mul_zero, neg_zero, e_zero, one_mul] at hp0
  simp only [add_zero, ← sub_eq_add_neg, endpoint_phase, one_mul] at hp1
  rw [hp0, hp1, add_comm, ← intervalIntegral.integral_of_le (neg_nonpos.mpr hr0),
    ← intervalIntegral.integral_of_le hr0, ← intervalIntegral.integral_of_le (by linarith : -rad1 N 1 ≤ rad1 N 1)]
  exact intervalIntegral.integral_add_adjacent_intervals
    (integrable_localCube1 hN0 1 0).intervalIntegrable (integrable_localCube1 hN0 1 0).intervalIntegrable

private theorem major_atom_disjoint {N : ℕ} (hnR : (10 : ℝ) ^ 18 ≤ (N : ℝ))
    {q₁ b₁ q₂ b₂ : ℕ} (hne : (⟨q₁, b₁⟩ : Σ q : ℕ, ℕ) ≠ ⟨q₂, b₂⟩)
    (hq1 : q₁ ∈ Icc 1 ⌊Qmaj1 N⌋₊) (hq2 : q₂ ∈ Icc 1 ⌊Qmaj1 N⌋₊)
    (hb1 : b₁ ∈ arcNumerators q₁) (hb2 : b₂ ∈ arcNumerators q₂) :
    Disjoint
      (if q₁ = 1 then Set.Icc (0 : ℝ) (rad1 N 1) ∪ Set.Icc (1 - rad1 N 1) 1
       else Set.Icc ((b₁ : ℝ) / q₁ - rad1 N q₁) ((b₁ : ℝ) / q₁ + rad1 N q₁))
      (if q₂ = 1 then Set.Icc (0 : ℝ) (rad1 N 1) ∪ Set.Icc (1 - rad1 N 1) 1
       else Set.Icc ((b₂ : ℝ) / q₂ - rad1 N q₂) ((b₂ : ℝ) / q₂ + rad1 N q₂)) := by
  have hq1l : (q₁ : ℝ) ≤ Qmaj1 N := (by exact_mod_cast (mem_Icc.mp hq1).2 : (q₁ : ℝ) ≤ ⌊Qmaj1 N⌋₊).trans (Nat.floor_le (by unfold Qmaj1; positivity))
  have hq2l : (q₂ : ℝ) ≤ Qmaj1 N := (by exact_mod_cast (mem_Icc.mp hq2).2 : (q₂ : ℝ) ≤ ⌊Qmaj1 N⌋₊).trans (Nat.floor_le (by unfold Qmaj1; positivity))
  have hmk : ∀ q b, q ∈ Icc 1 ⌊Qmaj1 N⌋₊ → b ∈ arcNumerators q →
      q ≠ 1 → ∃ r : ℚ, r.den = q ∧ (r : ℝ) = (b : ℝ) / q ∧ (r.den : ℝ) ≤ Qmaj1 N := by
    intro q b hq hb hne1
    let r : ℚ := ⟨b, q, by have := (mem_Icc.mp hq).1; omega, (mem_filter.mp hb).2.symm⟩
    exact ⟨r, rfl, by simp [r, Rat.cast_def],
      (by exact_mod_cast (mem_Icc.mp hq).2 : (q : ℝ) ≤ ⌊Qmaj1 N⌋₊).trans (Nat.floor_le (by unfold Qmaj1; positivity))⟩
  by_cases h1 : q₁ = 1 <;> by_cases h2 : q₂ = 1
  · subst h1 h2
    simp [arcNumerators] at hb1 hb2; subst hb1 hb2; exact absurd rfl hne
  · subst h1; obtain ⟨r, hrd, hrr, hrl⟩ := hmk q₂ b₂ hq2 hb2 h2
    simp only [↓reduceIte, h2]
    have hdL := disjoint_windows1 hnR (r := 0) (s := r) (fun h => h2 (by rw [← hrd, ← h]; simp)) (by simpa using hq1l) hrl
    have hdR := disjoint_windows1 hnR (r := 1) (s := r) (fun h => h2 (by rw [← hrd, ← h]; simp)) (by simpa using hq1l) hrl
    rw [Set.disjoint_left]; intro x hx hy; rcases hx with hL' | hR'
    · exact Set.disjoint_left.mp hdL (show x ∈ Set.Icc _ _ from by simpa using ⟨by linarith [hL'.1, (show 0 ≤ rad1 N 1 by unfold rad1; positivity)], hL'.2⟩) (by simpa [hrd, hrr] using hy)
    · exact Set.disjoint_left.mp hdR (show x ∈ Set.Icc _ _ from by simpa using ⟨by linarith [hR'.1], by linarith [hR'.2, (show 0 ≤ rad1 N 1 by unfold rad1; positivity)]⟩) (by simpa [hrd, hrr] using hy)
  · subst h2; obtain ⟨r, hrd, hrr, hrl⟩ := hmk q₁ b₁ hq1 hb1 h1
    simp only [↓reduceIte, h1]
    have hdL := disjoint_windows1 hnR (r := r) (s := 0) (fun h => h1 (by rw [← hrd, h]; simp)) hrl (by simpa using hq2l)
    have hdR := disjoint_windows1 hnR (r := r) (s := 1) (fun h => h1 (by rw [← hrd, h]; simp)) hrl (by simpa using hq2l)
    rw [Set.disjoint_left]; intro x hx hy; rcases hy with hL' | hR'
    · exact Set.disjoint_left.mp hdL (by simpa [hrd, hrr] using hx) (show x ∈ Set.Icc _ _ from by simpa using ⟨by linarith [hL'.1, (show 0 ≤ rad1 N 1 by unfold rad1; positivity)], hL'.2⟩)
    · exact Set.disjoint_left.mp hdR (by simpa [hrd, hrr] using hx) (show x ∈ Set.Icc _ _ from by simpa using ⟨by linarith [hR'.1], by linarith [hR'.2, (show 0 ≤ rad1 N 1 by unfold rad1; positivity)]⟩)
  · obtain ⟨r₁, hd1, hr1, hl1⟩ := hmk q₁ b₁ hq1 hb1 h1
    obtain ⟨r₂, hd2, hr2, hl2⟩ := hmk q₂ b₂ hq2 hb2 h2
    have hrne : r₁ ≠ r₂ := fun h => hne (Sigma.ext (by rw [← hd1, ← hd2, h]) (by
      have hb_eq : (b₁ : ℝ) / q₁ = (b₂ : ℝ) / q₂ := by rw [← hr1, ← hr2, h]
      have hq_eq : q₁ = q₂ := by rw [← hd1, ← hd2, h]
      subst hq_eq
      have hq1_pos : 1 ≤ q₁ := (mem_Icc.mp hq1).1
      have : b₁ = b₂ := by exact_mod_cast (div_left_inj₀ (by exact_mod_cast (by omega : q₁ ≠ 0) : (q₁ : ℝ) ≠ 0)).mp hb_eq
      simp [this]))
    simpa [h1, h2, hd1, hd2, hr1, hr2] using disjoint_windows1 hnR hrne hl1 hl2

private theorem major_atom_int_ne_one {N : ℕ} (hN0 : (0 : ℝ) < N) (hL0 : 0 < Real.log (N : ℝ))
    {P : ℝ → ℂ}
    (hP_eq : ∀ (r : ℚ) (x : ℝ), (r.den : ℝ) ≤ Qmaj1 N → |x - (r : ℝ)| ≤ rad1 N r.den →
      P x = principalWave1 N r.den ((r.num.emod r.den).toNat) (x - (r : ℝ)))
    (hrad_small : ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Qmaj1 N → rad1 N q < 1 / (2 * (q : ℝ) * Qmaj1 N))
    {q b : ℕ} (hq1 : 1 ≤ q) (hqle : (q : ℝ) ≤ Qmaj1 N) (hd1 : q ≠ 1) (hb : b ∈ arcNumerators q) :
    ∫ x in Set.Icc ((b : ℝ) / q - rad1 N q) ((b : ℝ) / q + rad1 N q) ∩ Set.Ioc (0 : ℝ) 1,
        P x ^ 3 * e (-(N * x)) =
      e (-(N * ((b : ℝ) / q))) * ∫ t in Set.Ioc (-rad1 N q) (rad1 N q), localCube1 N q b t := by
  have hr0 : 0 ≤ rad1 N q := by unfold rad1; positivity
  have hcop : q.Coprime b := (mem_filter.mp hb).2
  have hb_lt : b < q := mem_range.mp (mem_filter.mp hb).1
  have hb_pos : 1 ≤ b := by
    by_contra h; have hb0 : b = 0 := by omega
    subst hb0; simp at hcop; exact hd1 hcop
  have hcon : Set.EqOn (fun x => P x ^ 3 * e (-(N * x))) (translatedCube1 N q b ((b : ℝ) / q))
      (Set.Ioc ((b : ℝ) / q - rad1 N q) ((b : ℝ) / q + rad1 N q)) := by
    intro x hx; change P x ^ 3 * e (-(N * x)) = translatedCube1 N q b ((b : ℝ) / q) x
    unfold translatedCube1
    let r : ℚ := ⟨b, q, by omega, hcop.symm⟩
    have hrr : (r : ℝ) = (b : ℝ) / q := by simp [r, Rat.cast_def]
    have hmod : (r.num.emod r.den).toNat = b := by
      have hltz : (b : ℤ) < (q : ℤ) := Nat.cast_lt.mpr hb_lt
      change (Int.emod (b : ℤ) (q : ℤ)).toNat = b
      rw [show Int.emod (b : ℤ) (q : ℤ) = (b : ℤ) from Int.emod_eq_of_lt (Int.natCast_nonneg b) hltz]
      exact Int.toNat_natCast b
    rw [hP_eq r x (by simpa [r] using hqle) (by rw [hrr, abs_le]; constructor <;> linarith [hx.1, hx.2]), hmod, hrr]
  have hsub_c : Set.Icc ((b : ℝ) / q - rad1 N q) ((b : ℝ) / q + rad1 N q) ⊆ Set.Ioc (0 : ℝ) 1 := by
    intro x hx
    have hgap := hrad_small q (by omega) hqle
    have hQ1 : (1 : ℝ) ≤ Qmaj1 N := by
      have h1r : (1 : ℝ) ≤ q := by exact_mod_cast hq1
      exact h1r.trans hqle
    have hr_lt : rad1 N q < 1 / (q : ℝ) := hgap.trans_le (by rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith)
    have h1q : 1 / (q : ℝ) ≤ (b : ℝ) / q := by gcongr; exact_mod_cast hb_pos
    have hbq : (b : ℝ) / q + 1 / (q : ℝ) ≤ 1 := by
      rw [← add_div, div_le_one (by exact_mod_cast (by omega : 0 < q))]; exact_mod_cast (by omega : b + 1 ≤ q)
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hae : (Set.Icc ((b : ℝ) / q - rad1 N q) ((b : ℝ) / q + rad1 N q) ∩ Set.Ioc (0 : ℝ) 1 : Set ℝ) =ᵐ[volume]
      Set.Ioc ((b : ℝ) / q - rad1 N q) ((b : ℝ) / q + rad1 N q) := by
    rw [Set.inter_eq_left.mpr hsub_c]
    exact Ioc_ae_eq_Icc.symm
  rw [setIntegral_congr_set hae, setIntegral_congr_fun measurableSet_Ioc hcon]
  simpa [sub_eq_add_neg] using integral_translatedCube1 N q b ((b : ℝ) / q) (-rad1 N q) (rad1 N q) (by linarith)

private theorem major_integral_lower (rh : RiemannHypothesis)
    (grh : ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d), χ.IsPrimitive →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2)
    (grh4 : ∀ s : ℂ, 0 < s.re → s.re < 1 → chi4Mod4.LFunction s = 0 → s.re = 1 / 2)
    {N : ℕ} (hm : N % 4 = 3) (hn : 10 ^ 18 ≤ N) :
    0.0555 * (N : ℝ) ^ 2 ≤ (∫ α in Set.Ioc (0 : ℝ) 1 \ minorArcs1 N, wave1 N α ^ 3 * e (-(N * α))).re := by
  have hnR : (10 : ℝ) ^ 18 ≤ (N : ℝ) := by exact_mod_cast hn
  have hN0 : (0 : ℝ) < N := by linarith
  have hL := log_1e18 hnR
  have hL0 : 0 < Real.log (N : ℝ) := by linarith
  set Q := ⌊Qmaj1 N⌋₊
  have hQ_ge : 1600 ≤ Q := by
    apply Nat.le_floor; unfold Qmaj1; push_cast; nlinarith
  have hQ_pos : 0 < Q := by omega
  -- Define atom sets mirroring `Upper05.arcAtom` with `Qmaj1` and `rad1`.
  let atom (q b : ℕ) : Set ℝ :=
    if q = 1 then Set.Icc (0 : ℝ) (rad1 N 1) ∪ Set.Icc (1 - rad1 N 1) 1
    else Set.Icc ((b : ℝ) / q - rad1 N q) ((b : ℝ) / q + rad1 N q)
  classical
  let P (x : ℝ) : ℂ :=
    if h : ∃ r : ℚ, (r.den : ℝ) ≤ Qmaj1 N ∧ |x - r| ≤ rad1 N r.den then
      let r := Classical.choose h
      principalWave1 N r.den (r.num.emod r.den).toNat (x - r)
    else 0
  have hP_eq : ∀ (r : ℚ) (x : ℝ), (r.den : ℝ) ≤ Qmaj1 N → |x - r| ≤ rad1 N r.den →
      P x = principalWave1 N r.den (r.num.emod r.den).toNat (x - r) := by
    intro r x hr hx
    have hex : ∃ s : ℚ, (s.den : ℝ) ≤ Qmaj1 N ∧ |x - s| ≤ rad1 N s.den := ⟨r, hr, hx⟩
    simp only [P, dif_pos hex]
    have hs := Classical.choose_spec hex
    have heq : Classical.choose hex = r := by
      by_contra hne
      have hd := disjoint_windows1 hnR hne hs.1 hr
      rw [Set.disjoint_left] at hd
      exact hd (show x ∈ Set.Icc _ _ from ⟨by linarith [(abs_le.mp hs.2).1], by linarith [(abs_le.mp hs.2).2]⟩)
        (show x ∈ Set.Icc _ _ from ⟨by linarith [(abs_le.mp hx).1], by linarith [(abs_le.mp hx).2]⟩)
    rw [heq]
  have hrad1_lt : rad1 N 1 < 1 / 2 := by
    unfold rad1; simp [Nat.totient_one]
    rw [show (2⁻¹ : ℝ) = 1 / 2 by norm_num, div_lt_div_iff₀ hN0 (by norm_num)]
    have hlog100 : Real.log (100 : ℝ) ≤ 5 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      exact exp_ge_pow_taylor 5 5 0 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hsub := Real.log_le_sub_one_of_pos (div_pos hN0 (by norm_num : (0 : ℝ) < 100))
    rw [Real.log_div hN0.ne' (by norm_num)] at hsub
    linarith only [hsub, hlog100, hnR]
  have hrad_small : ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Qmaj1 N → rad1 N q < 1 / (2 * (q : ℝ) * Qmaj1 N) := by
    intro q hq hql
    have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
    have hq_rat : (q : ℝ) / q.totient ≤ 60 * Real.log N := by
      by_cases h61 : 61 ≤ q
      · have hp := (show (9 : ℝ) * q ≤ 2 * (q.totient : ℝ) ^ 2 by exact_mod_cast phi_sq_ge_nine_halves h61)
        have : (q : ℝ) ^ 2 ≤ (60 * Real.log N * q.totient) ^ 2 := by unfold Qmaj1 at hql; nlinarith
        exact (div_le_iff₀ hφ).mpr (le_of_sq_le_sq this (by positivity))
      · have hφ1' : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
        rw [div_le_iff₀ hφ]; nlinarith [show (q : ℝ) ≤ 60 by exact_mod_cast (by omega : q ≤ 60)]
    have hprod : 40 * Real.log N * ((q : ℝ) / q.totient) * Qmaj1 N < N := by
      have hsc : (Real.log N) ^ 3 / Real.exp (Real.log N / 2) ≤ 41.44 ^ 3 / Real.exp (41.44 / 2) :=
        l3_exp_anti (by norm_num) hL
      have he : (996000000 : ℝ) ≤ Real.exp (41.44 / 2) := exp_4144_half_ge
      have h3 : (Real.log N) ^ 3 ≤ (41.44 ^ 3 / 996000000) * Real.exp (Real.log N / 2) := by
        have := (div_le_iff₀ (Real.exp_pos _)).mp (hsc.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) he)); linarith
      have hN_half : N = Real.exp (Real.log N / 2) * Real.exp (Real.log N / 2) := by
        rw [← Real.exp_add]; ring_nf; exact (Real.exp_log hN0).symm
      unfold Qmaj1
      have hle14 : 40 * Real.log N * ((q : ℝ) / q.totient) * (6 * (Real.log N) ^ 2) ≤ 14400 * (Real.log N) ^ 4 := by
        have h1 := mul_le_mul_of_nonneg_left hq_rat (by positivity : 0 ≤ 40 * Real.log N)
        have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 6 * (Real.log N) ^ 2)
        have h3 : 40 * Real.log N * (60 * Real.log N) * (6 * (Real.log N) ^ 2) = 14400 * (Real.log N) ^ 4 := by ring
        linarith only [h2, h3]
      have h14 : 14400 * (Real.log N) ^ 4 < N := by
        have h1 : Real.log N ≤ (41.44 ^ 3 / (996000000 * 41.44 ^ 2)) * Real.exp (Real.log N / 2) := by
          have h41 : 41.44 ^ 2 * Real.log N ≤ (Real.log N) ^ 3 := by
            have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hL 2) hL0.le
            rw [show Real.log N ^ 2 * Real.log N = Real.log N ^ 3 by ring] at this; exact this
          linarith only [h41, h3]
        have hm := mul_le_mul h3 h1 hL0.le (by positivity)
        have hc : (14400 : ℝ) * (41.44 ^ 3 / 996000000) * (41.44 ^ 3 / (996000000 * 41.44 ^ 2)) < 1 := by norm_num
        calc 14400 * (Real.log N) ^ 4 = 14400 * ((Real.log N) ^ 3 * Real.log N) := by ring
          _ ≤ 14400 * ((41.44 ^ 3 / 996000000 * Real.exp (Real.log N / 2)) *
                (41.44 ^ 3 / (996000000 * 41.44 ^ 2) * Real.exp (Real.log N / 2))) :=
              mul_le_mul_of_nonneg_left hm (by norm_num)
          _ = (14400 * (41.44 ^ 3 / 996000000) * (41.44 ^ 3 / (996000000 * 41.44 ^ 2))) *
                (Real.exp (Real.log N / 2) * Real.exp (Real.log N / 2)) := by ring
          _ < 1 * (Real.exp (Real.log N / 2) * Real.exp (Real.log N / 2)) :=
              mul_lt_mul_of_pos_right hc (mul_pos (Real.exp_pos _) (Real.exp_pos _))
          _ = N := by rw [one_mul, ← hN_half]
      linarith only [hle14, h14]
    have hQpos : 0 < Qmaj1 N := by unfold Qmaj1; positivity
    unfold rad1; rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hmul := mul_lt_mul_of_pos_left hprod hφ
    have heq : (q.totient : ℝ) * (40 * Real.log N * ((q : ℝ) / q.totient) * Qmaj1 N) =
        20 * Real.log N * (2 * (q : ℝ) * Qmaj1 N) := by field_simp [hφ.ne']; ring
    linarith
  let Maj := Set.Ioc (0 : ℝ) 1 \ minorArcs1 N
  have hMaj_meas : MeasurableSet Maj := measurableSet_Ioc.diff (measurable_minorArcs1 N)
  have hMaj_eq : Maj = (⋃ q ∈ Icc 1 Q, ⋃ b ∈ arcNumerators q, atom q b) ∩ Set.Ioc (0 : ℝ) 1 := by
    ext x; constructor
    · intro hx
      have hc : x ∈ centralArcs1 N := by by_contra h; exact hx.2 ⟨hx.1, h⟩
      obtain ⟨⟨r, hr⟩, hrx⟩ := Set.mem_iUnion.mp hc
      refine ⟨?_, hx.1⟩
      have hq : r.den ∈ Icc 1 Q := mem_Icc.mpr ⟨r.pos, Nat.le_floor hr⟩
      have hru : (0 : ℝ) ≤ r ∧ (r : ℝ) ≤ 1 := by
        constructor
        · by_contra hlt; push_neg at hlt
          have hgap : 1 / (r.den : ℝ) ≤ -(r : ℝ) := by
            have := GoldbachEnergy.rat_distance_lower (r := r) (s := 0) (fun h => by rw [h] at hlt; norm_num at hlt)
            simpa [abs_of_neg hlt] using this
          have hQ1 : (1 : ℝ) ≤ Qmaj1 N := by unfold Qmaj1; nlinarith
          have hr_lt := hrad_small r.den r.pos hr
          have hdiv := div_le_div_of_nonneg_left zero_le_one (by positivity : (0 : ℝ) < 2 * r.den)
            (le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ 2 * r.den) hQ1)
          rw [show (1 : ℝ) / (2 * (r.den : ℝ)) = (1 / 2) * (1 / (r.den : ℝ)) by ring] at hdiv
          have hrx2 : x ≤ (r : ℝ) + rad1 N r.den := hrx.2
          have hx1 : (0 : ℝ) < x := hx.1.1
          have hpos2 : (0 : ℝ) < 1 / (r.den : ℝ) := by positivity
          linarith only [hx1, hrx2, hgap, hr_lt, hdiv, hpos2]
        · by_contra hgt; push_neg at hgt
          have hgap : 1 / (r.den : ℝ) ≤ (r : ℝ) - 1 := by
            have := GoldbachEnergy.rat_distance_lower (r := r) (s := 1) (fun h => by rw [h] at hgt; norm_num at hgt)
            simpa [abs_of_pos (by linarith : (0 : ℝ) < (r : ℝ) - 1)] using this
          have hQ1 : (1 : ℝ) ≤ Qmaj1 N := by unfold Qmaj1; nlinarith
          have hr_lt := hrad_small r.den r.pos hr
          have hdiv := div_le_div_of_nonneg_left zero_le_one (by positivity : (0 : ℝ) < 2 * r.den)
            (le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ 2 * r.den) hQ1)
          rw [show (1 : ℝ) / (2 * (r.den : ℝ)) = (1 / 2) * (1 / (r.den : ℝ)) by ring] at hdiv
          have hrx1 : (r : ℝ) - rad1 N r.den ≤ x := hrx.1
          have hx2 : x ≤ 1 := hx.1.2
          have hpos2 : (0 : ℝ) < 1 / (r.den : ℝ) := by positivity
          linarith only [hx2, hrx1, hgap, hr_lt, hdiv, hpos2]
      have hnum_nn : 0 ≤ r.num := Rat.num_nonneg.mpr (by exact_mod_cast hru.1)
      have hcoef : ((r.num.natAbs : ℕ) : ℝ) = ((r.num : ℤ) : ℝ) := by
        rw [← Int.cast_natCast]; congr 1; omega
      have hfrac : (r : ℝ) = (r.num.natAbs : ℝ) / r.den := by rw [Rat.cast_def, hcoef]
      refine Set.mem_iUnion₂.mpr ⟨r.den, hq, ?_⟩
      by_cases hd1 : r.den = 1
      · refine Set.mem_iUnion₂.mpr ⟨0, by simp [arcNumerators, hd1], ?_⟩
        simp only [atom, hd1, ↓reduceIte]
        have hle1 : r.num.natAbs ≤ 1 := by
          have := hru.2; rw [hfrac, hd1, Nat.cast_one, div_one] at this; exact_mod_cast this
        rcases (by omega : r.num.natAbs = 0 ∨ r.num.natAbs = 1) with h0 | h1
        · left; exact ⟨hx.1.1.le, by simpa [hd1, hfrac, h0] using hrx.2⟩
        · right; exact ⟨by simpa [hd1, hfrac, h1] using hrx.1, hx.1.2⟩
      · have hr_lt1 : (r : ℝ) < 1 := lt_of_le_of_ne hru.2 fun e => hd1 (by
          have : r = 1 := by exact_mod_cast e
          simp [this])
        have hblt : r.num.natAbs < r.den := by
          rw [hfrac, div_lt_iff₀ (by exact_mod_cast r.pos), one_mul] at hr_lt1; exact_mod_cast hr_lt1
        refine Set.mem_iUnion₂.mpr ⟨r.num.natAbs, mem_filter.mpr ⟨mem_range.mpr hblt, r.reduced.symm⟩, ?_⟩
        simpa [atom, hd1, hfrac] using hrx
    · rintro ⟨hu, hx⟩
      refine ⟨hx, fun hm' => hm'.2 ?_⟩
      obtain ⟨q, hq, hq'⟩ := Set.mem_iUnion₂.mp hu
      obtain ⟨b, hb, hxa⟩ := Set.mem_iUnion₂.mp hq'
      have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
      have hqle : (q : ℝ) ≤ Qmaj1 N := (by exact_mod_cast (mem_Icc.mp hq).2 : (q : ℝ) ≤ Q).trans (Nat.floor_le (by unfold Qmaj1; positivity))
      by_cases hd1 : q = 1
      · subst hd1; simp only [atom, ↓reduceIte] at hxa
        rcases hxa with hL' | hR'
        · exact Set.mem_iUnion.mpr ⟨⟨0, by simpa using hqle⟩, by simpa using ⟨by linarith [hL'.1, (show 0 ≤ rad1 N 1 by unfold rad1; positivity)], hL'.2⟩⟩
        · exact Set.mem_iUnion.mpr ⟨⟨1, by simpa using hqle⟩, by simpa using ⟨by linarith [hR'.1], by linarith [hR'.2, (show 0 ≤ rad1 N 1 by unfold rad1; positivity)]⟩⟩
      · simp only [atom, hd1, ↓reduceIte] at hxa
        have hcop : q.Coprime b := (mem_filter.mp hb).2
        let r : ℚ := ⟨b, q, by omega, hcop.symm⟩
        have hrr : (r : ℝ) = (b : ℝ) / q := by simp [r, Rat.cast_def]
        exact Set.mem_iUnion.mpr ⟨⟨r, by simpa [r] using hqle⟩, by simpa [r, hrr] using hxa⟩
  have hMaj_len : volume.real Maj ≤ 240 * (Real.log N) ^ 3 / N := by
    have hsub : Maj ⊆ ⋃ q ∈ Icc 1 Q, ⋃ b ∈ arcNumerators q, atom q b := by rw [hMaj_eq]; exact Set.inter_subset_left
    have hlen_atom : ∀ q ∈ Icc 1 Q, ∀ b ∈ arcNumerators q, volume.real (atom q b) ≤ 2 * rad1 N q := by
      intro q hq b _
      have hr0 : 0 ≤ rad1 N q := by unfold rad1; positivity
      by_cases hd1 : q = 1
      · subst hd1; simp only [atom, ↓reduceIte]
        exact (measureReal_union_le _ _).trans_eq (by
          rw [Real.volume_real_Icc_of_le hr0, Real.volume_real_Icc_of_le (by linarith : 1 - rad1 N 1 ≤ 1)]; ring)
      · simp only [atom, hd1, ↓reduceIte]
        rw [Real.volume_real_Icc_of_le (by linarith)]; linarith
    calc volume.real Maj
        ≤ ∑ q ∈ Icc 1 Q, ∑ b ∈ arcNumerators q, volume.real (atom q b) := by
            have hfinU : volume (⋃ q ∈ Icc 1 Q, ⋃ b ∈ arcNumerators q, atom q b) ≠ ⊤ := by
              refine (measure_biUnion_finset_le _ _).trans_lt ?_ |> ne_of_lt
              exact ENNReal.sum_lt_top.mpr fun q _ => (measure_biUnion_finset_le _ _).trans_lt
                (ENNReal.sum_lt_top.mpr fun b _ => by
                  dsimp [atom]; split_ifs
                  · exact (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨by simp, by simp⟩)
                  · simp)
            exact (measureReal_mono hsub hfinU).trans ((measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun q _ => measureReal_biUnion_finset_le _ _))
      _ ≤ ∑ q ∈ Icc 1 Q, ∑ _b ∈ arcNumerators q, (2 * rad1 N q) := sum_le_sum fun q hq => sum_le_sum fun b hb => hlen_atom q hq b hb
      _ = ∑ q ∈ Icc 1 Q, (40 * Real.log N / N) := by
          refine sum_congr rfl fun q hq => ?_
          have hcard : (arcNumerators q).card = q.totient := by rfl
          have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (mem_Icc.mp hq).1
          simp [hcard, rad1]; field_simp [hφ.ne', hN0.ne']; ring
      _ = (Q : ℝ) * (40 * Real.log N / N) := by simp
      _ ≤ Qmaj1 N * (40 * Real.log N / N) := by gcongr; exact Nat.floor_le (by unfold Qmaj1; positivity)
      _ = 240 * (Real.log N) ^ 3 / N := by unfold Qmaj1; ring
  -- Analytic error `∫_{Maj} ‖wave1^3 - P^3‖ ≤ 0.0018 * N^2`!
  have hMaj_err : ‖∫ x in Maj, (wave1 N x ^ 3 - P x ^ 3) * e (-(N * x))‖ ≤ 0.0018 * (N : ℝ) ^ 2 := by
    let E := 0.0015 * N / Real.log N
    have hE0 : 0 ≤ E := by dsimp [E]; positivity
    have hpt_err : ∀ x ∈ Maj, ‖wave1 N x - P x‖ ≤ E := by
      intro x hx
      have hc : x ∈ centralArcs1 N := by by_contra h; exact hx.2 ⟨hx.1, h⟩
      obtain ⟨⟨r, hr⟩, hrx⟩ := Set.mem_iUnion.mp hc
      have hβ : |x - r| ≤ rad1 N r.den := abs_le.mpr ⟨by linarith [hrx.1], by linarith [hrx.2]⟩
      rw [hP_eq r x hr hβ]
      exact major_pointwise_error rh grh hnR r hr hβ
    have hc1 := continuous_wave1 N hN0
    have hi2 : IntegrableOn (fun x => ‖wave1 N x‖ ^ 2) (Set.Ioc (0 : ℝ) 1) volume := (hc1.norm.pow 2).integrableOn_Ioc
    have hfin : volume Maj ≠ ⊤ := (measure_mono (Set.sdiff_subset : Maj ⊆ Set.Ioc 0 1)).trans_lt (by simp) |>.ne
    have hdom1 : IntegrableOn (fun x => 4.5 * E * ‖wave1 N x‖ ^ 2) Maj volume :=
      (hi2.mono_set Set.sdiff_subset).const_mul (4.5 * E)
    have hdom2 : IntegrableOn (fun _ : ℝ => 2.5 * E ^ 3) Maj volume :=
      integrableOn_const (C := 2.5 * E ^ 3) hfin
    have hdom : IntegrableOn (fun x => 4.5 * E * ‖wave1 N x‖ ^ 2 + 2.5 * E ^ 3) Maj volume :=
      hdom1.add hdom2
    have hb := norm_integral_le_of_norm_le hdom ((ae_restrict_mem hMaj_meas).mono fun x hx =>
      calc ‖(wave1 N x ^ 3 - P x ^ 3) * e (-(N * x))‖
          = ‖wave1 N x ^ 3 - P x ^ 3‖ * ‖e (-(N * x))‖ := norm_mul _ _
        _ = ‖wave1 N x ^ 3 - P x ^ 3‖ * 1 := by rw [norm_e]
        _ = ‖wave1 N x ^ 3 - P x ^ 3‖ := mul_one _
        _ ≤ 4.5 * E * ‖wave1 N x‖ ^ 2 + 2.5 * E ^ 3 := cube_difference (hpt_err x hx))
    refine hb.trans ?_
    rw [integral_add hdom1 hdom2, integral_const_mul, setIntegral_const, smul_eq_mul]
    have he := (setIntegral_mono_set hi2 (ae_of_all _ fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall (Set.sdiff_subset : Maj ⊆ Set.Ioc 0 1))).trans (energy_mod1_le rh grh4 hnR)
    calc _ ≤ 4.5 * E * (0.26 * N * Real.log N) + (240 * (Real.log N) ^ 3 / N) * (2.5 * E ^ 3) := by gcongr
      _ = 0.001757025 * (N : ℝ) ^ 2 := by dsimp [E]; field_simp [hL0.ne', hN0.ne']; ring
      _ ≤ 0.0018 * (N : ℝ) ^ 2 := by nlinarith
  -- Evaluate `∫_{Maj} P^3 * e(-Nx) = ∑_{q≤Q} centrePhase1 N q * ∫_{-rad1}^{rad1} localCube1`!
  let idx := (Icc 1 Q).sigma arcNumerators
  have hMaj_idx : Maj = ⋃ p ∈ idx, (atom p.1 p.2 ∩ Set.Ioc (0 : ℝ) 1) := by
    ext x; rw [hMaj_eq]; simp only [idx, Set.mem_inter_iff, Set.mem_iUnion, mem_sigma]
    constructor
    · rintro ⟨⟨q, hq, b, hb, hxa⟩, hxI⟩; exact ⟨⟨q, b⟩, ⟨hq, hb⟩, hxa, hxI⟩
    · rintro ⟨⟨q, b⟩, ⟨hq, hb⟩, hxa, hxI⟩; exact ⟨⟨q, hq, b, hb, hxa⟩, hxI⟩
  have hP_int_all : ∀ q ∈ Icc 1 Q, ∀ b ∈ arcNumerators q,
      IntegrableOn (fun x => P x ^ 3 * e (-(N * x))) (atom q b ∩ Set.Ioc (0 : ℝ) 1) := by
    intro q hq b hb
    have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
    have hqle : (q : ℝ) ≤ Qmaj1 N := (by exact_mod_cast (mem_Icc.mp hq).2 : (q : ℝ) ≤ Q).trans (Nat.floor_le (by unfold Qmaj1; positivity))
    by_cases hd1 : q = 1
    · subst hd1; have hb0 : b = 0 := by simp [arcNumerators] at hb; exact hb
      subst hb0; simp only [atom, ↓reduceIte]
      have heq_set : (Set.Icc (0 : ℝ) (rad1 N 1) ∪ Set.Icc (1 - rad1 N 1) 1) ∩ Set.Ioc (0 : ℝ) 1 =ᵐ[volume]
          Set.Ioc 0 (rad1 N 1) ∪ Set.Ioc (1 - rad1 N 1) 1 := by
        have h1 : (Set.Icc (0 : ℝ) (rad1 N 1) ∩ Set.Ioc (0 : ℝ) 1) = Set.Ioc 0 (rad1 N 1) := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioc]
          exact ⟨fun h => ⟨h.2.1, h.1.2⟩, fun h => ⟨⟨h.1.le, h.2⟩, h.1, by linarith [h.2, hrad1_lt]⟩⟩
        have h2 : (Set.Icc (1 - rad1 N 1) 1 ∩ Set.Ioc (0 : ℝ) 1) = Set.Icc (1 - rad1 N 1) 1 := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioc]
          exact ⟨fun h => h.1, fun h => ⟨h, by linarith [h.1, hrad1_lt], h.2⟩⟩
        rw [Set.union_inter_distrib_right, h1, h2]
        exact Filter.EventuallyEqSet.union
          (Filter.Eventually.of_forall fun _ => Iff.rfl)
          Ioc_ae_eq_Icc.symm
      refine IntegrableOn.congr_set_ae ?_ heq_set
      exact (((integrable_localCube1 hN0 1 0).comp_sub_right (0 : ℝ)).integrableOn.congr_fun
        (fun x hx => by
          rw [hP_eq 0 x (by simpa using hqle) (by simpa [abs_of_pos hx.1] using hx.2)]
          have h0m : (Int.emod (0 : ℚ).num (0 : ℚ).den).toNat = 0 := by decide
          have h0d : (0 : ℚ).den = 1 := rfl
          have h0c : ((0 : ℚ) : ℝ) = 0 := rfl
          rw [h0m, h0d, h0c]; unfold localCube1; simp) measurableSet_Ioc).union
        ((((integrable_localCube1 hN0 1 0).comp_sub_right (1 : ℝ)).const_mul (e (-(N * (1 : ℝ))))).integrableOn.congr_fun
          (fun x hx => by
            have hbd1 : |x - (1 : ℚ)| ≤ rad1 N (1 : ℚ).den := by
              rw [Rat.cast_one, abs_of_nonpos (by linarith [hx.2])]
              change -(x - 1) ≤ rad1 N 1; linarith [hx.1]
            rw [hP_eq 1 x (by simpa using hqle) hbd1]
            have h1m : (Int.emod (1 : ℚ).num (1 : ℚ).den).toNat = 0 := by decide
            have h1d : (1 : ℚ).den = 1 := rfl
            have h1c : ((1 : ℚ) : ℝ) = 1 := rfl
            rw [h1m, h1d, h1c]
            unfold localCube1
            rw [show (-(N * x) : ℝ) = -(N * 1) + (-N * (x - 1)) by ring, e_add]; ring) measurableSet_Ioc)
    · have hcop : q.Coprime b := (mem_filter.mp hb).2
      have hb_lt : b < q := mem_range.mp (mem_filter.mp hb).1
      have hb_pos : 1 ≤ b := by
        by_contra h; have hb0 : b = 0 := by omega
        subst hb0; simp at hcop; exact hd1 hcop
      have hcon := ((integrable_localCube1 hN0 q b).comp_sub_right ((b : ℝ) / q)).const_mul (e (-(N * ((b : ℝ) / q))))
      simp only [atom, hd1, ↓reduceIte]
      refine hcon.integrableOn.congr_fun (fun x hx => ?_) (measurableSet_Icc.inter measurableSet_Ioc)
      let r : ℚ := ⟨b, q, by omega, hcop.symm⟩
      have hrr : (r : ℝ) = (b : ℝ) / q := by simp [r, Rat.cast_def]
      have hmod : (r.num.emod r.den).toNat = b := by
        have hltz : (b : ℤ) < (q : ℤ) := Nat.cast_lt.mpr hb_lt
        change (Int.emod (b : ℤ) (q : ℤ)).toNat = b
        rw [show Int.emod (b : ℤ) (q : ℤ) = (b : ℤ) from Int.emod_eq_of_lt (Int.natCast_nonneg b) hltz]
        exact Int.toNat_natCast b
      rw [hP_eq r x (by simpa [r] using hqle) (by rw [hrr, abs_le]; constructor <;> linarith [hx.1.1, hx.1.2]), hmod, hrr]
      unfold localCube1; rw [show (-(N * x) : ℝ) = -(N * ((b : ℝ) / q)) + (-N * (x - (b : ℝ) / q)) by ring, e_add]; ring
  have hP_int : ∫ x in Maj, P x ^ 3 * e (-(N * x)) =
      ∑ q ∈ Icc 1 Q, centrePhase1 N q *
        ∫ u in Set.Ioc (-rad1 N q) (rad1 N q), (1 / centralDen (1 / N) u ^ 3) * e (-N * u) := by
    have hdisj : Pairwise fun p₁ p₂ : Σ q : ℕ, ℕ =>
        p₁.1 ∈ Icc 1 Q → p₂.1 ∈ Icc 1 Q → p₁.2 ∈ arcNumerators p₁.1 → p₂.2 ∈ arcNumerators p₂.1 →
        Disjoint (atom p₁.1 p₁.2) (atom p₂.1 p₂.2) := by
      rintro ⟨q₁, b₁⟩ ⟨q₂, b₂⟩ hne hq1 hq2 hb1 hb2
      exact major_atom_disjoint hnR hne hq1 hq2 hb1 hb2
    have hatom_int : ∀ q ∈ Icc 1 Q, ∀ b ∈ arcNumerators q,
        ∫ x in atom q b ∩ Set.Ioc (0 : ℝ) 1, P x ^ 3 * e (-(N * x)) =
        e (-(N * ((b : ℝ) / q))) * ∫ t in Set.Ioc (-rad1 N q) (rad1 N q), localCube1 N q b t := by
      intro q hq b hb
      have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
      have hqle : (q : ℝ) ≤ Qmaj1 N := (by exact_mod_cast (mem_Icc.mp hq).2 : (q : ℝ) ≤ Q).trans (Nat.floor_le (by unfold Qmaj1; positivity))
      by_cases hd1 : q = 1
      · subst hd1
        have hb0 : b = 0 := by simp [arcNumerators] at hb; exact hb
        subst hb0; simp only [atom, ↓reduceIte, Nat.cast_zero, Nat.cast_one]
        exact major_atom_int_one hN0 hrad1_lt hP_eq (by simpa using hqle)
      · simp only [atom, hd1, ↓reduceIte]
        exact major_atom_int_ne_one hN0 hL0 hP_eq hrad_small hq1 hqle hd1 hb
    have hpd : (idx : Set (Σ q : ℕ, ℕ)).PairwiseDisjoint (fun p => atom p.1 p.2 ∩ Set.Ioc (0 : ℝ) 1) := by
      intro p₁ hp₁ p₂ hp₂ hne
      have h1 := mem_sigma.mp hp₁; have h2 := mem_sigma.mp hp₂
      exact (hdisj hne h1.1 h2.1 h1.2 h2.2).mono Set.inter_subset_left Set.inter_subset_left
    have hmeas_a : ∀ p ∈ idx, MeasurableSet (atom p.1 p.2 ∩ Set.Ioc (0 : ℝ) 1) := fun p _ => by
      dsimp [atom]; split_ifs
      · exact (measurableSet_Icc.union measurableSet_Icc).inter measurableSet_Ioc
      · exact measurableSet_Icc.inter measurableSet_Ioc
    rw [show (∫ x in Maj, P x ^ 3 * e (-(N * x))) = ∑ p ∈ idx, ∫ x in atom p.1 p.2 ∩ Set.Ioc (0 : ℝ) 1, P x ^ 3 * e (-(N * x)) by
      rw [hMaj_idx]
      exact integral_biUnion_finset idx hmeas_a hpd fun p hp =>
        let ⟨h1, h2⟩ := mem_sigma.mp hp; hP_int_all p.1 h1 p.2 h2]
    rw [Finset.sum_sigma]
    refine sum_congr rfl fun q hq => ?_
    calc ∑ b ∈ arcNumerators q, ∫ x in atom q b ∩ Set.Ioc (0 : ℝ) 1, P x ^ 3 * e (-(N * x))
        = ∑ b ∈ arcNumerators q, e (-(N * ((b : ℝ) / q))) *
            (ratAmp1 q b ^ 3 * ∫ u in Set.Ioc (-rad1 N q) (rad1 N q), (1 / centralDen (1 / N) u ^ 3) * e (-N * u)) := by
            refine sum_congr rfl fun b hb => ?_
            rw [hatom_int q hq b hb]
            refine congrArg (e (-(N * ((b : ℝ) / q))) * ·) ?_
            simp_rw [localCube1_eq, integral_const_mul]
      _ = centrePhase1 N q * ∫ u in Set.Ioc (-rad1 N q) (rad1 N q), (1 / centralDen (1 / N) u ^ 3) * e (-N * u) := by
            unfold centrePhase1
            have : arcNumerators q = (range q).filter fun b => Nat.Coprime b q := by
              unfold arcNumerators; ext b; simp [Nat.coprime_comm]
            rw [this, sum_mul]; refine sum_congr rfl fun b _ => by ring
  -- Full integral and truncation tail!
  have hfull : ∫ u : ℝ, (1 / centralDen (1 / N) u ^ 3) * e (-N * u) =
      (((N : ℝ) ^ 2 / (2 * Real.exp 1) : ℝ) : ℂ) := by
    rw [central_integral (one_div_pos.mpr hN0) hN0]
    have ha : (-(↑(1 / (N : ℝ)) : ℂ)) * ((N : ℝ) : ℂ) = -1 := by
      push_cast; rw [neg_mul, one_div_mul_cancel (show (N : ℂ) ≠ 0 by exact_mod_cast (by omega : N ≠ 0))]
    rw [show (-(↑(1 / (N : ℝ)) : ℂ)) * ((N : ℝ) : ℂ) = -1 from ha, ← Complex.ofReal_one, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Real.exp_neg]
    push_cast; ring
  have htail_q : ∀ q ∈ Icc 1 Q,
      ‖(∫ u in Set.Ioc (-rad1 N q) (rad1 N q), (1 / centralDen (1 / N) u ^ 3) * e (-N * u)) -
        (((N : ℝ) ^ 2 / (2 * Real.exp 1) : ℝ) : ℂ)‖ ≤
      (q.totient : ℝ) ^ 2 * (N : ℝ) ^ 2 / (3200 * π ^ 3 * (Real.log N) ^ 2) := by
    intro q hq
    have hq0 : 0 < q := (mem_Icc.mp hq).1
    have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq0
    set R := rad1 N q
    have hR : 0 < R := by dsimp [R, rad1]; positivity
    let f : ℝ → ℂ := fun u => (1 / centralDen (1 / N) u ^ 3) * e (-N * u)
    have hfi : Integrable f :=
      (integrable_invDen (one_div_pos.mpr hN0)).mul_bdd
        (continuous_e.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
        (Eventually.of_forall fun u => (norm_e _).le)
    rw [← hfull, ← integral_add_compl (s := Set.Ioc (-R) R) measurableSet_Ioc hfi, sub_add_cancel_left, norm_neg]
    have hc : (Set.Ioc (-R) R)ᶜ = Set.Iic (-R) ∪ Set.Ioi R := by
      ext t; simp only [Set.mem_compl_iff, Set.mem_Ioc, Set.mem_union, Set.mem_Iic, Set.mem_Ioi]; grind
    have hd : Disjoint (Set.Iic (-R)) (Set.Ioi R) := Set.disjoint_left.mpr fun t h1 h2 => by
      linarith only [Set.mem_Iic.mp h1, Set.mem_Ioi.mp h2, hR]
    rw [hc, setIntegral_union hd measurableSet_Ioi hfi.integrableOn hfi.integrableOn]
    have hhalf : ∀ s : ℝ, |s| = 1 →
        ∫ t in Set.Ioi R, ‖f (s * t)‖ ≤ 1 / (2 * (2 * π) ^ 3 * R ^ 2) := by
      intro s hs
      have hg := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hR).const_mul (1 / (2 * π) ^ 3)
      calc _ ≤ ∫ t in Set.Ioi R, (1 / (2 * π) ^ 3) * t ^ (-3 : ℝ) := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hg ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            have ht0 : 0 < t := hR.trans ht
            have hden : 2 * π * t ≤ ‖centralDen (1 / N) (s * t)‖ := by
              have h := Complex.abs_im_le_norm (centralDen (1 / N) (s * t))
              simp only [centralDen, Complex.sub_im, Complex.ofReal_im, Complex.mul_im,
                Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_sub, abs_neg] at h
              simpa [centralDen, abs_mul, abs_of_pos Real.pi_pos, hs, abs_of_pos ht0] using h
            dsimp [f]; rw [norm_mul, norm_div, norm_one, norm_pow, norm_e, mul_one]
            calc (1 / ‖centralDen (1 / N) (s * t)‖ ^ 3)
                ≤ (1 / (2 * π * t) ^ 3) := by gcongr
              _ = (1 / (2 * π) ^ 3) * t ^ (-3 : ℝ) := by
                  rw [Real.rpow_neg ht0.le]; norm_num; ring
        _ = 1 / (2 * (2 * π) ^ 3 * R ^ 2) := by
            rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hR]
            norm_num [Real.rpow_neg hR.le]; ring
    have h1 := (norm_integral_le_integral_norm _).trans (by simpa using hhalf 1 (by norm_num))
    have h2 : ‖∫ t in Set.Iic (-R), f t‖ ≤ 1 / (2 * (2 * π) ^ 3 * R ^ 2) := by
      rw [← integral_comp_neg_Ioi R f]
      exact (norm_integral_le_integral_norm _).trans (by simpa using hhalf (-1) (by norm_num))
    refine ((norm_add_le _ _).trans (add_le_add h2 h1)).trans_eq ?_
    dsimp [R, rad1]; field_simp [hφ.ne', hN0.ne', hL0.ne', Real.pi_ne_zero]; ring
  have hcp_norm : ∀ q : ℕ, 0 < q → ‖centrePhase1 N q‖ ≤ 1 / (q.totient : ℝ) ^ 2 := by
    intro q hq
    have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
    unfold centrePhase1
    calc _ ≤ ∑ b ∈ (range q).filter (fun b => Nat.Coprime b q), ‖ratAmp1 q b‖ ^ 3 * 1 :=
          (norm_sum_le _ _).trans_eq (sum_congr rfl fun _ _ => by rw [norm_mul, norm_pow, norm_e])
      _ ≤ ∑ _b ∈ (range q).filter (fun b => Nat.Coprime b q), (1 / (q.totient : ℝ)) ^ 3 :=
          sum_le_sum fun b hb => by rw [mul_one]; gcongr; exact norm_ratAmp1_le hq (mem_filter.mp hb).2
      _ = 1 / (q.totient : ℝ) ^ 2 := by
          have hc : ((range q).filter (fun b => Nat.Coprime b q)).card = q.totient := by
            simp [Nat.totient, Nat.coprime_comm]
          rw [sum_const, hc, nsmul_eq_mul]; field_simp [hφ.ne']
  have htail_tot : ‖(∫ x in Maj, P x ^ 3 * e (-(N * x))) -
      (∑ q ∈ Icc 1 Q, centrePhase1 N q) * (((N : ℝ) ^ 2 / (2 * Real.exp 1) : ℝ) : ℂ)‖ ≤
      0.0001 * (N : ℝ) ^ 2 := by
    rw [hP_int, sum_mul, ← sum_sub_distrib]
    calc _ ≤ ∑ q ∈ Icc 1 Q, ‖centrePhase1 N q‖ *
            ‖(∫ u in Set.Ioc (-rad1 N q) (rad1 N q), (1 / centralDen (1 / N) u ^ 3) * e (-N * u)) -
              (((N : ℝ) ^ 2 / (2 * Real.exp 1) : ℝ) : ℂ)‖ :=
          (norm_sum_le _ _).trans_eq (sum_congr rfl fun _ _ => by rw [← mul_sub, norm_mul])
      _ ≤ ∑ q ∈ Icc 1 Q, (1 / (q.totient : ℝ) ^ 2) *
            ((q.totient : ℝ) ^ 2 * (N : ℝ) ^ 2 / (3200 * π ^ 3 * (Real.log N) ^ 2)) :=
          sum_le_sum fun q hq => mul_le_mul (hcp_norm q (mem_Icc.mp hq).1) (htail_q q hq) (norm_nonneg _) (by positivity)
      _ = (Q : ℝ) * ((N : ℝ) ^ 2 / (3200 * π ^ 3 * (Real.log N) ^ 2)) := by
          have hs : ∑ q ∈ Icc 1 Q, (1 / (q.totient : ℝ) ^ 2) *
              ((q.totient : ℝ) ^ 2 * (N : ℝ) ^ 2 / (3200 * π ^ 3 * (Real.log N) ^ 2)) =
              ∑ _q ∈ Icc 1 Q, ((N : ℝ) ^ 2 / (3200 * π ^ 3 * (Real.log N) ^ 2)) :=
            sum_congr rfl fun q hq => by
              have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (mem_Icc.mp hq).1
              field_simp [hφ.ne']
          rw [hs, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ ≤ Qmaj1 N * ((N : ℝ) ^ 2 / (3200 * π ^ 3 * (Real.log N) ^ 2)) := by
          gcongr; exact Nat.floor_le (by unfold Qmaj1; positivity)
      _ = (6 / (3200 * π ^ 3)) * (N : ℝ) ^ 2 := by unfold Qmaj1; field_simp [hL0.ne', Real.pi_ne_zero]
      _ ≤ 0.0001 * (N : ℝ) ^ 2 := by
          have hpi3 : (31 : ℝ) ≤ π ^ 3 :=
            (by norm_num : (31 : ℝ) ≤ 3.141592 ^ 3).trans (pow_le_pow_left₀ (by norm_num) Real.pi_gt_d6.le 3)
          have : 6 / (3200 * π ^ 3) ≤ 0.0001 := by rw [div_le_iff₀ (by positivity)]; linarith only [hpi3]
          exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  have hsing : 0.3125 ≤ (∑ q ∈ Icc 1 Q, centrePhase1 N q).re := mod4_ramanujan_lower hm hQ_ge
  have hmodel : 0.0574 * (N : ℝ) ^ 2 ≤ ((∑ q ∈ Icc 1 Q, centrePhase1 N q) * (((N : ℝ) ^ 2 / (2 * Real.exp 1) : ℝ) : ℂ)).re := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    have he_hi : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
    have hc : 0.0574 ≤ 0.3125 / (2 * Real.exp 1) := by rw [le_div_iff₀ (by positivity)]; linarith only [he_hi]
    have h1 := mul_le_mul_of_nonneg_right hsing (by positivity : 0 ≤ (N : ℝ) ^ 2 / (2 * Real.exp 1))
    have h2 := mul_le_mul_of_nonneg_right hc (sq_nonneg (N : ℝ))
    have heq : 0.3125 / (2 * Real.exp 1) * (N : ℝ) ^ 2 = 0.3125 * ((N : ℝ) ^ 2 / (2 * Real.exp 1)) := by ring
    linarith only [h1, h2, heq]
  have hsplit : (∫ x in Maj, wave1 N x ^ 3 * e (-(N * x))) -
      (∫ x in Maj, P x ^ 3 * e (-(N * x))) =
      ∫ x in Maj, (wave1 N x ^ 3 - P x ^ 3) * e (-(N * x)) := by
    have hiW : IntegrableOn (fun x => wave1 N x ^ 3 * e (-(N * x))) Maj :=
      (((continuous_wave1 N hN0).pow 3).mul (continuous_e.comp (continuous_const.mul continuous_id).neg)).integrableOn_Ioc (a := 0) (b := 1)
        |>.mono_set Set.sdiff_subset
    have hiP : IntegrableOn (fun x => P x ^ 3 * e (-(N * x))) Maj := by
      rw [hMaj_idx]
      exact integrableOn_finset_iUnion.mpr fun p hp =>
        let ⟨h1, h2⟩ := mem_sigma.mp hp; hP_int_all p.1 h1 p.2 h2
    rw [← integral_sub hiW hiP]; congr 1; ext x; ring
  have hre1 : -0.0018 * (N : ℝ) ^ 2 ≤ ((∫ x in Maj, wave1 N x ^ 3 * e (-(N * x))) - (∫ x in Maj, P x ^ 3 * e (-(N * x)))).re := by
    rw [hsplit]; linarith [(abs_le.mp ((Complex.abs_re_le_norm _).trans hMaj_err)).1]
  have hre2 : -0.0001 * (N : ℝ) ^ 2 ≤ ((∫ x in Maj, P x ^ 3 * e (-(N * x))) -
      (∑ q ∈ Icc 1 Q, centrePhase1 N q) * (((N : ℝ) ^ 2 / (2 * Real.exp 1) : ℝ) : ℂ)).re := by
    linarith [(abs_le.mp ((Complex.abs_re_le_norm _).trans htail_tot)).1]
  rw [Complex.sub_re] at hre1 hre2; linarith

/-! ### 6. Circle Identity, Non-Prime Removal & Final Theorem -/

private theorem nonprime_mod1_le {N : ℕ} (hn : 10 ^ 18 ≤ N) (h : ¬Triple1 N) :
    TernaryGoldbach.Helfgott.tri (amp1 N) (amp1 N) (amp1 N) N ≤ 12 * (N : ℝ) * Real.sqrt N * (Real.log N) ^ 2 := by
  classical
  let bad1 (n : ℕ) : ℝ := if n.Prime then 0 else Λ n
  have hb0 : ∀ n : ℕ, 0 ≤ bad1 n := fun n => by dsimp [bad1]; split_ifs <;> positivity
  have hf0 : ∀ n : ℕ, 0 ≤ (Λ n : ℝ) := fun _ => vonMangoldt_nonneg
  have ha0 : ∀ n : ℕ, 0 ≤ amp1 N n := amp1_nonneg N
  have ha_le : ∀ n : ℕ, amp1 N n ≤ if n % 4 = 1 then Λ n else 0 := fun n => by
    unfold amp1 amp; split_ifs
    · exact mul_le_of_le_one_right vonMangoldt_nonneg
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (Nat.cast_nonneg _)))
    · exact le_rfl
  let f1 (n : ℕ) : ℝ := if n % 4 = 1 then Λ n else 0
  have hf1_0 : ∀ n : ℕ, 0 ≤ f1 n := fun n => by dsimp [f1]; split_ifs <;> positivity
  have hp : ∀ i j k : ℕ, i + j + k = N →
      amp1 N i * amp1 N j * amp1 N k ≤ bad1 i * f1 j * f1 k + f1 i * bad1 j * f1 k + f1 i * f1 j * bad1 k := by
    intro i j k hs
    have hprod := mul_le_mul (mul_le_mul (ha_le i) (ha_le j) (ha0 j) (hf1_0 i)) (ha_le k) (ha0 k)
      (mul_nonneg (hf1_0 i) (hf1_0 j))
    have h1 := mul_nonneg (mul_nonneg (hb0 i) (hf1_0 j)) (hf1_0 k)
    have h2 := mul_nonneg (mul_nonneg (hf1_0 i) (hb0 j)) (hf1_0 k)
    have h3 := mul_nonneg (mul_nonneg (hf1_0 i) (hf1_0 j)) (hb0 k)
    refine hprod.trans ?_
    by_cases hi1 : i % 4 = 1
    · by_cases hj1 : j % 4 = 1
      · by_cases hk1 : k % 4 = 1
        · by_cases hip : i.Prime
          · by_cases hjp : j.Prime
            · have hkp : ¬k.Prime := fun hk => h ⟨i, j, k, hip, hi1, hjp, hj1, hk, hk1, hs.symm⟩
              simp only [bad1, hkp, ↓reduceIte, f1, hi1, hj1, hk1] at *; linarith
            · simp only [bad1, hjp, ↓reduceIte, f1, hi1, hj1, hk1] at *; linarith
          · simp only [bad1, hip, ↓reduceIte, f1, hi1, hj1, hk1] at *; linarith
        · simp only [f1, hk1, ↓reduceIte] at *; linarith
      · simp only [f1, hj1, ↓reduceIte] at *; linarith
    · simp only [f1, hi1, ↓reduceIte] at *; linarith
  have hu : TernaryGoldbach.Helfgott.tri (amp1 N) (amp1 N) (amp1 N) N ≤
      TernaryGoldbach.Helfgott.tri bad1 (fun n => Λ n) (fun n => Λ n) N +
      TernaryGoldbach.Helfgott.tri (fun n => Λ n) bad1 (fun n => Λ n) N +
      TernaryGoldbach.Helfgott.tri (fun n => Λ n) (fun n => Λ n) bad1 N := by
    have hf1_le : ∀ n : ℕ, f1 n ≤ Λ n := fun n => by dsimp [f1]; split_ifs <;> [exact le_rfl; exact vonMangoldt_nonneg]
    unfold TernaryGoldbach.Helfgott.tri; simp only [← sum_add_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
    by_cases hs : i + j + k = N
    · simp only [hs, ↓reduceIte]
      exact (hp i j k hs).trans (by gcongr <;> exact hf1_le _)
    · simp [hs]
  have hNat : 1 ≤ N := by omega
  have hR : 1 ≤ (N : ℝ) := by exact_mod_cast hNat
  have hL := Real.log_nonneg hR
  have hup : ∀ n : ℕ, n ≤ N → (Λ n : ℝ) ≤ Real.log N := fun n hn' => TernaryGoldbach.Helfgott.vonMangoldt_le_log_of_le hNat hn'
  have h1 := TernaryGoldbach.Helfgott.tri_le hb0 hf0 hf0 hup
  have h2 := TernaryGoldbach.Helfgott.tri_le hf0 hb0 hf0 hup
  rw [TernaryGoldbach.Helfgott.tri_swap23 (fun n => Λ n) (fun n => Λ n) bad1] at hu
  have hbs : ∑ n ∈ range (N + 1), bad1 n = Chebyshev.psi N - Chebyshev.theta N := by
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, sum_filter,
      Nat.range_succ_eq_Icc_zero, ← Finset.Ioc_insert_left (Nat.zero_le N), sum_insert (by simp)]
    simp [bad1, Finset.mem_Ioc, ite_not]
  have hall_s : ∑ n ∈ range (N + 1), (Λ n : ℝ) = Chebyshev.psi N := by
    simp [Chebyshev.psi_eq_sum_Icc, Nat.range_succ_eq_Icc_zero]
  rw [hbs, hall_s] at h1 h2
  have hb := Chebyshev.psi_sub_theta_le hR
  have hall : Chebyshev.psi N ≤ 2 * (N : ℝ) := by
    have hpa := psi_affine (show 0 ≤ (N : ℝ) by positivity)
    have hNR : (10 : ℝ) ^ 18 ≤ (N : ℝ) := by exact_mod_cast hn
    linarith only [hpa, hNR]
  have hb0' : 0 ≤ 2 * Real.sqrt N * Real.log N := by positivity
  have hr := mul_le_mul_of_nonneg_right (mul_le_mul hb hall (Chebyshev.psi_nonneg _) hb0') hL
  rw [mul_comm (Chebyshev.psi N) (Chebyshev.psi N - Chebyshev.theta N)] at h2
  linarith

theorem tail_mod4_from_1e18 (rh : RiemannHypothesis)
    (grh : ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d), χ.IsPrimitive →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2)
    {N : ℕ} (hm : N % 4 = 3) (hn : 10 ^ 18 ≤ N) : Triple1 N := by
  by_contra hno
  have hnR : (10 : ℝ) ^ 18 ≤ (N : ℝ) := by exact_mod_cast hn
  have hN0 : (0 : ℝ) < N := by linarith
  have hL := log_1e18 hnR
  have hL0 : 0 < Real.log (N : ℝ) := by linarith
  have grh4 : ∀ s : ℂ, 0 < s.re → s.re < 1 → chi4Mod4.LFunction s = 0 → s.re = 1 / 2 := by
    haveI : NeZero 4 := ⟨by decide⟩
    exact grh 4 chi4Mod4 chi4Mod4_isPrimitive
  -- Circle identity for `waveMod1`.
  have hcoef : (∫ α in Set.Ioc (0 : ℝ) 1, waveMod1 N α ^ 3 * e (-(N * α))).re =
      TernaryGoldbach.Helfgott.tri (amp1 N) (amp1 N) (amp1 N) N := by
    let a := fun n : ℕ => (amp1 N n : ℂ)
    have ha : Summable fun n => ‖a n‖ := by
      simpa [a, Real.norm_eq_abs, abs_of_nonneg (amp1_nonneg N _)] using amp1_summable N hN0
    have hi : ∫ α in Set.Ioc (0 : ℝ) 1, waveMod1 N α ^ 3 * e (-(N * α)) =
        ∑ i ∈ range (N + 1), ∑ j ∈ range (N + 1), ∑ k ∈ range (N + 1),
          if i + j + k = N then a i * a j * a k else 0 := by
      simpa only [waveMod1, expTsum, pow_succ, pow_zero, one_mul, a] using (circle_identity_tsum N ha ha ha).2
    rw [hi]; simp [TernaryGoldbach.Helfgott.tri, a, ← Complex.ofReal_mul, apply_ite Complex.re]
  -- Compare `waveMod1` vs `wave1`!
  have hdiff : ‖(∫ α in Set.Ioc (0 : ℝ) 1, waveMod1 N α ^ 3 * e (-(N * α))) -
      (∫ α in Set.Ioc (0 : ℝ) 1, wave1 N α ^ 3 * e (-(N * α)))‖ ≤ 0.0001 * (N : ℝ) ^ 2 := by
    have hc1 := continuous_wave1 N hN0
    have hcm := continuous_waveMod1 N hN0
    have hiW : IntegrableOn (fun α => wave1 N α ^ 3 * e (-(N * α))) (Set.Ioc (0 : ℝ) 1) volume :=
      ((hc1.pow 3).mul (continuous_e.comp (continuous_const.mul continuous_id).neg)).integrableOn_Ioc (a := 0) (b := 1)
    have hiM : IntegrableOn (fun α => waveMod1 N α ^ 3 * e (-(N * α))) (Set.Ioc (0 : ℝ) 1) volume :=
      ((hcm.pow 3).mul (continuous_e.comp (continuous_const.mul continuous_id).neg)).integrableOn_Ioc (a := 0) (b := 1)
    rw [← integral_sub hiM hiW]
    have hi2 : IntegrableOn (fun α => ‖wave1 N α‖ ^ 2) (Set.Ioc (0 : ℝ) 1) volume :=
      (hc1.norm.pow 2).integrableOn_Ioc (a := 0) (b := 1)
    let E := 2 * Real.log (N : ℝ)
    have hdom1 : IntegrableOn (fun α => 4.5 * E * ‖wave1 N α‖ ^ 2) (Set.Ioc (0 : ℝ) 1) volume :=
      hi2.const_mul (4.5 * E)
    have hdom2 : IntegrableOn (fun _ : ℝ => 2.5 * E ^ 3) (Set.Ioc (0 : ℝ) 1) volume :=
      continuous_const.integrableOn_Ioc
    have hdom : IntegrableOn (fun α => 4.5 * E * ‖wave1 N α‖ ^ 2 + 2.5 * E ^ 3) (Set.Ioc (0 : ℝ) 1) volume :=
      hdom1.add hdom2
    have hb := norm_integral_le_of_norm_le
      (f := fun α => waveMod1 N α ^ 3 * e (-(N * α)) - wave1 N α ^ 3 * e (-(N * α))) hdom
      ((ae_restrict_mem measurableSet_Ioc).mono fun α _ =>
        calc ‖waveMod1 N α ^ 3 * e (-(N * α)) - wave1 N α ^ 3 * e (-(N * α))‖
            = ‖(waveMod1 N α ^ 3 - wave1 N α ^ 3) * e (-(N * α))‖ := by ring_nf
          _ = ‖waveMod1 N α ^ 3 - wave1 N α ^ 3‖ * ‖e (-(N * α))‖ := norm_mul _ _
          _ = ‖waveMod1 N α ^ 3 - wave1 N α ^ 3‖ * 1 := by rw [norm_e]
          _ = ‖waveMod1 N α ^ 3 - wave1 N α ^ 3‖ := mul_one _
          _ = ‖wave1 N α ^ 3 - waveMod1 N α ^ 3‖ := norm_sub_rev _ _
          _ ≤ 4.5 * E * ‖wave1 N α‖ ^ 2 + 2.5 * E ^ 3 :=
              cube_difference (by have hd := norm_waveMod1_sub_wave1 hnR α; rwa [norm_sub_rev] at hd))
    refine hb.trans ?_
    rw [integral_add hdom1 hdom2, integral_const_mul, setIntegral_const, smul_eq_mul]
    simp only [Real.volume_real_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1), sub_zero, one_mul]
    have he := energy_mod1_le rh grh4 hnR
    have hL3 : (Real.log N) ^ 3 ≤ 10 ^ (-6 : ℤ) * (N : ℝ) := by
      have hsc : (Real.log N) ^ 3 / Real.exp (Real.log N / 2) ≤ 41.44 ^ 3 / Real.exp (41.44 / 2) :=
        l3_exp_anti (by norm_num) hL
      have he' : (996000000 : ℝ) ≤ Real.exp (41.44 / 2) :=
        exp_ge_pow_taylor _ 20 0.72 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h1 : (Real.log N) ^ 3 ≤ (41.44 ^ 3 / 996000000) * Real.exp (Real.log N / 2) := by
        have := (div_le_iff₀ (Real.exp_pos _)).mp (hsc.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) he')); linarith
      have hN_half : (N : ℝ) = Real.exp (Real.log N / 2) * Real.exp (Real.log N / 2) := by
        rw [← Real.exp_add]; ring_nf; exact (Real.exp_log hN0).symm
      have hgeE : (996000000 : ℝ) ≤ Real.exp (Real.log N / 2) := he'.trans (Real.exp_le_exp.mpr (by linarith only [hL]))
      have hc : (41.44 ^ 3 / 996000000 : ℝ) ≤ 10 ^ (-6 : ℤ) * 996000000 := by norm_num
      have hstep := mul_le_mul_of_nonneg_right (hc.trans (mul_le_mul_of_nonneg_left hgeE (by norm_num))) (Real.exp_pos (Real.log N / 2)).le
      calc (Real.log N) ^ 3 ≤ (41.44 ^ 3 / 996000000) * Real.exp (Real.log N / 2) := h1
        _ ≤ 10 ^ (-6 : ℤ) * Real.exp (Real.log N / 2) * Real.exp (Real.log N / 2) := hstep
        _ = 10 ^ (-6 : ℤ) * (N : ℝ) := by rw [mul_assoc, ← hN_half]
    have hL2 : (Real.log N) ^ 2 ≤ 10 ^ (-6 : ℤ) * (N : ℝ) := by
      have : (Real.log N) ^ 2 ≤ (Real.log N) ^ 3 := by
        have := mul_le_mul_of_nonneg_right (by linarith only [hL] : 1 ≤ Real.log N) (sq_nonneg (Real.log N))
        rw [one_mul, show Real.log N * Real.log N ^ 2 = Real.log N ^ 3 by ring] at this; exact this
      linarith only [this, hL3]
    dsimp [E]
    have hL2_N : (Real.log N) ^ 2 ≤ (N : ℝ) / 10 ^ 6 := by
      rw [show (10 : ℝ) ^ (-6 : ℤ) = 1 / 10 ^ 6 by norm_num] at hL2; linarith only [hL2]
    have hL3_N : (Real.log N) ^ 3 ≤ (N : ℝ) / 10 ^ 6 := by
      rw [show (10 : ℝ) ^ (-6 : ℤ) = 1 / 10 ^ 6 by norm_num] at hL3; linarith only [hL3]
    have hterm1 : 4.5 * (2 * Real.log N) * (∫ α in Set.Ioc (0 : ℝ) 1, ‖wave1 N α‖ ^ 2) ≤
        9 * Real.log N * (0.26 * N * Real.log N) := by
      have := mul_le_mul_of_nonneg_left he (by linarith only [hL] : 0 ≤ 4.5 * (2 * Real.log N))
      linarith only [this]
    have hterm1' : 9 * Real.log N * (0.26 * N * Real.log N) ≤ 0.00001 * (N : ℝ) ^ 2 := by
      have hm := mul_le_mul_of_nonneg_right hL2_N (by linarith only [hN0] : 0 ≤ 2.34 * (N : ℝ))
      rw [show 9 * Real.log N * (0.26 * N * Real.log N) = (Real.log N) ^ 2 * (2.34 * N) by ring]
      have hsq' : (N : ℝ) / 10 ^ 6 * (2.34 * N) ≤ 0.00001 * (N : ℝ) ^ 2 := by
        rw [show (N : ℝ) / 10 ^ 6 * (2.34 * N) = 0.00000234 * (N : ℝ) ^ 2 by ring]
        linarith only [sq_nonneg (N : ℝ)]
      linarith only [hm, hsq']
    have hterm2 : 2.5 * (2 * Real.log N) ^ 3 ≤ 0.00002 * (N : ℝ) ^ 2 := by
      have : 2.5 * (2 * Real.log N) ^ 3 = 20 * (Real.log N) ^ 3 := by ring
      have h1N : (1 : ℝ) ≤ N := by linarith only [hnR]
      linarith only [this, hL3_N, mul_le_mul_of_nonneg_left h1N hN0.le, hN0]
    linarith only [hterm1, hterm1', hterm2, sq_nonneg (N : ℝ)]
  -- Split `Ioc 0 1 = minorArcs1 N ∪ (Ioc 0 1 \ minorArcs1 N)`!
  have hsplit : ∫ α in Set.Ioc (0 : ℝ) 1, wave1 N α ^ 3 * e (-(N * α)) =
      (∫ α in minorArcs1 N, wave1 N α ^ 3 * e (-(N * α))) +
      (∫ α in Set.Ioc (0 : ℝ) 1 \ minorArcs1 N, wave1 N α ^ 3 * e (-(N * α))) := by
    have hiW : IntegrableOn (fun α => wave1 N α ^ 3 * e (-(N * α))) (Set.Ioc (0 : ℝ) 1) volume :=
      (((continuous_wave1 N hN0).pow 3).mul (continuous_e.comp (continuous_const.mul continuous_id).neg)).integrableOn_Ioc (a := 0) (b := 1)
    have hsub : minorArcs1 N ⊆ Set.Ioc (0 : ℝ) 1 := Set.sdiff_subset
    rw [← setIntegral_union (Set.disjoint_left.mpr fun _ h1 (h2 : _ ∈ Set.Ioc (0 : ℝ) 1 \ minorArcs1 N) => h2.2 h1) (measurableSet_Ioc.diff (measurable_minorArcs1 N))
      (hiW.mono_set hsub) (hiW.mono_set Set.sdiff_subset), Set.union_diff_cancel hsub]
  have hmin : ‖∫ α in minorArcs1 N, wave1 N α ^ 3 * e (-(N * α))‖ ≤ 0.0481 * (N : ℝ) ^ 2 := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have heq : (fun α => ‖wave1 N α ^ 3 * e (-(N * α))‖) = fun α => ‖wave1 N α‖ ^ 3 := by
      ext α; rw [norm_mul, norm_pow, norm_e, mul_one]
    rw [heq]; exact minor_integral_le rh grh grh4 hnR
  have hmaj := major_integral_lower rh grh grh4 hm hn
  have hmin_re : -0.0481 * (N : ℝ) ^ 2 ≤ (∫ α in minorArcs1 N, wave1 N α ^ 3 * e (-(N * α))).re := by
    linarith [(abs_le.mp ((Complex.abs_re_le_norm _).trans hmin)).1]
  have hdiff_re : -0.0001 * (N : ℝ) ^ 2 ≤ ((∫ α in Set.Ioc (0 : ℝ) 1, waveMod1 N α ^ 3 * e (-(N * α))) -
      (∫ α in Set.Ioc (0 : ℝ) 1, wave1 N α ^ 3 * e (-(N * α)))).re := by
    linarith [(abs_le.mp ((Complex.abs_re_le_norm _).trans hdiff)).1]
  have hlow : 0.0073 * (N : ℝ) ^ 2 ≤ TernaryGoldbach.Helfgott.tri (amp1 N) (amp1 N) (amp1 N) N := by
    rw [← hcoef]
    rw [Complex.sub_re] at hdiff_re
    rw [hsplit, Complex.add_re] at hdiff_re
    linarith
  have hup := nonprime_mod1_le hn hno
  have hsmall : 12 * (N : ℝ) * Real.sqrt N * (Real.log N) ^ 2 < 0.0073 * (N : ℝ) ^ 2 := by
    have hL2 : (Real.log N) ^ 2 ≤ 10 ^ (-4 : ℤ) * Real.sqrt N := by
      have hsc : (Real.log N) ^ 3 / Real.exp (Real.log N / 2) ≤ 41.44 ^ 3 / Real.exp (41.44 / 2) :=
        l3_exp_anti (by norm_num) hL
      have he' : (996000000 : ℝ) ≤ Real.exp (41.44 / 2) := exp_4144_half_ge
      have hsqrtN : Real.sqrt N = Real.exp (Real.log N / 2) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hN0]; congr 1; ring
      rw [hsqrtN]
      have h3 : (Real.log N) ^ 3 ≤ (41.44 ^ 3 / 996000000) * Real.exp (Real.log N / 2) := by
        have := (div_le_iff₀ (Real.exp_pos _)).mp (hsc.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) he')); linarith
      have h41 : 41.44 * (Real.log N) ^ 2 ≤ (Real.log N) ^ 3 := by
        have := mul_le_mul_of_nonneg_right hL (sq_nonneg (Real.log N))
        rw [show Real.log N * Real.log N ^ 2 = Real.log N ^ 3 by ring] at this; exact this
      have hc : (41.44 ^ 3 / 996000000 : ℝ) ≤ 41.44 * 0.0001 := by norm_num
      have hm := mul_le_mul_of_nonneg_right hc (Real.exp_pos (Real.log N / 2)).le
      rw [show (10 : ℝ) ^ (-4 : ℤ) = 0.0001 by norm_num]
      linarith only [h41, h3, hm]
    have hsq : Real.sqrt N * Real.sqrt N = (N : ℝ) := Real.mul_self_sqrt hN0.le
    have hm := mul_le_mul_of_nonneg_left hL2 (by positivity : 0 ≤ 12 * (N : ℝ) * Real.sqrt N)
    rw [show (10 : ℝ) ^ (-4 : ℤ) = 0.0001 by norm_num] at hm
    have heq : 12 * (N : ℝ) * Real.sqrt N * (0.0001 * Real.sqrt N) = 0.0012 * (N : ℝ) * (Real.sqrt N * Real.sqrt N) := by ring
    rw [heq, hsq] at hm
    linarith only [hm, sq_pos_of_pos hN0]
  linarith

end A002145Analytic


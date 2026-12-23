import Mathlib
import Conjectures.TriangleLogSaving.Fb10.Defs
import Conjectures.TriangleLogSaving.Fb10.GrhPrimes
import Conjectures.TriangleLogSaving.Fb10.PrimeAsymp
import Conjectures.TriangleLogSaving.Fb10.Freezing
import Conjectures.TriangleLogSaving.Fb10.MinorArcs
import Conjectures.TriangleLogSaving.Fb10.MajorArcs
import Conjectures.TriangleLogSaving.Fb10.MainTerm
import Conjectures.TriangleLogSaving.Fb10.RatioClosure

namespace Fb10
noncomputable section

open scoped BigOperators Classical ArithmeticFunction.vonMangoldt
open Finset Filter
open LixiangAnalyticNumberTheory.AdditiveNumberTheory

/-- Combine minor-arc, major-arc, singular-series tail, and smooth-term bounds into `|wConv - α*S*Z| ≤ (5/1000)*S*Z`. -/
lemma wConv_approx_of_parts {Y a b c d n : ℕ} (hY : 16 ≤ Y) (hc : 1 ≤ c)
    (hneven : Even n) (hn2 : 2 ≤ n) (f g : ℕ → ℝ) (α : ℝ)
    (hmin : ‖minorConv Y a b c d f n‖ ≤ (1 / 1000 : ℝ) * scale Y)
    (hmaj : ‖majorConv Y a b c d f n -
      ((∑ q₀ ∈ majorArcDenoms (arcP Y), singularTermBinary q₀ n) * smoothConv Y a b c d g n : ℂ)‖ ≤
      (1 / 1000 : ℝ) * scale Y)
    (htail : |goldbachBinarySingularSeries n -
      ∑ q₀ ∈ majorArcDenoms (arcP Y), singularTermBinary q₀ n| ≤ (1 / 2000 : ℝ))
    (hsmooth_abs : |smoothConv Y a b c d g n| ≤ 2 * scale Y)
    (hsmooth_err : |smoothConv Y a b c d g n - α * scale Y| ≤ (1 / 500 : ℝ) * scale Y) :
    |wConv Y a b c d f n - α * goldbachBinarySingularSeries n * scale Y| ≤
      (5 / 1000 : ℝ) * goldbachBinarySingularSeries n * scale Y := by
  set S := goldbachBinarySingularSeries n
  set SP := ∑ q₀ ∈ majorArcDenoms (arcP Y), singularTermBinary q₀ n
  set Z := scale Y
  have hS_ge1 : 1 ≤ S := one_le_goldbachBinarySingularSeries_of_even hneven hn2
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  have hZ_pos : 0 < Z := div_pos hY_pos (sq_pos_of_pos hlogY_pos)
  have hZ_le_SZ : Z ≤ S * Z := le_mul_of_one_le_left hZ_pos.le hS_ge1
  have hnorm_wConv : |wConv Y a b c d f n - SP * smoothConv Y a b c d g n| ≤ (2 / 1000 : ℝ) * Z := by
    have hEq := wConv_eq_majorConv_add_minorConv hY hc f (a := a) (b := b) (d := d) (n := n)
    have hdiff : ((wConv Y a b c d f n - SP * smoothConv Y a b c d g n : ℝ) : ℂ) =
        (majorConv Y a b c d f n - ((SP : ℂ) * (smoothConv Y a b c d g n : ℂ))) +
          minorConv Y a b c d f n := by
      push_cast; linear_combination hEq
    have hnorm := congrArg norm hdiff
    rw [Complex.norm_real, Real.norm_eq_abs] at hnorm
    rw [hnorm]
    exact (norm_add_le _ _).trans (by linarith only [hmaj, hmin])
  have htail_mul : |SP * smoothConv Y a b c d g n - S * smoothConv Y a b c d g n| ≤ (1 / 1000 : ℝ) * Z := by
    rw [← sub_mul, abs_mul, abs_sub_comm]
    calc |S - SP| * |smoothConv Y a b c d g n|
        ≤ (1 / 2000 : ℝ) * (2 * Z) := mul_le_mul htail hsmooth_abs (abs_nonneg _) (by norm_num)
      _ = (1 / 1000 : ℝ) * Z := by ring
  have hsmooth_mul : |S * smoothConv Y a b c d g n - α * S * Z| ≤ (2 / 1000 : ℝ) * S * Z := by
    rw [show S * smoothConv Y a b c d g n - α * S * Z = S * (smoothConv Y a b c d g n - α * Z) by ring,
      abs_mul, abs_of_pos (by linarith : 0 < S)]
    calc S * |smoothConv Y a b c d g n - α * Z| ≤ S * ((1 / 500 : ℝ) * Z) := by gcongr
      _ = (2 / 1000 : ℝ) * S * Z := by ring
  have h1 := abs_sub_le (wConv Y a b c d f n) (SP * smoothConv Y a b c d g n) (α * S * Z)
  have h2 := abs_sub_le (SP * smoothConv Y a b c d g n) (S * smoothConv Y a b c d g n) (α * S * Z)
  linarith

lemma eventually_fb10_thresholds (Cmaj Cmin : ℝ) (hCmaj_pos : 0 < Cmaj) (hCmin_pos : 0 < Cmin) :
    ∀ᶠ x : ℝ in atTop,
    (500 : ℝ) ≤ Real.log x ∧
    (4 : ℝ) ≤ x ^ (1 / 100 : ℝ) ∧
    (4000 : ℝ) * x ^ (99 / 100 : ℝ) ≤ x ∧
    6 * (4 * x ^ (99 / 100 : ℝ)) + 3 * (2 * x) ^ (2 / 3 : ℝ) + 2 * Real.sqrt (2 * x) + 12 ≤
      (1 / 1000 : ℝ) * (x / (Real.log (2 * x)) ^ 2) ∧
    16 * (2 * x) ^ (3 / 4 : ℝ) * Real.log (2 * x) ≤
      (1 / 1000 : ℝ) * (x / (Real.log (2 * x)) ^ 2) ∧
    Cmaj * (2 * x) ^ (99 / 100 : ℝ) * (Real.log (2 * (2 * x) ^ 2)) ^ 4 ≤
      (1 / 1000 : ℝ) * (x / (Real.log (2 * x)) ^ 2) ∧
    4 * x ^ (99 / 100 : ℝ) + 4 ≤ (1 / 500 : ℝ) * x ∧
    1024 * ((x ^ (1 / 25 : ℝ) / 2) ^ (-(1 / 4 : ℝ))) * x ^ (1 / 200 : ℝ) ≤ (1 / 2000 : ℝ) ∧
    4 * x ^ (199 / 200 : ℝ) * Real.log (2 * x) +
      3 * x ^ (1 / 100 : ℝ) * (Cmin * (2 * x) ^ (24 / 25 : ℝ) * (Real.log (2 * x)) ^ 10) ≤
      x ^ (499 / 500 : ℝ) := by
  have hlog2 := eventually_log_two_mul_pow_le_rpow 2 (show (0 : ℝ) < 1 / 500 by norm_num) (by norm_num)
  have hlog3 := eventually_log_two_mul_pow_le_rpow 3 (show (0 : ℝ) < 1 / 500 by norm_num) (by norm_num)
  have hlog6 := eventually_log_two_mul_pow_le_rpow 6 (show (0 : ℝ) < 1 / 500 by norm_num) (by norm_num)
  have hlog10 := eventually_log_two_mul_pow_le_rpow 10 (show (0 : ℝ) < 1 / 500 by norm_num) (by norm_num)
  have hlog1 := eventually_log_two_mul_pow_le_rpow 1 (show (0 : ℝ) < 1 / 500 by norm_num) (by norm_num)
  have hpow_big := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 1000 by norm_num)).eventually_ge_atTop
    (max 1000000 (max (1000000 * Cmaj) (1000000 * Cmin)))
  have hlog500 := Real.tendsto_log_atTop.eventually_ge_atTop (500 : ℝ)
  filter_upwards [hlog2, hlog3, hlog6, hlog10, hlog1, hpow_big, hlog500,
    eventually_ge_atTop (10000 : ℝ)] with x hl2 hl3 hl6 hl10 hl1 hpb hl500 hx10k
  have hx_pos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have h11000 : (1000000 : ℝ) ≤ x ^ (1 / 1000 : ℝ) := (le_max_left _ _).trans hpb
  have h1500 : (1000000 : ℝ) ≤ x ^ (1 / 500 : ℝ) :=
    h11000.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num))
  have hCmaj_le : 1000000 * Cmaj ≤ x ^ (1 / 500 : ℝ) :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans hpb)).trans
      (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num))
  have hCmin_le : 1000000 * Cmin ≤ x ^ (1 / 500 : ℝ) :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans hpb)).trans
      (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num))
  have hlog2x_pos : 0 < Real.log (2 * x) := Real.log_pos (by linarith)
  have h1100 : (1000000 : ℝ) ≤ x ^ (1 / 100 : ℝ) :=
    h1500.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num))
  have h2r : ∀ (a : ℝ), 0 ≤ a → a ≤ 1 → (2 : ℝ) ^ a ≤ 2 := fun a _ ha1 =>
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) ha1).trans_eq (Real.rpow_one 2)
  refine ⟨hl500, by linarith, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc (4000 : ℝ) * x ^ (99 / 100 : ℝ)
        ≤ x ^ (1 / 100 : ℝ) * x ^ (99 / 100 : ℝ) := by gcongr; linarith
      _ = x := by rw [← Real.rpow_add hx_pos]; norm_num
  · rw [mul_div_assoc', le_div_iff₀ (sq_pos_of_pos hlog2x_pos)]
    have h23 : (2 * x) ^ (2 / 3 : ℝ) ≤ 2 * x ^ (99 / 100 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hx_pos.le]
      have := h2r (2 / 3) (by norm_num) (by norm_num)
      have := Real.rpow_le_rpow_of_exponent_le hx1 (show (2 / 3 : ℝ) ≤ 99 / 100 by norm_num)
      gcongr
    have hsq : Real.sqrt (2 * x) ≤ 2 * x ^ (99 / 100 : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.mul_rpow (by norm_num) hx_pos.le]
      have := h2r (1 / 2) (by norm_num) (by norm_num)
      have := Real.rpow_le_rpow_of_exponent_le hx1 (show (1 / 2 : ℝ) ≤ 99 / 100 by norm_num)
      gcongr
    have h12 : (12 : ℝ) ≤ 12 * x ^ (99 / 100 : ℝ) := by
      have : 1 ≤ x ^ (99 / 100 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
      linarith
    have hsum46 : 6 * (4 * x ^ (99 / 100 : ℝ)) + 3 * (2 * x) ^ (2 / 3 : ℝ) + 2 * Real.sqrt (2 * x) + 12 ≤
        46 * x ^ (99 / 100 : ℝ) := by linarith
    calc (6 * (4 * x ^ (99 / 100 : ℝ)) + 3 * (2 * x) ^ (2 / 3 : ℝ) + 2 * Real.sqrt (2 * x) + 12) *
          (Real.log (2 * x)) ^ 2
        ≤ (46 * x ^ (99 / 100 : ℝ)) * x ^ (1 / 500 : ℝ) :=
          mul_le_mul hsum46 hl2 (sq_nonneg _) (by positivity)
      _ = 46 * x ^ (496 / 500 : ℝ) := by rw [mul_assoc, ← Real.rpow_add hx_pos]; norm_num
      _ ≤ (1 / 1000 : ℝ) * (x ^ (4 / 500 : ℝ) * x ^ (496 / 500 : ℝ)) := by
          have h4500 : (46000 : ℝ) ≤ x ^ (4 / 500 : ℝ) :=
            (by norm_num : (46000 : ℝ) ≤ 1000000).trans
              (h1500.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)))
          nlinarith [Real.rpow_nonneg hx_pos.le (496 / 500 : ℝ)]
      _ = (1 / 1000 : ℝ) * x := by rw [← Real.rpow_add hx_pos]; norm_num
  · rw [mul_div_assoc', le_div_iff₀ (sq_pos_of_pos hlog2x_pos)]
    have h34 : (2 * x) ^ (3 / 4 : ℝ) ≤ 2 * x ^ (3 / 4 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hx_pos.le]
      have := h2r (3 / 4) (by norm_num) (by norm_num); gcongr
    calc 16 * (2 * x) ^ (3 / 4 : ℝ) * Real.log (2 * x) * (Real.log (2 * x)) ^ 2
        = 16 * (2 * x) ^ (3 / 4 : ℝ) * (Real.log (2 * x)) ^ 3 := by ring
      _ ≤ 16 * (2 * x ^ (3 / 4 : ℝ)) * x ^ (1 / 500 : ℝ) := by gcongr
      _ = 32 * x ^ (376 / 500 : ℝ) := by
          rw [show 16 * (2 * x ^ (3 / 4 : ℝ)) * x ^ (1 / 500 : ℝ) =
            32 * (x ^ (3 / 4 : ℝ) * x ^ (1 / 500 : ℝ)) by ring, ← Real.rpow_add hx_pos]; norm_num
      _ ≤ (1 / 1000 : ℝ) * (x ^ (124 / 500 : ℝ) * x ^ (376 / 500 : ℝ)) := by
          have h124 : (32000 : ℝ) ≤ x ^ (124 / 500 : ℝ) :=
            (by norm_num : (32000 : ℝ) ≤ 1000000).trans
              (h1500.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)))
          nlinarith [Real.rpow_nonneg hx_pos.le (376 / 500 : ℝ)]
      _ = (1 / 1000 : ℝ) * x := by rw [← Real.rpow_add hx_pos]; norm_num
  · rw [mul_div_assoc', le_div_iff₀ (sq_pos_of_pos hlog2x_pos)]
    have hlog8 : Real.log (2 * (2 * x) ^ 2) ≤ 3 * Real.log (2 * x) := by
      have hle : 2 * (2 * x) ^ 2 ≤ (2 * x) ^ 3 := by nlinarith
      have := Real.log_le_log (by positivity) hle
      rwa [Real.log_pow] at this
    have hlog8_4 : (Real.log (2 * (2 * x) ^ 2)) ^ 4 ≤ 81 * (Real.log (2 * x)) ^ 4 := by
      calc (Real.log (2 * (2 * x) ^ 2)) ^ 4 ≤ (3 * Real.log (2 * x)) ^ 4 :=
            pow_le_pow_left₀ (Real.log_nonneg (by nlinarith)) hlog8 4
        _ = 81 * (Real.log (2 * x)) ^ 4 := by ring
    have h299 : (2 * x) ^ (99 / 100 : ℝ) ≤ 2 * x ^ (99 / 100 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hx_pos.le]
      have := h2r (99 / 100) (by norm_num) (by norm_num); gcongr
    calc Cmaj * (2 * x) ^ (99 / 100 : ℝ) * (Real.log (2 * (2 * x) ^ 2)) ^ 4 * (Real.log (2 * x)) ^ 2
        ≤ Cmaj * (2 * x ^ (99 / 100 : ℝ)) * (81 * (Real.log (2 * x)) ^ 4) * (Real.log (2 * x)) ^ 2 := by gcongr
      _ = (162 * Cmaj) * x ^ (99 / 100 : ℝ) * (Real.log (2 * x)) ^ 6 := by ring
      _ ≤ (162 * Cmaj) * x ^ (99 / 100 : ℝ) * x ^ (1 / 500 : ℝ) := by gcongr
      _ = (162 * Cmaj) * x ^ (496 / 500 : ℝ) := by rw [mul_assoc, ← Real.rpow_add hx_pos]; norm_num
      _ ≤ (1 / 1000 : ℝ) * (x ^ (4 / 500 : ℝ) * x ^ (496 / 500 : ℝ)) := by
          have h4500 : 162000 * Cmaj ≤ x ^ (4 / 500 : ℝ) :=
            (by linarith : 162000 * Cmaj ≤ 1000000 * Cmaj).trans
              (hCmaj_le.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)))
          nlinarith [Real.rpow_nonneg hx_pos.le (496 / 500 : ℝ)]
      _ = (1 / 1000 : ℝ) * x := by rw [← Real.rpow_add hx_pos]; norm_num
  · have h1 : (4000 : ℝ) * x ^ (99 / 100 : ℝ) ≤ x := by
      calc (4000 : ℝ) * x ^ (99 / 100 : ℝ)
          ≤ x ^ (1 / 100 : ℝ) * x ^ (99 / 100 : ℝ) := by gcongr; linarith
        _ = x := by rw [← Real.rpow_add hx_pos]; norm_num
    linarith
  · have hpow_eq : (x ^ (1 / 25 : ℝ) / 2) ^ (-(1 / 4 : ℝ)) =
        (2 : ℝ) ^ (1 / 4 : ℝ) * x ^ (-(1 / 100 : ℝ)) := by
      rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hx_pos.le,
        Real.rpow_neg (by norm_num), div_eq_mul_inv, inv_inv]
      norm_num; ring
    rw [hpow_eq]
    have h214 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := h2r (1 / 4) (by norm_num) (by norm_num)
    have hprod_x : x ^ (-(1 / 100 : ℝ)) * x ^ (1 / 200 : ℝ) = 1 / x ^ (1 / 200 : ℝ) := by
      rw [← Real.rpow_add hx_pos, show (-(1 / 100 : ℝ) + 1 / 200) = -(1 / 200 : ℝ) by norm_num,
        Real.rpow_neg hx_pos.le, ← one_div]
    calc 1024 * ((2 : ℝ) ^ (1 / 4 : ℝ) * x ^ (-(1 / 100 : ℝ))) * x ^ (1 / 200 : ℝ)
        ≤ 1024 * (2 * x ^ (-(1 / 100 : ℝ))) * x ^ (1 / 200 : ℝ) := by gcongr
      _ = 2048 * (x ^ (-(1 / 100 : ℝ)) * x ^ (1 / 200 : ℝ)) := by ring
      _ = 2048 / x ^ (1 / 200 : ℝ) := by rw [hprod_x]; ring
      _ ≤ 1 / 2000 := by
          have h1200 : (4096000 : ℝ) ≤ x ^ (1 / 200 : ℝ) := by
            have : (1000000 : ℝ) ^ 2 ≤ (x ^ (1 / 500 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) h1500 2
            have hsq : (x ^ (1 / 500 : ℝ)) ^ 2 = x ^ (2 / 500 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
            have hle : x ^ (2 / 500 : ℝ) ≤ x ^ (1 / 200 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
            linarith [show (4096000 : ℝ) ≤ (1000000 : ℝ) ^ 2 by norm_num]
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  · have hterm1 : 4 * x ^ (199 / 200 : ℝ) * Real.log (2 * x) ≤ (1 / 2 : ℝ) * x ^ (499 / 500 : ℝ) := by
      have h1 : Real.log (2 * x) ≤ x ^ (1 / 500 : ℝ) := by simpa using hl1
      calc 4 * x ^ (199 / 200 : ℝ) * Real.log (2 * x)
          ≤ 4 * x ^ (199 / 200 : ℝ) * x ^ (1 / 500 : ℝ) := by gcongr
        _ = 4 * x ^ (997 / 1000 : ℝ) := by rw [mul_assoc, ← Real.rpow_add hx_pos]; norm_num
        _ ≤ (1 / 2 : ℝ) * (x ^ (1 / 1000 : ℝ) * x ^ (997 / 1000 : ℝ)) := by
            have h8 : (8 : ℝ) ≤ x ^ (1 / 1000 : ℝ) := by linarith
            nlinarith [Real.rpow_nonneg hx_pos.le (997 / 1000 : ℝ)]
        _ = (1 / 2 : ℝ) * x ^ (499 / 500 : ℝ) := by rw [← Real.rpow_add hx_pos]; norm_num
    have hterm2 : 3 * x ^ (1 / 100 : ℝ) * (Cmin * (2 * x) ^ (24 / 25 : ℝ) * (Real.log (2 * x)) ^ 10) ≤
        (1 / 2 : ℝ) * x ^ (499 / 500 : ℝ) := by
      have h24 : (2 * x) ^ (24 / 25 : ℝ) ≤ 2 * x ^ (24 / 25 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) hx_pos.le]
        have := h2r (24 / 25) (by norm_num) (by norm_num); gcongr
      calc 3 * x ^ (1 / 100 : ℝ) * (Cmin * (2 * x) ^ (24 / 25 : ℝ) * (Real.log (2 * x)) ^ 10)
          ≤ 3 * x ^ (1 / 100 : ℝ) * (Cmin * (2 * x ^ (24 / 25 : ℝ)) * x ^ (1 / 500 : ℝ)) := by gcongr
        _ = (6 * Cmin) * (x ^ (1 / 100 : ℝ) * x ^ (24 / 25 : ℝ) * x ^ (1 / 500 : ℝ)) := by ring
        _ = (6 * Cmin) * x ^ (486 / 500 : ℝ) := by
            rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; norm_num
        _ ≤ (1 / 2 : ℝ) * (x ^ (13 / 500 : ℝ) * x ^ (486 / 500 : ℝ)) := by
            have h12 : 12 * Cmin ≤ x ^ (13 / 500 : ℝ) :=
              (by linarith : 12 * Cmin ≤ 1000000 * Cmin).trans
                (hCmin_le.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)))
            nlinarith [Real.rpow_nonneg hx_pos.le (486 / 500 : ℝ)]
        _ = (1 / 2 : ℝ) * x ^ (499 / 500 : ℝ) := by rw [← Real.rpow_add hx_pos]; norm_num
    linarith

end
end Fb10

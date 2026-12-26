import Mathlib
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.RHBlockCrit2H
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.Perron

noncomputable section
namespace BH04
open Complex MeasureTheory Filter Topology Set Finset
open scoped Classical ArithmeticFunction

set_option maxHeartbeats 800000 in
lemma E1Sum_crit_res_bound (hRH : RiemannHypothesis) {K k : ℕ} {δ0 : ℝ}
    (hK : Real.exp 20000 ≤ (K : ℝ)) (hkK : ((k + 1 : ℕ) : ℝ) ≤ Real.log ((K ^ 2 : ℕ) : ℝ))
    (hδ0 : 0 < δ0) (hδ1 : δ0 ≤ 1 / 4)
    {s : ℂ} (hs_lo : 1 / 2 + δ0 ≤ s.re) (hs_hi : s.re ≤ 1) :
    q00Blk K k * ‖(1 - (B1 (aBox K) s) ^ 4) * primeSum K (2 * K) s * primeSum (2 * K) (4 * K) s‖ ≤
      (10 ^ 24 / δ0 ^ 6) * (Real.log ((K ^ 2 : ℕ) : ℝ)) ^ 12 * (Real.log (2 + |s.im|)) ^ 2 *
        q00UB K k * ((K ^ 2 : ℕ) : ℝ) ^ (1 / 2 + δ0 - s.re) := by
  have hb := aBox_bounds hK
  have hqb := q_bounds hRH hK hkK
  set N : ℝ := ((K ^ 2 : ℕ) : ℝ)
  have hlogN_ge1 : 1 ≤ Real.log N := by linarith [hb.hlogN]
  have hlogt_ge : (1 / 2 : ℝ) ≤ Real.log (2 + |s.im|) := by
    linarith [Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num),
      Real.log_le_log (by norm_num : (0:ℝ) < 2) (show (2:ℝ) ≤ 2 + |s.im| by linarith [abs_nonneg s.im])]
  have ha_14 : aBox K ≤ 1 / 4 := by linarith [hb.ha_small]
  set Sa : ℂ → ℂ := primeSum K (2 * K)
  set Sb : ℂ → ℂ := primeSum (2 * K) (4 * K)
  obtain ⟨hSa_split, hSb_split, hlog16K_le, hK_pow_N, hδ4_6, hδ_le1, hδ_le2⟩ :=
    E1Sum_crit_helpers hRH hK hδ0 hδ1
  have hres_bd : q00Blk K k * ‖(1 - (B1 (aBox K) s) ^ 4) * Sa s * Sb s‖ ≤
      (10 ^ 24 / δ0 ^ 6) * (Real.log N) ^ 12 * (Real.log (2 + |s.im|)) ^ 2 *
        q00UB K k * N ^ (1 / 2 + δ0 - s.re) := by
    have ⟨hMa, hEa⟩ := hSa_split s (by linarith) (by linarith)
    have ⟨hMb, hEb⟩ := hSb_split s (by linarith) (by linarith)
    set Ma := mainTerm K (2 * K) ((K : ℝ) ^ (-(1:ℝ)/2)) s
    set Mb := mainTerm (2 * K) (4 * K) (((2 * K : ℕ) : ℝ) ^ (-(1:ℝ)/2)) s
    set Ea := Sa s - Ma
    set Eb := Sb s - Mb
    have hB4 := norm_B1_pow4_sub_one_le hb.ha0 ha_14 (z := s) (by rw [abs_of_pos (by linarith)]; nlinarith [hb.ha_small])
    rw [show ‖(B1 (aBox K) s) ^ 4 - 1‖ = ‖1 - (B1 (aBox K) s) ^ 4‖ from norm_sub_rev _ _] at hB4
    have hns : ‖s‖ ≤ 1 + |s.im| := by
      have := Complex.norm_le_abs_re_add_abs_im s; rw [abs_of_pos (by linarith)] at this; linarith
    have hB_min : ‖1 - (B1 (aBox K) s) ^ 4‖ ≤ 1300 * min 1 ((aBox K) ^ 2 * (1 + |s.im|) ^ 2) :=
      hB4.trans (by gcongr)
    have hmin_1 : min (1 : ℝ) ((aBox K) ^ 2 * (1 + |s.im|) ^ 2) ≤ aBox K * (1 + |s.im|) := by
      by_cases hc : aBox K * (1 + |s.im|) ≤ 1
      · exact (min_le_right _ _).trans (by nlinarith [mul_nonneg hb.ha0.le (show 0 ≤ 1 + |s.im| by linarith [abs_nonneg s.im])])
      · push Not at hc; exact (min_le_left _ _).trans hc.le
    have hprod_split : ‖Sa s * Sb s‖ ≤ ‖Ma‖ * ‖Mb‖ + ‖Ea‖ * ‖Mb‖ + ‖Ma‖ * ‖Eb‖ + ‖Ea‖ * ‖Eb‖ := by
      rw [show Sa s = Ma + Ea by simp [Ea], show Sb s = Mb + Eb by simp [Eb],
        show (Ma + Ea) * (Mb + Eb) = Ma * Mb + Ea * Mb + Ma * Eb + Ea * Eb by ring]
      calc _ ≤ ‖Ma * Mb + Ea * Mb + Ma * Eb‖ + ‖Ea * Eb‖ := norm_add_le _ _
        _ ≤ ‖Ma * Mb + Ea * Mb‖ + ‖Ma * Eb‖ + ‖Ea * Eb‖ := by linarith [norm_add_le (Ma * Mb + Ea * Mb) (Ma * Eb)]
        _ ≤ ‖Ma * Mb‖ + ‖Ea * Mb‖ + ‖Ma * Eb‖ + ‖Ea * Eb‖ := by linarith [norm_add_le (Ma * Mb) (Ea * Mb)]
        _ = _ := by simp
    set W := (Real.log N) ^ 12 * (Real.log (2 + |s.im|)) ^ 2 * N ^ (1 / 2 + δ0 - s.re)
    have hW_nn : 0 ≤ W := by positivity
    have hlogN_nn : 0 ≤ Real.log N := by linarith
    have hl := hlog16K_le |s.im| (abs_nonneg s.im)
    have hlt_1 : (1 : ℝ) ≤ 4 * (Real.log (2 + |s.im|)) ^ 2 := by nlinarith
    have hlt_2 : Real.log (2 + |s.im|) ≤ 2 * (Real.log (2 + |s.im|)) ^ 2 := by nlinarith
    have ht1 : min (1 : ℝ) ((aBox K) ^ 2 * (1 + |s.im|) ^ 2) * (‖Ma‖ * ‖Mb‖) ≤ (10 ^ 7 / δ0 ^ 4) * W := by
      have ha2 : (aBox K) ^ 2 = N ^ (-(1:ℝ)/2) * (Real.log N) ^ 10 := by
        change (N ^ (-(1:ℝ)/4) * (Real.log N) ^ 5) ^ 2 = N ^ (-(1:ℝ)/2) * (Real.log N) ^ 10
        rw [mul_pow, ← Real.rpow_natCast (N ^ (-(1:ℝ)/4)) 2, ← Real.rpow_mul hb.hN_pos.le, ← pow_mul]
        norm_num; left; congr 1; exact hb.hN_eq.symm
      have hln10 : (Real.log N) ^ 10 ≤ (Real.log N) ^ 12 := pow_le_pow_right₀ hlogN_ge1 (by norm_num)
      have h1_im : (1 + |s.im|) ≠ 0 := by linarith [abs_nonneg s.im]
      calc _ ≤ ((aBox K) ^ 2 * (1 + |s.im|) ^ 2) *
              ((432 * (K : ℝ) ^ (1 - s.re) / (1 + |s.im|)) * (864 * (K : ℝ) ^ (1 - s.re) / (1 + |s.im|))) :=
            mul_le_mul (min_le_right _ _) (mul_le_mul hMa hMb (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
        _ = 432 * 864 * (Real.log N) ^ 10 * (N ^ (-(1:ℝ)/2) * ((K : ℝ) ^ (1 - s.re) * (K : ℝ) ^ (1 - s.re))) := by
            rw [ha2]; field_simp [h1_im]
        _ = 432 * 864 * (Real.log N) ^ 10 * N ^ (1 / 2 - s.re) := by
            rw [← Real.rpow_add hb.hK_pos, show (1 - s.re) + (1 - s.re) = 2 * (1 - s.re) by ring,
              hK_pow_N, ← Real.rpow_add hb.hN_pos]; congr 2; ring
        _ ≤ 432 * 864 * (Real.log N) ^ 12 * (4 * (Real.log (2 + |s.im|)) ^ 2) * N ^ (1 / 2 + δ0 - s.re) := by
            have hr := Real.rpow_le_rpow_of_exponent_le hb.hN_ge1 (by linarith : 1 / 2 - s.re ≤ 1 / 2 + δ0 - s.re)
            have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hln10 (by norm_num : (0:ℝ) ≤ 432 * 864)) hlt_1 zero_le_one (by positivity)
            have h2 := mul_le_mul h1 hr (by positivity) (by positivity)
            linarith
        _ = 1492992 * W := by dsimp only [W]; ring
        _ ≤ (10 ^ 7 / δ0 ^ 4) * W := mul_le_mul_of_nonneg_right (by
            have h1 : (1492992 : ℝ) ≤ 10 ^ 7 := by norm_num
            have h2 : (1 : ℝ) ≤ 1 / δ0 ^ 4 := hδ_le1.trans hδ_le2
            have := mul_le_mul h1 h2 zero_le_one (by norm_num : (0:ℝ) ≤ 10 ^ 7)
            linarith [show (10 ^ 7 : ℝ) * (1 / δ0 ^ 4) = 10 ^ 7 / δ0 ^ 4 by ring]) hW_nn
    have ht2 : min (1 : ℝ) ((aBox K) ^ 2 * (1 + |s.im|) ^ 2) * (‖Ea‖ * ‖Mb‖ + ‖Ma‖ * ‖Eb‖) ≤ (2 * 10 ^ 12 / δ0 ^ 4) * W := by
      have hkp : aBox K * ((K : ℝ) ^ (1 / 2 + δ0 - s.re) * (K : ℝ) ^ (1 - s.re)) =
          (Real.log N) ^ 5 * N ^ (1 / 2 + δ0 / 2 - s.re) := by
        change (N ^ (-(1:ℝ)/4) * (Real.log N) ^ 5) * ((K : ℝ) ^ (1 / 2 + δ0 - s.re) * (K : ℝ) ^ (1 - s.re)) = _
        rw [← Real.rpow_add hb.hK_pos, show (1 / 2 + δ0 - s.re) + (1 - s.re) = 2 * (3 / 4 + δ0 / 2 - s.re) by ring, hK_pow_N]
        calc N ^ (-(1:ℝ)/4) * (Real.log N) ^ 5 * N ^ (3 / 4 + δ0 / 2 - s.re)
            = (Real.log N) ^ 5 * (N ^ (-(1:ℝ)/4) * N ^ (3 / 4 + δ0 / 2 - s.re)) := by ring
          _ = (Real.log N) ^ 5 * N ^ (1 / 2 + δ0 / 2 - s.re) := by rw [← Real.rpow_add hb.hN_pos]; congr 2; ring
      have hEM : ‖Ea‖ * ‖Mb‖ + ‖Ma‖ * ‖Eb‖ ≤
          ((16 * 10 ^ 7 / δ0 ^ 2) * 864) * (K : ℝ) ^ (1 / 2 + δ0 - s.re) * (K : ℝ) ^ (1 - s.re) / (1 + |s.im|) *
            Real.log N * Real.log (16 * (K : ℝ) + |s.im|) := by
        have hlog16_nn : 0 ≤ Real.log (16 * (K : ℝ) + |s.im|) := Real.log_nonneg (by linarith [hb.hK_ge, abs_nonneg s.im])
        have h1 := mul_le_mul hEa hMb (norm_nonneg _)
          (mul_nonneg (mul_nonneg (by positivity) hlogN_nn) hlog16_nn)
        have h2 := mul_le_mul hMa hEb (norm_nonneg _) (by positivity)
        have hterm_eq : (8 * 10 ^ 7 / δ0 ^ 2 * (K : ℝ) ^ (1 / 2 + δ0 - s.re) * Real.log N * Real.log (16 * (K : ℝ) + |s.im|)) *
              (864 * (K : ℝ) ^ (1 - s.re) / (1 + |s.im|)) +
            (432 * (K : ℝ) ^ (1 - s.re) / (1 + |s.im|)) *
              (16 * 10 ^ 7 / δ0 ^ 2 * (K : ℝ) ^ (1 / 2 + δ0 - s.re) * Real.log N * Real.log (16 * (K : ℝ) + |s.im|)) =
            ((16 * 10 ^ 7 / δ0 ^ 2) * 864) * (K : ℝ) ^ (1 / 2 + δ0 - s.re) * (K : ℝ) ^ (1 - s.re) / (1 + |s.im|) *
              Real.log N * Real.log (16 * (K : ℝ) + |s.im|) := by ring
        linarith
      have hln7 : (Real.log N) ^ 7 ≤ (Real.log N) ^ 12 := pow_le_pow_right₀ hlogN_ge1 (by norm_num)
      have h1_im : (1 + |s.im|) ≠ 0 := by linarith [abs_nonneg s.im]
      have hlog16_nn : 0 ≤ Real.log (16 * (K : ℝ) + |s.im|) := Real.log_nonneg (by linarith [hb.hK_ge, abs_nonneg s.im])
      calc _ ≤ (aBox K * (1 + |s.im|)) *
              (((16 * 10 ^ 7 / δ0 ^ 2) * 864) * (K : ℝ) ^ (1 / 2 + δ0 - s.re) * (K : ℝ) ^ (1 - s.re) / (1 + |s.im|) *
                Real.log N * Real.log (16 * (K : ℝ) + |s.im|)) :=
            mul_le_mul hmin_1 hEM (add_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
              (mul_nonneg hb.ha0.le (by linarith [abs_nonneg s.im]))
        _ = ((16 * 10 ^ 7 / δ0 ^ 2) * 864) * (aBox K * ((K : ℝ) ^ (1 / 2 + δ0 - s.re) * (K : ℝ) ^ (1 - s.re))) *
              Real.log N * Real.log (16 * (K : ℝ) + |s.im|) := by field_simp [h1_im]
        _ ≤ ((16 * 10 ^ 7 / δ0 ^ 2) * 864) * ((Real.log N) ^ 5 * N ^ (1 / 2 + δ0 - s.re)) *
              Real.log N * (4 * Real.log N * Real.log (2 + |s.im|)) := by
            rw [hkp]
            have hr := Real.rpow_le_rpow_of_exponent_le hb.hN_ge1 (by linarith : 1 / 2 + δ0 / 2 - s.re ≤ 1 / 2 + δ0 - s.re)
            exact mul_le_mul (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr (by positivity)) (by positivity)) hlogN_nn)
              hl hlog16_nn (by positivity)
        _ = (55296 * 10 ^ 7 / δ0 ^ 2) * (Real.log N) ^ 7 * Real.log (2 + |s.im|) * N ^ (1 / 2 + δ0 - s.re) := by ring
        _ ≤ (10 ^ 12 / δ0 ^ 4) * (Real.log N) ^ 12 * (2 * (Real.log (2 + |s.im|)) ^ 2) * N ^ (1 / 2 + δ0 - s.re) := by
            have hc : (55296 * 10 ^ 7 : ℝ) ≤ 10 ^ 12 := by norm_num
            have h1 : 55296 * 10 ^ 7 / δ0 ^ 2 ≤ 10 ^ 12 / δ0 ^ 4 := by
              rw [show (55296 * 10 ^ 7 : ℝ) / δ0 ^ 2 = (55296 * 10 ^ 7) * (1 / δ0 ^ 2) by ring,
                show (10 ^ 12 : ℝ) / δ0 ^ 4 = 10 ^ 12 * (1 / δ0 ^ 4) by ring]
              exact mul_le_mul hc hδ_le2 (by positivity) (by norm_num)
            exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul h1 hln7 (by positivity) (by positivity))
              hlt_2 (by linarith) (by positivity)) (by positivity)
        _ = (2 * 10 ^ 12 / δ0 ^ 4) * W := by dsimp only [W]; ring
    have ht3 : min (1 : ℝ) ((aBox K) ^ 2 * (1 + |s.im|) ^ 2) * (‖Ea‖ * ‖Eb‖) ≤ (10 ^ 18 / δ0 ^ 4) * W := by
      have hkp : (K : ℝ) ^ (1 / 2 + δ0 - s.re) * (K : ℝ) ^ (1 / 2 + δ0 - s.re) = N ^ (1 / 2 + δ0 - s.re) := by
        rw [← Real.rpow_add hb.hK_pos, show (1 / 2 + δ0 - s.re) + (1 / 2 + δ0 - s.re) = 2 * (1 / 2 + δ0 - s.re) by ring, hK_pow_N]
      have hln4 : (Real.log N) ^ 4 ≤ (Real.log N) ^ 12 := pow_le_pow_right₀ hlogN_ge1 (by norm_num)
      have hlog16_nn : 0 ≤ Real.log (16 * (K : ℝ) + |s.im|) := Real.log_nonneg (by linarith [hb.hK_ge, abs_nonneg s.im])
      calc _ ≤ 1 * (‖Ea‖ * ‖Eb‖) := mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
        _ ≤ ((8 * 10 ^ 7 / δ0 ^ 2) * (K : ℝ) ^ (1 / 2 + δ0 - s.re) * Real.log N * Real.log (16 * (K : ℝ) + |s.im|)) *
              ((16 * 10 ^ 7 / δ0 ^ 2) * (K : ℝ) ^ (1 / 2 + δ0 - s.re) * Real.log N * Real.log (16 * (K : ℝ) + |s.im|)) := by
            rw [one_mul]; exact mul_le_mul hEa hEb (norm_nonneg _) (by positivity)
        _ = (128 * 10 ^ 14 / δ0 ^ 4) * (Real.log N) ^ 2 * (Real.log (16 * (K : ℝ) + |s.im|)) ^ 2 * N ^ (1 / 2 + δ0 - s.re) := by
            linear_combination (128 * 10 ^ 14 / δ0 ^ 4) * (Real.log N) ^ 2 * (Real.log (16 * (K : ℝ) + |s.im|)) ^ 2 * hkp
        _ ≤ (128 * 10 ^ 14 / δ0 ^ 4) * (Real.log N) ^ 2 * (4 * Real.log N * Real.log (2 + |s.im|)) ^ 2 * N ^ (1 / 2 + δ0 - s.re) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog16_nn hl 2) (by positivity)) (by positivity)
        _ = (2048 * 10 ^ 14 / δ0 ^ 4) * (Real.log N) ^ 4 * (Real.log (2 + |s.im|)) ^ 2 * N ^ (1 / 2 + δ0 - s.re) := by ring
        _ ≤ (10 ^ 18 / δ0 ^ 4) * W := by
            dsimp only [W]
            have hc : (2048 * 10 ^ 14 : ℝ) ≤ 10 ^ 18 := by norm_num
            have h1 := mul_le_mul (div_le_div_of_nonneg_right hc (by positivity : 0 ≤ δ0 ^ 4)) hln4 (by positivity) (by positivity)
            have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (sq_nonneg (Real.log (2 + |s.im|))))
              (Real.rpow_nonneg hb.hN_pos.le (1 / 2 + δ0 - s.re))
            linarith
    have hB0 : 0 ≤ min (1 : ℝ) ((aBox K) ^ 2 * (1 + |s.im|) ^ 2) := le_min (by norm_num) (by positivity)
    have hsum3 : min (1 : ℝ) ((aBox K) ^ 2 * (1 + |s.im|) ^ 2) * ‖Sa s * Sb s‖ ≤ (2 * 10 ^ 18 / δ0 ^ 4) * W := by
      have hA : min (1 : ℝ) ((aBox K) ^ 2 * (1 + |s.im|) ^ 2) * ‖Sa s * Sb s‖ ≤
          (10 ^ 7 / δ0 ^ 4 + 2 * 10 ^ 12 / δ0 ^ 4 + 10 ^ 18 / δ0 ^ 4) * W := by
        nlinarith [mul_le_mul_of_nonneg_left hprod_split hB0]
      exact hA.trans (by
        have hc : (10 ^ 7 + 2 * 10 ^ 12 + 10 ^ 18 : ℝ) ≤ 2 * 10 ^ 18 := by norm_num
        have := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ W / δ0 ^ 4)
        linarith [show (10 ^ 7 / δ0 ^ 4 + 2 * 10 ^ 12 / δ0 ^ 4 + 10 ^ 18 / δ0 ^ 4) * W =
          (10 ^ 7 + 2 * 10 ^ 12 + 10 ^ 18) * (W / δ0 ^ 4) by ring,
          show (2 * 10 ^ 18 / δ0 ^ 4) * W = (2 * 10 ^ 18) * (W / δ0 ^ 4) by ring])
    rw [mul_assoc, norm_mul]
    calc q00Blk K k * (‖1 - (B1 (aBox K) s) ^ 4‖ * ‖Sa s * Sb s‖)
        ≤ q00UB K k * (1300 * ((2 * 10 ^ 18 / δ0 ^ 4) * W)) :=
          mul_le_mul hqb.hq00_le
            ((mul_le_mul_of_nonneg_right hB_min (norm_nonneg _)).trans
              (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsum3 (by norm_num)))
            (by positivity) (by unfold q00UB; positivity)
      _ = (2600 * 10 ^ 18 / δ0 ^ 4) * (Real.log N) ^ 12 * (Real.log (2 + |s.im|)) ^ 2 *
            q00UB K k * N ^ (1 / 2 + δ0 - s.re) := by
          dsimp only [W]; ring
      _ ≤ (10 ^ 24 / δ0 ^ 6) * (Real.log N) ^ 12 * (Real.log (2 + |s.im|)) ^ 2 *
            q00UB K k * N ^ (1 / 2 + δ0 - s.re) := by
          have hc : (2600 * 10 ^ 18 : ℝ) ≤ 10 ^ 24 := by norm_num
          have h1 : 2600 * 10 ^ 18 / δ0 ^ 4 ≤ 10 ^ 24 / δ0 ^ 6 := by
            rw [show (2600 * 10 ^ 18 : ℝ) / δ0 ^ 4 = (2600 * 10 ^ 18) * (1 / δ0 ^ 4) by ring,
              show (10 ^ 24 : ℝ) / δ0 ^ 6 = 10 ^ 24 * (1 / δ0 ^ 6) by ring]
            exact mul_le_mul hc hδ4_6 (by positivity) (by norm_num)
          have hqnn : 0 ≤ q00UB K k := by unfold q00UB; positivity
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity)) (sq_nonneg _)) hqnn) (by positivity)
  exact hres_bd

end BH04
end

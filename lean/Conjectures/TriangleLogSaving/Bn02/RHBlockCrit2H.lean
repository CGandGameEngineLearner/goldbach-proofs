import Mathlib
import Conjectures.TriangleLogSaving.Bn02.RHBlockCrit

noncomputable section
namespace BN02
open Complex MeasureTheory Filter Topology Set Finset
open scoped Classical ArithmeticFunction

lemma E1Sum_crit_helpers {K : ℕ} {ε δ0 : ℝ}
    (hRH : RiemannHypothesis)
    (hK : Real.exp 20000 ≤ (K : ℝ)) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 10)
    (hδ0 : 0 < δ0) (hδ1 : δ0 ≤ 1 / 4) :
    (∀ u : ℂ, 0 ≤ u.re → u.re ≤ 3 →
      ‖mainTerm K (2 * K) ((K : ℝ) ^ (-(1:ℝ)/2)) u‖ ≤ 432 * (K : ℝ) ^ (1 - u.re) / (1 + |u.im|) ∧
      ‖primeSum K (2 * K) u - mainTerm K (2 * K) ((K : ℝ) ^ (-(1:ℝ)/2)) u‖ ≤
        (8 * 10 ^ 7 / δ0 ^ 2) * (K : ℝ) ^ (1 / 2 + δ0 - u.re) * Real.log ((K ^ 2 : ℕ) : ℝ) * Real.log (16 * (K : ℝ) + |u.im|)) ∧
    (∀ u : ℂ, 0 ≤ u.re → u.re ≤ 3 →
      ‖mainTerm (2 * K) (4 * K) (((2 * K : ℕ) : ℝ) ^ (-(1:ℝ)/2)) u‖ ≤ 864 * (K : ℝ) ^ (1 - u.re) / (1 + |u.im|) ∧
      ‖primeSum (2 * K) (4 * K) u - mainTerm (2 * K) (4 * K) (((2 * K : ℕ) : ℝ) ^ (-(1:ℝ)/2)) u‖ ≤
        (16 * 10 ^ 7 / δ0 ^ 2) * (K : ℝ) ^ (1 / 2 + δ0 - u.re) * Real.log ((K ^ 2 : ℕ) : ℝ) * Real.log (16 * (K : ℝ) + |u.im|)) ∧
    (∀ x : ℝ, 0 ≤ x → Real.log (16 * (K : ℝ) + x) ≤ 4 * Real.log ((K ^ 2 : ℕ) : ℝ) * Real.log (2 + x)) ∧
    (∀ e : ℝ, (K : ℝ) ^ (2 * e) = ((K ^ 2 : ℕ) : ℝ) ^ e) ∧
    (1 / δ0 ^ 4 ≤ 1 / δ0 ^ 6) ∧
    (1 ≤ 1 / δ0 ^ 2) ∧
    (1 / δ0 ^ 2 ≤ 1 / δ0 ^ 4) := by
  have hb := aBox_bounds hK
  set N : ℝ := ((K ^ 2 : ℕ) : ℝ)
  set Sa : ℂ → ℂ := primeSum K (2 * K)
  set Sb : ℂ → ℂ := primeSum (2 * K) (4 * K)
  have hSa_split : ∀ u : ℂ, 0 ≤ u.re → u.re ≤ 3 →
      ‖mainTerm K (2 * K) ((K : ℝ) ^ (-(1:ℝ)/2)) u‖ ≤ 432 * (K : ℝ) ^ (1 - u.re) / (1 + |u.im|) ∧
      ‖Sa u - mainTerm K (2 * K) ((K : ℝ) ^ (-(1:ℝ)/2)) u‖ ≤
        (8 * 10 ^ 7 / δ0 ^ 2) * (K : ℝ) ^ (1 / 2 + δ0 - u.re) * Real.log N * Real.log (16 * (K : ℝ) + |u.im|) := by
    intro u hlo hhi; refine ⟨mainTerm_norm_bound hb.hK_10k hlo hhi, ?_⟩
    have hp := primeSum_approx_explicit hRH hb.hK_10k hδ0 hδ1 hlo hhi
    have hl8 : Real.log (8 * (K : ℝ)) ≤ Real.log N :=
      Real.log_le_log (by linarith [hb.hK_pos]) (by change 8 * (K : ℝ) ≤ ((K ^ 2 : ℕ) : ℝ); rw [hb.hN_eq]; nlinarith [hb.hK_ge])
    have hl_sum : Real.log (2 + |u.im|) + Real.log (8 * (K : ℝ)) ≤ 2 * Real.log (16 * (K : ℝ) + |u.im|) := by
      linarith [Real.log_le_log (by linarith [abs_nonneg u.im]) (show 2 + |u.im| ≤ 16 * (K : ℝ) + |u.im| by linarith [hb.hK_ge]),
        Real.log_le_log (by linarith [hb.hK_pos]) (show 8 * (K : ℝ) ≤ 16 * (K : ℝ) + |u.im| by linarith [abs_nonneg u.im])]
    dsimp only at hp; refine hp.trans ?_
    have hlog8_nn : 0 ≤ Real.log (8 * (K : ℝ)) := Real.log_nonneg (by linarith [hb.hK_ge])
    have hlog_sum_nn : 0 ≤ Real.log (2 + |u.im|) + Real.log (8 * (K : ℝ)) :=
      by exact add_nonneg (Real.log_nonneg (by linarith [abs_nonneg u.im])) hlog8_nn
    have hcoef_nn : 0 ≤ (4 * 10 ^ 7 / δ0 ^ 2) * (K : ℝ) ^ (1 / 2 + δ0 - u.re) := by positivity
    calc (4 * 10 ^ 7 / δ0 ^ 2) * (K : ℝ) ^ (1 / 2 + δ0 - u.re) *
            Real.log (8 * (K : ℝ)) * (Real.log (2 + |u.im|) + Real.log (8 * (K : ℝ)))
        ≤ (4 * 10 ^ 7 / δ0 ^ 2) * (K : ℝ) ^ (1 / 2 + δ0 - u.re) *
            Real.log N * (2 * Real.log (16 * (K : ℝ) + |u.im|)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hl8 hcoef_nn) hl_sum hlog_sum_nn (mul_nonneg hcoef_nn (by linarith))
      _ = _ := by ring
  have hSb_split : ∀ u : ℂ, 0 ≤ u.re → u.re ≤ 3 →
      ‖mainTerm (2 * K) (4 * K) (((2 * K : ℕ) : ℝ) ^ (-(1:ℝ)/2)) u‖ ≤ 864 * (K : ℝ) ^ (1 - u.re) / (1 + |u.im|) ∧
      ‖Sb u - mainTerm (2 * K) (4 * K) (((2 * K : ℕ) : ℝ) ^ (-(1:ℝ)/2)) u‖ ≤
        (16 * 10 ^ 7 / δ0 ^ 2) * (K : ℝ) ^ (1 / 2 + δ0 - u.re) * Real.log N * Real.log (16 * (K : ℝ) + |u.im|) := by
    intro u hlo hhi
    have h2K_p : ((2 * K : ℕ) : ℝ) = 2 * (K : ℝ) := by push_cast; ring
    have h2K_10k : 10000 ≤ 2 * K := le_trans hb.hK_10k (by omega)
    have hm := mainTerm_norm_bound (L := 2 * K) h2K_10k hlo hhi
    rw [show 2 * (2 * K) = 4 * K by ring] at hm
    have h2p : ∀ e : ℝ, e ≤ 1 → ((2 * K : ℕ) : ℝ) ^ e ≤ 2 * (K : ℝ) ^ e := fun e he => by
      rw [h2K_p]; by_cases hs : 0 ≤ e
      · rw [Real.mul_rpow (by norm_num) hb.hK_pos.le]
        have : (2 : ℝ) ^ e ≤ 2 := by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) he
        nlinarith [Real.rpow_nonneg hb.hK_pos.le e]
      · exact (Real.rpow_le_rpow_of_nonpos hb.hK_pos (by linarith [hb.hK_pos]) (by linarith)).trans
          (by linarith [Real.rpow_nonneg hb.hK_pos.le e])
    have hp := primeSum_approx_explicit hRH (L := 2 * K) h2K_10k hδ0 hδ1 hlo hhi
    rw [show 2 * (2 * K) = 4 * K by ring] at hp; dsimp only at hp
    have hl16 : Real.log (8 * ((2 * K : ℕ) : ℝ)) ≤ Real.log N :=
      Real.log_le_log (by rw [h2K_p]; linarith [hb.hK_pos]) (by
        rw [h2K_p]; change 8 * (2 * (K : ℝ)) ≤ ((K ^ 2 : ℕ) : ℝ); rw [hb.hN_eq]; nlinarith [hb.hK_ge])
    have hl_sum : Real.log (2 + |u.im|) + Real.log (8 * ((2 * K : ℕ) : ℝ)) ≤ 2 * Real.log (16 * (K : ℝ) + |u.im|) := by
      rw [h2K_p]
      linarith [Real.log_le_log (by linarith [abs_nonneg u.im]) (show 2 + |u.im| ≤ 16 * (K : ℝ) + |u.im| by linarith [hb.hK_ge]),
        Real.log_le_log (by linarith [hb.hK_pos]) (show 8 * (2 * (K : ℝ)) ≤ 16 * (K : ℝ) + |u.im| by linarith [abs_nonneg u.im])]
    refine ⟨hm.trans (by
      have h1 := h2p (1 - u.re) (by linarith)
      calc 432 * ((2 * K : ℕ) : ℝ) ^ (1 - u.re) / (1 + |u.im|)
          ≤ 432 * (2 * (K : ℝ) ^ (1 - u.re)) / (1 + |u.im|) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) (by linarith [abs_nonneg u.im])
        _ = _ := by ring), hp.trans ?_⟩
    have h2 := h2p (1 / 2 + δ0 - u.re) (by linarith)
    have hlog16_nn : 0 ≤ Real.log (8 * ((2 * K : ℕ) : ℝ)) := Real.log_nonneg (by rw [h2K_p]; linarith [hb.hK_ge])
    have hlog_sum_nn : 0 ≤ Real.log (2 + |u.im|) + Real.log (8 * ((2 * K : ℕ) : ℝ)) :=
      by exact add_nonneg (Real.log_nonneg (by linarith [abs_nonneg u.im])) hlog16_nn
    have hc_nn : 0 ≤ (4 * 10 ^ 7 / δ0 ^ 2) := by positivity
    calc (4 * 10 ^ 7 / δ0 ^ 2) * ((2 * K : ℕ) : ℝ) ^ (1 / 2 + δ0 - u.re) *
            Real.log (8 * ((2 * K : ℕ) : ℝ)) * (Real.log (2 + |u.im|) + Real.log (8 * ((2 * K : ℕ) : ℝ)))
        ≤ (4 * 10 ^ 7 / δ0 ^ 2) * (2 * (K : ℝ) ^ (1 / 2 + δ0 - u.re)) *
            Real.log N * (2 * Real.log (16 * (K : ℝ) + |u.im|)) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h2 hc_nn) hl16 hlog16_nn (by positivity))
            hl_sum hlog_sum_nn (by positivity)
      _ = _ := by ring
  have hlog16K_le : ∀ x : ℝ, 0 ≤ x → Real.log (16 * (K : ℝ) + x) ≤ 4 * Real.log N * Real.log (2 + x) := fun x hx => by
    have hlogN_ge1 : 1 ≤ Real.log N := by linarith [hb.hlogN]
    have h1 : 16 * (K : ℝ) + x ≤ 16 * (K : ℝ) * (2 + x) := by nlinarith [hb.hK_ge]
    have h2 := (Real.log_le_log (by linarith [hb.hK_pos]) h1).trans_eq
      (Real.log_mul (by linarith [hb.hK_pos]) (by linarith))
    have h3 : Real.log (16 * (K : ℝ)) ≤ Real.log N :=
      Real.log_le_log (by linarith [hb.hK_pos]) (by change 16 * (K : ℝ) ≤ ((K ^ 2 : ℕ) : ℝ); rw [hb.hN_eq]; nlinarith [hb.hK_ge])
    have h4 : (1 / 2 : ℝ) ≤ Real.log (2 + x) := by
      linarith [Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num),
        Real.log_le_log (by norm_num : (0:ℝ) < 2) (show (2:ℝ) ≤ 2 + x by linarith)]
    nlinarith
  have hK_pow_N : ∀ e : ℝ, (K : ℝ) ^ (2 * e) = N ^ e := fun e => by
    change (K : ℝ) ^ (2 * e) = ((K ^ 2 : ℕ) : ℝ) ^ e
    rw [hb.hN_eq, ← Real.rpow_natCast (K : ℝ) 2, ← Real.rpow_mul hb.hK_pos.le]; push_cast; rfl
  have hδ4_6 : 1 / δ0 ^ 4 ≤ 1 / δ0 ^ 6 :=
    one_div_le_one_div_of_le (by positivity) (by
      have hsq : δ0 ^ 2 ≤ 1 := by nlinarith
      have h4 : 0 ≤ δ0 ^ 4 := by positivity
      calc δ0 ^ 6 = δ0 ^ 4 * δ0 ^ 2 := by ring
        _ ≤ δ0 ^ 4 * 1 := mul_le_mul_of_nonneg_left hsq h4
        _ = δ0 ^ 4 := mul_one _)
  have hδ_le1 : 1 ≤ 1 / δ0 ^ 2 := (le_div_iff₀ (sq_pos_of_pos hδ0)).mpr (by nlinarith)
  have hδ_le2 : 1 / δ0 ^ 2 ≤ 1 / δ0 ^ 4 :=
    one_div_le_one_div_of_le (by positivity) (by
      have hsq : δ0 ^ 2 ≤ 1 := by nlinarith
      calc δ0 ^ 4 = δ0 ^ 2 * δ0 ^ 2 := by ring
        _ ≤ δ0 ^ 2 * 1 := mul_le_mul_of_nonneg_left hsq (sq_nonneg δ0)
        _ = δ0 ^ 2 := mul_one _)
  exact ⟨hSa_split, hSb_split, hlog16K_le, hK_pow_N, hδ4_6, hδ_le1, hδ_le2⟩

end BN02
end

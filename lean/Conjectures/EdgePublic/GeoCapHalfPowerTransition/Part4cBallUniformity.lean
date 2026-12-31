import Mathlib
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bClippedEnergy
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bGeomOps

open scoped InnerProductSpace Topology ContDiff BigOperators NNReal ENNReal Classical
open MeasureTheory Set Filter
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothCutoffs hiding Amb Ed S
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothTools hiding Amb Ed S
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bClippedEnergy hiding Amb Ed S

namespace Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4cBallAndTraceless

/-! ## Section 1: Elementary Energy Error and Gamma Comparison Bounds -/

/-- For `0 < ε` and `0 < t`, `Real.log t ≤ t ^ ε / ε`. -/
lemma log_le_rpow_div {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    Real.log t ≤ t ^ ε / ε := by
  have h1 : Real.log (t ^ ε) ≤ t ^ ε - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht ε)
  rw [Real.log_rpow ht] at h1
  rw [le_div_iff₀ hε]
  linarith

/-- For `1 ≤ W`, `W ^ (d - a) ≤ energyErr d a W`. -/
lemma rpow_sub_a_le_energyErr {d : ℕ} {a W : ℝ} (hW1 : 1 ≤ W) :
    W ^ ((d : ℝ) - a) ≤ energyErr d a W := by
  have hW_pos : 0 < W := by linarith
  unfold energyErr
  by_cases ha1 : 1 ≤ a
  · have hpow : W ^ ((d : ℝ) - a) ≤ W ^ ((d : ℝ) - 1) :=
      Real.rpow_le_rpow_of_exponent_le hW1 (by linarith)
    have hJ : 1 ≤ dyadicJ a W := dyadicJ_ge_one a W
    calc W ^ ((d : ℝ) - a) ≤ W ^ ((d : ℝ) - 1) := hpow
      _ = W ^ ((d : ℝ) - 1) * 1 := (mul_one _).symm
      _ ≤ W ^ ((d : ℝ) - 1) * dyadicJ a W := mul_le_mul_of_nonneg_left hJ (by positivity)
  · push Not at ha1
    set M : ℕ := dyadicN W
    have h4W : 4 * W ≤ (2 : ℝ) ^ M := dyadicN_ge hW1
    have hM_pos : 1 ≤ M := by
      by_contra h0; push Not at h0
      have hM0 : M = 0 := Nat.lt_one_iff.mp h0
      rw [hM0, pow_zero] at h4W; linarith
    have hk_mem : M - 1 ∈ Finset.range M := Finset.mem_range.mpr (by omega)
    have hW_le_2k : W ≤ (2 : ℝ) ^ (M - 1) := by
      have h2 : (2 : ℝ) ^ M = 2 * (2 : ℝ) ^ (M - 1) := by
        obtain ⟨k, hk⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
        rw [hk, Nat.add_sub_cancel, pow_succ']
      linarith
    have hterm : W ^ (1 - a) ≤ ((2 : ℝ) ^ (M - 1)) ^ (1 - a) :=
      Real.rpow_le_rpow hW_pos.le hW_le_2k (by linarith)
    have hsum_le : ((2 : ℝ) ^ (M - 1)) ^ (1 - a) ≤ ∑ k ∈ Finset.range M, ((2 : ℝ) ^ k) ^ (1 - a) :=
      Finset.single_le_sum (f := fun k => ((2 : ℝ) ^ k) ^ (1 - a)) (fun k _ => by positivity) hk_mem
    have hJ_ge : W ^ (1 - a) ≤ dyadicJ a W := by
      unfold dyadicJ; linarith
    calc W ^ ((d : ℝ) - a) = W ^ ((d : ℝ) - 1) * W ^ (1 - a) := by
          rw [← Real.rpow_add hW_pos]; congr 1; ring
      _ ≤ W ^ ((d : ℝ) - 1) * dyadicJ a W := mul_le_mul_of_nonneg_left hJ_ge (by positivity)

/-- For `d - 1 < s < d` and `α = d - s ≤ p < 1`, `W ^ (d - 1) * logFactor p α W ≤ C * energyErr d (2p - α) W`. -/
lemma rpow_d_sub_one_mul_logFactor_le_energyErr {d : ℕ} {s p : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ)) (_hp_lo : (d : ℝ) - s ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {W : ℝ}, 1 ≤ W →
      W ^ ((d : ℝ) - 1) * logFactor p ((d : ℝ) - s) W ≤ C * energyErr d (2 * p - ((d : ℝ) - s)) W := by
  set α : ℝ := (d : ℝ) - s
  have hα_lt1 : α < 1 := by dsimp only [α]; linarith
  by_cases hpa : p = α
  · set ε : ℝ := 1 - α
    have hε : 0 < ε := by dsimp only [ε]; linarith
    set C : ℝ := 1 + (2 : ℝ) ^ ε / ε
    refine ⟨C, by positivity, fun {W} hW1 => ?_⟩
    have hW_pos : 0 < W := by linarith
    have hlog : logFactor p α W ≤ C * W ^ ε := by
      unfold logFactor; simp only [hpa, ite_true]
      have h1 : Real.log (2 * W) ≤ (2 * W) ^ ε / ε := log_le_rpow_div hε (by positivity)
      rw [Real.mul_rpow (by norm_num) hW_pos.le, mul_div_right_comm] at h1
      have hW_ge1 : (1 : ℝ) ≤ W ^ ε := Real.one_le_rpow hW1 hε.le
      calc 1 + Real.log (2 * W) ≤ W ^ ε + ((2 : ℝ) ^ ε / ε) * W ^ ε := by linarith
        _ = C * W ^ ε := by dsimp only [C]; ring
    have ha_eq : 2 * p - α = α := by rw [hpa]; ring
    calc W ^ ((d : ℝ) - 1) * logFactor p α W
        ≤ W ^ ((d : ℝ) - 1) * (C * W ^ ε) := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = C * (W ^ ((d : ℝ) - 1) * W ^ (1 - α)) := by dsimp only [ε]; ring
      _ = C * W ^ ((d : ℝ) - α) := by rw [← Real.rpow_add hW_pos]; congr 2; ring
      _ ≤ C * energyErr d α W := mul_le_mul_of_nonneg_left (rpow_sub_a_le_energyErr hW1) (by positivity)
      _ = C * energyErr d (2 * p - α) W := by rw [ha_eq]
  · refine ⟨1, one_pos, fun {W} hW1 => ?_⟩
    have hW_pos : 0 < W := by linarith
    unfold logFactor; simp only [hpa, ite_false, mul_one, one_mul]
    unfold energyErr
    simpa using mul_le_mul_of_nonneg_left (dyadicJ_ge_one (2 * p - α) W) (Real.rpow_pos_of_pos hW_pos ((d : ℝ) - 1)).le

/-- Strict exponent comparisons `γ < p` and `γ < a` under the `(S8)` hypothesis on `γ`. -/
lemma gamma_lt_p_and_a {d : ℕ} {s p γ : ℝ}
    (hsd : s < (d : ℝ)) (_hp_lo : (d : ℝ) - s ≤ p)
    (hγ_pos : 0 < γ)
    (hγ_hi : (2 * p - ((d : ℝ) - s) ≤ 1 → γ < (2 * p - ((d : ℝ) - s)) / 2) ∧
             (1 < 2 * p - ((d : ℝ) - s) → γ ≤ 1 / 2)) :
    γ < p ∧ γ < 2 * p - ((d : ℝ) - s) ∧ γ ≤ 1 / 2 := by
  set α : ℝ := (d : ℝ) - s
  set a : ℝ := 2 * p - α
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  by_cases ha1 : a ≤ 1
  · have hγ_a : γ < a / 2 := hγ_hi.1 ha1
    have ha_le_2p : a ≤ 2 * p := by dsimp only [a]; linarith
    exact ⟨by linarith, by linarith, by linarith⟩
  · push Not at ha1
    have hγ_half : γ ≤ 1 / 2 := hγ_hi.2 ha1
    have h2p_gt1 : 1 < 2 * p := by dsimp only [a] at ha1; linarith
    exact ⟨by linarith, by linarith, hγ_half⟩

/-- Master `γ`-decay bounds for `(dyadicJ a W / W)^(1/2)`, `energyErr d a W`, and `W^(d-p) * logFactor`. -/
lemma energyErr_and_logFactor_le_rpow_gamma {d : ℕ} {s p γ : ℝ}
    (hsd : s < (d : ℝ)) (hp_lo : (d : ℝ) - s ≤ p)
    (hγ_pos : 0 < γ)
    (hγ_hi : (2 * p - ((d : ℝ) - s) ≤ 1 → γ < (2 * p - ((d : ℝ) - s)) / 2) ∧
             (1 < 2 * p - ((d : ℝ) - s) → γ ≤ 1 / 2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {W : ℝ}, 1 ≤ W →
      (dyadicJ (2 * p - ((d : ℝ) - s)) W / W) ^ ((1 : ℝ) / 2) ≤ C * W ^ (-γ) ∧
      energyErr d (2 * p - ((d : ℝ) - s)) W ≤ C * W ^ ((d : ℝ) - γ) ∧
      W ^ ((d : ℝ) - p) * logFactor p ((d : ℝ) - s) W ≤ C * W ^ ((d : ℝ) - γ) := by
  set α : ℝ := (d : ℝ) - s
  set a : ℝ := 2 * p - α
  obtain ⟨hγ_lt_p, hγ_lt_a, hγ_le_half⟩ := gamma_lt_p_and_a hsd hp_lo hγ_pos hγ_hi
  -- Step 1: Bound `dyadicJ a W / W ≤ C_J * W ^ (-2 * γ)`
  have hJ_bound : ∃ C_J : ℝ, 0 < C_J ∧ ∀ {W : ℝ}, 1 ≤ W → dyadicJ a W / W ≤ C_J * W ^ (-2 * γ) := by
    by_cases ha_lt1 : a < 1
    · have hγ_a : γ < a / 2 := hγ_hi.1 ha_lt1.le
      set q : ℝ := (2 : ℝ) ^ (1 - a)
      have hq_gt1 : 1 < q := Real.one_lt_rpow (by norm_num) (by linarith)
      set C_J : ℝ := 1 + (32 : ℝ) ^ (1 - a) / (q - 1)
      refine ⟨C_J, by positivity, fun {W} hW1 => ?_⟩
      have hW_pos : 0 < W := by linarith
      set M : ℕ := dyadicN W
      have h2M_le : (2 : ℝ) ^ M ≤ 32 * W := dyadicN_le hW1
      have hgeom : ∑ k ∈ Finset.range M, ((2 : ℝ) ^ k) ^ (1 - a) ≤ (32 * W) ^ (1 - a) / (q - 1) := by
        have hrew : ∑ k ∈ Finset.range M, ((2 : ℝ) ^ k) ^ (1 - a) = ∑ k ∈ Finset.range M, q ^ k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp only [q]
          rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast ((2 : ℝ) ^ (1 - a)) k,
            ← Real.rpow_mul (by norm_num), mul_comm]
        rw [hrew, geom_sum_eq hq_gt1.ne']
        have hqM : q ^ M ≤ (32 * W) ^ (1 - a) := by
          dsimp only [q]
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 - a)) M, ← Real.rpow_mul (by norm_num),
            mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
          exact Real.rpow_le_rpow (by positivity) h2M_le (by linarith)
        have hq1_pos : 0 < q - 1 := by linarith
        rw [div_le_div_iff_of_pos_right hq1_pos]; linarith
      have hJ_le : dyadicJ a W ≤ C_J * W ^ (1 - a) := by
        unfold dyadicJ
        have h1 : (1 : ℝ) ≤ W ^ (1 - a) := Real.one_le_rpow hW1 (by linarith)
        rw [Real.mul_rpow (by norm_num) hW_pos.le, mul_div_right_comm] at hgeom
        calc 1 + ∑ k ∈ Finset.range M, ((2 : ℝ) ^ k) ^ (1 - a)
            ≤ W ^ (1 - a) + ((32 : ℝ) ^ (1 - a) / (q - 1)) * W ^ (1 - a) := by linarith
          _ = C_J * W ^ (1 - a) := by dsimp only [C_J]; ring
      calc dyadicJ a W / W ≤ (C_J * W ^ (1 - a)) / W := div_le_div_of_nonneg_right hJ_le hW_pos.le
        _ = C_J * W ^ (-a) := by
            rw [mul_div_assoc, show W ^ (1 - a) / W = W ^ (-a) by
              rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hW_pos]; congr 1; ring]
        _ ≤ C_J * W ^ (-2 * γ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hW1 (by linarith)) (by positivity)
    · push Not at ha_lt1
      by_cases ha_eq1 : a = 1
      · have hγ_lt_half : γ < 1 / 2 := by
          have := hγ_hi.1 ha_eq1.le; linarith
        set ε : ℝ := 1 - 2 * γ
        have hε : 0 < ε := by dsimp only [ε]; linarith
        set C_J : ℝ := 1 + (Real.log 32 + (1 / ε)) / Real.log 2
        have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        refine ⟨C_J, by positivity, fun {W} hW1 => ?_⟩
        have hW_pos : 0 < W := by linarith
        set M : ℕ := dyadicN W
        have h2M_le : (2 : ℝ) ^ M ≤ 32 * W := dyadicN_le hW1
        have hM_le : (M : ℝ) ≤ (Real.log 32 + Real.log W) / Real.log 2 := by
          have hlog := Real.log_le_log (by positivity) h2M_le
          rw [Real.log_pow, Real.log_mul (by norm_num) hW_pos.ne'] at hlog
          rw [le_div_iff₀ hlog2]; exact hlog
        have hlogW : Real.log W ≤ (1 / ε) * W ^ ε := by
          have := log_le_rpow_div hε hW_pos; linarith [show W ^ ε / ε = (1 / ε) * W ^ ε by ring]
        have hW_ge1 : (1 : ℝ) ≤ W ^ ε := Real.one_le_rpow hW1 hε.le
        have hsum_eq : ∑ k ∈ Finset.range M, ((2 : ℝ) ^ k) ^ (1 - a) = (M : ℝ) := by
          rw [ha_eq1, sub_self]; simp
        have hJ_le : dyadicJ a W ≤ C_J * W ^ ε := by
          unfold dyadicJ; rw [hsum_eq]
          have h1 : (Real.log 32 + Real.log W) / Real.log 2 ≤ ((Real.log 32 + 1 / ε) / Real.log 2) * W ^ ε := by
            have h32 : 0 ≤ Real.log 32 := Real.log_nonneg (by norm_num)
            rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hlog2]
            have := mul_le_mul_of_nonneg_left hW_ge1 h32
            linarith
          calc 1 + (M : ℝ) ≤ W ^ ε + ((Real.log 32 + 1 / ε) / Real.log 2) * W ^ ε := by linarith
            _ = C_J * W ^ ε := by dsimp only [C_J]; ring
        calc dyadicJ a W / W ≤ (C_J * W ^ ε) / W := div_le_div_of_nonneg_right hJ_le hW_pos.le
          _ = C_J * W ^ (-2 * γ) := by
              rw [mul_div_assoc, show W ^ ε / W = W ^ (-2 * γ) by
                rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hW_pos]; congr 1; dsimp only [ε]; ring]
      · have ha_gt1 : 1 < a := lt_of_le_of_ne ha_lt1 (Ne.symm ha_eq1)
        have hdy := dyadic_sum_rpow_neg (show 1 - a < 0 by linarith)
        set C_J : ℝ := 1 + (1 - (2 : ℝ) ^ (1 - a))⁻¹
        have h2lt : (2 : ℝ) ^ (1 - a) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
        have hC_J : 0 < C_J := by dsimp only [C_J]; have : 0 < (1 - (2 : ℝ) ^ (1 - a))⁻¹ := inv_pos.mpr (by linarith); linarith
        refine ⟨C_J, hC_J, fun {W} hW1 => ?_⟩
        have hW_pos : 0 < W := by linarith
        have hJ_le : dyadicJ a W ≤ C_J := by
          unfold dyadicJ; linarith [hdy (dyadicN W)]
        calc dyadicJ a W / W ≤ C_J / W := div_le_div_of_nonneg_right hJ_le hW_pos.le
          _ = C_J * W ^ (-1 : ℝ) := by rw [div_eq_mul_inv, Real.rpow_neg_one]
          _ ≤ C_J * W ^ (-2 * γ) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hW1 (by linarith)) hC_J.le
  obtain ⟨C_J, hC_J, hJ_bd⟩ := hJ_bound
  -- Step 2: Bound `logFactor p α W ≤ C_L * W ^ (p - γ)`
  set ε_p : ℝ := p - γ
  have hε_p : 0 < ε_p := by dsimp only [ε_p]; linarith
  set C_L : ℝ := 1 + (2 : ℝ) ^ ε_p / ε_p
  have hL_bd : ∀ {W : ℝ}, 1 ≤ W → logFactor p α W ≤ C_L * W ^ ε_p := fun {W} hW1 => by
    have hW_pos : 0 < W := by linarith
    have hW_ge1 : (1 : ℝ) ≤ W ^ ε_p := Real.one_le_rpow hW1 hε_p.le
    unfold logFactor; split_ifs
    · have h1 : Real.log (2 * W) ≤ (2 * W) ^ ε_p / ε_p := log_le_rpow_div hε_p (by positivity)
      rw [Real.mul_rpow (by norm_num) hW_pos.le, mul_div_right_comm] at h1
      calc 1 + Real.log (2 * W) ≤ W ^ ε_p + ((2 : ℝ) ^ ε_p / ε_p) * W ^ ε_p := by linarith
        _ = C_L * W ^ ε_p := by dsimp only [C_L]; ring
    · have : 1 ≤ C_L := by dsimp only [C_L]; linarith [show 0 < (2 : ℝ) ^ ε_p / ε_p by positivity]
      calc (1 : ℝ) ≤ 1 * W ^ ε_p := by linarith
        _ ≤ C_L * W ^ ε_p := mul_le_mul_of_nonneg_right this (by positivity)
  set C : ℝ := max (max (C_J ^ ((1 : ℝ) / 2)) C_J) C_L
  refine ⟨C, by positivity, fun {W} hW1 => ?_⟩
  have hW_pos : 0 < W := by linarith
  have hJ := hJ_bd hW1
  have hJ_nn : 0 ≤ dyadicJ a W / W := div_nonneg (by linarith [dyadicJ_ge_one a W]) hW_pos.le
  refine ⟨?_, ?_, ?_⟩
  · calc (dyadicJ a W / W) ^ ((1 : ℝ) / 2)
        ≤ (C_J * W ^ (-2 * γ)) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow hJ_nn hJ (by norm_num)
      _ = C_J ^ ((1 : ℝ) / 2) * (W ^ (-2 * γ)) ^ ((1 : ℝ) / 2) := Real.mul_rpow hC_J.le (by positivity)
      _ = C_J ^ ((1 : ℝ) / 2) * W ^ (-γ) := by rw [← Real.rpow_mul hW_pos.le]; congr 2; ring
      _ ≤ C * W ^ (-γ) := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) (by positivity)
  · have hE_eq : energyErr d a W = W ^ (d : ℝ) * (dyadicJ a W / W) := by
      unfold energyErr
      rw [show W ^ ((d : ℝ) - 1) = W ^ (d : ℝ) / W by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hW_pos]; congr 1]
      ring
    calc energyErr d a W = W ^ (d : ℝ) * (dyadicJ a W / W) := hE_eq
      _ ≤ W ^ (d : ℝ) * (C_J * W ^ (-2 * γ)) := mul_le_mul_of_nonneg_left hJ (by positivity)
      _ = C_J * W ^ ((d : ℝ) - 2 * γ) := by rw [mul_left_comm, ← Real.rpow_add hW_pos]; congr 2; ring
      _ ≤ C_J * W ^ ((d : ℝ) - γ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hW1 (by linarith)) hC_J.le
      _ ≤ C * W ^ ((d : ℝ) - γ) :=
          mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) (by positivity)
  · calc W ^ ((d : ℝ) - p) * logFactor p α W
        ≤ W ^ ((d : ℝ) - p) * (C_L * W ^ ε_p) := mul_le_mul_of_nonneg_left (hL_bd hW1) (by positivity)
      _ = C_L * (W ^ ((d : ℝ) - p) * W ^ (p - γ)) := by dsimp only [ε_p]; ring
      _ = C_L * W ^ ((d : ℝ) - γ) := by rw [← Real.rpow_add hW_pos]; congr 2; ring
      _ ≤ C * W ^ ((d : ℝ) - γ) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-! ## Section 2: Isometry Transport and Collar-Trimming Clipped Count -/

/-- Weakening the separation constant of a `SmoothCountConfig`. -/
lemma smoothCountConfig_of_le_sep {d N m_ord : ℕ} {s p c_sep c_sep' C_cov C_sc : ℝ} {x : Fin N → S d}
    (hcfg : SmoothCountConfig d N s p m_ord c_sep C_cov C_sc x)
    (hc' : 0 < c_sep') (hle : c_sep' ≤ c_sep) :
    SmoothCountConfig d N s p m_ord c_sep' C_cov C_sc x where
  hN := hcfg.hN
  hmin := hcfg.hmin
  hc_sep := hc'
  hC_cov := hcfg.hC_cov
  hC_sc := hcfg.hC_sc
  hsep := fun i j hij => (mul_le_mul_of_nonneg_right hle (by positivity)).trans (hcfg.hsep i j hij)
  hcov := hcfg.hcov
  hcount := hcfg.hcount

/-- Integral invariance under a sphere isometry `sphereEquivOfIsometry J`. -/
lemma integral_sigma_comp_isometry {d : ℕ} (J : Amb d ≃ₗᵢ[ℝ] Amb d) (g : S d → ℝ) :
    ∫ y : S d, g (sphereEquivOfIsometry J y) ∂(sigma d) = ∫ y : S d, g y ∂(sigma d) := by
  have hmp := measurePreserving_sigma_of_isometry J
  let eJ : S d ≃ᵐ S d :=
    { toEquiv := sphereEquivOfIsometry J
      measurable_toFun := measurable_sphereEquivOfIsometry J
      measurable_invFun := measurable_sphereEquivOfIsometry J.symm }
  exact hmp.integral_comp eJ.measurableEmbedding g

/-- Transport of `ptsEvalOn` under a linear isometry equivalence `J : Amb d ≃ₗᵢ[ℝ] Amb d`. -/
lemma ptsEvalOn_isometry {d N n : ℕ} (J : Amb d ≃ₗᵢ[ℝ] Amb d)
    (pts : Fin n → S d) (E : Set (Amb d)) (f : Amb d → ℝ) :
    ptsEvalOn d N n (fun i => sphereEquivOfIsometry J (pts i)) (J '' E) f =
      ptsEvalOn d N n pts E (f ∘ J) := by
  unfold ptsEvalOn; dsimp only
  set R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  have hmem : ∀ a : Amb d, J a ∈ J '' E ↔ a ∈ E := fun a =>
    ⟨fun ⟨b, hb, hba⟩ => J.injective hba ▸ hb, fun ha => ⟨a, ha, rfl⟩⟩
  have hind : ∀ y : S d, (J '' E).indicator f (R • (sphereEquivOfIsometry J y : Amb d)) =
      E.indicator (f ∘ J) (R • (y : Amb d)) := fun y => by
    change (J '' E).indicator f (R • J (y : Amb d)) = E.indicator (f ∘ J) (R • (y : Amb d))
    rw [← map_smul]
    by_cases hy : R • (y : Amb d) ∈ E
    · rw [Set.indicator_of_mem ((hmem _).mpr hy), Set.indicator_of_mem hy]; rfl
    · rw [Set.indicator_of_notMem (mt (hmem _).mp hy), Set.indicator_of_notMem hy]
  have hsum : (∑ i : Fin n, (J '' E).indicator f (R • (sphereEquivOfIsometry J (pts i) : Amb d))) =
      ∑ i : Fin n, E.indicator (f ∘ J) (R • (pts i : Amb d)) :=
    Finset.sum_congr rfl fun i _ => hind (pts i)
  have hint : ∫ y : S d, (J '' E).indicator f (R • (y : Amb d)) ∂(sigma d) =
      ∫ y : S d, E.indicator (f ∘ J) (R • (y : Amb d)) ∂(sigma d) := by
    rw [← integral_sigma_comp_isometry J (fun y : S d => (J '' E).indicator f (R • (y : Amb d)))]
    exact integral_congr_ae (Eventually.of_forall hind)
  rw [hsum, hint]

/-- Transport of `localEnergy` under a linear isometry equivalence `J : Amb d ≃ₗᵢ[ℝ] Amb d`. -/
lemma localEnergy_isometry {d N n : ℕ} {s : ℝ} (J : Amb d ≃ₗᵢ[ℝ] Amb d)
    (pts : Fin n → S d) (D : Set (Amb d)) :
    localEnergy d N n (fun i => sphereEquivOfIsometry J (pts i)) (J '' D) s =
      localEnergy d N n pts D s := by
  unfold localEnergy ptsDoubleOn; dsimp only
  set R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  have hmem : ∀ a : Amb d, J a ∈ J '' D ↔ a ∈ D := fun a =>
    ⟨fun ⟨b, hb, hba⟩ => J.injective hba ▸ hb, fun ha => ⟨a, ha, rfl⟩⟩
  have hdist : ∀ a b : S d,
      ‖R • (sphereEquivOfIsometry J a : Amb d) - R • (sphereEquivOfIsometry J b : Amb d)‖ =
        ‖R • (a : Amb d) - R • (b : Amb d)‖ := fun a b => by
    change ‖R • J (a : Amb d) - R • J (b : Amb d)‖ = ‖R • (a : Amb d) - R • (b : Amb d)‖
    rw [← map_smul, ← map_smul, ← map_sub, J.norm_map]
  have h1 : (∑ i : Fin n, ∑ j : Fin n,
      if sphereEquivOfIsometry J (pts i) ≠ sphereEquivOfIsometry J (pts j) ∧
         R • (sphereEquivOfIsometry J (pts i) : Amb d) ∈ J '' D ∧
         R • (sphereEquivOfIsometry J (pts j) : Amb d) ∈ J '' D
      then ‖R • (sphereEquivOfIsometry J (pts i) : Amb d) - R • (sphereEquivOfIsometry J (pts j) : Amb d)‖ ^ (-s)
      else 0) =
      ∑ i : Fin n, ∑ j : Fin n,
      if pts i ≠ pts j ∧ R • (pts i : Amb d) ∈ D ∧ R • (pts j : Amb d) ∈ D
      then ‖R • (pts i : Amb d) - R • (pts j : Amb d)‖ ^ (-s) else 0 := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hne : (sphereEquivOfIsometry J (pts i) ≠ sphereEquivOfIsometry J (pts j)) ↔ (pts i ≠ pts j) :=
      (sphereEquivOfIsometry J).injective.ne_iff
    have hm1 : (R • (sphereEquivOfIsometry J (pts i) : Amb d) ∈ J '' D) ↔ (R • (pts i : Amb d) ∈ D) := by
      change R • J (pts i : Amb d) ∈ J '' D ↔ _; rw [← map_smul]; exact hmem _
    have hm2 : (R • (sphereEquivOfIsometry J (pts j) : Amb d) ∈ J '' D) ↔ (R • (pts j : Amb d) ∈ D) := by
      change R • J (pts j : Amb d) ∈ J '' D ↔ _; rw [← map_smul]; exact hmem _
    simp only [hne, hm1, hm2, hdist]
  have hinner : ∀ a : S d,
      (J '' D).indicator (fun x => ∫ y : S d, (J '' D).indicator (fun b => ‖x - b‖ ^ (-s)) (R • (y : Amb d)) ∂(sigma d))
        (R • (sphereEquivOfIsometry J a : Amb d)) =
      D.indicator (fun x => ∫ y : S d, D.indicator (fun b => ‖x - b‖ ^ (-s)) (R • (y : Amb d)) ∂(sigma d))
        (R • (a : Amb d)) := fun a => by
    have hma : (R • (sphereEquivOfIsometry J a : Amb d) ∈ J '' D) ↔ (R • (a : Amb d) ∈ D) := by
      change R • J (a : Amb d) ∈ J '' D ↔ _; rw [← map_smul]; exact hmem _
    by_cases ha : R • (a : Amb d) ∈ D
    · rw [Set.indicator_of_mem (hma.mpr ha), Set.indicator_of_mem ha]
      rw [← integral_sigma_comp_isometry J (fun y : S d =>
        (J '' D).indicator (fun b => ‖R • (sphereEquivOfIsometry J a : Amb d) - b‖ ^ (-s)) (R • (y : Amb d)))]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only
      have hmy : (R • (sphereEquivOfIsometry J y : Amb d) ∈ J '' D) ↔ (R • (y : Amb d) ∈ D) := by
        change R • J (y : Amb d) ∈ J '' D ↔ _; rw [← map_smul]; exact hmem _
      by_cases hy : R • (y : Amb d) ∈ D
      · rw [Set.indicator_of_mem (hmy.mpr hy), Set.indicator_of_mem hy, hdist]
      · rw [Set.indicator_of_notMem (mt hmy.mp hy), Set.indicator_of_notMem hy]
    · rw [Set.indicator_of_notMem (mt hma.mp ha), Set.indicator_of_notMem ha]
  have h2 : (∑ i : Fin n, (J '' D).indicator (fun a => ∫ y : S d,
      (J '' D).indicator (fun b => ‖a - b‖ ^ (-s)) (R • (y : Amb d)) ∂(sigma d))
      (R • (sphereEquivOfIsometry J (pts i) : Amb d))) =
      ∑ i : Fin n, D.indicator (fun a => ∫ y : S d,
        D.indicator (fun b => ‖a - b‖ ^ (-s)) (R • (y : Amb d)) ∂(sigma d)) (R • (pts i : Amb d)) :=
    Finset.sum_congr rfl fun i _ => hinner (pts i)
  have h3 : (∑ j : Fin n, (J '' D).indicator (fun b => ∫ y : S d,
      (J '' D).indicator (fun a => ‖a - b‖ ^ (-s)) (R • (y : Amb d)) ∂(sigma d))
      (R • (sphereEquivOfIsometry J (pts j) : Amb d))) =
      ∑ j : Fin n, D.indicator (fun b => ∫ y : S d,
        D.indicator (fun a => ‖a - b‖ ^ (-s)) (R • (y : Amb d)) ∂(sigma d)) (R • (pts j : Amb d)) := by
    have hsym_l : ∀ x : Amb d, ∫ y : S d, (J '' D).indicator (fun a => ‖a - x‖ ^ (-s)) (R • (y : Amb d)) ∂(sigma d) =
        ∫ y : S d, (J '' D).indicator (fun b => ‖x - b‖ ^ (-s)) (R • (y : Amb d)) ∂(sigma d) := fun x =>
      integral_congr_ae (Eventually.of_forall fun y => by
        dsimp only
        by_cases hy : R • (y : Amb d) ∈ J '' D
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, norm_sub_rev]
        · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy])
    have hsym_r : ∀ x : Amb d, ∫ y : S d, D.indicator (fun a => ‖a - x‖ ^ (-s)) (R • (y : Amb d)) ∂(sigma d) =
        ∫ y : S d, D.indicator (fun b => ‖x - b‖ ^ (-s)) (R • (y : Amb d)) ∂(sigma d) := fun x =>
      integral_congr_ae (Eventually.of_forall fun y => by
        dsimp only
        by_cases hy : R • (y : Amb d) ∈ D
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, norm_sub_rev]
        · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy])
    simp_rw [hsym_l, hsym_r]; exact h2
  have h4 : ∫ y₁ : S d, ∫ y₂ : S d, (J '' D).indicator (fun a =>
      (J '' D).indicator (fun b => ‖a - b‖ ^ (-s)) (R • (y₂ : Amb d))) (R • (y₁ : Amb d)) ∂(sigma d) ∂(sigma d) =
      ∫ y₁ : S d, ∫ y₂ : S d, D.indicator (fun a =>
        D.indicator (fun b => ‖a - b‖ ^ (-s)) (R • (y₂ : Amb d))) (R • (y₁ : Amb d)) ∂(sigma d) ∂(sigma d) := by
    rw [← integral_sigma_comp_isometry J (fun y₁ : S d => ∫ y₂ : S d, (J '' D).indicator (fun a =>
      (J '' D).indicator (fun b => ‖a - b‖ ^ (-s)) (R • (y₂ : Amb d))) (R • (y₁ : Amb d)) ∂(sigma d))]
    refine integral_congr_ae (Eventually.of_forall fun y₁ => ?_)
    dsimp only
    have hinner' := hinner y₁
    have hpull : ∀ (S0 : Set (Amb d)) (x : Amb d),
        ∫ y₂ : S d, S0.indicator (fun a => S0.indicator (fun b => ‖a - b‖ ^ (-s)) (R • (y₂ : Amb d))) x ∂(sigma d) =
        S0.indicator (fun a => ∫ y₂ : S d, S0.indicator (fun b => ‖a - b‖ ^ (-s)) (R • (y₂ : Amb d)) ∂(sigma d)) x :=
      fun S0 x => by
        by_cases hx : x ∈ S0
        · simp only [Set.indicator_of_mem hx]
        · simp only [Set.indicator_of_notMem hx, integral_zero]
    rw [hpull (J '' D), hpull D]; exact hinner'
  rw [h1, h2, h3, h4]

/-- Frame-transport isometry sending `(z, U)` to `(z', U')` intertwines `eaChart` and `eaBall`. -/
lemma frameIso_trans_eaChart {d : ℕ}
    {z z' : Amb d} (hz : ‖z‖ = 1) (hz' : ‖z'‖ = 1)
    {U U' : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0) (hUz' : ∀ u, ⟪U' u, z'⟫_ℝ = 0)
    (R W : ℝ) :
    let J : Amb d ≃ₗᵢ[ℝ] Amb d :=
      (Part4aEqualAreaAndDiv.frameIso d z hz U hUz).symm.trans (Part4aEqualAreaAndDiv.frameIso d z' hz' U' hUz')
    (∀ u : Ed d, J (Part4aEqualAreaAndDiv.eaChart d z U R u) = Part4aEqualAreaAndDiv.eaChart d z' U' R u) ∧
    J '' eaBall d z U R W = eaBall d z' U' R W := by
  intro J
  have hJz : J z = z' := by
    dsimp only [J]
    rw [LinearIsometryEquiv.trans_apply,
      show (Part4aEqualAreaAndDiv.frameIso d z hz U hUz).symm z = Part4aEqualAreaAndDiv.z0 d from
        (Part4aEqualAreaAndDiv.frameIso d z hz U hUz).symm_apply_eq.mpr
          (Part4aEqualAreaAndDiv.frameIso_apply_z0 d z hz U hUz).symm,
      Part4aEqualAreaAndDiv.frameIso_apply_z0 d z' hz' U' hUz']
  have hJU : ∀ u : Ed d, J (U u) = U' u := fun u => by
    dsimp only [J]
    rw [LinearIsometryEquiv.trans_apply,
      show (Part4aEqualAreaAndDiv.frameIso d z hz U hUz).symm (U u) = Part4aEqualAreaAndDiv.U0 d u from
        (Part4aEqualAreaAndDiv.frameIso d z hz U hUz).symm_apply_eq.mpr
          (Part4aEqualAreaAndDiv.frameIso_apply_U0 d z hz U hUz u).symm,
      Part4aEqualAreaAndDiv.frameIso_apply_U0 d z' hz' U' hUz' u]
  have hch : ∀ u : Ed d, J (Part4aEqualAreaAndDiv.eaChart d z U R u) = Part4aEqualAreaAndDiv.eaChart d z' U' R u := by
    intro u; unfold Part4aEqualAreaAndDiv.eaChart
    rw [map_add, map_smul, map_smul, hJz, hJU]
  refine ⟨hch, ?_⟩
  unfold eaBall; rw [← Set.image_comp]; exact Set.image_congr fun u _ => hch u

/-- Filtering an injective configuration `pts` to the points inside `D` preserves `ptsEvalOn` and `localEnergy`. -/
lemma restrict_pts_to_set {d N n : ℕ} {pts : Fin n → S d} {D : Set (Amb d)}
    (hinj : Function.Injective pts) (s : ℝ) :
    let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
    let I_D : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => R • (pts i : Amb d) ∈ D)
    let pts_D : Fin I_D.card → S d := fun k => pts (I_D.equivFin.symm k).1
    Function.Injective pts_D ∧
    (∀ k : Fin I_D.card, R • (pts_D k : Amb d) ∈ D) ∧
    (∀ f : Amb d → ℝ, ptsEvalOn d N I_D.card pts_D D f = ptsEvalOn d N n pts D f) ∧
    localEnergy d N I_D.card pts_D D s = localEnergy d N n pts D s := by
  intro R I_D pts_D
  have hinjD : Function.Injective pts_D := fun k₁ k₂ h =>
    I_D.equivFin.symm.injective (Subtype.ext (hinj h))
  have hmemD : ∀ k : Fin I_D.card, R • (pts_D k : Amb d) ∈ D := fun k =>
    (Finset.mem_filter.mp (I_D.equivFin.symm k).2).2
  have hsum1 : ∀ g : S d → ℝ,
      (∑ k : Fin I_D.card, D.indicator (fun a => g (pts_D k)) (R • (pts_D k : Amb d))) =
      ∑ i : Fin n, D.indicator (fun a => g (pts i)) (R • (pts i : Amb d)) := fun g => by
    have hrhs : (∑ i : Fin n, D.indicator (fun _ => g (pts i)) (R • (pts i : Amb d))) =
        ∑ i ∈ I_D, g (pts i) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : R • (pts i : Amb d) ∈ D <;> simp [hi]
    have hlhs : (∑ k : Fin I_D.card, D.indicator (fun _ => g (pts_D k)) (R • (pts_D k : Amb d))) =
        ∑ k : Fin I_D.card, g (pts_D k) :=
      Finset.sum_congr rfl fun k _ => Set.indicator_of_mem (hmemD k) _
    rw [hlhs, hrhs, ← Finset.sum_coe_sort I_D]
    exact (Fintype.sum_equiv I_D.equivFin (fun i : I_D => g (pts i.1)) (fun k => g (pts_D k))
      fun i => by simp [pts_D]).symm
  have heval : ∀ f : Amb d → ℝ, ptsEvalOn d N I_D.card pts_D D f = ptsEvalOn d N n pts D f := fun f => by
    unfold ptsEvalOn; dsimp only; congr 1
    have h1 : (∑ k : Fin I_D.card, D.indicator f (R • (pts_D k : Amb d))) =
        ∑ k : Fin I_D.card, D.indicator (fun _ => f (R • (pts_D k : Amb d))) (R • (pts_D k : Amb d)) :=
      Finset.sum_congr rfl fun k _ => by rw [Set.indicator_of_mem (hmemD k), Set.indicator_of_mem (hmemD k)]
    have h2 : (∑ i : Fin n, D.indicator f (R • (pts i : Amb d))) =
        ∑ i : Fin n, D.indicator (fun _ => f (R • (pts i : Amb d))) (R • (pts i : Amb d)) :=
      Finset.sum_congr rfl fun i _ => by by_cases hi : R • (pts i : Amb d) ∈ D <;> simp [hi]
    rw [h1, h2]; exact hsum1 (fun a => f (R • (a : Amb d)))
  have henergy : localEnergy d N I_D.card pts_D D s = localEnergy d N n pts D s := by
    unfold localEnergy ptsDoubleOn; dsimp only
    have h1 : (∑ k₁ : Fin I_D.card, ∑ k₂ : Fin I_D.card,
        if pts_D k₁ ≠ pts_D k₂ ∧ R • (pts_D k₁ : Amb d) ∈ D ∧ R • (pts_D k₂ : Amb d) ∈ D
        then ‖R • (pts_D k₁ : Amb d) - R • (pts_D k₂ : Amb d)‖ ^ (-s) else 0) =
        ∑ i : Fin n, ∑ j : Fin n,
        if pts i ≠ pts j ∧ R • (pts i : Amb d) ∈ D ∧ R • (pts j : Amb d) ∈ D
        then ‖R • (pts i : Amb d) - R • (pts j : Amb d)‖ ^ (-s) else 0 := by
      have hr : (∑ i : Fin n, ∑ j : Fin n,
          if pts i ≠ pts j ∧ R • (pts i : Amb d) ∈ D ∧ R • (pts j : Amb d) ∈ D
          then ‖R • (pts i : Amb d) - R • (pts j : Amb d)‖ ^ (-s) else 0) =
          ∑ i ∈ I_D, ∑ j ∈ I_D,
          if pts i ≠ pts j then ‖R • (pts i : Amb d) - R • (pts j : Amb d)‖ ^ (-s) else 0 := by
        dsimp only [I_D]; rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : R • (pts i : Amb d) ∈ D
        · simp only [hi, ite_true]; rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : R • (pts j : Amb d) ∈ D <;> simp [hj]
        · simp only [hi, ite_false]; refine Finset.sum_eq_zero fun j _ => ?_; simp
      have hl : (∑ k₁ : Fin I_D.card, ∑ k₂ : Fin I_D.card,
          if pts_D k₁ ≠ pts_D k₂ ∧ R • (pts_D k₁ : Amb d) ∈ D ∧ R • (pts_D k₂ : Amb d) ∈ D
          then ‖R • (pts_D k₁ : Amb d) - R • (pts_D k₂ : Amb d)‖ ^ (-s) else 0) =
          ∑ k₁ : Fin I_D.card, ∑ k₂ : Fin I_D.card,
          if pts_D k₁ ≠ pts_D k₂ then ‖R • (pts_D k₁ : Amb d) - R • (pts_D k₂ : Amb d)‖ ^ (-s) else 0 :=
        Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => by
          simp only [hmemD k₁, hmemD k₂, and_true]
      rw [hl, hr, ← Finset.sum_coe_sort I_D]
      refine (Fintype.sum_equiv I_D.equivFin _ _ fun i => ?_).symm
      rw [← Finset.sum_coe_sort I_D]
      exact Fintype.sum_equiv I_D.equivFin _ _ fun j => by simp [pts_D]
    have h2 : (∑ k : Fin I_D.card, D.indicator (fun a => ∫ y : S d, D.indicator (fun b => ‖a - b‖ ^ (-s))
          (R • (y : Amb d)) ∂(sigma d)) (R • (pts_D k : Amb d))) =
        ∑ i : Fin n, D.indicator (fun a => ∫ y : S d, D.indicator (fun b => ‖a - b‖ ^ (-s))
          (R • (y : Amb d)) ∂(sigma d)) (R • (pts i : Amb d)) := by
      have := heval (fun a => ∫ y : S d, D.indicator (fun b => ‖a - b‖ ^ (-s)) (R • (y : Amb d)) ∂(sigma d))
      unfold ptsEvalOn at this; dsimp only at this; linarith
    have h3 : (∑ k : Fin I_D.card, D.indicator (fun b => ∫ y : S d, D.indicator (fun a => ‖a - b‖ ^ (-s))
          (R • (y : Amb d)) ∂(sigma d)) (R • (pts_D k : Amb d))) =
        ∑ i : Fin n, D.indicator (fun b => ∫ y : S d, D.indicator (fun a => ‖a - b‖ ^ (-s))
          (R • (y : Amb d)) ∂(sigma d)) (R • (pts i : Amb d)) := by
      have := heval (fun b => ∫ y : S d, D.indicator (fun a => ‖a - b‖ ^ (-s)) (R • (y : Amb d)) ∂(sigma d))
      unfold ptsEvalOn at this; dsimp only at this; linarith
    rw [h1, h2, h3]
  exact ⟨hinjD, hmemD, heval, henergy⟩

/-- Deleting a collar subset `S_drop` from an injective `c_sep`-separated configuration inside `D ⊆ eaBall`
preserves `HasClippedCount` (with an additive constant depending only on `d, c_sep, K, K_col`). -/
lemma hasClippedCount_trim_collar {d : ℕ} (hd : 2 ≤ d) {p c_sep K_col : ℝ}
    (hp_lt1 : p < 1) (hc_sep : 0 < c_sep) (hK_col : 0 ≤ K_col) (m K : ℕ) :
    ∃ C_drop : ℝ, 0 < C_drop ∧
      ∀ {N n₁ n₂ : ℕ} (_ : 2 ≤ N) {pts₁ : Fin n₁ → S d} {pts₂ : Fin n₂ → S d}
        {C₁ : ℝ} {D : Set (Amb d)}
        {z : Amb d} (_ : ‖z‖ = 1) {U : Ed d →ₗᵢ[ℝ] Amb d} (_ : ∀ u, ⟪U u, z⟫_ℝ = 0)
        {W : ℝ} (_ : 1 ≤ W)
        (_ : W ≤ (Part4aEqualAreaAndDiv.c_ea' d / 32) * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
        (A : Fin K → (Ed d ≃L[ℝ] Ed d))
        (_ : ∀ k : Fin K, |LinearMap.det (A k).toLinearMap| = 1)
        (_ : ∀ k : Fin K, ∀ u : Ed d, (1 / 2) * ‖u‖ ≤ ‖A k u‖ ∧ ‖A k u‖ ≤ 2 * ‖u‖)
        (S_drop : Finset (Fin n₁)),
        let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
        D ⊆ eaBall d z U R W →
        HasClippedCount d N n₁ pts₁ p m C₁ D →
        (∀ i : Fin n₁, R • (pts₁ i : Amb d) ∈ D) →
        (∀ i j : Fin n₁, i ≠ j → c_sep ≤ ‖R • (pts₁ i : Amb d) - R • (pts₁ j : Amb d)‖) →
        (∀ i ∈ S_drop, ‖Part4aEqualAreaAndDiv.eaChartInv d z U R (R • (pts₁ i : Amb d))‖ ≤ W ∧
          ∃ q : Fin (K + 1),
            |‖extEllipsoids A q (Part4aEqualAreaAndDiv.eaChartInv d z U R (R • (pts₁ i : Amb d)))‖ ^ 2 - W ^ 2| ≤
              K_col * W) →
        (∃ e : {i : Fin n₁ // i ∉ S_drop} ≃ Fin n₂, ∀ i, pts₂ (e i) = pts₁ i.1) →
        (S_drop.card : ℝ) ≤ C_drop * W ^ ((d : ℝ) - 1) ∧
        HasClippedCount d N n₂ pts₂ p m (C₁ + C_drop) D := by
  obtain ⟨C_ell, hC_ell, hell⟩ := ellipsoid_shell_packing_le hd
  set r0 : ℝ := min (c_sep / 2) 1
  have hr0_pos : 0 < r0 := lt_min (by positivity) one_pos
  have hr0_le1 : r0 ≤ 1 := min_le_right _ _
  set C_drop : ℝ := ((K + 1 : ℕ) : ℝ) * C_ell * (1 + K_col / r0) * (4 / r0) ^ (d - 1)
  have hC_drop_pos : 0 < C_drop := by positivity
  refine ⟨C_drop, hC_drop_pos,
    fun {N n₁ n₂} hN {pts₁ pts₂ C₁ D} {z} hz {U} hUz {W} hW1 hWR A hAdet hAbil S_drop => ?_⟩
  intro R hD_sub hE₁ hmem₁ hsep₁ hS_col ⟨e_bij, he_eq⟩
  have hR_pos : 0 < R := scaleR_pos hN
  have hW_pos : 0 < W := by linarith
  have hc'_pos : 0 < Part4aEqualAreaAndDiv.c_ea' d := Part4aEqualAreaAndDiv.c_ea'_pos d hd
  have hc'_le_cea : Part4aEqualAreaAndDiv.c_ea' d ≤ Part4aEqualAreaAndDiv.c_ea d := by
    unfold Part4aEqualAreaAndDiv.c_ea'; linarith [Part4aEqualAreaAndDiv.c_ea_pos d hd]
  have hW_le_cea : W ≤ Part4aEqualAreaAndDiv.c_ea d * R :=
    hWR.trans (mul_le_mul_of_nonneg_right (by linarith) hR_pos.le)
  have hAext_det := extEllipsoids_det_one hAdet
  have hAext_bil := extEllipsoids_bilip hAbil
  let uOf : Fin n₁ → Ed d := fun i => Part4aEqualAreaAndDiv.eaChartInv d z U R (R • (pts₁ i : Amb d))
  have hI_u : ∀ i : Fin n₁, uOf i ∈ Metric.closedBall (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) ∧
      Part4aEqualAreaAndDiv.eaChart d z U R (uOf i) = R • (pts₁ i : Amb d) ∧ ‖uOf i‖ ≤ W := by
    intro i
    obtain ⟨u, hu, hu_eq⟩ := hD_sub (hmem₁ i)
    have huW : ‖u‖ ≤ W := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
    have hcb : u ∈ Metric.closedBall (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) := by
      simp only [Metric.mem_closedBall, dist_zero_right]; linarith
    have hinv : uOf i = u := by
      dsimp only [uOf]; rw [← hu_eq]; exact Part4aEqualAreaAndDiv.eaChartInv_eaChart d hd z hUz hR_pos hcb
    exact ⟨hinv ▸ hcb, hinv ▸ hu_eq, hinv ▸ huW⟩
  have hinj_u : Function.Injective uOf := fun i j hij => by
    by_contra hne
    have hsep := hsep₁ i j hne
    have heq : R • (pts₁ i : Amb d) = R • (pts₁ j : Amb d) := by
      rw [← (hI_u i).2.1, ← (hI_u j).2.1, hij]
    rw [heq, sub_self, norm_zero] at hsep; linarith
  have husep : ∀ i j : Fin n₁, i ≠ j → r0 ≤ ‖uOf i - uOf j‖ := fun i j hij => by
    have hbil := (Part4aEqualAreaAndDiv.eaChart_bilipschitz d hd hz hUz hR_pos (hI_u i).1 (hI_u j).1).2
    rw [(hI_u i).2.1, (hI_u j).2.1] at hbil
    have hsep := hsep₁ i j hij
    have : r0 ≤ c_sep / 2 := min_le_left _ _
    linarith
  -- General cardinality bound for any subset `S_sub ⊆ S_drop` contained in an `Ed`-ball of radius `t_ed` (`1 ≤ t_ed`)
  have hcard_ball : ∀ (S_sub : Finset (Fin n₁)) (u0 : Ed d) (t_ed : ℝ),
      S_sub ⊆ S_drop → 1 ≤ t_ed → (∀ i ∈ S_sub, ‖uOf i - u0‖ ≤ t_ed) →
      (S_sub.card : ℝ) ≤ ((K + 1 : ℕ) : ℝ) * C_ell * (1 + K_col / r0) * (t_ed / r0) ^ (d - 1) := by
    intro S_sub u0 t_ed hsub ht1 hrad
    have hcov : S_sub ⊆ Finset.univ.biUnion (fun q : Fin (K + 1) =>
        S_sub.filter (fun i => |‖extEllipsoids A q (uOf i)‖ ^ 2 - W ^ 2| ≤ K_col * W)) := by
      intro i hi; obtain ⟨q, hq⟩ := (hS_col i (hsub hi)).2
      exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q, Finset.mem_filter.mpr ⟨hi, hq⟩⟩
    have hle : (S_sub.card : ℝ) ≤ ∑ q : Fin (K + 1),
        ((S_sub.filter (fun i => |‖extEllipsoids A q (uOf i)‖ ^ 2 - W ^ 2| ≤ K_col * W)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    refine hle.trans ?_
    have hq_bd : ∀ q : Fin (K + 1),
        ((S_sub.filter (fun i => |‖extEllipsoids A q (uOf i)‖ ^ 2 - W ^ 2| ≤ K_col * W)).card : ℝ) ≤
          C_ell * (1 + K_col / r0) * (t_ed / r0) ^ (d - 1) := by
      intro q
      set Iq := S_sub.filter (fun i => |‖extEllipsoids A q (uOf i)‖ ^ 2 - W ^ 2| ≤ K_col * W)
      set Fq : Finset (Ed d) := Iq.image uOf
      have hceq : Iq.card = Fq.card := (Finset.card_image_of_injOn hinj_u.injOn).symm
      rw [hceq]
      refine hell (extEllipsoids A q) (hAext_det q) (hAext_bil q) u0 W t_ed r0 (K_col / r0) Fq
        hW_pos (by linarith) hr0_pos (by linarith) (by positivity) ?_ ?_
      · intro u hu; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
        have hi' := Finset.mem_filter.mp hi
        have hcan : (K_col / r0) * W * r0 = K_col * W := by field_simp [hr0_pos.ne']
        exact ⟨hrad i hi'.1, by rw [hcan]; exact hi'.2⟩
      · intro u hu v hv huv
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
        exact husep i j (fun h => huv (congr_arg uOf h))
    calc ∑ q : Fin (K + 1),
          ((S_sub.filter (fun i => |‖extEllipsoids A q (uOf i)‖ ^ 2 - W ^ 2| ≤ K_col * W)).card : ℝ)
        ≤ ∑ _q : Fin (K + 1), (C_ell * (1 + K_col / r0) * (t_ed / r0) ^ (d - 1)) :=
          Finset.sum_le_sum fun q _ => hq_bd q
      _ = ((K + 1 : ℕ) : ℝ) * C_ell * (1 + K_col / r0) * (t_ed / r0) ^ (d - 1) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hhd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  refine ⟨?_, ⟨hE₁.1, by linarith [hE₁.2.1, hC_drop_pos], fun x₀ t B ψ hx₀ ht1 ht3R hB hψ_cd hψ_supp hψ_bd => ?_⟩⟩
  · have h1 := hcard_ball S_drop 0 W subset_rfl hW1 (fun i _ => by rw [sub_zero]; exact (hI_u i).2.2)
    refine h1.trans ?_
    have hW_div : (W / r0) ^ (d - 1) ≤ (4 / r0) ^ (d - 1) * W ^ ((d : ℝ) - 1) := by
      have hdiv : W / r0 = (1 / r0) * W := by ring
      rw [hdiv, mul_pow, ← Real.rpow_natCast W (d - 1), hhd1]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (by norm_num) hr0_pos.le) _) (by positivity)
    calc ((K + 1 : ℕ) : ℝ) * C_ell * (1 + K_col / r0) * (W / r0) ^ (d - 1)
        ≤ ((K + 1 : ℕ) : ℝ) * C_ell * (1 + K_col / r0) * ((4 / r0) ^ (d - 1) * W ^ ((d : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left hW_div (by positivity)
      _ = C_drop * W ^ ((d : ℝ) - 1) := by dsimp only [C_drop]; ring
  · -- Difference `ptsEvalOn pts₂ D ψ - ptsEvalOn pts₁ D ψ = - ∑ i ∈ S_drop, ψ (R • pts₁ i)`
    have hdiff : ptsEvalOn d N n₂ pts₂ D ψ - ptsEvalOn d N n₁ pts₁ D ψ =
        - ∑ i ∈ S_drop, ψ (R • (pts₁ i : Amb d)) := by
      unfold ptsEvalOn; dsimp only
      have hsum2 : (∑ j : Fin n₂, D.indicator ψ (R • (pts₂ j : Amb d))) =
          ∑ i : Fin n₁, if i ∉ S_drop then ψ (R • (pts₁ i : Amb d)) else 0 := by
        have h1 : (∑ j : Fin n₂, D.indicator ψ (R • (pts₂ j : Amb d))) =
            ∑ i : {i : Fin n₁ // i ∉ S_drop}, ψ (R • (pts₁ i.1 : Amb d)) := by
          refine (Fintype.sum_equiv e_bij.symm _ _ fun j => ?_)
          have hj : pts₂ j = pts₁ (e_bij.symm j).1 := by
            have := he_eq (e_bij.symm j); rwa [Equiv.apply_symm_apply] at this
          rw [hj, Set.indicator_of_mem (hmem₁ _)]
        rw [h1, ← Finset.sum_filter]
        exact Finset.sum_bij (fun (a : {i : Fin n₁ // i ∉ S_drop}) _ => a.1)
          (fun a _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun b hb => ⟨⟨b, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      have hsum1 : (∑ i : Fin n₁, D.indicator ψ (R • (pts₁ i : Amb d))) =
          (∑ i : Fin n₁, if i ∉ S_drop then ψ (R • (pts₁ i : Amb d)) else 0) +
          ∑ i ∈ S_drop, ψ (R • (pts₁ i : Amb d)) := by
        have hl : (∑ i : Fin n₁, D.indicator ψ (R • (pts₁ i : Amb d))) =
            ∑ i : Fin n₁, ψ (R • (pts₁ i : Amb d)) :=
          Finset.sum_congr rfl fun i _ => Set.indicator_of_mem (hmem₁ i) _
        rw [hl, ← Finset.sum_filter, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∉ S_drop)]
        congr 1; refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext i; simp
      rw [hsum2, hsum1]; ring
    set S_act : Finset (Fin n₁) := S_drop.filter (fun i => ‖R • (pts₁ i : Amb d) - x₀‖ ≤ t)
    have hact_eq : (∑ i ∈ S_drop, ψ (R • (pts₁ i : Amb d))) = ∑ i ∈ S_act, ψ (R • (pts₁ i : Amb d)) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : ‖R • (pts₁ i : Amb d) - x₀‖ ≤ t
      · simp only [hi, ite_true]
      · simp only [hi, ite_false]; push Not at hi; exact hψ_supp _ hi
    have hact_card : (S_act.card : ℝ) ≤ C_drop * t ^ ((d : ℝ) - 1) := by
      by_cases hne : S_act.Nonempty
      · obtain ⟨i0, hi0⟩ := hne
        have hi0_t : ‖R • (pts₁ i0 : Amb d) - x₀‖ ≤ t := (Finset.mem_filter.mp hi0).2
        have hrad : ∀ i ∈ S_act, ‖uOf i - uOf i0‖ ≤ 4 * t := fun i hi => by
          have hi_t : ‖R • (pts₁ i : Amb d) - x₀‖ ≤ t := (Finset.mem_filter.mp hi).2
          have hdist : ‖R • (pts₁ i : Amb d) - R • (pts₁ i0 : Amb d)‖ ≤ 2 * t := by
            have htri := norm_sub_le (R • (pts₁ i : Amb d) - x₀) (R • (pts₁ i0 : Amb d) - x₀)
            have hsub : R • (pts₁ i : Amb d) - x₀ - (R • (pts₁ i0 : Amb d) - x₀) =
                R • (pts₁ i : Amb d) - R • (pts₁ i0 : Amb d) := by abel
            rw [hsub] at htri; linarith
          have hbil := (Part4aEqualAreaAndDiv.eaChart_bilipschitz d hd hz hUz hR_pos (hI_u i).1 (hI_u i0).1).1
          rw [(hI_u i).2.1, (hI_u i0).2.1] at hbil; linarith
        have h1 := hcard_ball S_act (uOf i0) (4 * t) (Finset.filter_subset _ _) (by linarith) hrad
        refine h1.trans_eq ?_
        have hdiv : (4 * t) / r0 = (4 / r0) * t := by ring
        rw [hdiv, mul_pow, ← Real.rpow_natCast t (d - 1), hhd1]; dsimp only [C_drop]; ring
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
        have ht_pos : 0 < t := by linarith
        positivity
    have hsum_bd : |∑ i ∈ S_drop, ψ (R • (pts₁ i : Amb d))| ≤ C_drop * B * t ^ ((d : ℝ) - p) := by
      rw [hact_eq]
      have hpsi0 : ∀ i ∈ S_act, |ψ (R • (pts₁ i : Amb d))| ≤ B := fun i _ => by
        have := hψ_bd 0 (Nat.zero_le m) (R • (pts₁ i : Amb d))
        simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using this
      have ht_pow : t ^ ((d : ℝ) - 1) ≤ t ^ ((d : ℝ) - p) :=
        Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
      calc |∑ i ∈ S_act, ψ (R • (pts₁ i : Amb d))|
          ≤ ∑ i ∈ S_act, |ψ (R • (pts₁ i : Amb d))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ S_act, B := Finset.sum_le_sum hpsi0
        _ = (S_act.card : ℝ) * B := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (C_drop * t ^ ((d : ℝ) - 1)) * B := mul_le_mul_of_nonneg_right hact_card hB
        _ ≤ (C_drop * t ^ ((d : ℝ) - p)) * B :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_pow (by positivity)) hB
        _ = C_drop * B * t ^ ((d : ℝ) - p) := by ring
    have horig := hE₁.2.2 x₀ t B ψ hx₀ ht1 ht3R hB hψ_cd hψ_supp hψ_bd
    have hrew : ptsEvalOn d N n₂ pts₂ D ψ =
        ptsEvalOn d N n₁ pts₁ D ψ + (ptsEvalOn d N n₂ pts₂ D ψ - ptsEvalOn d N n₁ pts₁ D ψ) := by ring
    rw [hrew, hdiff]
    calc |ptsEvalOn d N n₁ pts₁ D ψ + -∑ i ∈ S_drop, ψ (R • (pts₁ i : Amb d))|
        ≤ |ptsEvalOn d N n₁ pts₁ D ψ| + |-∑ i ∈ S_drop, ψ (R • (pts₁ i : Amb d))| := abs_add_le _ _
      _ = |ptsEvalOn d N n₁ pts₁ D ψ| + |∑ i ∈ S_drop, ψ (R • (pts₁ i : Amb d))| := by rw [abs_neg]
      _ ≤ C₁ * B * t ^ ((d : ℝ) - p) + C_drop * B * t ^ ((d : ℝ) - p) := by linarith
      _ = (C₁ + C_drop) * B * t ^ ((d : ℝ) - p) := by ring

/-! ## Section 3: Section S6 — Pure-Trace Ball Energy Bound and Uniformity -/

/-- `(S6)` Ball energy magnitude bound: `|E_D| ≤ C * W ^ d`. -/
theorem ball_energy_bound {d : ℕ} (hd : 2 ≤ d) {s p : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ))
    (hp_lo : (d : ℝ) - s ≤ p) (hp_hi : p < 1)
    (m_ord : ℕ) {c_sep C_cov C_sc : ℝ} (hc_sep : 0 < c_sep) (hC_sc : 0 < C_sc) :
    ∃ C_eb : ℝ, 0 < C_eb ∧
      ∀ {N : ℕ} {x : Fin N → S d}
        (_ : SmoothCountConfig d N s p m_ord c_sep C_cov C_sc x)
        {z : Amb d} (_ : ‖z‖ = 1) {U : Ed d →ₗᵢ[ℝ] Amb d} (_ : ∀ u, ⟪U u, z⟫_ℝ = 0)
        {W : ℝ} (_ : 1 ≤ W)
        (_ : W ≤ (Part4aEqualAreaAndDiv.c_ea' d / 32) * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))),
        let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
        |localEnergy d N N x (eaBall d z U R W) s| ≤ C_eb * W ^ d := by
  obtain ⟨C_cc, hC_cc, hcc⟩ := clipped_count_eaBall hd (s := s) hp_hi m_ord hc_sep (C_cov := C_cov) hC_sc
  obtain ⟨C_bb, hC_bb, hbb⟩ := ptsDoubleOn_riesz_ball_bound hd hs_gt hsd hp_lo hc_sep m_ord
  refine ⟨C_bb * (C_cc * C_cc + 1), by positivity, fun {N x} hcfg {z} hz {U} hUz {W} hW1 hWR => ?_⟩
  intro R
  have hccD := hcc hcfg hz hUz hW1 hWR
  have hsep : ∀ i j : Fin N, i ≠ j → R • (x i : Amb d) ∈ eaBall d z U R W →
      R • (x j : Amb d) ∈ eaBall d z U R W → c_sep ≤ ‖R • (x i : Amb d) - R • (x j : Amb d)‖ :=
    fun i j hij _ _ => sep_rescaled hcfg hij
  have hsep12 : ∀ i j : Fin N, x i ≠ x j → R • (x i : Amb d) ∈ eaBall d z U R W →
      R • (x j : Amb d) ∈ eaBall d z U R W → c_sep ≤ ‖R • (x i : Amb d) - R • (x j : Amb d)‖ :=
    fun i j hne _ _ => sep_rescaled hcfg (fun h => hne (by rw [h]))
  exact hbb hcfg.hN hz hUz hW1 hWR subset_rfl subset_rfl hsep hsep hsep12 hccD hccD

/-- One-sided `(S6)` comparison between two equal-area balls of the same radius `W`. -/
private lemma ball_energy_le_other {d : ℕ} (hd : 2 ≤ d) {s p : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ))
    (hp_lo : (d : ℝ) - s ≤ p) (hp_hi : p < 1)
    (m_ord : ℕ) (hm_ord : 1 ≤ m_ord)
    {c_sep C_cov C_sc : ℝ} (hc_sep : 0 < c_sep) (hC_sc : 0 < C_sc) :
    ∃ C_u : ℝ, 0 < C_u ∧
      ∀ {N : ℕ} {x : Fin N → S d}
        (_ : SmoothCountConfig d N s p m_ord c_sep C_cov C_sc x)
        {z z' : Amb d} (_ : ‖z‖ = 1) (_ : ‖z'‖ = 1)
        {U U' : Ed d →ₗᵢ[ℝ] Amb d} (_ : ∀ u, ⟪U u, z⟫_ℝ = 0) (_ : ∀ u, ⟪U' u, z'⟫_ℝ = 0)
        {W : ℝ} (_ : 1 ≤ W)
        (_ : W ≤ (Part4aEqualAreaAndDiv.c_ea' d / 32) * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))),
        let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
        let α : ℝ := (d : ℝ) - s
        let a_exp : ℝ := 2 * p - α
        localEnergy d N N x (eaBall d z' U' R W) s ≤
          localEnergy d N N x (eaBall d z U R W) s +
            C_u * (energyErr d a_exp W + W ^ ((d : ℝ) - p) * logFactor p α W) := by
  obtain ⟨C_cc, hC_cc, hcc⟩ := clipped_count_eaBall hd (s := s) hp_hi m_ord hc_sep (C_cov := C_cov) hC_sc
  obtain ⟨C_drop, hC_drop, hdrop⟩ := hasClippedCount_trim_collar hd hp_hi hc_sep (by positivity : 0 ≤ 4 * c_sep) m_ord 0
  obtain ⟨C_trim, hC_trim, htrim⟩ := trim_energy_change_bound hd hs_gt hsd hp_lo hc_sep (by positivity : 0 ≤ 4 * c_sep) m_ord 0
  obtain ⟨C_cmp, hC_cmp, hcmp⟩ := competitor_energy_comparison hd hs_gt hsd hp_lo hp_hi m_ord hm_ord hc_sep hC_sc
  obtain ⟨C_rad, hC_rad, hrad⟩ := radial_cutoff_iteratedFDeriv_bound (E := Amb d) m_ord
  have hC_rad_pos : 0 < C_rad := by linarith
  set C_cnt : ℝ := C_cc * (C_rad * (2 ^ m_ord : ℝ)) * (4 : ℝ) ^ ((d : ℝ) - p)
  set C_r : ℝ := C_drop + 2 * C_cnt
  set C_u : ℝ := C_trim * (C_cc + 1) * C_drop + C_cmp * ((C_cc + C_drop) + 1) * (1 + C_r + C_r ^ 2)
  refine ⟨C_u, by positivity, fun {N x} hcfg {z z'} hz hz' {U U'} hUz hUz' {W} hW1 hWR => ?_⟩
  intro R α a_exp
  have hR_pos : 0 < R := scaleR_pos hcfg.hN
  have hW_pos : 0 < W := by linarith
  have hc'_pos : 0 < Part4aEqualAreaAndDiv.c_ea' d := Part4aEqualAreaAndDiv.c_ea'_pos d hd
  have hc'_le_cea : Part4aEqualAreaAndDiv.c_ea' d ≤ Part4aEqualAreaAndDiv.c_ea d := by
    unfold Part4aEqualAreaAndDiv.c_ea'; linarith [Part4aEqualAreaAndDiv.c_ea_pos d hd]
  have hW_le_cea : W ≤ Part4aEqualAreaAndDiv.c_ea d * R :=
    hWR.trans (mul_le_mul_of_nonneg_right (by linarith) hR_pos.le)
  have h4W_lt : 4 * W < Part4aEqualAreaAndDiv.c_ea' d * R := by
    have : 0 < Part4aEqualAreaAndDiv.c_ea' d * R := mul_pos hc'_pos hR_pos
    linarith [hWR]
  set D : Set (Amb d) := eaBall d z U R W
  set D' : Set (Amb d) := eaBall d z' U' R W
  have hccD := hcc hcfg hz hUz hW1 hWR
  have hccD' := hcc hcfg hz' hUz' hW1 hWR
  have hD'_2W : ∀ y ∈ D', ‖y - R • z'‖ ≤ 2 * W := fun y hy => by
    change y ∈ eaBall d z' U' R W at hy; rw [eaBall_eq_ellipsoidCut_zero] at hy
    exact ellipsoidCut_subset_ball hd hz' hUz' hR_pos hW_pos.le hW_le_cea 0 Fin.elim0 hy
  -- Step 1: Restrict `x` to `D` and transport via isometry `J : D ≃ D'`
  have hx_inj : Function.Injective x := fun i j hij => by
    by_contra hne
    have hsep := sep_rescaled hcfg hne
    dsimp only at hsep; rw [hij, sub_self, norm_zero] at hsep; linarith
  set I_D : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => R • (x i : Amb d) ∈ D)
  let x_D : Fin I_D.card → S d := fun k => x (I_D.equivFin.symm k).1
  obtain ⟨hxD_inj, hxD_mem, hxD_eval, hxD_en⟩ := restrict_pts_to_set (N := N) (D := D) hx_inj s
  have hcc_xD : HasClippedCount d N I_D.card x_D p m_ord C_cc D :=
    ⟨hccD.1, hccD.2.1, fun x0 t B ψ hx0 ht1 ht3R hB hcd hsup hbd => by
      rw [hxD_eval]; exact hccD.2.2 x0 t B ψ hx0 ht1 ht3R hB hcd hsup hbd⟩
  let J : Amb d ≃ₗᵢ[ℝ] Amb d :=
    (Part4aEqualAreaAndDiv.frameIso d z hz U hUz).symm.trans (Part4aEqualAreaAndDiv.frameIso d z' hz' U' hUz')
  obtain ⟨hJ_ch, hJ_D⟩ := frameIso_trans_eaChart hz hz' hUz hUz' R W
  let y : Fin I_D.card → S d := fun k => sphereEquivOfIsometry J (x_D k)
  have hy_inj : Function.Injective y := (sphereEquivOfIsometry J).injective.comp hxD_inj
  have hy_mem : ∀ k : Fin I_D.card, R • (y k : Amb d) ∈ D' := fun k => by
    dsimp only [D']; rw [← hJ_D]; change R • J (x_D k : Amb d) ∈ J '' D; rw [← map_smul]; exact ⟨_, hxD_mem k, rfl⟩
  have hy_sep : ∀ k₁ k₂ : Fin I_D.card, k₁ ≠ k₂ → c_sep ≤ ‖R • (y k₁ : Amb d) - R • (y k₂ : Amb d)‖ := fun k₁ k₂ hne => by
    change c_sep ≤ ‖R • J (x_D k₁ : Amb d) - R • J (x_D k₂ : Amb d)‖
    rw [← map_smul, ← map_smul, ← map_sub, J.norm_map]
    exact sep_rescaled hcfg (fun h => hne (I_D.equivFin.symm.injective (Subtype.ext h)))
  have hcc_y : HasClippedCount d N I_D.card y p m_ord C_cc D' := by
    dsimp only [D']; rw [← hJ_D]; exact hasClippedCount_isometry hcc_xD J
  have hy_en : localEnergy d N I_D.card y D' s = localEnergy d N N x D s := by
    dsimp only [D']; rw [← hJ_D, localEnergy_isometry J x_D D, hxD_en]
  -- Step 2: Trim the boundary collar `W - 2 * c_sep < ‖eaChartInv (R • y k)‖`
  set S_drop : Finset (Fin I_D.card) :=
    Finset.univ.filter (fun k : Fin I_D.card =>
      W - 2 * c_sep < ‖Part4aEqualAreaAndDiv.eaChartInv d z' U' R (R • (y k : Amb d))‖)
  have hS_col : ∀ k ∈ S_drop,
      ‖Part4aEqualAreaAndDiv.eaChartInv d z' U' R (R • (y k : Amb d))‖ ≤ W ∧
      ∃ q : Fin (0 + 1),
        |‖extEllipsoids Fin.elim0 q (Part4aEqualAreaAndDiv.eaChartInv d z' U' R (R • (y k : Amb d)))‖ ^ 2 - W ^ 2| ≤
          (4 * c_sep) * W := by
    intro k hk
    have hgt : W - 2 * c_sep < ‖Part4aEqualAreaAndDiv.eaChartInv d z' U' R (R • (y k : Amb d))‖ :=
      (Finset.mem_filter.mp hk).2
    obtain ⟨u, hu, hu_eq⟩ := hy_mem k
    have huW : ‖u‖ ≤ W := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
    have hcb : u ∈ Metric.closedBall (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) := by
      simp only [Metric.mem_closedBall, dist_zero_right]; linarith
    have hinv : Part4aEqualAreaAndDiv.eaChartInv d z' U' R (R • (y k : Amb d)) = u := by
      rw [← hu_eq]; exact Part4aEqualAreaAndDiv.eaChartInv_eaChart d hd z' hUz' hR_pos hcb
    refine ⟨hinv ▸ huW, 0, ?_⟩
    rw [hinv]; simp only [extEllipsoids, Fin.cons_zero, ContinuousLinearEquiv.refl_apply]
    have hsq : ‖u‖ ^ 2 ≤ W ^ 2 := pow_le_pow_left₀ (norm_nonneg u) huW 2
    rw [abs_of_nonpos (by linarith)]
    have hfac : -(‖u‖ ^ 2 - W ^ 2) = (W - ‖u‖) * (W + ‖u‖) := by ring
    rw [hfac]; rw [hinv] at hgt
    have h1 : W - ‖u‖ ≤ 2 * c_sep := by linarith
    have h2 : W + ‖u‖ ≤ 2 * W := by linarith
    nlinarith [norm_nonneg u]
  let S_keep := {k : Fin I_D.card // k ∉ S_drop}
  set n_t : ℕ := Fintype.card S_keep
  let e_bij : S_keep ≃ Fin n_t := Fintype.equivFin S_keep
  let y_t : Fin n_t → S d := fun j => y (e_bij.symm j).1
  have he_eq : ∀ k : S_keep, y_t (e_bij k) = y k.1 := fun k => by simp [y_t]
  have hyt_inj : Function.Injective y_t := fun j₁ j₂ h =>
    e_bij.symm.injective (Subtype.ext (hy_inj h))
  have hyt_mem : ∀ j : Fin n_t, R • (y_t j : Amb d) ∈ D' := fun j => hy_mem _
  have hyt_sep : ∀ j₁ j₂ : Fin n_t, j₁ ≠ j₂ → c_sep ≤ ‖R • (y_t j₁ : Amb d) - R • (y_t j₂ : Amb d)‖ :=
    fun j₁ j₂ hne => hy_sep _ _ (fun h => hne (e_bij.symm.injective (Subtype.ext h)))
  have hyt_sep_x : ∀ j : Fin n_t, ∀ i : Fin N,
      R • (x i : Amb d) ∉ D' → ‖R • (x i : Amb d) - R • z'‖ ≤ 4 * W →
      c_sep ≤ ‖R • (y_t j : Amb d) - R • (x i : Amb d)‖ := by
    intro j i hxi_out hxi_4W
    have hj_nmem : (e_bij.symm j).1 ∉ S_drop := (e_bij.symm j).2
    have hj_u_le : ‖Part4aEqualAreaAndDiv.eaChartInv d z' U' R (R • (y_t j : Amb d))‖ ≤ W - 2 * c_sep := by
      have : ¬ (W - 2 * c_sep < ‖Part4aEqualAreaAndDiv.eaChartInv d z' U' R (R • (y_t j : Amb d))‖) :=
        fun h => hj_nmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      linarith
    obtain ⟨u₁, hu₁, hu₁_eq⟩ := hyt_mem j
    have hu₁W : ‖u₁‖ ≤ W := by simpa [Metric.mem_closedBall, dist_zero_right] using hu₁
    have hu₁_cb : u₁ ∈ Metric.closedBall (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) := by
      simp only [Metric.mem_closedBall, dist_zero_right]; linarith
    have hu₁_inv : Part4aEqualAreaAndDiv.eaChartInv d z' U' R (R • (y_t j : Amb d)) = u₁ := by
      rw [← hu₁_eq]; exact Part4aEqualAreaAndDiv.eaChartInv_eaChart d hd z' hUz' hR_pos hu₁_cb
    have hxi_norm : ‖R • (x i : Amb d)‖ = R := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, show ‖(x i : Amb d)‖ = 1 by simp, mul_one]
    have hinv₂ := Part4aEqualAreaAndDiv.eaChart_eaChartInv d hd hz' hUz' hR_pos hxi_norm (by linarith)
    set u₂ : Ed d := Part4aEqualAreaAndDiv.eaChartInv d z' U' R (R • (x i : Amb d))
    have hu₂_cb : u₂ ∈ Metric.closedBall (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) := by
      simp only [Metric.mem_closedBall, dist_zero_right]; exact hinv₂.2.le
    have hu₂_gt : W < ‖u₂‖ := by
      by_contra hle; push Not at hle
      exact hxi_out ⟨u₂, by simpa [Metric.mem_closedBall, dist_zero_right] using hle, hinv₂.1⟩
    have hbil := (Part4aEqualAreaAndDiv.eaChart_bilipschitz d hd hz' hUz' hR_pos hu₁_cb hu₂_cb).1
    rw [hu₁_eq, hinv₂.1] at hbil
    have htri := norm_add_le (u₂ - u₁) u₁
    rw [sub_add_cancel, norm_sub_rev] at htri
    rw [hu₁_inv] at hj_u_le; linarith
  obtain ⟨hdrop_card, hcc_yt⟩ := hdrop hcfg.hN hz' hUz' hW1 hWR Fin.elim0
    (fun k => Fin.elim0 k) (fun k => Fin.elim0 k) S_drop subset_rfl hcc_y hy_mem hy_sep hS_col ⟨e_bij, he_eq⟩
  have htrim_en := htrim hcfg.hN hz' hUz' hW1 hWR Fin.elim0
    (fun k => Fin.elim0 k) (fun k => Fin.elim0 k) S_drop hD'_2W hcc_y hy_inj hyt_inj hy_mem hyt_mem hy_sep hS_col ⟨e_bij, he_eq⟩
  -- Step 3: Particle count mismatch `r = |n_t - m'| ≤ C_r * W ^ (d - p)`
  set I_D' : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => R • (x i : Amb d) ∈ D')
  have hcount_ball : ∀ (z0 : Amb d) (hz0 : ‖z0‖ = 1) (U0 : Ed d →ₗᵢ[ℝ] Amb d) (hU0 : ∀ u, ⟪U0 u, z0⟫_ℝ = 0)
      (hcc0 : HasClippedCount d N N x p m_ord C_cc (eaBall d z0 U0 R W)),
      |((Finset.univ.filter (fun i : Fin N => R • (x i : Amb d) ∈ eaBall d z0 U0 R W)).card : ℝ) -
        (N : ℝ) * (sigma d).real {y : S d | R • (y : Amb d) ∈ eaBall d z0 U0 R W}| ≤ C_cnt * W ^ ((d : ℝ) - p) := by
    intro z0 hz0 U0 hU0 hcc0
    let χ : Amb d → ℝ := fun a => stressChi (‖a - R • z0‖ / (2 * W))
    have hχ_one : ∀ a ∈ eaBall d z0 U0 R W, χ a = 1 := fun a ha => by
      have ha' := ha; rw [eaBall_eq_ellipsoidCut_zero] at ha'
      have h2W := ellipsoidCut_subset_ball hd hz0 hU0 hR_pos hW_pos.le hW_le_cea 0 Fin.elim0 ha'
      dsimp only [χ]; exact stressChi_one_of_Icc (by positivity) ((div_le_one (by positivity)).mpr h2W)
    have hev : ptsEvalOn d N N x (eaBall d z0 U0 R W) χ =
        ((Finset.univ.filter (fun i : Fin N => R • (x i : Amb d) ∈ eaBall d z0 U0 R W)).card : ℝ) -
        (N : ℝ) * (sigma d).real {y : S d | R • (y : Amb d) ∈ eaBall d z0 U0 R W} := by
      unfold ptsEvalOn; dsimp only
      change (∑ i : Fin N, (eaBall d z0 U0 R W).indicator χ (R • (x i : Amb d))) -
        (N : ℝ) * ∫ y : S d, (eaBall d z0 U0 R W).indicator χ (R • (y : Amb d)) ∂(sigma d) = _
      congr 1
      · rw [Finset.card_filter, Nat.cast_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : R • (x i : Amb d) ∈ eaBall d z0 U0 R W
        · simp only [Set.indicator_of_mem hi, hi, ite_true, hχ_one _ hi, Nat.cast_one]
        · simp only [Set.indicator_of_notMem hi, hi, ite_false, Nat.cast_zero]
      · congr 1
        have hS0 : MeasurableSet {y : S d | R • (y : Amb d) ∈ eaBall d z0 U0 R W} :=
          (continuous_subtype_val.const_smul R).measurable hcc0.1
        have heq : (fun y : S d => (eaBall d z0 U0 R W).indicator χ (R • (y : Amb d))) =
            {y : S d | R • (y : Amb d) ∈ eaBall d z0 U0 R W}.indicator (fun _ => (1 : ℝ)) := by
          ext y; by_cases hy : R • (y : Amb d) ∈ eaBall d z0 U0 R W
          · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (show y ∈ {y : S d | R • (y : Amb d) ∈ eaBall d z0 U0 R W} from hy),
              hχ_one _ hy]
          · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (show y ∉ {y : S d | R • (y : Amb d) ∈ eaBall d z0 U0 R W} from hy)]
        rw [heq, integral_indicator_const (1 : ℝ) hS0, smul_eq_mul, mul_one]
    rw [← hev]
    have h4W_3R : 4 * W ≤ 3 * R := by
      have := c_ea'_le_one_eighth hd
      have : Part4aEqualAreaAndDiv.c_ea' d * R ≤ R := by nlinarith
      linarith
    have hbd := hcc0.2.2 (R • z0) (4 * W) (C_rad * (2 ^ m_ord : ℝ)) χ
      (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, hz0, mul_one])
      (by linarith) h4W_3R (by positivity)
      ((radial_cutoff_contDiff (R • z0) (2 * W)).of_le (WithTop.coe_le_coe.mpr le_top))
      (fun y hy => by dsimp only [χ]; exact stressChi_zero_of_two_le (by rw [le_div_iff₀ (by positivity)]; linarith))
      (fun j hj y => by
        refine (hrad (R • z0) (2 * W) (by positivity) j hj y).trans ?_
        have hpow : (2 * W) ^ (-(j : ℝ)) = (2 : ℝ) ^ (j : ℝ) * (4 * W) ^ (-(j : ℝ)) := by
          have h4 : (4 * W : ℝ) ^ (-(j : ℝ)) = (2 : ℝ) ^ (-(j : ℝ)) * (2 * W) ^ (-(j : ℝ)) := by
            rw [show (4 * W : ℝ) = 2 * (2 * W) by ring, Real.mul_rpow (by norm_num) (by positivity)]
          rw [h4, ← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero, one_mul]
        rw [hpow]
        have h2j : (2 : ℝ) ^ (j : ℝ) ≤ (2 ^ m_ord : ℝ) := by
          rw [Real.rpow_natCast]; exact pow_le_pow_right₀ (by norm_num) hj
        calc C_rad * ((2 : ℝ) ^ (j : ℝ) * (4 * W) ^ (-(j : ℝ)))
            = (C_rad * (2 : ℝ) ^ (j : ℝ)) * (4 * W) ^ (-(j : ℝ)) := by ring
          _ ≤ (C_rad * (2 ^ m_ord : ℝ)) * (4 * W) ^ (-(j : ℝ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2j hC_rad_pos.le) (by positivity))
    refine hbd.trans_eq ?_
    rw [Real.mul_rpow (by norm_num) hW_pos.le]; dsimp only [C_cnt]; ring
  have hvol_eq : (N : ℝ) * (sigma d).real {y : S d | R • (y : Amb d) ∈ D} =
      (N : ℝ) * (sigma d).real {y : S d | R • (y : Amb d) ∈ D'} := by
    have hW_lt : W < Part4aEqualAreaAndDiv.c_ea d * R := by
      have : Part4aEqualAreaAndDiv.c_ea' d / 32 * R < Part4aEqualAreaAndDiv.c_ea d * R :=
        mul_lt_mul_of_pos_right (by linarith) hR_pos
      exact hWR.trans_lt this
    rw [eaBall_N_sigma_real hd hcfg.hN hz hUz hW_pos.le hW_lt,
      eaBall_N_sigma_real hd hcfg.hN hz' hUz' hW_pos.le hW_lt]
  have hnt_eq : (n_t : ℝ) + (S_drop.card : ℝ) = (I_D.card : ℝ) := by
    have h1 : n_t + S_drop.card = I_D.card := by
      dsimp only [n_t, S_keep]
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
      exact Nat.sub_add_cancel (by simpa [Fintype.card_fin] using Finset.card_le_univ S_drop)
    exact_mod_cast h1
  set r : ℝ := |(n_t : ℝ) - (I_D'.card : ℝ)|
  have hr_le : r ≤ C_r * W ^ ((d : ℝ) - p) := by
    have h1 := hcount_ball z hz U hUz hccD
    have h2 := hcount_ball z' hz' U' hUz' hccD'
    have hW_pow : W ^ ((d : ℝ) - 1) ≤ W ^ ((d : ℝ) - p) :=
      Real.rpow_le_rpow_of_exponent_le hW1 (by linarith)
    have hdrop_p : (S_drop.card : ℝ) ≤ C_drop * W ^ ((d : ℝ) - p) :=
      hdrop_card.trans (mul_le_mul_of_nonneg_left hW_pow (by positivity))
    have hdiff_id : (n_t : ℝ) - (I_D'.card : ℝ) =
        -(S_drop.card : ℝ) +
        ((I_D.card : ℝ) - (N : ℝ) * (sigma d).real {y : S d | R • (y : Amb d) ∈ D}) -
        ((I_D'.card : ℝ) - (N : ℝ) * (sigma d).real {y : S d | R • (y : Amb d) ∈ D'}) := by
      rw [hvol_eq]; linarith
    dsimp only [r]; rw [hdiff_id]
    have htri := abs_sub_le (-(S_drop.card : ℝ) +
      ((I_D.card : ℝ) - (N : ℝ) * (sigma d).real {y : S d | R • (y : Amb d) ∈ D}))
      0 ((I_D'.card : ℝ) - (N : ℝ) * (sigma d).real {y : S d | R • (y : Amb d) ∈ D'})
    rw [sub_zero, zero_sub, abs_neg] at htri
    have htri2 := abs_add_le (-(S_drop.card : ℝ))
      ((I_D.card : ℝ) - (N : ℝ) * (sigma d).real {y : S d | R • (y : Amb d) ∈ D})
    rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) S_drop.card)] at htri2
    dsimp only [C_r]; linarith
  -- Step 4: Apply `competitor_energy_comparison` on `D'` and combine with `htrim_en`
  have hcomp := hcmp hcfg hz' hUz' hW1 hWR hyt_inj hyt_mem hyt_sep hyt_sep_x hcc_yt
  have hr2_le : r ^ 2 * W ^ (α - (d : ℝ)) ≤ C_r ^ 2 * energyErr d a_exp W := by
    have hsq : r ^ 2 ≤ (C_r * W ^ ((d : ℝ) - p)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hr_le 2
    have hexp : (W ^ ((d : ℝ) - p)) ^ 2 * W ^ (α - (d : ℝ)) = W ^ ((d : ℝ) - a_exp) := by
      rw [← Real.rpow_natCast (W ^ ((d : ℝ) - p)) 2, ← Real.rpow_mul hW_pos.le, ← Real.rpow_add hW_pos]
      congr 1; dsimp only [a_exp]; push_cast; ring
    calc r ^ 2 * W ^ (α - (d : ℝ))
        ≤ (C_r * W ^ ((d : ℝ) - p)) ^ 2 * W ^ (α - (d : ℝ)) := mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = C_r ^ 2 * ((W ^ ((d : ℝ) - p)) ^ 2 * W ^ (α - (d : ℝ))) := by rw [mul_pow]; ring
      _ = C_r ^ 2 * W ^ ((d : ℝ) - a_exp) := by rw [hexp]
      _ ≤ C_r ^ 2 * energyErr d a_exp W := mul_le_mul_of_nonneg_left (rpow_sub_a_le_energyErr hW1) (by positivity)
  have hb_nn : 0 ≤ logFactor p α W := by
    unfold logFactor; split_ifs
    · linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * W by linarith)]
    · positivity
  have hrb_le : r * logFactor p α W ≤ C_r * (W ^ ((d : ℝ) - p) * logFactor p α W) := by
    calc r * logFactor p α W ≤ (C_r * W ^ ((d : ℝ) - p)) * logFactor p α W := mul_le_mul_of_nonneg_right hr_le hb_nn
      _ = C_r * (W ^ ((d : ℝ) - p) * logFactor p α W) := by ring
  have hdrop_b : (S_drop.card : ℝ) * logFactor p α W ≤ C_drop * (W ^ ((d : ℝ) - p) * logFactor p α W) := by
    have hW_pow : W ^ ((d : ℝ) - 1) ≤ W ^ ((d : ℝ) - p) :=
      Real.rpow_le_rpow_of_exponent_le hW1 (by linarith)
    calc (S_drop.card : ℝ) * logFactor p α W
        ≤ (C_drop * W ^ ((d : ℝ) - 1)) * logFactor p α W := mul_le_mul_of_nonneg_right hdrop_card hb_nn
      _ ≤ (C_drop * W ^ ((d : ℝ) - p)) * logFactor p α W :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW_pow (by positivity)) hb_nn
      _ = C_drop * (W ^ ((d : ℝ) - p) * logFactor p α W) := by ring
  have htrim_up : localEnergy d N n_t y_t D' s ≤
      localEnergy d N N x D s + C_trim * (C_cc + 1) * C_drop * (W ^ ((d : ℝ) - p) * logFactor p α W) := by
    have h1 := (abs_le.mp htrim_en).2
    rw [hy_en] at h1
    have h2 : C_trim * (C_cc + 1) * (S_drop.card : ℝ) * logFactor p α W ≤
        C_trim * (C_cc + 1) * C_drop * (W ^ ((d : ℝ) - p) * logFactor p α W) := by
      have := mul_le_mul_of_nonneg_left hdrop_b (show 0 ≤ C_trim * (C_cc + 1) by positivity)
      linarith
    linarith
  have hE_nn : 0 ≤ energyErr d a_exp W := by
    unfold energyErr; have := dyadicJ_ge_one a_exp W; positivity
  have hWb_nn : 0 ≤ W ^ ((d : ℝ) - p) * logFactor p α W := mul_nonneg (by positivity) hb_nn
  have hcmp_step : C_cmp * (C_cc + C_drop + 1) * (energyErr d a_exp W + r * logFactor p α W + r ^ 2 * W ^ (α - (d : ℝ))) ≤
      C_cmp * (C_cc + C_drop + 1) * (1 + C_r + C_r ^ 2) * (energyErr d a_exp W + W ^ ((d : ℝ) - p) * logFactor p α W) := by
    have hinner : energyErr d a_exp W + r * logFactor p α W + r ^ 2 * W ^ (α - (d : ℝ)) ≤
        (1 + C_r + C_r ^ 2) * (energyErr d a_exp W + W ^ ((d : ℝ) - p) * logFactor p α W) := by
      have h1 : 0 ≤ C_r * energyErr d a_exp W := by positivity
      have h2 : 0 ≤ (1 + C_r ^ 2) * (W ^ ((d : ℝ) - p) * logFactor p α W) := by positivity
      have hsum := add_le_add (add_le_add (le_refl (energyErr d a_exp W)) hrb_le) hr2_le
      have hexp : (1 + C_r + C_r ^ 2) * (energyErr d a_exp W + W ^ ((d : ℝ) - p) * logFactor p α W) =
          (energyErr d a_exp W + C_r * (W ^ ((d : ℝ) - p) * logFactor p α W) + C_r ^ 2 * energyErr d a_exp W) +
          C_r * energyErr d a_exp W + (1 + C_r ^ 2) * (W ^ ((d : ℝ) - p) * logFactor p α W) := by ring
      rw [hexp]; linarith
    exact (mul_le_mul_of_nonneg_left hinner (by positivity)).trans_eq (by ring)
  have htrim_step : C_trim * (C_cc + 1) * C_drop * (W ^ ((d : ℝ) - p) * logFactor p α W) ≤
      C_trim * (C_cc + 1) * C_drop * (energyErr d a_exp W + W ^ ((d : ℝ) - p) * logFactor p α W) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  set A_tr : ℝ := C_trim * (C_cc + 1) * C_drop
  set A_cm : ℝ := C_cmp * ((C_cc + C_drop) + 1) * (1 + C_r + C_r ^ 2)
  set Err : ℝ := energyErr d a_exp W + W ^ ((d : ℝ) - p) * logFactor p α W
  have hC_u_eq : C_u = A_tr + A_cm := rfl
  have htot : localEnergy d N N x D' s ≤ localEnergy d N N x D s + C_u * Err := by
    rw [hC_u_eq, add_mul]
    calc localEnergy d N N x D' s
        ≤ localEnergy d N n_t y_t D' s +
            C_cmp * (C_cc + C_drop + 1) * (energyErr d a_exp W + r * logFactor p α W + r ^ 2 * W ^ (α - (d : ℝ))) := hcomp
      _ ≤ (localEnergy d N N x D s + C_trim * (C_cc + 1) * C_drop * (W ^ ((d : ℝ) - p) * logFactor p α W)) +
            A_cm * Err := add_le_add htrim_up hcmp_step
      _ ≤ (localEnergy d N N x D s + A_tr * Err) + A_cm * Err := add_le_add (add_le_add le_rfl htrim_step) le_rfl
      _ = localEnergy d N N x D s + (A_tr * Err + A_cm * Err) := by ring
  exact htot

/-- `(S6)` Uniformity of equal-area ball energies:
`|E_D - E_{D'}| ≤ C * (E(W) + W ^ (d - p) * logFactor p (d - s) W)`. -/
theorem ball_energy_uniformity {d : ℕ} (hd : 2 ≤ d) {s p : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ))
    (hp_lo : (d : ℝ) - s ≤ p) (hp_hi : p < 1)
    (m_ord : ℕ) (hm_ord : 1 ≤ m_ord)
    {c_sep C_cov C_sc : ℝ} (hc_sep : 0 < c_sep) (hC_sc : 0 < C_sc) :
    ∃ C_unif : ℝ, 0 < C_unif ∧
      ∀ {N : ℕ} {x : Fin N → S d}
        (_ : SmoothCountConfig d N s p m_ord c_sep C_cov C_sc x)
        {z z' : Amb d} (_ : ‖z‖ = 1) (_ : ‖z'‖ = 1)
        {U U' : Ed d →ₗᵢ[ℝ] Amb d} (_ : ∀ u, ⟪U u, z⟫_ℝ = 0) (_ : ∀ u, ⟪U' u, z'⟫_ℝ = 0)
        {W : ℝ} (_ : 1 ≤ W)
        (_ : W ≤ (Part4aEqualAreaAndDiv.c_ea' d / 32) * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))),
        let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
        let α : ℝ := (d : ℝ) - s
        let a_exp : ℝ := 2 * p - α
        |localEnergy d N N x (eaBall d z U R W) s - localEnergy d N N x (eaBall d z' U' R W) s| ≤
          C_unif * (energyErr d a_exp W + W ^ ((d : ℝ) - p) * logFactor p α W) := by
  obtain ⟨C_u, hC_u, hu⟩ := ball_energy_le_other hd hs_gt hsd hp_lo hp_hi m_ord hm_ord hc_sep hC_sc
  refine ⟨C_u, hC_u, fun {N x} hcfg {z z'} hz hz' {U U'} hUz hUz' {W} hW1 hWR => ?_⟩
  intro R α a_exp
  have h1 := hu hcfg hz' hz hUz' hUz hW1 hWR
  have h2 := hu hcfg hz hz' hUz hUz' hW1 hWR
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4cBallAndTraceless

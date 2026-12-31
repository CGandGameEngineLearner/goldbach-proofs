import Mathlib
import Conjectures.EdgePublic.TothForcedTransportMoments
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.DisplacementFirstMoment

/-!
# Section 16.7.1 Master `(D8)` Displacement Moments & Weighted `extSegBoxSeq` Corollaries

Closes the §16.7.1 forced-transport bootstrap using `Conjectures.EdgePublic.TothForcedTransportMoments`
and exports:
- `displacement_moments_D8`
- `extSegBoxSeq_tail_le_D8`
- `extSegBoxSeq_weighted_l1_le_D8`
-/

namespace TothOCW

open Finset BigOperators Matrix
open scoped Classical Matrix

noncomputable section


/-! ## Section 4: Master `(D8)` Displacement Moments & Weighted `extSegBoxSeq` Corollaries -/

set_option maxHeartbeats 1550000 in
/-- Master §16.7.1 `(D8)` theorem: on any fixed `GoodExposureD7` exposure (for either forward or
backward direction), the stopped walk displacement has uniform `L^P` norm `≤ C_P (β^(1/4) + √(R β / N))`
for all `0 ≤ R * β / N ≤ 2 * β^s`! -/
theorem displacement_moments_D8 {d : ℕ} (bt : BootToolkit d) {C_A C_d7 : ℝ}
    (hCA1 : 1 ≤ C_A) (hCd7 : 0 < C_d7) (pReq : ℕ) (hpReq : 1 ≤ pReq) :
    ∃ B₀ C_D8 : ℝ, 16 ≤ B₀ ∧ 0 < C_D8 ∧
      ∀ {β : ℝ}, B₀ ≤ β →
        ∀ {L N : ℕ} [NeZero L] (hL : Even L) (hN : 0 < N),
          max (8 * (d : ℝ) * β) (16 * (d : ℝ) ^ 2 * β ^ ((d : ℝ) / 2 + 1)) ≤ (N : ℝ) →
          let s : ℝ := (d : ℝ) / 2
          let A_big : ℝ := C_A * β ^ s
          let A : ℝ := A_big - 2 * (d : ℝ)
          100 * (A_big + 1) ≤ (L : ℝ) →
          ∀ (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (x₀ : Fin d → ℤ)
            (ω : SwCfg d L N bt.hd),
            GoodExposureD7 bt hL hN β s₀ T₀ x₀ A_big C_d7 ω →
            ∀ (dir : Bool) (r₀ : Fin N) (u : Tor d L),
              u ∈ boxT x₀ A →
              u ∉ blockedAtLayer hL bt.hd hN (softPins d L N ∪ testPins s₀ T₀)
                (holeLayerDir dir (cycLayer s₀ (2 * d * r₀.val)) 0) ω →
              ∀ (R : ℕ), (R : ℝ) * β / (N : ℝ) ≤ 2 * β ^ s →
                ∑ ξ : BitWalk d R, wWalk (pEdge β N) R ξ *
                  (rhoZ (liftT x₀ (roundWalkPos hL bt.hd hN (softPins d L N ∪ testPins s₀ T₀) ω x₀ A
                    (layDir dir (cycLayer s₀ (2 * d * r₀.val))) ξ u R le_rfl)) (liftT x₀ u)) ^ pReq ≤
                  (C_D8 * (β ^ ((1 : ℝ) / 4) + Real.sqrt ((R : ℝ) * β / (N : ℝ)))) ^ pReq := by
  have hd3 : 3 ≤ d := bt.hd3
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
  let s : ℝ := (d : ℝ) / 2
  have hs_ge : (3 : ℝ) / 2 ≤ s := by dsimp only [s]; linarith
  have hs1 : 1 < s := by linarith
  let ν : ℝ := 1 / (32 * (d : ℝ))
  -- Choose `P_big ≥ pReq` large enough that `ν * P_big ≥ 2 * s^2 + 2`!
  let P_big : ℕ := max pReq (32 * d * (d * d + 4))
  have hP_ge_req : pReq ≤ P_big := le_max_left _ _
  have hP_ge1 : 1 ≤ P_big := le_trans hpReq hP_ge_req
  have hP_pos : 0 < P_big := by omega
  have hνP_ge : 2 * s ^ 2 + 2 ≤ ν * (P_big : ℝ) := by
    have h1 : (32 * d * (d * d + 4) : ℕ) ≤ P_big := le_max_right _ _
    have h1R : 32 * (d : ℝ) * ((d : ℝ) ^ 2 + 4) ≤ (P_big : ℝ) := by
      have : ((32 * d * (d * d + 4) : ℕ) : ℝ) ≤ (P_big : ℝ) := by exact_mod_cast h1
      push_cast at this; linarith
    have hmul : ν * (P_big : ℝ) ≥ (d : ℝ) ^ 2 + 4 := by
      dsimp only [ν]
      have hdpos : (0 : ℝ) < 32 * (d : ℝ) := by positivity
      calc ν * (P_big : ℝ) = (P_big : ℝ) / (32 * (d : ℝ)) := by dsimp only [ν]; ring
        _ ≥ (32 * (d : ℝ) * ((d : ℝ) ^ 2 + 4)) / (32 * (d : ℝ)) :=
          div_le_div_of_nonneg_right h1R hdpos.le
        _ = (d : ℝ) ^ 2 + 4 := by field_simp
    have h2s2 : 2 * s ^ 2 = (d : ℝ) ^ 2 / 2 := by dsimp only [s]; ring
    linarith only [h2s2, hmul, sq_nonneg (d : ℝ)]
  -- Explicit martingale constant `C_mart`, bootstrap threshold `K`, and `C_in, C_out`:
  let C_mart : ℝ := (2 * (P_big.factorial : ℝ) * Real.exp (4 * Real.exp 4)) ^ (1 / (P_big : ℝ))
  have hCmart_pos : 0 < C_mart := by dsimp only [C_mart]; positivity
  let K : ℝ := 2 * (C_mart + 2)
  have hK_pos : 0 < K := by dsimp only [K]; linarith
  have hK_ge4 : 4 ≤ K := by dsimp only [K]; linarith
  let C_in : ℝ := (8 * (d : ℝ) + 1) * (4 * (d : ℝ) + 3) ^ d * (4 * (d : ℝ) + 6) ^ d * C_d7 *
    (4 + bt.C_pt * 2 ^ s * (1 + 1 / (s - 1) + 5 * 2 ^ s))
  let C_out : ℝ := (d : ℝ) * (8 + 5 * C_d7 * (3 * C_A) ^ d)
  have hCin_pos : 0 < C_in := by dsimp only [C_in]; have := bt.hC_pt; positivity
  have hCout_pos : 0 < C_out := by dsimp only [C_out]; positivity
  let F_P : ℝ := (P_big.factorial : ℝ) ^ (1 / (P_big : ℝ))
  have hFP_pos : 0 < F_P := by dsimp only [F_P]; positivity
  -- Pick `B₀ ≥ 16` large enough for:
  -- (a) `bt.A₀_nash ≤ C_A * β^s`, `4*d + 4 ≤ C_A * β^s`,
  -- (b) `C_out * K^P_big ≤ β` (so `C_out * K^P_big * β^(2*s^2 + 1 - ν*P_big) ≤ 1`),
  -- (c) `(2 + 2 * F_P * (2 + C_in * β^(1/16))) / β^(1/4) ≤ 1` (i.e. `2 + 4 * F_P + 2 * F_P * C_in ≤ β^(3/16)`!).
  let M_thr : ℝ := max (max 16 (max bt.A₀_nash (4 * (d : ℝ) + 4)))
    (max (C_out * K ^ P_big) ((2 + 4 * F_P + 2 * F_P * C_in) ^ (6 : ℕ)))
  let B₀ : ℝ := M_thr
  have hB0_ge16 : 16 ≤ B₀ := (le_max_left _ _).trans (le_max_left _ _)
  let C_D8 : ℝ := (d : ℝ) * (K / 2)
  have hCD8_pos : 0 < C_D8 := by dsimp only [C_D8]; positivity
  refine ⟨B₀, C_D8, hB0_ge16, hCD8_pos, ?_⟩
  intro β hβ L N _ hL hN hN_max _s A_big A hLA s₀ T₀ x₀ ω hGood dir r₀ u hu hu_nb R hR_time
  have hβ16 : 16 ≤ β := hB0_ge16.trans hβ
  have hβ1 : 1 ≤ β := by linarith
  have hβ0 : 0 < β := by linarith
  have hN_big : 8 * (d : ℝ) * β ≤ (N : ℝ) := (le_max_left _ _).trans hN_max
  have hN_bias : 16 * (d : ℝ) ^ 2 * β ^ (s + 1) ≤ (N : ℝ) := (le_max_right _ _).trans hN_max
  have hN0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hβs_ge_β : β ≤ β ^ s := by
    calc β = β ^ (1 : ℝ) := (Real.rpow_one β).symm
      _ ≤ β ^ s := Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith)
  have hA_nash : bt.A₀_nash ≤ A_big := by
    have h1 : bt.A₀_nash ≤ β := ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hβ)
    exact h1.trans (hβs_ge_β.trans (le_mul_of_one_le_left (by positivity) hCA1))
  have hA_big_ge : 4 * (d : ℝ) + 4 ≤ A_big := by
    have h1 : 4 * (d : ℝ) + 4 ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hβ)
    exact h1.trans (hβs_ge_β.trans (le_mul_of_one_le_left (by positivity) hCA1))
  have hLA_half : A + 2 * (d : ℝ) + 2 < (L : ℝ) / 2 := by dsimp only [A]; linarith
  have hp0 : 0 ≤ pEdge β N := (pEdge_pos hβ0 hN).le
  have hp1 : pEdge β N ≤ 1 := pEdge_lt_one.le
  -- Define `R_max = ⌊2 * β^s * N / β⌋` and the discrete bootstrap sequence `uSeq : ℕ → ℝ`!
  let R_max : ℕ := Nat.floor (2 * β ^ s * (N : ℝ) / β)
  have hR_le_max : R ≤ R_max := by
    apply Nat.le_floor
    have h1 := (div_le_iff₀ hN0).mp hR_time
    rw [le_div_iff₀ hβ0]; linarith
  have hRmax_time : ∀ r ≤ R_max, (r : ℝ) * β / (N : ℝ) ≤ 2 * β ^ s := by
    intro r hr
    have h1 : (r : ℝ) ≤ 2 * β ^ s * (N : ℝ) / β := (by exact_mod_cast hr : (r : ℝ) ≤ (R_max : ℝ)).trans (Nat.floor_le (by positivity))
    have h2 : (r : ℝ) * β ≤ 2 * β ^ s * (N : ℝ) := (le_div_iff₀ hβ0).mp h1
    exact (div_le_iff₀ hN0).mpr h2
  set P := softPins d L N ∪ testPins s₀ T₀
  let ratio : ℕ → (Fin N × Tor d L × Fin d) → ℝ := fun r q =>
    if q.2.1 ∈ boxT x₀ A ∧ q.2.1 ∉ blockedAtLayer hL bt.hd hN P (holeLayerDir dir (cycLayer s₀ (2 * d * q.1.val)) 0) ω then
      ((∑ ξ : BitWalk d r, wWalk (pEdge β N) r ξ *
        |(liftT x₀ (roundWalkPos hL bt.hd hN P ω x₀ A (layDir dir (cycLayer s₀ (2 * d * q.1.val))) ξ q.2.1 r le_rfl) q.2.2 : ℝ) -
         (liftT x₀ q.2.1 q.2.2 : ℝ)| ^ P_big) ^ (1 / (P_big : ℝ))) /
        (β ^ ((1 : ℝ) / 4) + Real.sqrt ((r : ℝ) * β / (N : ℝ)))
    else 0
  have hQ_ne : (Finset.univ : Finset (Fin N × Tor d L × Fin d)).Nonempty :=
    ⟨(⟨0, hN⟩, redT x₀, ⟨0, bt.hd⟩), Finset.mem_univ _⟩
  let uSeq : ℕ → ℝ := fun r => if r ≤ R_max then (Finset.univ.sup' hQ_ne (ratio r)) else 0
  have huSeq_nn : ∀ r, 0 ≤ uSeq r := fun r => by
    dsimp only [uSeq]; split_ifs
    · refine le_trans ?_ (Finset.le_sup' (ratio r) (Finset.mem_univ (⟨0, hN⟩, redT x₀, ⟨0, bt.hd⟩)))
      dsimp only [ratio]; split_ifs
      · exact div_nonneg (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ =>
          mul_nonneg (wWalk_nonneg hp0 hp1 r _) (pow_nonneg (abs_nonneg _) _)) _) (by positivity)
      · exact le_rfl
    · exact le_rfl
  -- Check the 3 hypotheses of `TothForcedTransportMoments` bootstrap closure on `uSeq`!
  have hu0 : uSeq 0 ≤ K := by
    dsimp only [uSeq]; split_ifs
    · rw [Finset.sup'_le_iff]; intro q _
      dsimp only [ratio]; split_ifs
      · simp [roundWalkPos, zero_pow (by omega : P_big ≠ 0), Real.zero_rpow (by positivity : (P_big : ℝ)⁻¹ ≠ 0)]
        exact hK_pos.le
      · exact hK_pos.le
    · exact hK_pos.le
  have hstep_u : ∀ r : ℕ, uSeq (r + 1) ≤ uSeq r + K / 2 := by
    intro r
    by_cases hr1 : r + 1 ≤ R_max
    · have hr : r ≤ R_max := by omega
      dsimp only [uSeq]; rw [if_pos hr1, if_pos hr]
      rw [Finset.sup'_le_iff]; intro q _
      dsimp only [ratio]; split_ifs with hq
      · set s_q := cycLayer s₀ (2 * d * q.1.val)
        set lay_q := layDir dir s_q
        -- By `abs_roundDisp_le_two`, `|X_{r+1}(i) - z(i)| ≤ |X_r(i) - z(i)| + 2`!
        have htri_snoc : ∀ (ξ' : BitWalk d r) (b : BitRound d),
            |(liftT x₀ (roundWalkPos hL bt.hd hN P ω x₀ A lay_q (Fin.snoc ξ' b) q.2.1 (r + 1) le_rfl) q.2.2 : ℝ) -
              (liftT x₀ q.2.1 q.2.2 : ℝ)| ≤
            |(liftT x₀ (roundWalkPos hL bt.hd hN P ω x₀ A lay_q ξ' q.2.1 r le_rfl) q.2.2 : ℝ) -
              (liftT x₀ q.2.1 q.2.2 : ℝ)| + 2 := by
          intro ξ' b
          have hsnoc : roundWalkPos hL bt.hd hN P ω x₀ A lay_q (Fin.snoc ξ' b) q.2.1 (r + 1) le_rfl =
              stepRound hL bt.hd hN P ω x₀ A lay_q r b (roundWalkPos hL bt.hd hN P ω x₀ A lay_q ξ' q.2.1 r le_rfl) := by
            change stepRound hL bt.hd hN P ω x₀ A lay_q r (Fin.snoc (α := fun _ => BitRound d) ξ' b ⟨r, Nat.lt_succ_self r⟩)
              (roundWalkPos hL bt.hd hN P ω x₀ A lay_q (Fin.snoc ξ' b) q.2.1 r (Nat.le_succ r)) = _
            have hlast : (⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)) = Fin.last r := rfl
            rw [hlast, Fin.snoc_last, roundWalkPos_snoc_cast]
          rw [hsnoc]
          have hd2 := abs_roundDisp_le_two hL bt.hd hN P ω x₀ hLA_half dir s_q r
            (roundWalkPos hL bt.hd hN P ω x₀ A lay_q ξ' q.2.1 r le_rfl) b q.2.2
          unfold roundDisp at hd2
          have hadd := abs_add_le
            ((liftT x₀ (stepRound hL bt.hd hN P ω x₀ A lay_q r b
              (roundWalkPos hL bt.hd hN P ω x₀ A lay_q ξ' q.2.1 r le_rfl)) q.2.2 : ℝ) -
             (liftT x₀ (roundWalkPos hL bt.hd hN P ω x₀ A lay_q ξ' q.2.1 r le_rfl) q.2.2 : ℝ))
            ((liftT x₀ (roundWalkPos hL bt.hd hN P ω x₀ A lay_q ξ' q.2.1 r le_rfl) q.2.2 : ℝ) -
             (liftT x₀ q.2.1 q.2.2 : ℝ))
          have hsimp : ((liftT x₀ (stepRound hL bt.hd hN P ω x₀ A lay_q r b
              (roundWalkPos hL bt.hd hN P ω x₀ A lay_q ξ' q.2.1 r le_rfl)) q.2.2 : ℝ) -
             (liftT x₀ (roundWalkPos hL bt.hd hN P ω x₀ A lay_q ξ' q.2.1 r le_rfl) q.2.2 : ℝ)) +
            ((liftT x₀ (roundWalkPos hL bt.hd hN P ω x₀ A lay_q ξ' q.2.1 r le_rfl) q.2.2 : ℝ) -
             (liftT x₀ q.2.1 q.2.2 : ℝ)) =
            (liftT x₀ (stepRound hL bt.hd hN P ω x₀ A lay_q r b
              (roundWalkPos hL bt.hd hN P ω x₀ A lay_q ξ' q.2.1 r le_rfl)) q.2.2 : ℝ) -
             (liftT x₀ q.2.1 q.2.2 : ℝ) := by ring
          rw [hsimp] at hadd; linarith only [hadd,hd2]
        have hLp_inc : (∑ ξ : BitWalk d (r + 1), wWalk (pEdge β N) (r + 1) ξ *
              |(liftT x₀ (roundWalkPos hL bt.hd hN P ω x₀ A lay_q ξ q.2.1 (r + 1) le_rfl) q.2.2 : ℝ) -
                (liftT x₀ q.2.1 q.2.2 : ℝ)| ^ P_big) ^ (1 / (P_big : ℝ)) ≤
            (∑ ξ' : BitWalk d r, wWalk (pEdge β N) r ξ' *
              |(liftT x₀ (roundWalkPos hL bt.hd hN P ω x₀ A lay_q ξ' q.2.1 r le_rfl) q.2.2 : ℝ) -
                (liftT x₀ q.2.1 q.2.2 : ℝ)| ^ P_big) ^ (1 / (P_big : ℝ)) + 2 := by
          have h1 : (∑ ξ : BitWalk d (r + 1), wWalk (pEdge β N) (r + 1) ξ *
                |(liftT x₀ (roundWalkPos hL bt.hd hN P ω x₀ A lay_q ξ q.2.1 (r + 1) le_rfl) q.2.2 : ℝ) -
                  (liftT x₀ q.2.1 q.2.2 : ℝ)| ^ P_big) ≤
              ∑ ξ' : BitWalk d r, wWalk (pEdge β N) r ξ' *
                (|(liftT x₀ (roundWalkPos hL bt.hd hN P ω x₀ A lay_q ξ' q.2.1 r le_rfl) q.2.2 : ℝ) -
                  (liftT x₀ q.2.1 q.2.2 : ℝ)| + 2) ^ P_big := by
            rw [sum_wWalk_succ_last]
            apply Finset.sum_le_sum; intro ξ' _
            apply mul_le_mul_of_nonneg_left _ (wWalk_nonneg hp0 hp1 r ξ')
            calc ∑ b : BitRound d, wRound (pEdge β N) b * _
                ≤ ∑ b : BitRound d, wRound (pEdge β N) b *
                    (|(liftT x₀ (roundWalkPos hL bt.hd hN P ω x₀ A lay_q ξ' q.2.1 r le_rfl) q.2.2 : ℝ) -
                      (liftT x₀ q.2.1 q.2.2 : ℝ)| + 2) ^ P_big :=
                  Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
                    (pow_le_pow_left₀ (abs_nonneg _) (htri_snoc ξ' b) P_big) (wRound_nonneg hp0 hp1 b)
              _ = _ := by rw [← Finset.sum_mul, wRound_sum_eq_one, one_mul]
          have hmink := finite_Lp_minkowski (wWalk (pEdge β N) r)
            (fun ξ' => |(liftT x₀ (roundWalkPos hL bt.hd hN P ω x₀ A lay_q ξ' q.2.1 r le_rfl) q.2.2 : ℝ) -
              (liftT x₀ q.2.1 q.2.2 : ℝ)|)
            (fun _ => 2) (wWalk_nonneg hp0 hp1 r) (fun _ => abs_nonneg _) (fun _ => by norm_num) hP_ge1
          have h2const : (∑ ξ' : BitWalk d r, wWalk (pEdge β N) r ξ' * (2 : ℝ) ^ P_big) ^ (1 / (P_big : ℝ)) = 2 := by
            rw [← Finset.sum_mul, wWalk_sum_eq_one, one_mul, ← Real.rpow_natCast (2 : ℝ) P_big,
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
              mul_one_div_cancel (Nat.cast_pos.mpr hP_pos).ne', Real.rpow_one]
          rw [h2const] at hmink
          exact (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ =>
            mul_nonneg (wWalk_nonneg hp0 hp1 (r + 1) _) (pow_nonneg (abs_nonneg _) _)) h1 (by positivity)).trans hmink
        have hden_le : β ^ ((1 : ℝ) / 4) + Real.sqrt ((r : ℝ) * β / (N : ℝ)) ≤
            β ^ ((1 : ℝ) / 4) + Real.sqrt (((r + 1 : ℕ) : ℝ) * β / (N : ℝ)) := by
          apply sum_mono_pair le_rfl (Real.sqrt_le_sqrt _)
          apply div_le_div_of_nonneg_right _ hN0.le
          apply mul_le_mul_of_nonneg_right _ hβ0.le
          exact_mod_cast Nat.le_succ r
        have hden_ge1 : 1 ≤ β ^ ((1 : ℝ) / 4) + Real.sqrt ((r : ℝ) * β / (N : ℝ)) := by
          have : 1 ≤ β ^ ((1 : ℝ) / 4) := Real.one_le_rpow hβ1 (by norm_num)
          linarith [Real.sqrt_nonneg ((r : ℝ) * β / (N : ℝ))]
        have hdiv_le : ((∑ ξ : BitWalk d (r + 1), wWalk (pEdge β N) (r + 1) ξ *
              |(liftT x₀ (roundWalkPos hL bt.hd hN P ω x₀ A lay_q ξ q.2.1 (r + 1) le_rfl) q.2.2 : ℝ) -
                (liftT x₀ q.2.1 q.2.2 : ℝ)| ^ P_big) ^ (1 / (P_big : ℝ))) /
            (β ^ ((1 : ℝ) / 4) + Real.sqrt (((r + 1 : ℕ) : ℝ) * β / (N : ℝ))) ≤
            ratio r q + 2 := by
          have hr_eq : ratio r q = ((∑ ξ' : BitWalk d r, wWalk (pEdge β N) r ξ' *
              |(liftT x₀ (roundWalkPos hL bt.hd hN P ω x₀ A lay_q ξ' q.2.1 r le_rfl) q.2.2 : ℝ) -
                (liftT x₀ q.2.1 q.2.2 : ℝ)| ^ P_big) ^ (1 / (P_big : ℝ))) /
            (β ^ ((1 : ℝ) / 4) + Real.sqrt ((r : ℝ) * β / (N : ℝ))) := by
            dsimp only [ratio]; rw [if_pos hq]
          rw [hr_eq]
          calc _ ≤ ((∑ ξ' : BitWalk d r, wWalk (pEdge β N) r ξ' *
                  |(liftT x₀ (roundWalkPos hL bt.hd hN P ω x₀ A lay_q ξ' q.2.1 r le_rfl) q.2.2 : ℝ) -
                    (liftT x₀ q.2.1 q.2.2 : ℝ)| ^ P_big) ^ (1 / (P_big : ℝ)) + 2) /
                (β ^ ((1 : ℝ) / 4) + Real.sqrt ((r : ℝ) * β / (N : ℝ))) :=
              (div_le_div_of_nonneg_right hLp_inc (by positivity)).trans
                (div_le_div_of_nonneg_left (le_trans (Real.rpow_nonneg (Finset.sum_nonneg fun ξ _ => mul_nonneg (wWalk_nonneg hp0 hp1 (r+1) ξ) (pow_nonneg (abs_nonneg _) _)) _) hLp_inc) (by positivity) hden_le)
            _ = _ + 2 / (β ^ ((1 : ℝ) / 4) + Real.sqrt ((r : ℝ) * β / (N : ℝ))) := add_div _ _ _
            _ ≤ _ + 2 := sum_mono_pair le_rfl (div_le_self (by norm_num) hden_ge1)
        have hsup := Finset.le_sup' (ratio r) (Finset.mem_univ q)
        linarith only [hsup,hdiv_le,hK_ge4]
      · have hnn : 0 ≤ Finset.univ.sup' hQ_ne (ratio r) := by
          have := huSeq_nn r; dsimp only [uSeq] at this; rwa [if_pos hr] at this
        linarith
    · dsimp only [uSeq]; rw [if_neg hr1]
      have h1 := huSeq_nn r; dsimp only [uSeq] at h1; linarith
  have hguard_u : ∀ r : ℕ, (∀ j ≤ r, uSeq j ≤ K) → uSeq r ≤ K / 2 := by
    intro r hleK
    by_cases hr : r ≤ R_max
    · -- First-moment bound `b = C_in * β^(1/16) + 1` for all `R' ≤ r`:
      have hBoot_r : ∀ (r' : ℕ), r' ≤ r →
          ∀ (r₁ : Fin N) (z : Tor d L), z ∈ boxT x₀ A →
            z ∉ blockedAtLayer hL bt.hd hN P (holeLayerDir dir (cycLayer s₀ (2 * d * r₁.val)) 0) ω →
            ∀ (t : ℕ), t ≤ r' → ∀ i : Fin d,
              (∑ ξ : BitWalk d t, wWalk (pEdge β N) t ξ *
                |(liftT x₀ (roundWalkPos hL bt.hd hN P ω x₀ A (layDir dir (cycLayer s₀ (2 * d * r₁.val))) ξ z t le_rfl) i : ℝ) -
                 (liftT x₀ z i : ℝ)| ^ P_big) ^ (1 / (P_big : ℝ)) ≤
              K * (β ^ ((1 : ℝ) / 4) + Real.sqrt ((t : ℝ) * β / (N : ℝ))) := by
        intro r' hr' r₁ z hz hz_nb t ht i
        have ht_max : t ≤ R_max := by omega
        have h1 : ratio t (r₁, z, i) ≤ K := by
          have hu_t := hleK t (by omega)
          dsimp only [uSeq] at hu_t; rw [if_pos ht_max] at hu_t
          exact (Finset.le_sup' (ratio t) (Finset.mem_univ (r₁, z, i))).trans hu_t
        dsimp only [ratio] at h1; rw [if_pos ⟨hz, hz_nb⟩] at h1
        exact (div_le_iff₀ (by positivity : 0 < β ^ ((1 : ℝ) / 4) + Real.sqrt ((t : ℝ) * β / (N : ℝ)))).mp h1
      let b : ℝ := C_in * β ^ ((1 : ℝ) / 16) + 1
      have hb0 : 0 ≤ b := by dsimp only [b]; positivity
      have hCout_le1 : C_out * K ^ P_big * β ^ (2 * s ^ 2 + 1 - ν * (P_big : ℝ)) ≤ 1 := by
        have hCK_le : C_out * K ^ P_big ≤ β :=
          ((le_max_left _ _).trans (le_max_right _ _)).trans hβ
        have hexp_le : 2 * s ^ 2 + 1 - ν * (P_big : ℝ) ≤ -1 := by linarith
        calc C_out * K ^ P_big * β ^ (2 * s ^ 2 + 1 - ν * (P_big : ℝ))
            ≤ β * β ^ (-1 : ℝ) := mul_le_mul hCK_le (Real.rpow_le_rpow_of_exponent_le hβ1 hexp_le)
              (by positivity) hβ0.le
          _ = 1 := by rw [Real.rpow_neg_one, mul_inv_cancel₀ hβ0.ne']
      have h1st : ∀ (r₁ : Fin N) (z : Tor d L), z ∈ boxT x₀ A →
          z ∉ blockedAtLayer hL bt.hd hN P (holeLayerDir dir (cycLayer s₀ (2 * d * r₁.val)) 0) ω →
          ∀ r' ≤ r,
            ∑ ξ : BitWalk d r', wWalk (pEdge β N) r' ξ *
              ∑ t : Fin r', aRound hL bt.hd hN β P ω x₀ A (layDir dir (cycLayer s₀ (2 * d * r₁.val))) t.val
                (roundWalkPos hL bt.hd hN P ω x₀ A (layDir dir (cycLayer s₀ (2 * d * r₁.val))) ξ z t.val t.isLt.le) ≤ b := by
        intro r₁ z hz hz_nb r' hr'
        have hexp := exp_sum_aRound_le_of_hyp bt hL hN hβ16 hCA1 hCd7 hN_big s₀ T₀ x₀ ω
          hA_nash hA_big_ge hLA hGood dir hP_ge1 hK_pos (hRmax_time r' (by omega))
          (hBoot_r r' hr') r₁ z hz hz_nb
        dsimp only [b]; linarith only [hexp, hCout_le1]
      have hord := ordered_prod_aRound_le hL bt.hd hN hβ0 hb0 s₀ T₀ ω x₀ A dir r h1st
      -- Now evaluate `uSeq r ≤ K / 2`:
      dsimp only [uSeq]; rw [if_pos hr]
      rw [Finset.sup'_le_iff]; intro q _
      dsimp only [ratio]; split_ifs with hq
      · set s_q := cycLayer s₀ (2 * d * q.1.val)
        set lay_q := layDir dir s_q
        -- Apply `Conjectures.EdgePublic.TothForcedTransportMoments` to `a(ξ, t) = aRound t (X_t)`:
        have hFT := (Conjectures.EdgePublic.TothForcedTransportMoments r P_big hP_pos
          (BitWalk d r) (wWalk (pEdge β N) r)
          (fun ξ t => aRound hL bt.hd hN β P ω x₀ A lay_q t.val
            (roundWalkPos hL bt.hd hN P ω x₀ A lay_q ξ q.2.1 t.val t.isLt.le))
          b (wWalk_nonneg hp0 hp1 r) (wWalk_sum_eq_one _ r) hb0
          (fun ξ t => aRound_bounds hL bt.hd hN hβ0 hN_big P ω x₀ A lay_q t.val _)
          (fun k hk => hord k (Finset.mem_Icc.mp hk).1 q.1 q.2.1 hq.1 hq.2 r le_rfl)).2.1
        have hB_Lp : (∑ ξ : BitWalk d r, wWalk (pEdge β N) r ξ *
              (2 * ∑ t : Fin r, aRound hL bt.hd hN β P ω x₀ A lay_q t.val
                (roundWalkPos hL bt.hd hN P ω x₀ A lay_q ξ q.2.1 t.val t.isLt.le)) ^ P_big) ^ (1 / (P_big : ℝ)) ≤
            2 * F_P * (1 + b) := by
          have hmul : ∑ ξ : BitWalk d r, wWalk (pEdge β N) r ξ *
                (2 * ∑ t : Fin r, aRound hL bt.hd hN β P ω x₀ A lay_q t.val
                  (roundWalkPos hL bt.hd hN P ω x₀ A lay_q ξ q.2.1 t.val t.isLt.le)) ^ P_big ≤
              (2 ^ P_big * (P_big.factorial : ℝ)) * (1 + b) ^ P_big := by
            have hrew : ∑ ξ : BitWalk d r, wWalk (pEdge β N) r ξ *
                  (2 * ∑ t : Fin r, aRound hL bt.hd hN β P ω x₀ A lay_q t.val
                    (roundWalkPos hL bt.hd hN P ω x₀ A lay_q ξ q.2.1 t.val t.isLt.le)) ^ P_big =
                2 ^ P_big * ∑ ξ : BitWalk d r, wWalk (pEdge β N) r ξ *
                  (∑ t : Fin r, aRound hL bt.hd hN β P ω x₀ A lay_q t.val
                    (roundWalkPos hL bt.hd hN P ω x₀ A lay_q ξ q.2.1 t.val t.isLt.le)) ^ P_big := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ξ _; rw [mul_pow]; ring
            rw [hrew, mul_assoc]
            exact mul_le_mul_of_nonneg_left hFT (by positivity)
          have hrp := Real.rpow_le_rpow
            (Finset.sum_nonneg fun ξ _ => mul_nonneg (wWalk_nonneg hp0 hp1 r ξ) (pow_nonneg
              (mul_nonneg (by norm_num) (Finset.sum_nonneg fun t _ =>
                (aRound_bounds hL bt.hd hN hβ0 hN_big P ω x₀ A lay_q t.val _).1)) _))
            hmul (by positivity : (0 : ℝ) ≤ 1 / (P_big : ℝ))
          refine hrp.trans_eq ?_
          rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_natCast (2 : ℝ) P_big, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_natCast (1 + b) P_big, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 + b),
            mul_one_div_cancel (Nat.cast_pos.mpr hP_pos).ne', Real.rpow_one, Real.rpow_one]
        -- Clean bias `8 * d^2 * r * p^2 ≤ 1`:
        have hbias_le1 : 8 * (d : ℝ) ^ 2 * (r : ℝ) * (pEdge β N) ^ 2 ≤ 1 := by
          have hp_div : pEdge β N ≤ β / (N : ℝ) := pEdge_le_div
          have hr_time := hRmax_time r hr
          have h1 : (r : ℝ) * (pEdge β N) ^ 2 ≤ (2 * β ^ s) * (β / (N : ℝ)) := by
            calc (r : ℝ) * (pEdge β N) ^ 2 ≤ (r : ℝ) * (β / (N : ℝ)) ^ 2 :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp0 hp_div 2) (Nat.cast_nonneg r)
              _ = ((r : ℝ) * β / (N : ℝ)) * (β / (N : ℝ)) := by ring
              _ ≤ (2 * β ^ s) * (β / (N : ℝ)) := mul_le_mul_of_nonneg_right hr_time (by positivity)
          have hβs1 : β ^ s * β = β ^ (s + 1) := by rw [Real.rpow_add hβ0, Real.rpow_one]
          calc 8 * (d : ℝ) ^ 2 * (r : ℝ) * (pEdge β N) ^ 2
              = 8 * (d : ℝ) ^ 2 * ((r : ℝ) * (pEdge β N) ^ 2) := by ring
            _ ≤ 8 * (d : ℝ) ^ 2 * ((2 * β ^ s) * (β / (N : ℝ))) := mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = (16 * (d : ℝ) ^ 2 * (β ^ s * β)) / (N : ℝ) := by ring
            _ = (16 * (d : ℝ) ^ 2 * β ^ (s + 1)) / (N : ℝ) := by rw [hβs1]
            _ ≤ 1 := (div_le_one hN0).mpr hN_bias
        -- Combine via Minkowski on `abs_walk_disp_le_mart_add_drift`!
        have hLp_tot : (∑ ξ : BitWalk d r, wWalk (pEdge β N) r ξ *
              |(liftT x₀ (roundWalkPos hL bt.hd hN P ω x₀ A lay_q ξ q.2.1 r le_rfl) q.2.2 : ℝ) -
                (liftT x₀ q.2.1 q.2.2 : ℝ)| ^ P_big) ^ (1 / (P_big : ℝ)) ≤
            C_mart * (1 + Real.sqrt ((r : ℝ) * β / (N : ℝ))) + 1 + 2 * F_P * (1 + b) := by
          let fM : BitWalk d r → ℝ := fun ξ => |martSum hL bt.hd hN β P ω x₀ A lay_q r ξ q.2.1 q.2.2|
          let fB : BitWalk d r → ℝ := fun ξ => 2 * ∑ t : Fin r, aRound hL bt.hd hN β P ω x₀ A lay_q t.val
            (roundWalkPos hL bt.hd hN P ω x₀ A lay_q ξ q.2.1 t.val t.isLt.le)
          have hfM_nn : ∀ ξ, 0 ≤ fM ξ := fun _ => abs_nonneg _
          have hfB_nn : ∀ ξ, 0 ≤ fB ξ := fun ξ => mul_nonneg (by norm_num) (Finset.sum_nonneg fun t _ =>
            (aRound_bounds hL bt.hd hN hβ0 hN_big P ω x₀ A lay_q t.val _).1)
          have hpt : ∀ ξ : BitWalk d r,
              |(liftT x₀ (roundWalkPos hL bt.hd hN P ω x₀ A lay_q ξ q.2.1 r le_rfl) q.2.2 : ℝ) -
                (liftT x₀ q.2.1 q.2.2 : ℝ)| ≤ (fM ξ + 1) + fB ξ := fun ξ => by
            have h1 := abs_walk_disp_le_mart_add_drift hL bt.hd hN hβ0 P ω x₀ hLA_half dir s_q r ξ q.2.1 q.2.2
            dsimp only [fM, fB]; linarith only [h1, hbias_le1]
          have hsum_le := Finset.sum_le_sum (s := (Finset.univ : Finset (BitWalk d r))) fun ξ _ =>
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hpt ξ) P_big) (wWalk_nonneg hp0 hp1 r ξ)
          have hrp := Real.rpow_le_rpow (Finset.sum_nonneg fun ξ _ =>
            mul_nonneg (wWalk_nonneg hp0 hp1 r ξ) (pow_nonneg (abs_nonneg _) _)) hsum_le (by positivity : (0 : ℝ) ≤ 1 / (P_big : ℝ))
          have hmink1 := finite_Lp_minkowski (wWalk (pEdge β N) r) (fun ξ => fM ξ + 1) fB
            (wWalk_nonneg hp0 hp1 r) (fun ξ => by linarith only [hfM_nn ξ]) hfB_nn hP_ge1
          have hmink2 := finite_Lp_minkowski (wWalk (pEdge β N) r) fM (fun _ => 1)
            (wWalk_nonneg hp0 hp1 r) hfM_nn (fun _ => zero_le_one) hP_ge1
          have h1const : (∑ ξ : BitWalk d r, wWalk (pEdge β N) r ξ * (1 : ℝ) ^ P_big) ^ (1 / (P_big : ℝ)) = 1 := by
            simp [wWalk_sum_eq_one]
          rw [h1const] at hmink2
          have hmart := martingale_Lp_le hL bt.hd hN hβ0 P ω x₀ hLA_half dir s_q r q.2.1 q.2.2 hP_ge1
          linarith only [hrp, hmink1, hmink2, hmart, hB_Lp]
        -- Divide by `β^(1/4) + √(r*β/N)`:
        rw [div_le_iff₀ (by positivity : 0 < β ^ ((1 : ℝ) / 4) + Real.sqrt ((r : ℝ) * β / (N : ℝ)))]
        have hβ14 : 1 ≤ β ^ ((1 : ℝ) / 4) := Real.one_le_rpow hβ1 (by norm_num)
        have hrem_le : 1 + 2 * F_P * (1 + b) ≤ 2 * β ^ ((1 : ℝ) / 4) := by
          have hthr : (2 + 4 * F_P + 2 * F_P * C_in) ^ (6 : ℕ) ≤ β :=
            ((le_max_right _ _).trans (le_max_right _ _)).trans hβ
          have h16_le : 2 + 4 * F_P + 2 * F_P * C_in ≤ β ^ ((3 : ℝ) / 16) := by
            have h6 := Real.rpow_le_rpow (by positivity) hthr (by norm_num : (0 : ℝ) ≤ 1 / 6)
            rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (by positivity), show ((6 : ℕ) : ℝ) * (1 / 6) = 1 by norm_num,
              Real.rpow_one] at h6
            exact h6.trans (Real.rpow_le_rpow_of_exponent_le hβ1 (by norm_num))
          have hβ16_ge1 : 1 ≤ β ^ ((1 : ℝ) / 16) := Real.one_le_rpow hβ1 (by norm_num)
          have hprod_β : β ^ ((3 : ℝ) / 16) * β ^ ((1 : ℝ) / 16) = β ^ ((1 : ℝ) / 4) := by
            rw [← Real.rpow_add hβ0]; congr 1; norm_num
          have h1 : 1 + 2 * F_P * (1 + b) ≤ (2 + 4 * F_P + 2 * F_P * C_in) * β ^ ((1 : ℝ) / 16) := by
            dsimp only [b]; linarith only [hβ16_ge1, mul_le_mul_of_nonneg_left hβ16_ge1 hFP_pos.le]
          calc 1 + 2 * F_P * (1 + b) ≤ (2 + 4 * F_P + 2 * F_P * C_in) * β ^ ((1 : ℝ) / 16) := h1
            _ ≤ β ^ ((3 : ℝ) / 16) * β ^ ((1 : ℝ) / 16) := mul_le_mul_of_nonneg_right h16_le (by positivity)
            _ = β ^ ((1 : ℝ) / 4) := hprod_β
            _ ≤ 2 * β ^ ((1 : ℝ) / 4) := by linarith only [hβ14]
        have hK2 : K / 2 = C_mart + 2 := by dsimp only [K]; ring
        rw [hK2]
        linarith only [hLp_tot, hrem_le, mul_le_mul_of_nonneg_left hβ14 hCmart_pos.le, Real.sqrt_nonneg ((r : ℝ) * β / (N : ℝ))]
      · positivity
    · dsimp only [uSeq]; rw [if_neg hr]; positivity
  have hclosure : ∀ r : ℕ, uSeq r ≤ K / 2 := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      apply hguard_u
      intro t ht
      cases t with
      | zero => exact hu0
      | succ t => linarith only [ih t ht, hstep_u t]
  -- Deduce `E[rhoZ ^ P_big] ≤ ((d : ℝ) * (K/2) * denom)^P_big`, then Jensen down to `pReq ≤ P_big`!
  have hcoord_Pbig : ∀ i : Fin d,
      ∑ ξ : BitWalk d R, wWalk (pEdge β N) R ξ *
        |(liftT x₀ (roundWalkPos hL bt.hd hN P ω x₀ A (layDir dir (cycLayer s₀ (2 * d * r₀.val))) ξ u R le_rfl) i : ℝ) -
         (liftT x₀ u i : ℝ)| ^ P_big ≤
      ((K / 2) * (β ^ ((1 : ℝ) / 4) + Real.sqrt ((R : ℝ) * β / (N : ℝ)))) ^ P_big := by
    intro i
    have h1 := hclosure R
    dsimp only [uSeq] at h1; rw [if_pos hR_le_max] at h1
    have h2 := (Finset.le_sup' (ratio R) (Finset.mem_univ (r₀, u, i))).trans h1
    dsimp only [ratio] at h2; rw [if_pos ⟨hu, hu_nb⟩] at h2
    have h3 := (div_le_iff₀ (by positivity : 0 < β ^ ((1 : ℝ) / 4) + Real.sqrt ((R : ℝ) * β / (N : ℝ)))).mp h2
    have hnn : 0 ≤ ∑ ξ : BitWalk d R, wWalk (pEdge β N) R ξ *
        |(liftT x₀ (roundWalkPos hL bt.hd hN P ω x₀ A (layDir dir (cycLayer s₀ (2 * d * r₀.val))) ξ u R le_rfl) i : ℝ) -
         (liftT x₀ u i : ℝ)| ^ P_big :=
      Finset.sum_nonneg fun ξ _ => mul_nonneg (wWalk_nonneg hp0 hp1 R ξ) (pow_nonneg (abs_nonneg _) _)
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hnn _) h3 P_big
    rw [← Real.rpow_natCast _ P_big, ← Real.rpow_mul hnn,
      one_div_mul_cancel (Nat.cast_pos.mpr hP_pos).ne', Real.rpow_one] at hpow
    exact hpow
  set S_den : ℝ := β ^ ((1 : ℝ) / 4) + Real.sqrt ((R : ℝ) * β / (N : ℝ))
  have hSden_pos : 0 < S_den := by dsimp only [S_den]; positivity
  have hrho_Pbig : ∑ ξ : BitWalk d R, wWalk (pEdge β N) R ξ *
        (rhoZ (liftT x₀ (roundWalkPos hL bt.hd hN P ω x₀ A (layDir dir (cycLayer s₀ (2 * d * r₀.val))) ξ u R le_rfl))
          (liftT x₀ u)) ^ P_big ≤
      (C_D8 * S_den) ^ P_big := by
    have hd_pow : (d : ℝ) ≤ (d : ℝ) ^ P_big := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by linarith
      simpa using pow_le_pow_right₀ hd1 hP_ge1
    calc ∑ ξ : BitWalk d R, wWalk (pEdge β N) R ξ *
          (rhoZ (liftT x₀ (roundWalkPos hL bt.hd hN P ω x₀ A (layDir dir (cycLayer s₀ (2 * d * r₀.val))) ξ u R le_rfl))
            (liftT x₀ u)) ^ P_big
        ≤ ∑ ξ : BitWalk d R, wWalk (pEdge β N) R ξ *
            ∑ i : Fin d, |(liftT x₀ (roundWalkPos hL bt.hd hN P ω x₀ A (layDir dir (cycLayer s₀ (2 * d * r₀.val))) ξ u R le_rfl) i : ℝ) -
              (liftT x₀ u i : ℝ)| ^ P_big :=
          Finset.sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_left (rhoZ_pow_le_sum_coord_pow _ _ hP_ge1)
            (wWalk_nonneg hp0 hp1 R ξ)
      _ = ∑ i : Fin d, ∑ ξ : BitWalk d R, wWalk (pEdge β N) R ξ *
            |(liftT x₀ (roundWalkPos hL bt.hd hN P ω x₀ A (layDir dir (cycLayer s₀ (2 * d * r₀.val))) ξ u R le_rfl) i : ℝ) -
              (liftT x₀ u i : ℝ)| ^ P_big := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      _ ≤ ∑ _i : Fin d, ((K / 2) * S_den) ^ P_big := Finset.sum_le_sum (fun i _ => hcoord_Pbig i)
      _ = (d : ℝ) * ((K / 2) * S_den) ^ P_big := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (d : ℝ) ^ P_big * ((K / 2) * S_den) ^ P_big := mul_le_mul_of_nonneg_right hd_pow (by positivity)
      _ = (C_D8 * S_den) ^ P_big := by dsimp only [C_D8]; rw [← mul_pow]; congr 1; ring
  -- Jensen / Hölder monotonicity from `P_big` down to `pReq ≤ P_big`:
  -- `Y^pReq ≤ (C_D8 * S_den)^pReq * (1 + (Y / (C_D8 * S_den))^P_big)`? Even tighter: `x^pReq ≤ 1 + x^P_big` loses a factor `2`,
  -- OR exact Jensen: `E[Y^pReq]^(1/pReq) ≤ E[Y^P_big]^(1/P_big)` via `Real.sum_mul_rpow_le` / `ConvexOn.map_sum_le`!
  have hY_jens : (∑ ξ : BitWalk d R, wWalk (pEdge β N) R ξ *
        (rhoZ (liftT x₀ (roundWalkPos hL bt.hd hN P ω x₀ A (layDir dir (cycLayer s₀ (2 * d * r₀.val))) ξ u R le_rfl))
          (liftT x₀ u)) ^ pReq) ≤
      (C_D8 * S_den) ^ pReq := by
    let q : ℝ := (P_big : ℝ) / (pReq : ℝ)
    have hpReq_pos : (0 : ℝ) < (pReq : ℝ) := by exact_mod_cast (show 0 < pReq by omega)
    have hq1 : 1 ≤ q := (one_le_div hpReq_pos).mpr (by exact_mod_cast hP_ge_req)
    have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ => t ^ q) := convexOn_rpow hq1
    have hjen := hconv.map_sum_le (t := Finset.univ)
      (w := wWalk (pEdge β N) R)
      (p := fun ξ => (rhoZ (liftT x₀ (roundWalkPos hL bt.hd hN P ω x₀ A (layDir dir (cycLayer s₀ (2 * d * r₀.val))) ξ u R le_rfl))
          (liftT x₀ u)) ^ pReq)
      (fun ξ _ => wWalk_nonneg hp0 hp1 R ξ) (wWalk_sum_eq_one _ R)
      (fun ξ _ => Set.mem_Ici.mpr (pow_nonneg (rhoZ_nonneg _ _) _))
    simp only [smul_eq_mul] at hjen
    have hpow_eq : ∀ ξ : BitWalk d R,
        ((rhoZ (liftT x₀ (roundWalkPos hL bt.hd hN P ω x₀ A (layDir dir (cycLayer s₀ (2 * d * r₀.val))) ξ u R le_rfl))
          (liftT x₀ u)) ^ pReq) ^ q =
        (rhoZ (liftT x₀ (roundWalkPos hL bt.hd hN P ω x₀ A (layDir dir (cycLayer s₀ (2 * d * r₀.val))) ξ u R le_rfl))
          (liftT x₀ u)) ^ P_big := fun ξ => by
      rw [← Real.rpow_natCast _ pReq, ← Real.rpow_mul (rhoZ_nonneg _ _),
        show (pReq : ℝ) * q = (P_big : ℝ) by dsimp only [q]; field_simp, Real.rpow_natCast]
    simp_rw [hpow_eq] at hjen
    have hcomb := hjen.trans hrho_Pbig
    have hrp := Real.rpow_le_rpow
      (Real.rpow_nonneg (Finset.sum_nonneg fun ξ _ => mul_nonneg (wWalk_nonneg hp0 hp1 R ξ) (pow_nonneg (rhoZ_nonneg _ _) _)) _)
      hcomb (by positivity : (0 : ℝ) ≤ 1 / q)
    rw [← Real.rpow_mul (Finset.sum_nonneg fun ξ _ => mul_nonneg (wWalk_nonneg hp0 hp1 R ξ) (pow_nonneg (rhoZ_nonneg _ _) _)),
      mul_one_div_cancel (by linarith : q ≠ 0), Real.rpow_one,
      ← Real.rpow_natCast (C_D8 * S_den) P_big, ← Real.rpow_mul (by positivity),
      show (P_big : ℝ) * (1 / q) = (pReq : ℝ) by dsimp only [q]; field_simp, Real.rpow_natCast] at hrp
    exact hrp
  exact hY_jens

end
end TothOCW

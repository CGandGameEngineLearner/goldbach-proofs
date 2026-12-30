import Mathlib
import Conjectures.EdgePublic.TothArcDiscrepancyRate.TorusModel
import Conjectures.EdgePublic.TothArcDiscrepancyRate.TreeSparsity
import Conjectures.EdgePublic.TothArcDiscrepancyRate.LatticeNash
import Conjectures.EdgePublic.TothArcDiscrepancyRate.Rank1Det
import Conjectures.EdgePublic.TothArcDiscrepancyRate.SwitchEntropy
import Conjectures.EdgePublic.TothArcDiscrepancyRate.DiscreteExposureBase
import Conjectures.EdgePublic.TothArcDiscrepancyRate.DiscreteExposure
import Conjectures.EdgePublic.TothArcDiscrepancyRate.DetourFlowEnergy
import Conjectures.EdgePublic.TothArcDiscrepancyRate.DetourFlowBounds
import Conjectures.EdgePublic.TothArcDiscrepancyRate.DetourFlowPairing
import Conjectures.EdgePublic.TothArcDiscrepancyRate.SparsityBootstrapBase

/-!
# Section 5 Continuity Bootstrap (eq 8) and Section 9.1 Backward Induction (eq 27)

Pure Mathlib finite-sum formalization importing `SparsityBootstrapBase`:
1. Explicit dimension/temperature constants `p_boot`, `C0_boot`, `p_eff`, `β₀_boot`,
   `B_boot`, `k_boot`, `L₀_boot`, `N₀_boot`.
2. Continuity bootstrap closure lemma on `[q_min, 1]`, `k_boot`-point separation Markov bound
   for `G_T`, and `W_S` exponential Markov transfer from layer `m > n` to `G_T`.
3. Backward induction from `n = N_top` down to `k_boot` proving:
   - `sparsity_eq27` (eq (27) for all `n ≥ k_boot` and `q ≥ B_boot * n / V`)
   - `sparsity_eq8_high_q` (eq (8) for all `q ∈ [L⁻¹, 1]`)
   - `bL_le_half_of_q_ge` (`bL ≤ p_boot β ≤ 1 / 2`)
   - `prob_blocked_frac_gt_le`, `prob_not_GT_le` (`P(¬ G_T) ≤ (p_boot β)^(2d)`)
   - `sparsity_on_GT_all_sizes`, `sparsity_on_GT_expBlocked_all_sizes` (unrestricted-size `G_T` sparsity).
-/

namespace Conjectures.EdgePublic.TothArcDiscrepancyRate.SparsityBootstrap

open Finset
open Conjectures.EdgePublic.TothArcDiscrepancyRate.TorusModel
open Conjectures.EdgePublic.TothArcDiscrepancyRate.LatticeNashFlows
  (torusDist torusDist_self torusDist_comm torusDist_triangle card_torusBall_le)
open Conjectures.EdgePublic.TothArcDiscrepancyRate.Rank1Det
open Conjectures.EdgePublic.TothArcDiscrepancyRate.CyclicFourierFejer
open Conjectures.EdgePublic.TothArcDiscrepancyRate.DiscreteExposureBase
open Conjectures.EdgePublic.TothArcDiscrepancyRate.DiscreteExposure
open Conjectures.EdgePublic.TothArcDiscrepancyRate.DetourFlowEnergy
open Conjectures.EdgePublic.TothArcDiscrepancyRate.DetourFlowPairing
open Conjectures.EdgePublic.TothArcDiscrepancyRate.SparsityBootstrapBase

/-! ## Section 1: Explicit Bootstrap Constants and Elementary Bounds -/

noncomputable def p_boot (β : ℝ) : ℝ := β ^ (-(9 / 10 : ℝ))

noncomputable def C0_boot (d : ℕ) : ℝ := max (16 * C17 d) 1

noncomputable def p_eff (d : ℕ) (β : ℝ) : ℝ := p_boot β * Real.exp (8 * C0_boot d)

private noncomputable def K_A (d : ℕ) : ℝ := 150 * (d : ℝ)

private noncomputable def k1b (d : ℕ) : ℕ := Nat.ceil (2 / ξ10 d)

noncomputable def β₀_boot (d : ℕ) : ℝ :=
  let c1a := 24 * C17 d * C10 d * (K_A d) ^ d * Real.exp (16 * (d : ℝ) * C0_boot d)
  let c1b := 24 * C17 d * C10 d * (((k1b d).factorial : ℝ) / (c10 d) ^ (k1b d))
  let c2 := 12 * C17 d
  let c3 := 24 * C17 d
  let c4 := (12 * C17 d * M0_sp d * (2 * K_A d) ^ α_sp) ^ 2
  let c5 := (12 * C17 d * C16s d * (K_A d) ^ α_sp) ^ 20
  let cth := (Real.exp (8 * C0_boot d) / p_thresh d) ^ 2
  max 16 (max (max c1a c1b) (max (max c2 c3) (max (max c4 c5) cth)))

noncomputable def B_boot (d : ℕ) (β : ℝ) : ℝ := C0_boot d / p_boot β

noncomputable def k_boot (d : ℕ) (β : ℝ) : ℕ :=
  max (2 * d) (Nat.ceil (10 * (d : ℝ) * Real.log (1 / p_boot β)) + 1)

noncomputable def N_top (d l : ℕ) : ℕ :=
  Nat.ceil (M0_sp d * (1 + (l + 3 : ℝ)) ^ α_sp)

noncomputable def L₀_boot (d : ℕ) (β : ℝ) : ℕ :=
  max (40 * A_boot d β)
    (max (Nat.ceil (2 * B_boot d β * (M0_sp d + 1)) + 4)
      (max (Nat.ceil (((k_boot d β : ℝ) ^ 2 * (4 * (k_boot d β : ℝ) ^ 20 + 1) ^ d) /
        (p_boot β) ^ (k_boot d β)) + 4)
        ((k_boot d β) ^ 20 + 4)))

noncomputable def N₀_boot (d l : ℕ) (β : ℝ) : ℕ := N17 d l (A_boot d β) β

lemma C0_boot_ge_one (d : ℕ) : 1 ≤ C0_boot d := le_max_right _ _

lemma C0_boot_ge_16_C17 (d : ℕ) : 16 * C17 d ≤ C0_boot d := le_max_left _ _

lemma β₀_boot_ge_16 (d : ℕ) : 16 ≤ β₀_boot d := le_max_left _ _

lemma β₀_boot_gt_one (d : ℕ) : 1 < β₀_boot d := lt_of_lt_of_le (by norm_num) (β₀_boot_ge_16 d)

lemma p_boot_pos {β : ℝ} (hβ : 0 < β) : 0 < p_boot β := Real.rpow_pos_of_pos hβ _

lemma p_boot_le_one {β : ℝ} (hβ : 1 ≤ β) : p_boot β ≤ 1 := by
  unfold p_boot
  have h := Real.rpow_le_rpow_of_nonpos zero_lt_one hβ (by norm_num : -(9 / 10 : ℝ) ≤ 0)
  simpa using h

lemma p_boot_le_quarter {d : ℕ} {β : ℝ} (hβ : β₀_boot d ≤ β) : p_boot β ≤ 1 / 4 := by
  have h16 : (16 : ℝ) ≤ β := (β₀_boot_ge_16 d).trans hβ
  have h1 : p_boot β ≤ β ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h2 : β ^ (-(1 / 2 : ℝ)) ≤ (16 : ℝ) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) h16 (by norm_num)
  have h3 : (16 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 4 := by
    rw [show (16 : ℝ) = (4 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
      show (2 : ℝ) * -(1 / 2 : ℝ) = -1 by ring, Real.rpow_neg_one]; norm_num
  linarith

lemma p_boot_le_p_eff (d : ℕ) {β : ℝ} (hβ : 0 < β) : p_boot β ≤ p_eff d β := by
  unfold p_eff
  have hexp : 1 ≤ Real.exp (8 * C0_boot d) := Real.one_le_exp (by linarith [C0_boot_ge_one d])
  nlinarith [p_boot_pos hβ]

lemma p_eff_pos (d : ℕ) {β : ℝ} (hβ : 0 < β) : 0 < p_eff d β :=
  mul_pos (p_boot_pos hβ) (Real.exp_pos _)

lemma p_eff_le_p_thresh {d : ℕ} {β : ℝ} (hβ : β₀_boot d ≤ β) : p_eff d β ≤ p_thresh d := by
  have hβ1 : 1 ≤ β := by linarith [β₀_boot_ge_16 d]
  have hcth : (Real.exp (8 * C0_boot d) / p_thresh d) ^ 2 ≤ β := by
    unfold β₀_boot at hβ
    exact le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _)))) hβ
  have hth_pos := p_thresh_pos d
  have hsqrt : Real.exp (8 * C0_boot d) / p_thresh d ≤ β ^ (1 / 2 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hcth (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.rpow_two, ← Real.rpow_mul (by positivity), show (2 : ℝ) * (1 / 2 : ℝ) = 1 by ring,
      Real.rpow_one] at h1
    exact h1
  have hpb : p_boot β ≤ β ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hβ1 (by norm_num)
  have hinv : β ^ (-(1 / 2 : ℝ)) = (β ^ (1 / 2 : ℝ))⁻¹ := Real.rpow_neg (by linarith) _
  unfold p_eff
  have h1 : p_boot β * Real.exp (8 * C0_boot d) ≤ (β ^ (1 / 2 : ℝ))⁻¹ * Real.exp (8 * C0_boot d) := by
    rw [← hinv]; exact mul_le_mul_of_nonneg_right hpb (Real.exp_nonneg _)
  have h2 : (β ^ (1 / 2 : ℝ))⁻¹ * Real.exp (8 * C0_boot d) ≤ p_thresh d := by
    rw [inv_mul_eq_div, div_le_iff₀ (Real.rpow_pos_of_pos (by linarith) _)]
    have h3 := (div_le_iff₀ hth_pos).mp hsqrt
    linarith
  exact h1.trans h2

lemma p_boot_le_p_thresh {d : ℕ} {β : ℝ} (hβ : β₀_boot d ≤ β) : p_boot β ≤ p_thresh d :=
  (p_boot_le_p_eff d (by linarith [β₀_boot_ge_16 d])).trans (p_eff_le_p_thresh hβ)

private lemma A_boot_bounds {d : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ : 1 ≤ β) :
    β ≤ (A_boot d β : ℝ) ∧ (A_boot d β : ℝ) ≤ K_A d * β := by
  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  constructor
  · have h1 := sixteen_e_d_beta_le_A_boot d β
    have h16 : (1 : ℝ) ≤ 16 * Real.exp 1 * (d : ℝ) := by
      have := mul_le_mul he1 hd3 (by norm_num) (by linarith); linarith
    have h2 := mul_le_mul_of_nonneg_right h16 (by linarith : 0 ≤ β)
    linarith
  · unfold A_boot A0 K_A
    push_cast
    have hceil : (Nat.ceil (16 * Real.exp 1 * (d : ℝ) * β) : ℝ) < 16 * Real.exp 1 * (d : ℝ) * β + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    nlinarith

private lemma sq_le_two_mul_two_pow (n : ℕ) : (n : ℝ) ^ 2 ≤ 2 * (2 : ℝ) ^ n := by
  have hnat : n ^ 2 ≤ 2 * 2 ^ n := by
    induction n with
    | zero => norm_num
    | succ k ih =>
      rcases k with _ | _ | _ | k'
      · norm_num
      · norm_num
      · norm_num
      · have h1 : (k' + 3 + 1) ^ 2 ≤ 2 * (k' + 3) ^ 2 := by
          have : (k' + 3 + 1) ^ 2 + (k' ^ 2 + 4 * k' + 2) = 2 * (k' + 3) ^ 2 := by ring
          omega
        calc (k' + 3 + 1) ^ 2 ≤ 2 * (k' + 3) ^ 2 := h1
          _ ≤ 2 * (2 * 2 ^ (k' + 3)) := Nat.mul_le_mul_left 2 ih
          _ = 2 * 2 ^ (k' + 3 + 1) := by rw [pow_succ']; ring
  exact_mod_cast hnat

/-- Core numeric inequality: for `β ≥ β₀_boot d` and sparse `T` with `|T| * (V⁻¹ / q) ≤ p_boot β / C0_boot d`,
the entire eq (17) RHS with `p := p_eff d β` and `P_notG ≤ (p_boot β)^(2 * d)` is `≤ p_boot β / 2`! -/
private lemma eq17_rhs_le_half_p_boot {d l : ℕ} (hd : 3 ≤ d) {β q : ℝ}
    (hβ : β₀_boot d ≤ β) (_hq0 : 0 < q)
    (T : Finset (X d l)) (hTsp : IsSparseTorus d l (M0_sp d) α_sp T)
    (hT_q : (T.card : ℝ) * ((V d l : ℝ)⁻¹ / q) ≤ p_boot β / C0_boot d)
    {P_notG : ℝ} (hPG : P_notG ≤ (p_boot β) ^ (2 * d)) :
    let A := A_boot d β
    let b_T : ℕ := T.sup (fun i => (T.filter (fun j => torusDist d (l + 3) i j ≤ A)).card)
    let Δ_A : ℝ := C10 d * ((A : ℝ) ^ d * (p_eff d β) ^ (2 * d) + Real.exp (-c10 d * (A : ℝ) ^ (ξ10 d)))
    C17 d * (Δ_A + P_notG + (1 / 2 : ℝ) ^ A + (b_T : ℝ) * β ^ (-(d : ℝ) / 2) +
      C16s d * (A : ℝ) ^ α_sp / β + (T.card : ℝ) * ((V d l : ℝ)⁻¹ / q)) ≤ p_boot β / 2 := by
  intro A b_T Δ_A
  have hβ16 : 16 ≤ β := (β₀_boot_ge_16 d).trans hβ
  have hβ1 : 1 ≤ β := by linarith
  have hβpos : 0 < β := by linarith
  have hpb_pos : 0 < p_boot β := p_boot_pos hβpos
  have hC17_pos : 0 < C17 d := C17_pos hd
  have hC10_pos : 0 < C10 d := C10_pos (by omega)
  have hM0_nn : 0 ≤ M0_sp d := le_trans zero_le_one (le_max_right _ _)
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  obtain ⟨hA_lo, hA_hi⟩ := A_boot_bounds hd hβ1
  -- Extract the 6 lower bounds on `β` from `β₀_boot d ≤ β`:
  have hβ' := hβ; unfold β₀_boot at hβ'
  have hc1a : 24 * C17 d * C10 d * (K_A d) ^ d * Real.exp (16 * (d : ℝ) * C0_boot d) ≤ β :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hβ'
  have hc1b : 24 * C17 d * C10 d * (((k1b d).factorial : ℝ) / (c10 d) ^ (k1b d)) ≤ β :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hβ'
  have hc2 : 12 * C17 d ≤ β :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hβ'
  have hc3 : 24 * C17 d ≤ β :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hβ'
  have hc4 : (12 * C17 d * M0_sp d * (2 * K_A d) ^ α_sp) ^ 2 ≤ β :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _))))) hβ'
  have hc5 : (12 * C17 d * C16s d * (K_A d) ^ α_sp) ^ 20 ≤ β :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _))))) hβ'
  have hpb_div : p_boot β / β = β ^ (-(9 / 10 : ℝ) + -1) := by
    unfold p_boot; rw [div_eq_mul_inv _ β, ← Real.rpow_neg_one β, ← Real.rpow_add hβpos]
  -- Term 1a: `C17 d * C10 d * A^d * (p_eff d β)^(2*d) ≤ p_boot β / 24`
  have ht1a : C17 d * (C10 d * ((A : ℝ) ^ d * (p_eff d β) ^ (2 * d))) ≤ p_boot β / 24 := by
    have hAd : (A : ℝ) ^ d ≤ (K_A d) ^ d * β ^ d := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg A) hA_hi d
    have hpeff : (p_eff d β) ^ (2 * d) = (p_boot β) ^ (2 * d) * Real.exp (16 * (d : ℝ) * C0_boot d) := by
      unfold p_eff; rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    have hβpow : β ^ d * (p_boot β) ^ (2 * d) ≤ p_boot β / β := by
      rw [hpb_div]; unfold p_boot
      rw [← Real.rpow_natCast β d, ← Real.rpow_natCast (β ^ (-(9 / 10 : ℝ))) (2 * d),
        ← Real.rpow_mul (le_of_lt hβpos), ← Real.rpow_add hβpos]
      apply Real.rpow_le_rpow_of_exponent_le hβ1
      push_cast; linarith
    calc C17 d * (C10 d * ((A : ℝ) ^ d * (p_eff d β) ^ (2 * d)))
        ≤ C17 d * (C10 d * (((K_A d) ^ d * β ^ d) * ((p_boot β) ^ (2 * d) * Real.exp (16 * (d : ℝ) * C0_boot d)))) := by
          rw [hpeff]; gcongr
      _ = (C17 d * C10 d * (K_A d) ^ d * Real.exp (16 * (d : ℝ) * C0_boot d)) * (β ^ d * (p_boot β) ^ (2 * d)) := by ring
      _ ≤ (C17 d * C10 d * (K_A d) ^ d * Real.exp (16 * (d : ℝ) * C0_boot d)) * (p_boot β / β) :=
          mul_le_mul_of_nonneg_left hβpow (by unfold K_A; positivity)
      _ ≤ p_boot β / 24 := by
          rw [mul_div_assoc', div_le_div_iff₀ hβpos (by norm_num : (0 : ℝ) < 24)]
          have hmul := mul_le_mul_of_nonneg_right hc1a (le_of_lt hpb_pos); linarith
  -- Term 1b: `C17 d * C10 d * exp(-c10 d * A^(ξ10 d)) ≤ p_boot β / 24`
  have ht1b : C17 d * (C10 d * Real.exp (-c10 d * (A : ℝ) ^ (ξ10 d))) ≤ p_boot β / 24 := by
    have hξpos := ξ10_pos (by omega : 1 ≤ d)
    have hApow : β ^ (ξ10 d) ≤ (A : ℝ) ^ (ξ10 d) := Real.rpow_le_rpow (le_of_lt hβpos) hA_lo (le_of_lt hξpos)
    have hexp1 : Real.exp (-c10 d * (A : ℝ) ^ (ξ10 d)) ≤ Real.exp (-c10 d * β ^ (ξ10 d)) :=
      Real.exp_le_exp.mpr (by have := mul_le_mul_of_nonneg_left hApow (le_of_lt (c10_pos d)); linarith)
    have hexp2 := exp_neg_le_div_rpow (c10_pos d) hξpos hβ1 (2 : ℝ)
    have hβ2 : β ^ (-(2 : ℝ)) ≤ p_boot β / β := by
      rw [hpb_div]; exact Real.rpow_le_rpow_of_exponent_le hβ1 (by norm_num)
    calc C17 d * (C10 d * Real.exp (-c10 d * (A : ℝ) ^ (ξ10 d)))
        ≤ C17 d * (C10 d * ((((k1b d).factorial : ℝ) / (c10 d) ^ (k1b d)) * β ^ (-(2 : ℝ)))) := by
          gcongr; exact hexp1.trans hexp2
      _ ≤ (C17 d * C10 d * (((k1b d).factorial : ℝ) / (c10 d) ^ (k1b d))) * (p_boot β / β) := by
          rw [← mul_assoc, ← mul_assoc]
          exact mul_le_mul_of_nonneg_left hβ2 (by have := c10_pos d; positivity)
      _ ≤ p_boot β / 24 := by
          rw [mul_div_assoc', div_le_div_iff₀ hβpos (by norm_num : (0 : ℝ) < 24)]
          have hmul := mul_le_mul_of_nonneg_right hc1b (le_of_lt hpb_pos); linarith
  -- Term 2: `C17 d * P_notG ≤ p_boot β / 12`
  have ht2 : C17 d * P_notG ≤ p_boot β / 12 := by
    have hpow : (p_boot β) ^ (2 * d) ≤ p_boot β / β := by
      rw [hpb_div]; unfold p_boot
      rw [← Real.rpow_natCast (β ^ (-(9 / 10 : ℝ))) (2 * d), ← Real.rpow_mul (le_of_lt hβpos)]
      apply Real.rpow_le_rpow_of_exponent_le hβ1
      push_cast; linarith
    calc C17 d * P_notG ≤ C17 d * (p_boot β) ^ (2 * d) := mul_le_mul_of_nonneg_left hPG (le_of_lt hC17_pos)
      _ ≤ C17 d * (p_boot β / β) := mul_le_mul_of_nonneg_left hpow (le_of_lt hC17_pos)
      _ ≤ p_boot β / 12 := by
          rw [mul_div_assoc', div_le_div_iff₀ hβpos (by norm_num : (0 : ℝ) < 12)]
          have hmul := mul_le_mul_of_nonneg_right hc2 (le_of_lt hpb_pos); linarith
  -- Term 3: `C17 d * (1 / 2)^A ≤ p_boot β / 12`
  have ht3 : C17 d * (1 / 2 : ℝ) ^ A ≤ p_boot β / 12 := by
    have h2A : (1 / 2 : ℝ) ^ A ≤ 2 / β ^ 2 := by
      have hsq := sq_le_two_mul_two_pow A
      have hA_sq : β ^ 2 ≤ (A : ℝ) ^ 2 := pow_le_pow_left₀ (le_of_lt hβpos) hA_lo 2
      rw [one_div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hβ2 : 2 / β ^ 2 ≤ 2 * (p_boot β / β) := by
      have h1 : β ^ (-(2 : ℝ)) ≤ p_boot β / β := by
        rw [hpb_div]; exact Real.rpow_le_rpow_of_exponent_le hβ1 (by norm_num)
      have h2 : 1 / β ^ 2 = β ^ (-(2 : ℝ)) := by
        rw [Real.rpow_neg (le_of_lt hβpos), Real.rpow_two, one_div]
      rw [show 2 / β ^ 2 = 2 * (1 / β ^ 2) by ring, h2]; linarith
    calc C17 d * (1 / 2 : ℝ) ^ A ≤ C17 d * (2 * (p_boot β / β)) :=
          mul_le_mul_of_nonneg_left (h2A.trans hβ2) (le_of_lt hC17_pos)
      _ ≤ p_boot β / 12 := by
          rw [show C17 d * (2 * (p_boot β / β)) = (2 * C17 d * p_boot β) / β by ring,
            div_le_div_iff₀ hβpos (by norm_num : (0 : ℝ) < 12)]
          have hmul := mul_le_mul_of_nonneg_right hc3 (le_of_lt hpb_pos); linarith
  -- Term 4: `C17 d * (b_T * β^(-d/2)) ≤ p_boot β / 12`
  have ht4 : C17 d * ((b_T : ℝ) * β ^ (-(d : ℝ) / 2)) ≤ p_boot β / 12 := by
    have hbT_le : (b_T : ℝ) ≤ M0_sp d * (2 * K_A d) ^ α_sp * β ^ α_sp := by
      have h1 : (b_T : ℝ) ≤ M0_sp d * (1 + (A : ℝ)) ^ α_sp := by
        by_cases hTne : T.Nonempty
        · obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image T (fun i => (T.filter (fun j => torusDist d (l + 3) i j ≤ A)).card) hTne
          have hbe : b_T = (T.filter (fun j => torusDist d (l + 3) i₀ j ≤ A)).card :=
            le_antisymm (Finset.sup_le fun i hi => hmax i hi) (Finset.le_sup (f := fun i => (T.filter (fun j => torusDist d (l + 3) i j ≤ A)).card) hi₀)
          rw [hbe]; exact hTsp i₀ A
        · have hTe : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hTne
          subst hTe; simp [b_T]; exact mul_nonneg hM0_nn (Real.rpow_nonneg (by positivity) _)
      have h2 : (1 + (A : ℝ)) ^ α_sp ≤ (2 * K_A d) ^ α_sp * β ^ α_sp := by
        rw [← Real.mul_rpow (by unfold K_A; positivity) (le_of_lt hβpos)]
        apply Real.rpow_le_rpow (by positivity) _ (by unfold α_sp; norm_num)
        have hKA : 1 ≤ K_A d := by unfold K_A; linarith
        have hKβ : 1 ≤ K_A d * β := by
          have := mul_le_mul hKA hβ1 (by norm_num) (by linarith); linarith
        linarith
      exact h1.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 hM0_nn)
    have hpow : β ^ α_sp * β ^ (-(d : ℝ) / 2) ≤ p_boot β * β ^ (-(1 / 2 : ℝ)) := by
      unfold p_boot; rw [← Real.rpow_add hβpos, ← Real.rpow_add hβpos]
      apply Real.rpow_le_rpow_of_exponent_le hβ1
      unfold α_sp; linarith
    have hsqrt_c4 : 12 * C17 d * M0_sp d * (2 * K_A d) ^ α_sp ≤ β ^ (1 / 2 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by unfold K_A; positivity) hc4 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_two, ← Real.rpow_mul (by unfold K_A; positivity), show (2 : ℝ) * (1 / 2 : ℝ) = 1 by ring,
        Real.rpow_one] at h1
      exact h1
    have hinv : β ^ (-(1 / 2 : ℝ)) = (β ^ (1 / 2 : ℝ))⁻¹ := Real.rpow_neg (le_of_lt hβpos) _
    calc C17 d * ((b_T : ℝ) * β ^ (-(d : ℝ) / 2))
        ≤ C17 d * ((M0_sp d * (2 * K_A d) ^ α_sp * β ^ α_sp) * β ^ (-(d : ℝ) / 2)) := by gcongr
      _ = (C17 d * M0_sp d * (2 * K_A d) ^ α_sp) * (β ^ α_sp * β ^ (-(d : ℝ) / 2)) := by ring
      _ ≤ (C17 d * M0_sp d * (2 * K_A d) ^ α_sp) * (p_boot β * β ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hpow (by unfold K_A; positivity)
      _ ≤ p_boot β / 12 := by
          rw [hinv, show (C17 d * M0_sp d * (2 * K_A d) ^ α_sp) * (p_boot β * (β ^ (1 / 2 : ℝ))⁻¹) =
              (C17 d * M0_sp d * (2 * K_A d) ^ α_sp * p_boot β) / β ^ (1 / 2 : ℝ) by ring,
            div_le_div_iff₀ (Real.rpow_pos_of_pos hβpos _) (by norm_num : (0 : ℝ) < 12)]
          have hmul := mul_le_mul_of_nonneg_right hsqrt_c4 (le_of_lt hpb_pos); linarith
  -- Term 5: `C17 d * (C16s d * A^α_sp / β) ≤ p_boot β / 12`
  have ht5 : C17 d * (C16s d * (A : ℝ) ^ α_sp / β) ≤ p_boot β / 12 := by
    have hAα : (A : ℝ) ^ α_sp ≤ (K_A d) ^ α_sp * β ^ α_sp := by
      rw [← Real.mul_rpow (by unfold K_A; positivity) (le_of_lt hβpos)]
      exact Real.rpow_le_rpow (Nat.cast_nonneg A) hA_hi (by unfold α_sp; norm_num)
    have hpow : β ^ α_sp / β = p_boot β * β ^ (-(1 / 20 : ℝ)) := by
      unfold p_boot α_sp
      rw [div_eq_mul_inv _ β, ← Real.rpow_neg_one β, ← Real.rpow_add hβpos, ← Real.rpow_add hβpos]
      congr 1; norm_num
    have hroot_c5 : 12 * C17 d * C16s d * (K_A d) ^ α_sp ≤ β ^ (1 / 20 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by have := C16s_pos hd; unfold K_A; positivity) hc5 (by norm_num : (0 : ℝ) ≤ 1 / 20)
      rw [← Real.rpow_natCast _ 20, ← Real.rpow_mul (by have := C16s_pos hd; unfold K_A; positivity),
        show ((20 : ℕ) : ℝ) * (1 / 20 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
      exact h1
    have hinv : β ^ (-(1 / 20 : ℝ)) = (β ^ (1 / 20 : ℝ))⁻¹ := Real.rpow_neg (le_of_lt hβpos) _
    calc C17 d * (C16s d * (A : ℝ) ^ α_sp / β)
        ≤ C17 d * (C16s d * ((K_A d) ^ α_sp * β ^ α_sp) / β) := by have := C16s_pos hd; gcongr
      _ = (C17 d * C16s d * (K_A d) ^ α_sp) * (β ^ α_sp / β) := by ring
      _ = (C17 d * C16s d * (K_A d) ^ α_sp) * (p_boot β * (β ^ (1 / 20 : ℝ))⁻¹) := by rw [hpow, hinv]
      _ ≤ p_boot β / 12 := by
          rw [show (C17 d * C16s d * (K_A d) ^ α_sp) * (p_boot β * (β ^ (1 / 20 : ℝ))⁻¹) =
              (C17 d * C16s d * (K_A d) ^ α_sp * p_boot β) / β ^ (1 / 20 : ℝ) by ring,
            div_le_div_iff₀ (Real.rpow_pos_of_pos hβpos _) (by norm_num : (0 : ℝ) < 12)]
          have hmul := mul_le_mul_of_nonneg_right hroot_c5 (le_of_lt hpb_pos); linarith
  -- Term 6: `C17 d * (|T| * (V⁻¹ / q)) ≤ p_boot β / 12`
  have ht6 : C17 d * ((T.card : ℝ) * ((V d l : ℝ)⁻¹ / q)) ≤ p_boot β / 12 := by
    have hC0_pos : 0 < C0_boot d := lt_of_lt_of_le zero_lt_one (C0_boot_ge_one d)
    calc C17 d * ((T.card : ℝ) * ((V d l : ℝ)⁻¹ / q))
        ≤ C17 d * (p_boot β / C0_boot d) := mul_le_mul_of_nonneg_left hT_q (le_of_lt hC17_pos)
      _ ≤ p_boot β / 12 := by
          rw [mul_div_assoc', div_le_div_iff₀ hC0_pos (by norm_num : (0 : ℝ) < 12)]
          have hmul := mul_le_mul_of_nonneg_right (C0_boot_ge_16_C17 d) (le_of_lt hpb_pos)
          linarith [mul_pos hC17_pos hpb_pos]
  have hΔ_split : C17 d * Δ_A = C17 d * (C10 d * ((A : ℝ) ^ d * (p_eff d β) ^ (2 * d))) +
      C17 d * (C10 d * Real.exp (-c10 d * (A : ℝ) ^ (ξ10 d))) := by dsimp only [Δ_A]; ring
  linarith

/-! ## Section 2: Continuity Closure, Sparse Size Cap, `G_T` Bound, and `W_S` Transfer -/

/-- Continuity bootstrap closure on `[q_min, 1]`. -/
private lemma continuity_bootstrap_Icc {q_min : ℝ} (_hq_le : q_min ≤ 1)
    {F : ℝ → ℝ} (hcont : Continuous F) (hF1 : F 1 ≤ 1 / 2)
    (hstep : ∀ q ∈ Set.Icc q_min 1, F q ≤ 1 → F q ≤ 1 / 2) :
    ∀ q ∈ Set.Icc q_min 1, F q ≤ 1 := by
  intro q hq
  by_contra hgt
  push Not at hgt
  have h34_mem : (3 / 4 : ℝ) ∈ Set.Icc (F 1) (F q) := ⟨by linarith, by linarith⟩
  obtain ⟨q₁, hq₁, hFq₁⟩ := intermediate_value_Icc' hq.2 hcont.continuousOn h34_mem
  have hq₁_in : q₁ ∈ Set.Icc q_min 1 := ⟨le_trans hq.1 hq₁.1, hq₁.2⟩
  have hle := hstep q₁ hq₁_in (by linarith)
  linarith

/-- Every sparse set `S` on `X d l` has cardinality at most `N_top d l`. -/
lemma sparse_card_le_N_top {d l : ℕ} {S : Finset (X d l)}
    (hS : IsSparseTorus d l (M0_sp d) α_sp S) : S.card ≤ N_top d l := by
  have hfilt : S.filter (fun y => torusDist d (l + 3) 0 y ≤ l + 3) = S := by
    rw [Finset.filter_eq_self]
    intro y _
    unfold torusDist; rw [Finset.sup_le_iff]; intro i _
    exact le_trans (min_le_left _ _) (le_of_lt (ZMod.val_lt _))
  have h1 := hS 0 (l + 3)
  rw [hfilt] at h1
  push_cast at h1
  have h2 : M0_sp d * (1 + ((l : ℝ) + 3)) ^ α_sp ≤ (N_top d l : ℝ) := Nat.le_ceil _
  exact_mod_cast (h1.trans h2)

/-- For `l + 3 ≥ L₀_boot d β`, `q_{N_top} = B_boot * N_top / V ≤ (l + 3)⁻¹ ≤ 1 / 2` and `k_boot ≤ N_top`. -/
private lemma L0_boot_props {d l : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ : β₀_boot d ≤ β)
    (hL : L₀_boot d β ≤ l + 3) :
    40 * A_boot d β ≤ l + 3 ∧
    B_boot d β * (N_top d l : ℝ) / (V d l : ℝ) ≤ ((l + 3 : ℝ)⁻¹) ∧
    B_boot d β * (N_top d l : ℝ) / (V d l : ℝ) ≤ 1 / 2 ∧
    k_boot d β ≤ N_top d l ∧
    ((k_boot d β : ℝ) ^ 2 * (4 * (k_boot d β : ℝ) ^ 20 + 1) ^ d) / (V d l : ℝ) ≤ (p_boot β) ^ (k_boot d β) := by
  have hβ1 : 1 ≤ β := by linarith [β₀_boot_ge_16 d]
  have hpb_pos : 0 < p_boot β := p_boot_pos (by linarith)
  have hB_pos : 0 < B_boot d β := div_pos (lt_of_lt_of_le zero_lt_one (C0_boot_ge_one d)) hpb_pos
  have hM0_ge1 : 1 ≤ M0_sp d := le_max_right _ _
  have h40 : 40 * A_boot d β ≤ l + 3 := le_trans (le_max_left _ _) hL
  have hL_B : Nat.ceil (2 * B_boot d β * (M0_sp d + 1)) + 4 ≤ l + 3 :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hL_sep : Nat.ceil (((k_boot d β : ℝ) ^ 2 * (4 * (k_boot d β : ℝ) ^ 20 + 1) ^ d) /
      (p_boot β) ^ (k_boot d β)) + 4 ≤ l + 3 :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL
  have hL_k : (k_boot d β) ^ 20 + 4 ≤ l + 3 :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL
  have hL4 : (4 : ℝ) ≤ (l + 3 : ℝ) := by exact_mod_cast (show 4 ≤ l + 3 by omega)
  have hLpos : (0 : ℝ) < (l + 3 : ℝ) := by linarith
  have hVpos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hV_ge_L3 : (l + 3 : ℝ) ^ 3 ≤ (V d l : ℝ) := by
    unfold V; push_cast
    exact pow_le_pow_right₀ (by linarith) hd
  have hV_ge_L : (l + 3 : ℝ) ≤ (V d l : ℝ) :=
    (le_self_pow₀ (by linarith : (1 : ℝ) ≤ (l + 3 : ℝ)) (by norm_num : 3 ≠ 0)).trans hV_ge_L3
  -- Bound `N_top`:
  have hNtop_le : (N_top d l : ℝ) ≤ 2 * (M0_sp d + 1) * (l + 3 : ℝ) := by
    have h1 : (N_top d l : ℝ) < M0_sp d * (1 + (l + 3 : ℝ)) ^ α_sp + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h2 : (1 + (l + 3 : ℝ)) ^ α_sp ≤ 1 + (l + 3 : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ 1 + (l + 3 : ℝ)) (by unfold α_sp; norm_num : α_sp ≤ 1)
      simpa using this
    nlinarith
  have hqN_le_invL : B_boot d β * (N_top d l : ℝ) / (V d l : ℝ) ≤ (l + 3 : ℝ)⁻¹ := by
    have hB_le : 2 * B_boot d β * (M0_sp d + 1) ≤ (l + 3 : ℝ) := by
      have h1 := Nat.le_ceil (2 * B_boot d β * (M0_sp d + 1))
      have h2 : (Nat.ceil (2 * B_boot d β * (M0_sp d + 1)) : ℝ) ≤ (l + 3 : ℝ) := by
        exact_mod_cast (show Nat.ceil (2 * B_boot d β * (M0_sp d + 1)) ≤ l + 3 by omega)
      exact h1.trans h2
    rw [div_le_iff₀ hVpos, inv_mul_eq_div, le_div_iff₀ hLpos]
    have hprod : B_boot d β * (N_top d l : ℝ) * (l + 3 : ℝ) ≤ (2 * B_boot d β * (M0_sp d + 1)) * (l + 3 : ℝ) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hNtop_le (le_of_lt hB_pos)
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hLpos)
      linarith
    have hprod2 : (2 * B_boot d β * (M0_sp d + 1)) * (l + 3 : ℝ) ^ 2 ≤ (l + 3 : ℝ) ^ 3 := by
      have h1 := mul_le_mul_of_nonneg_right hB_le (sq_nonneg (l + 3 : ℝ))
      linarith
    linarith
  have hqN_half : B_boot d β * (N_top d l : ℝ) / (V d l : ℝ) ≤ 1 / 2 := by
    have hinv : (l + 3 : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_eq_one_div, div_le_div_iff₀ hLpos (by norm_num)]; linarith
    exact hqN_le_invL.trans hinv
  have hk_le_Ntop : k_boot d β ≤ N_top d l := by
    have hk20 : ((k_boot d β : ℝ) ^ 20) ≤ 1 + (l + 3 : ℝ) := by
      exact_mod_cast (show (k_boot d β) ^ 20 ≤ 1 + (l + 3) by omega)
    have hrpow : (k_boot d β : ℝ) ≤ (1 + (l + 3 : ℝ)) ^ α_sp := by
      have h1 := Real.rpow_le_rpow (by positivity) hk20 (by unfold α_sp; norm_num : 0 ≤ α_sp)
      rw [← Real.rpow_natCast _ 20, ← Real.rpow_mul (Nat.cast_nonneg _),
        show ((20 : ℕ) : ℝ) * α_sp = 1 by unfold α_sp; norm_num, Real.rpow_one] at h1
      exact h1
    have hmul : (k_boot d β : ℝ) ≤ M0_sp d * (1 + (l + 3 : ℝ)) ^ α_sp := by nlinarith [Nat.cast_nonneg (α := ℝ) (k_boot d β)]
    have hceil : (k_boot d β : ℝ) ≤ (N_top d l : ℝ) := hmul.trans (Nat.le_ceil _)
    exact_mod_cast hceil
  have hsep : ((k_boot d β : ℝ) ^ 2 * (4 * (k_boot d β : ℝ) ^ 20 + 1) ^ d) / (V d l : ℝ) ≤ (p_boot β) ^ (k_boot d β) := by
    have h1 := Nat.le_ceil (((k_boot d β : ℝ) ^ 2 * (4 * (k_boot d β : ℝ) ^ 20 + 1) ^ d) / (p_boot β) ^ (k_boot d β))
    have h2 : (Nat.ceil (((k_boot d β : ℝ) ^ 2 * (4 * (k_boot d β : ℝ) ^ 20 + 1) ^ d) / (p_boot β) ^ (k_boot d β)) : ℝ) ≤ (l + 3 : ℝ) := by
      exact_mod_cast (show Nat.ceil (((k_boot d β : ℝ) ^ 2 * (4 * (k_boot d β : ℝ) ^ 20 + 1) ^ d) / (p_boot β) ^ (k_boot d β)) ≤ l + 3 by omega)
    have h3 : ((k_boot d β : ℝ) ^ 2 * (4 * (k_boot d β : ℝ) ^ 20 + 1) ^ d) / (p_boot β) ^ (k_boot d β) ≤ (V d l : ℝ) :=
      (h1.trans h2).trans hV_ge_L
    rw [div_le_iff₀ hVpos]
    have h4 := (div_le_iff₀ (pow_pos hpb_pos _)).mp h3
    linarith
  exact ⟨h40, hqN_le_invL, hqN_half, hk_le_Ntop, hsep⟩

open Classical in
/-- `k_boot`-point uniform tuple bound for `P(|blockedSeam| > 4 * p_boot β * V) ≤ (p_boot β)^(2 * d)`
assuming layer `k_boot d β` holds at `q`! -/
private lemma prob_not_Gseam_of_layer_k {d l N : ℕ} (hd : 3 ≤ d) {β q : ℝ}
    (hβ : β₀_boot d ≤ β) (hL : L₀_boot d β ≤ l + 3) (hN : N₀_boot d l β ≤ N)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hlayer : ∀ S : Finset (X d l), IsSparseTorus d l (M0_sp d) α_sp S → S.card ≤ k_boot d β →
      ∑ cfg : SwitchCfg d l N × SoftCfg d l,
        (if S ⊆ blockedSeam d l (permOf d l N cfg.1) cfg.2 then jointWeight d l N (β / (N : ℝ)) q cfg else 0) ≤
        (p_boot β) ^ S.card) :
    ∑ cfg : SwitchCfg d l N × SoftCfg d l,
      (if 4 * p_boot β * (V d l : ℝ) < ((blockedSeam d l (permOf d l N cfg.1) cfg.2).card : ℝ) then
        jointWeight d l N (β / (N : ℝ)) q cfg else 0) ≤
      (p_boot β) ^ (2 * d) := by
  have : NeZero (l + 3) := neZero_add_three l
  set k := k_boot d β
  set p_sw := β / (N : ℝ)
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : N_nash d l β ≤ N := le_trans (le_max_left _ _) hN
    unfold N_nash at this; exact Nat.cast_pos.mpr (by omega)
  have hβ1 : 1 ≤ β := by linarith [β₀_boot_ge_16 d]
  have hp_sw_nn : 0 ≤ p_sw := div_nonneg (by linarith) (le_of_lt hNpos)
  have hp_sw_le1 : p_sw ≤ 1 := by
    dsimp only [p_sw]; rw [div_le_one hNpos]
    have h1 : β ≤ (Nat.ceil β : ℝ) := Nat.le_ceil β
    have h2 : N_nash d l β ≤ N := le_trans (le_max_left _ _) hN
    have h3 : (Nat.ceil β : ℝ) ≤ (N : ℝ) := by unfold N_nash at h2; exact_mod_cast (show Nat.ceil β ≤ N by omega)
    linarith
  have hpb_pos : 0 < p_boot β := p_boot_pos (by linarith)
  have hpb_le1 : p_boot β ≤ 1 := p_boot_le_one hβ1
  have hVpos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hsep_bd := (L0_boot_props hd hβ hL).2.2.2.2
  have hk_ge2d : 2 * d ≤ k := le_max_left _ _
  have hk_pos : 1 ≤ k := by omega
  -- Markov on `(|blockedSeam| / V)^k`:
  have hmarkov : (4 * p_boot β) ^ k * ∑ cfg : SwitchCfg d l N × SoftCfg d l,
        (if 4 * p_boot β * (V d l : ℝ) < ((blockedSeam d l (permOf d l N cfg.1) cfg.2).card : ℝ) then
          jointWeight d l N p_sw q cfg else 0) ≤
      ∑ cfg : SwitchCfg d l N × SoftCfg d l,
        jointWeight d l N p_sw q cfg * (((blockedSeam d l (permOf d l N cfg.1) cfg.2).card : ℝ) / (V d l : ℝ)) ^ k := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro cfg _
    have hw := jointWeight_nonneg d l N hp_sw_nn hp_sw_le1 hq0 hq1 cfg
    by_cases hgt : 4 * p_boot β * (V d l : ℝ) < ((blockedSeam d l (permOf d l N cfg.1) cfg.2).card : ℝ)
    · simp only [hgt, ↓reduceIte]
      have hdiv : 4 * p_boot β ≤ ((blockedSeam d l (permOf d l N cfg.1) cfg.2).card : ℝ) / (V d l : ℝ) := by
        rw [le_div_iff₀ hVpos]; exact le_of_lt hgt
      have hpow := pow_le_pow_left₀ (by positivity) hdiv k
      nlinarith
    · simp only [hgt, ↓reduceIte, mul_zero]; exact mul_nonneg hw (by positivity)
  -- Expand `(|B| / V)^k` as average over tuples `x : Fin k → X d l`!
  have hexpand : (∑ cfg : SwitchCfg d l N × SoftCfg d l,
        jointWeight d l N p_sw q cfg * (((blockedSeam d l (permOf d l N cfg.1) cfg.2).card : ℝ) / (V d l : ℝ)) ^ k) =
      (1 / (V d l : ℝ) ^ k) * ∑ x : Fin k → X d l, ∑ cfg : SwitchCfg d l N × SoftCfg d l,
        if univ.image x ⊆ blockedSeam d l (permOf d l N cfg.1) cfg.2 then jointWeight d l N p_sw q cfg else 0 := by
    have hpt : ∀ cfg : SwitchCfg d l N × SoftCfg d l,
        (((blockedSeam d l (permOf d l N cfg.1) cfg.2).card : ℝ) / (V d l : ℝ)) ^ k =
        (1 / (V d l : ℝ) ^ k) * ∑ x : Fin k → X d l,
          if univ.image x ⊆ blockedSeam d l (permOf d l N cfg.1) cfg.2 then (1 : ℝ) else 0 := by
      intro cfg
      set B := blockedSeam d l (permOf d l N cfg.1) cfg.2
      have hcard : (∑ x : Fin k → X d l, if univ.image x ⊆ B then (1 : ℝ) else 0) = (B.card : ℝ) ^ k := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hf : univ.filter (fun x : Fin k → X d l => univ.image x ⊆ B) =
            Fintype.piFinset (fun _ : Fin k => B) := by
          ext x; simp [Fintype.mem_piFinset, Finset.image_subset_iff]
        rw [hf, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        push_cast; rfl
      rw [hcard, div_pow]; ring
    simp_rw [hpt, ← mul_assoc]
    have hpull : ∀ cfg : SwitchCfg d l N × SoftCfg d l,
        jointWeight d l N p_sw q cfg * (1 / (V d l : ℝ) ^ k) *
          ∑ x : Fin k → X d l, (if univ.image x ⊆ blockedSeam d l (permOf d l N cfg.1) cfg.2 then (1 : ℝ) else 0) =
        (1 / (V d l : ℝ) ^ k) * ∑ x : Fin k → X d l,
          if univ.image x ⊆ blockedSeam d l (permOf d l N cfg.1) cfg.2 then jointWeight d l N p_sw q cfg else 0 := by
      intro cfg; rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _
      split_ifs <;> ring
    simp_rw [hpull, ← Finset.mul_sum]
    congr 1; exact Finset.sum_comm
  -- Partition `x : Fin k → X d l` into well-separated (`> 2 * k^20`) and bad tuples!
  let isSep : (Fin k → X d l) → Prop := fun x =>
    ∀ r₁ r₂ : Fin k, r₁ ≠ r₂ → 2 * k ^ 20 < torusDist d (l + 3) (x r₁) (x r₂)
  have hsep_sparse : ∀ x : Fin k → X d l, isSep x →
      IsSparseTorus d l (M0_sp d) α_sp (univ.image x) ∧ (univ.image x).card = k := by
    intro x hx
    have hinj : Function.Injective x := by
      intro r₁ r₂ heq; by_contra hne
      have hgt := hx r₁ r₂ hne; rw [heq, torusDist_self] at hgt; omega
    have hcard : (univ.image x).card = k := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    refine ⟨fun z u => ?_, hcard⟩
    have hM0 : (1 : ℝ) ≤ M0_sp d := le_max_right _ _
    by_cases hu : u ≤ k ^ 20
    · have hc1 : ((univ.image x).filter (fun y => torusDist d (l + 3) z y ≤ u)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        rcases mem_image.mp (mem_filter.mp ha).1 with ⟨r₁, _, rfl⟩
        rcases mem_image.mp (mem_filter.mp hb).1 with ⟨r₂, _, rfl⟩
        by_contra hne
        have hrne : r₁ ≠ r₂ := fun h => hne (by rw [h])
        have hgt := hx r₁ r₂ hrne
        have htri := torusDist_triangle d (l + 3) (x r₁) z (x r₂)
        rw [torusDist_comm d (l + 3) (x r₁) z] at htri
        have ha' := (mem_filter.mp ha).2; have hb' := (mem_filter.mp hb).2; omega
      have h1 : (1 : ℝ) ≤ (1 + (u : ℝ)) ^ α_sp :=
        Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) u]) (by unfold α_sp; norm_num)
      have hc1R : (((univ.image x).filter (fun y => torusDist d (l + 3) z y ≤ u)).card : ℝ) ≤ 1 := by exact_mod_cast hc1
      nlinarith
    · have hle : ((univ.image x).filter (fun y => torusDist d (l + 3) z y ≤ u)).card ≤ k :=
        (Finset.card_filter_le _ _).trans (le_of_eq hcard)
      have hk20 : (k : ℝ) ^ 20 ≤ 1 + (u : ℝ) := by exact_mod_cast (show k ^ 20 ≤ 1 + u by omega)
      have hrpow : (k : ℝ) ≤ (1 + (u : ℝ)) ^ α_sp := by
        have h1 := Real.rpow_le_rpow (by positivity) hk20 (by unfold α_sp; norm_num : 0 ≤ α_sp)
        rw [← Real.rpow_natCast _ 20, ← Real.rpow_mul (Nat.cast_nonneg _),
          show ((20 : ℕ) : ℝ) * α_sp = 1 by unfold α_sp; norm_num, Real.rpow_one] at h1
        exact h1
      have hleR : (((univ.image x).filter (fun y => torusDist d (l + 3) z y ≤ u)).card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hle
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
  -- Count non-separated tuples!
  have hbad_card : ((univ : Finset (Fin k → X d l)).filter (fun x => ¬ isSep x)).card ≤
      k ^ 2 * (4 * k ^ 20 + 1) ^ d * (V d l) ^ (k - 1) := by
    let badPair : Fin k × Fin k → Finset (Fin k → X d l) := fun ⟨r₁, r₂⟩ =>
      if r₁ = r₂ then ∅ else univ.filter (fun x : Fin k → X d l => torusDist d (l + 3) (x r₁) (x r₂) ≤ 2 * k ^ 20)
    have hcov : (univ : Finset (Fin k → X d l)).filter (fun x => ¬ isSep x) ⊆
        (univ : Finset (Fin k × Fin k)).biUnion badPair := by
      intro x hx
      have hns := (mem_filter.mp hx).2
      unfold isSep at hns; push Not at hns
      rcases hns with ⟨r₁, r₂, hne, hle⟩
      exact mem_biUnion.mpr ⟨(r₁, r₂), mem_univ _, by simp [badPair, hne, hle]⟩
    have hpair_le : ∀ pr : Fin k × Fin k, (badPair pr).card ≤ (4 * k ^ 20 + 1) ^ d * (V d l) ^ (k - 1) := by
      rintro ⟨r₁, r₂⟩
      dsimp only [badPair]
      by_cases h12 : r₁ = r₂
      · simp [h12]
      · simp only [h12, ↓reduceIte]
        -- Fiber over `y = x r₁` and remaining coordinates `{r : Fin k // r ≠ r₂}`!
        let f : (Fin k → X d l) → ({r : Fin k // r ≠ r₂} → X d l) := fun x r => x r.1
        have hfib : ∀ g : {r : Fin k // r ≠ r₂} → X d l,
            ((univ.filter (fun x : Fin k → X d l => torusDist d (l + 3) (x r₁) (x r₂) ≤ 2 * k ^ 20)).filter
              (fun x => f x = g)).card ≤ (4 * k ^ 20 + 1) ^ d := by
          intro g
          have hinj : Set.InjOn (fun x : Fin k → X d l => x r₂)
              (((univ.filter (fun x : Fin k → X d l => torusDist d (l + 3) (x r₁) (x r₂) ≤ 2 * k ^ 20)).filter
                (fun x => f x = g)) : Set (Fin k → X d l)) := by
            intro x₁ hx₁ x₂ hx₂ heq
            have h1 := (mem_filter.mp hx₁).2; have h2 := (mem_filter.mp hx₂).2
            funext r
            by_cases hr : r = r₂
            · subst hr; exact heq
            · have := congrFun (h1.trans h2.symm) ⟨r, hr⟩; exact this
          have himg : ((univ.filter (fun x : Fin k → X d l => torusDist d (l + 3) (x r₁) (x r₂) ≤ 2 * k ^ 20)).filter
              (fun x => f x = g)).image (fun x => x r₂) ⊆
              univ.filter (fun y : X d l => torusDist d (l + 3) y (g ⟨r₁, h12⟩) ≤ 2 * k ^ 20) := by
            intro y hy
            rcases mem_image.mp hy with ⟨x, hx, rfl⟩
            have hfg := congrFun (mem_filter.mp hx).2 ⟨r₁, h12⟩
            have hd := (mem_filter.mp (mem_filter.mp hx).1).2
            rw [mem_filter]; refine ⟨mem_univ _, ?_⟩
            rw [torusDist_comm]; exact hfg ▸ hd
          calc _ = (((univ.filter (fun x : Fin k → X d l => torusDist d (l + 3) (x r₁) (x r₂) ≤ 2 * k ^ 20)).filter
                  (fun x => f x = g)).image (fun x => x r₂)).card := (Finset.card_image_of_injOn hinj).symm
            _ ≤ (univ.filter (fun y : X d l => torusDist d (l + 3) y (g ⟨r₁, h12⟩) ≤ 2 * k ^ 20)).card :=
                Finset.card_le_card himg
            _ ≤ (2 * (2 * k ^ 20) + 1) ^ d := card_torusBall_le d (l + 3) (g ⟨r₁, h12⟩) (2 * k ^ 20)
            _ = (4 * k ^ 20 + 1) ^ d := by ring_nf
        have hsum := Finset.card_eq_sum_card_fiberwise (f := f)
          (s := univ.filter (fun x : Fin k → X d l => torusDist d (l + 3) (x r₁) (x r₂) ≤ 2 * k ^ 20))
          (t := univ) (fun _ _ => mem_univ _)
        rw [hsum]
        calc ∑ g : {r : Fin k // r ≠ r₂} → X d l,
              ((univ.filter (fun x : Fin k → X d l => torusDist d (l + 3) (x r₁) (x r₂) ≤ 2 * k ^ 20)).filter
                (fun x => f x = g)).card
            ≤ ∑ _g : {r : Fin k // r ≠ r₂} → X d l, (4 * k ^ 20 + 1) ^ d := Finset.sum_le_sum fun g _ => hfib g
          _ = Fintype.card ({r : Fin k // r ≠ r₂} → X d l) * (4 * k ^ 20 + 1) ^ d := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
          _ = (4 * k ^ 20 + 1) ^ d * (V d l) ^ (k - 1) := by
              rw [Fintype.card_fun, card_X, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique, mul_comm]
    calc ((univ : Finset (Fin k → X d l)).filter (fun x => ¬ isSep x)).card
        ≤ ((univ : Finset (Fin k × Fin k)).biUnion badPair).card := Finset.card_le_card hcov
      _ ≤ ∑ pr : Fin k × Fin k, (badPair pr).card := Finset.card_biUnion_le
      _ ≤ ∑ _pr : Fin k × Fin k, ((4 * k ^ 20 + 1) ^ d * (V d l) ^ (k - 1)) := Finset.sum_le_sum fun pr _ => hpair_le pr
      _ = k ^ 2 * (4 * k ^ 20 + 1) ^ d * (V d l) ^ (k - 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]; ring
  -- Bound the expectation `E[(|B| / V)^k] ≤ 2 * (p_boot β)^k`!
  have hmoment : ∑ cfg : SwitchCfg d l N × SoftCfg d l,
        jointWeight d l N p_sw q cfg * (((blockedSeam d l (permOf d l N cfg.1) cfg.2).card : ℝ) / (V d l : ℝ)) ^ k ≤
      2 * (p_boot β) ^ k := by
    rw [hexpand]
    rw [← Finset.sum_filter_add_sum_filter_not (univ : Finset (Fin k → X d l)) isSep]
    have hgood_sum : ∑ x ∈ univ.filter isSep, ∑ cfg : SwitchCfg d l N × SoftCfg d l,
          (if univ.image x ⊆ blockedSeam d l (permOf d l N cfg.1) cfg.2 then jointWeight d l N p_sw q cfg else 0) ≤
        (V d l : ℝ) ^ k * (p_boot β) ^ k := by
      calc _ ≤ ∑ _x ∈ univ.filter isSep, (p_boot β) ^ k := Finset.sum_le_sum fun x hx => by
            obtain ⟨hsp, hcard⟩ := hsep_sparse x (mem_filter.mp hx).2
            simpa [hcard] using hlayer (univ.image x) hsp (le_of_eq hcard)
        _ = ((univ.filter isSep).card : ℝ) * (p_boot β) ^ k := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (V d l : ℝ) ^ k * (p_boot β) ^ k := by
            apply mul_le_mul_of_nonneg_right _ (pow_nonneg (le_of_lt hpb_pos) k)
            have hc : (univ.filter isSep).card ≤ (V d l) ^ k := by
              calc (univ.filter isSep).card ≤ (univ : Finset (Fin k → X d l)).card := Finset.card_filter_le _ _
                _ = (V d l) ^ k := by rw [Finset.card_univ, Fintype.card_fun, card_X, Fintype.card_fin]
            exact_mod_cast hc
    have hbad_sum : ∑ x ∈ univ.filter (fun x => ¬ isSep x), ∑ cfg : SwitchCfg d l N × SoftCfg d l,
          (if univ.image x ⊆ blockedSeam d l (permOf d l N cfg.1) cfg.2 then jointWeight d l N p_sw q cfg else 0) ≤
        (V d l : ℝ) ^ k * (p_boot β) ^ k := by
      have hterm1 : ∀ x : Fin k → X d l, ∑ cfg : SwitchCfg d l N × SoftCfg d l,
          (if univ.image x ⊆ blockedSeam d l (permOf d l N cfg.1) cfg.2 then jointWeight d l N p_sw q cfg else 0) ≤ 1 := by
        intro x
        calc _ ≤ ∑ cfg : SwitchCfg d l N × SoftCfg d l, jointWeight d l N p_sw q cfg :=
              Finset.sum_le_sum fun cfg _ => by
                split_ifs; exact le_rfl; exact jointWeight_nonneg d l N hp_sw_nn hp_sw_le1 hq0 hq1 cfg
          _ = 1 := sum_jointWeight_eq_one d l N p_sw q
      have hbadR : (((univ : Finset (Fin k → X d l)).filter (fun x => ¬ isSep x)).card : ℝ) ≤
          (k : ℝ) ^ 2 * (4 * (k : ℝ) ^ 20 + 1) ^ d * (V d l : ℝ) ^ (k - 1) := by
        exact_mod_cast hbad_card
      have hVk : (V d l : ℝ) ^ (k - 1) * (V d l : ℝ) = (V d l : ℝ) ^ k := by
        rw [← pow_succ, Nat.sub_add_cancel hk_pos]
      have hmul := mul_le_mul_of_nonneg_right hsep_bd (pow_nonneg (le_of_lt hVpos) k)
      have hdiv_eq : ((k : ℝ) ^ 2 * (4 * (k : ℝ) ^ 20 + 1) ^ d) / (V d l : ℝ) * (V d l : ℝ) ^ k =
          (k : ℝ) ^ 2 * (4 * (k : ℝ) ^ 20 + 1) ^ d * (V d l : ℝ) ^ (k - 1) := by
        rw [← hVk]; field_simp [ne_of_gt hVpos]
      rw [hdiv_eq] at hmul
      calc _ ≤ ∑ _x ∈ univ.filter (fun x => ¬ isSep x), (1 : ℝ) := Finset.sum_le_sum fun x _ => hterm1 x
        _ = (((univ : Finset (Fin k → X d l)).filter (fun x => ¬ isSep x)).card : ℝ) := by simp
        _ ≤ (V d l : ℝ) ^ k * (p_boot β) ^ k := by linarith
    have hsum_tot := add_le_add hgood_sum hbad_sum
    have h2eq : (V d l : ℝ) ^ k * (p_boot β) ^ k + (V d l : ℝ) ^ k * (p_boot β) ^ k =
        2 * ((V d l : ℝ) ^ k * (p_boot β) ^ k) := by ring
    rw [h2eq] at hsum_tot
    calc (1 / (V d l : ℝ) ^ k) * _ ≤ (1 / (V d l : ℝ) ^ k) * (2 * ((V d l : ℝ) ^ k * (p_boot β) ^ k)) :=
          mul_le_mul_of_nonneg_left hsum_tot (by positivity)
      _ = 2 * (p_boot β) ^ k := by field_simp [ne_of_gt (pow_pos hVpos k)]
  -- Divide Markov by `(4 * p_boot β)^k` and bound `2 / 4^k ≤ (p_boot β)^(2 * d)`!
  have hprob_le : ∑ cfg : SwitchCfg d l N × SoftCfg d l,
        (if 4 * p_boot β * (V d l : ℝ) < ((blockedSeam d l (permOf d l N cfg.1) cfg.2).card : ℝ) then
          jointWeight d l N p_sw q cfg else 0) ≤ 2 * (1 / 4 : ℝ) ^ k := by
    have h1 := hmarkov.trans hmoment
    have hpos : 0 < (4 * p_boot β) ^ k := pow_pos (by positivity) k
    have h2 := (le_div_iff₀' hpos).mpr h1
    have hrew : 2 * (p_boot β) ^ k / (4 * p_boot β) ^ k = 2 * (1 / 4 : ℝ) ^ k := by
      rw [mul_pow, one_div_pow]; field_simp [ne_of_gt (pow_pos hpb_pos k)]
    rwa [hrew] at h2
  have htail_le : 2 * (1 / 4 : ℝ) ^ k ≤ (p_boot β) ^ (2 * d) := by
    have hk_sub : 10 * (d : ℝ) * Real.log (1 / p_boot β) ≤ ((k - 1 : ℕ) : ℝ) := by
      have h1 : Nat.ceil (10 * (d : ℝ) * Real.log (1 / p_boot β)) + 1 ≤ k := le_max_right _ _
      have h2 := Nat.le_ceil (10 * (d : ℝ) * Real.log (1 / p_boot β))
      have h3 : (Nat.ceil (10 * (d : ℝ) * Real.log (1 / p_boot β)) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show Nat.ceil (10 * (d : ℝ) * Real.log (1 / p_boot β)) ≤ k - 1 by omega)
      exact h2.trans h3
    have h14 : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
      rw [Real.exp_neg, one_div, inv_le_inv₀ (by norm_num) (Real.exp_pos 1)]
      linarith [Real.exp_one_lt_d9]
    have hlog_nn : 0 ≤ Real.log (1 / p_boot β) :=
      Real.log_nonneg (by rw [one_le_div hpb_pos]; exact hpb_le1)
    have h2d_le : (2 * d : ℝ) * Real.log (1 / p_boot β) ≤ ((k - 1 : ℕ) : ℝ) := by nlinarith
    have hpow_step : 2 * (1 / 4 : ℝ) ^ k ≤ (1 / 4 : ℝ) ^ (k - 1) := by
      have hk1 : (1 / 4 : ℝ) ^ k = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ (k - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hk_pos]
      rw [hk1]; nlinarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 4 by norm_num) (k - 1)]
    have hexp_step : (1 / 4 : ℝ) ^ (k - 1) ≤ Real.exp (-((k - 1 : ℕ) : ℝ)) := by
      calc (1 / 4 : ℝ) ^ (k - 1) ≤ (Real.exp (-1)) ^ (k - 1) := pow_le_pow_left₀ (by norm_num) h14 (k - 1)
        _ = Real.exp (-((k - 1 : ℕ) : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    have hexp_pb : Real.exp (-((k - 1 : ℕ) : ℝ)) ≤ (p_boot β) ^ (2 * d) := by
      have hrhs : (p_boot β) ^ (2 * d) = Real.exp (-((2 * d : ℝ) * Real.log (1 / p_boot β))) := by
        rw [Real.log_div one_ne_zero (ne_of_gt hpb_pos), Real.log_one, zero_sub,
          show -((2 * (d : ℝ)) * -Real.log (p_boot β)) = ((2 * d : ℕ) : ℝ) * Real.log (p_boot β) by push_cast; ring,
          Real.exp_nat_mul, Real.exp_log hpb_pos]
      rw [hrhs]; exact Real.exp_le_exp.mpr (by linarith)
    exact hpow_step.trans (hexp_step.trans hexp_pb)
  exact hprob_le.trans htail_le

/-- Elementary inequality `Real.exp (-2 * x) ≤ 1 - x` for `0 ≤ x ≤ 1 / 2`. -/
private lemma exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ 2 * x by linarith) 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
  norm_num at hsum
  have hprod : 1 ≤ (1 + 2 * x + (2 * x) ^ 2 / 2) * (1 - x) := by nlinarith [sq_nonneg x]
  have hmul : 1 ≤ Real.exp (2 * x) * (1 - x) :=
    hprod.trans (mul_le_mul_of_nonneg_right hsum (by linarith))
  rw [show -2 * x = -(2 * x) by ring, Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
  linarith

open Classical in
/-- Transfer from already-proved layer `m = |S|` (at `q_m = B_boot * m / V ≤ 1 / 2`) to `G_T`-intersected
sparsity at ANY `q`, ANY `T`, and ANY slice `k ≤ N`! -/
private lemma transfer_GT_layer_m {d l N : ℕ} (hd : 3 ≤ d) (_hN : 1 ≤ N)
    {β q : ℝ} (hβ : β₀_boot d ≤ β) (hL : L₀_boot d β ≤ l + 3)
    (hp0 : 0 ≤ β / (N : ℝ)) (hp1 : β / (N : ℝ) ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (T : Finset (X d l)) (k : ℕ) (hk : k ≤ N)
    (S : Finset (X d l)) (hSsp : IsSparseTorus d l (M0_sp d) α_sp S)
    (hlayer_m : ∑ cfg : SwitchCfg d l N × SoftCfg d l,
        (if S ⊆ blockedAtSlice d l N cfg.1 cfg.2 k then
          jointWeight d l N (β / (N : ℝ)) (B_boot d β * (S.card : ℝ) / (V d l : ℝ)) cfg else 0) ≤
        (p_boot β) ^ S.card) :
    ∑ ex ∈ univ.filter (fun ex : Exposure d l N =>
        ((ex.blocked0.card : ℝ) ≤ 4 * p_boot β * (V d l : ℝ)) ∧ S ⊆ expBlocked ex (k * K_edge d l)),
      expProb d l N (β / (N : ℝ)) q T ex ≤ (p_eff d β) ^ S.card := by
  set p_sw := β / (N : ℝ)
  set m := S.card
  set q_m := B_boot d β * (m : ℝ) / (V d l : ℝ)
  have hβ1 : 1 ≤ β := by linarith [β₀_boot_ge_16 d]
  have hpb_pos : 0 < p_boot β := p_boot_pos (by linarith)
  have hVpos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hm_le : m ≤ N_top d l := sparse_card_le_N_top hSsp
  have hqm_nn : 0 ≤ q_m := by
    dsimp only [q_m, B_boot]; have := C0_boot_ge_one d; positivity
  have hqm_half : q_m ≤ 1 / 2 := by
    have h1 : q_m ≤ B_boot d β * (N_top d l : ℝ) / (V d l : ℝ) := by
      dsimp only [q_m]
      apply div_le_div_of_nonneg_right _ (le_of_lt hVpos)
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hm_le)
        (div_nonneg (le_trans zero_le_one (C0_boot_ge_one d)) (le_of_lt hpb_pos))
    exact h1.trans (L0_boot_props hd hβ hL).2.2.1
  -- Define `W_S ω` = total vertices in cycles of `permOf ω` hitting `S.image (partialSlicePerm ω k).symm`:
  let U_S : SwitchCfg d l N → Finset (X d l) := fun ω =>
    let S0 := S.image (partialSlicePerm d l N ω k).symm
    ((permCycles (permOf d l N ω)).filter (fun C => ¬ Disjoint C S0)).biUnion id
  have hsoft_qm : ∀ ω : SwitchCfg d l N,
      ∑ ξ : SoftCfg d l, (if S ⊆ blockedAtSlice d l N ω ξ k then softWeight d l q_m ξ else 0) =
        (1 - q_m) ^ (U_S ω).card := by
    intro ω
    let τ := partialSlicePerm d l N ω k
    have hiff : ∀ ξ : SoftCfg d l,
        S ⊆ blockedAtSlice d l N ω ξ k ↔ S.image τ.symm ⊆ blockedSeam d l (permOf d l N ω) ξ := by
      intro ξ; unfold blockedAtSlice
      constructor
      · intro hsub y hy
        rcases mem_image.mp hy with ⟨s, hs, rfl⟩
        rcases mem_image.mp (hsub hs) with ⟨z, hz, heq⟩
        have htz : τ.symm s = z := by rw [← heq]; exact τ.symm_apply_apply z
        rwa [htz]
      · intro hsub s hs
        exact mem_image.mpr ⟨τ.symm s, hsub (mem_image_of_mem τ.symm hs), τ.apply_symm_apply s⟩
    simp_rw [hiff]
    rw [sum_softWeight_subset_blockedSeam d l (permOf d l N ω) (S.image τ.symm) q_m]
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    dsimp only [U_S, τ]
    exact (Finset.card_biUnion (fun C₁ h1 C₂ h2 hne =>
      permCycles_disjoint _ (mem_filter.mp h1).1 (mem_filter.mp h2).1 hne)).symm
  -- Show that on `ex = extractExposure T ω ξ`, `G_T ex ∧ S ⊆ expBlocked ex (k * K)` implies `(U_S ω).card ≤ 4 * p_boot β * V`!
  have hdom : ∀ (ω : SwitchCfg d l N) (ξ : SoftCfg d l),
      let ex := extractExposure d l N T ω ξ
      ((ex.blocked0.card : ℝ) ≤ 4 * p_boot β * (V d l : ℝ)) ∧ S ⊆ expBlocked ex (k * K_edge d l) →
      ((U_S ω).card : ℝ) ≤ 4 * p_boot β * (V d l : ℝ) := by
    intro ω ξ ex ⟨hGT, hSsub⟩
    have hU_sub : U_S ω ⊆ ex.blocked0 := by
      intro y hy
      rcases mem_biUnion.mp hy with ⟨C, hCf, hyC⟩
      have hC := (mem_filter.mp hCf).1
      have hnd := (mem_filter.mp hCf).2
      rw [Finset.not_disjoint_iff] at hnd
      rcases hnd with ⟨z, hzC, hzS0⟩
      rcases mem_image.mp hzS0 with ⟨s, hsS, rfl⟩
      have hs_in := hSsub hsS
      have hB_eq := (expBlocked_extractExposure_eq d l N T ω ξ (k * K_edge d l)
        (Nat.mul_le_mul_right _ hk)).2
      rw [partStepPerm_slice d l N ω k hk] at hB_eq
      change s ∈ expBlocked (extractExposure d l N T ω ξ) (k * K_edge d l) at hs_in
      rw [hB_eq, mem_image] at hs_in
      rcases hs_in with ⟨w, hwB0, hτw⟩
      have hw_eq : (partialSlicePerm d l N ω k).symm s = w := by
        rw [← hτw]; exact (partialSlicePerm d l N ω k).symm_apply_apply w
      rw [hw_eq] at hzC
      have hCeq : cycleFinset (permOf d l N ω) w = C := by
        rcases mem_image.mp hC with ⟨r, _, rfl⟩
        exact cycleFinset_eq_of_mem _ hzC
      have hy_cyc : y ∈ cycleFinset (permOf d l N ω) w := hCeq.symm ▸ hyC
      have hceq2 : cycleFinset (permOf d l N ω) y = cycleFinset (permOf d l N ω) w :=
        cycleFinset_eq_of_mem _ hy_cyc
      have hwspec := (mem_filter.mp hwB0).2
      exact mem_filter.mpr ⟨mem_univ y, hceq2.symm ▸ hwspec⟩
    have hcard : ((U_S ω).card : ℝ) ≤ (ex.blocked0.card : ℝ) := by exact_mod_cast Finset.card_le_card hU_sub
    exact hcard.trans hGT
  -- Rewrite LHS via `sum_expProb_mul` and apply exponential Markov at `q_m`:
  have hlhs_eq : (∑ ex ∈ univ.filter (fun ex : Exposure d l N =>
        ((ex.blocked0.card : ℝ) ≤ 4 * p_boot β * (V d l : ℝ)) ∧ S ⊆ expBlocked ex (k * K_edge d l)),
        expProb d l N p_sw q T ex) =
      ∑ cfg : SwitchCfg d l N × SoftCfg d l,
        jointWeight d l N p_sw q cfg *
          if ((extractExposure d l N T cfg.1 cfg.2).blocked0.card : ℝ) ≤ 4 * p_boot β * (V d l : ℝ) ∧
              S ⊆ expBlocked (extractExposure d l N T cfg.1 cfg.2) (k * K_edge d l)
          then 1 else 0 := by
    rw [Finset.sum_filter]
    calc (∑ ex : Exposure d l N,
            if ((ex.blocked0.card : ℝ) ≤ 4 * p_boot β * (V d l : ℝ)) ∧ S ⊆ expBlocked ex (k * K_edge d l)
            then expProb d l N p_sw q T ex else 0)
        = ∑ ex : Exposure d l N, expProb d l N p_sw q T ex *
            if ((ex.blocked0.card : ℝ) ≤ 4 * p_boot β * (V d l : ℝ)) ∧ S ⊆ expBlocked ex (k * K_edge d l)
            then 1 else 0 := Finset.sum_congr rfl fun ex _ => by split_ifs <;> ring
      _ = _ := sum_expProb_mul d l N p_sw q T _
  rw [hlhs_eq]
  have h1 : (∑ cfg : SwitchCfg d l N × SoftCfg d l,
        jointWeight d l N p_sw q cfg *
          if ((extractExposure d l N T cfg.1 cfg.2).blocked0.card : ℝ) ≤ 4 * p_boot β * (V d l : ℝ) ∧
              S ⊆ expBlocked (extractExposure d l N T cfg.1 cfg.2) (k * K_edge d l)
          then 1 else 0) ≤
      ∑ ω : SwitchCfg d l N, bernWeight d l N p_sw ω *
        if ((U_S ω).card : ℝ) ≤ 4 * p_boot β * (V d l : ℝ) then 1 else 0 := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_le_sum; intro ω _
    calc (∑ ξ : SoftCfg d l, jointWeight d l N p_sw q (ω, ξ) *
            if ((extractExposure d l N T ω ξ).blocked0.card : ℝ) ≤ 4 * p_boot β * (V d l : ℝ) ∧
                S ⊆ expBlocked (extractExposure d l N T ω ξ) (k * K_edge d l) then 1 else 0)
        ≤ ∑ ξ : SoftCfg d l, jointWeight d l N p_sw q (ω, ξ) *
            if ((U_S ω).card : ℝ) ≤ 4 * p_boot β * (V d l : ℝ) then 1 else 0 := by
          apply Finset.sum_le_sum; intro ξ _
          apply mul_le_mul_of_nonneg_left _ (jointWeight_nonneg d l N hp0 hp1 hq0 hq1 (ω, ξ))
          split_ifs with hA hB hB
          · exact le_rfl
          · exact absurd (hdom ω ξ hA) hB
          · norm_num
          · exact le_rfl
      _ = bernWeight d l N p_sw ω * if ((U_S ω).card : ℝ) ≤ 4 * p_boot β * (V d l : ℝ) then 1 else 0 := by
          simp only [jointWeight, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, sum_softWeight_eq_one, one_mul]
  have h2 : Real.exp (-8 * C0_boot d * (m : ℝ)) *
        (∑ ω : SwitchCfg d l N, bernWeight d l N p_sw ω *
          if ((U_S ω).card : ℝ) ≤ 4 * p_boot β * (V d l : ℝ) then 1 else 0) ≤
      (p_boot β) ^ m := by
    have hexp_eq : Real.exp (-8 * C0_boot d * (m : ℝ)) = Real.exp (-2 * q_m * (4 * p_boot β * (V d l : ℝ))) := by
      congr 1; dsimp only [q_m, B_boot]; field_simp [ne_of_gt hpb_pos, ne_of_gt hVpos]; ring
    have hmarkov : Real.exp (-8 * C0_boot d * (m : ℝ)) *
          (∑ ω : SwitchCfg d l N, bernWeight d l N p_sw ω *
            if ((U_S ω).card : ℝ) ≤ 4 * p_boot β * (V d l : ℝ) then 1 else 0) ≤
        ∑ ω : SwitchCfg d l N, bernWeight d l N p_sw ω * (1 - q_m) ^ (U_S ω).card := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro ω _
      have hbw := bernWeight_nonneg d l N p_sw hp0 hp1 ω
      by_cases hU : ((U_S ω).card : ℝ) ≤ 4 * p_boot β * (V d l : ℝ)
      · simp only [hU, ↓reduceIte, mul_one]; rw [mul_comm, hexp_eq]
        apply mul_le_mul_of_nonneg_left _ hbw
        have h1qm_pos : 0 < 1 - q_m := by linarith
        have h1qm_le1 : 1 - q_m ≤ 1 := by linarith
        have ha : Real.exp (-2 * q_m * (4 * p_boot β * (V d l : ℝ))) ≤ (1 - q_m) ^ (4 * p_boot β * (V d l : ℝ)) := by
          rw [← Real.log_exp (-2 * q_m), ← Real.rpow_def_of_pos (Real.exp_pos (-2 * q_m)) (4 * p_boot β * (V d l : ℝ))]
          exact Real.rpow_le_rpow (Real.exp_nonneg _) (exp_neg_two_mul_le_one_sub hqm_nn hqm_half) (by positivity)
        have hb : (1 - q_m) ^ (4 * p_boot β * (V d l : ℝ)) ≤ (1 - q_m) ^ (U_S ω).card := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_ge h1qm_pos h1qm_le1 hU
        exact ha.trans hb
      · simp only [hU, ↓reduceIte, mul_zero]
        exact mul_nonneg hbw (pow_nonneg (by linarith) _)
    have hlayer_eq : (∑ ω : SwitchCfg d l N, bernWeight d l N p_sw ω * (1 - q_m) ^ (U_S ω).card) =
        ∑ cfg : SwitchCfg d l N × SoftCfg d l,
          if S ⊆ blockedAtSlice d l N cfg.1 cfg.2 k then jointWeight d l N p_sw q_m cfg else 0 := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro ω _
      rw [← hsoft_qm ω, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro ξ _; unfold jointWeight; split_ifs <;> ring
    rw [hlayer_eq] at hmarkov
    exact hmarkov.trans hlayer_m
  have h3 : (∑ ω : SwitchCfg d l N, bernWeight d l N p_sw ω *
        if ((U_S ω).card : ℝ) ≤ 4 * p_boot β * (V d l : ℝ) then 1 else 0) ≤
      (p_eff d β) ^ m := by
    have hmul := mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg (8 * C0_boot d * (m : ℝ)))
    rw [← mul_assoc, ← Real.exp_add, show 8 * C0_boot d * (m : ℝ) + -8 * C0_boot d * (m : ℝ) = 0 by ring,
      Real.exp_zero, one_mul] at hmul
    have hrhs : Real.exp (8 * C0_boot d * (m : ℝ)) * (p_boot β) ^ m = (p_eff d β) ^ m := by
      unfold p_eff; rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
    rwa [hrhs] at hmul
  exact h1.trans h3

/-! ## Section 3: Main Bootstrap Theorems (`sparsity_eq27`, `sparsity_eq8_high_q`, `bL_le_half_of_q_ge`, `G_T` Bounds) -/

/-- Continuity of `q ↦ P_q(S ⊆ blockedSeam)` for fixed finite `d, l, N, p_sw, S`. -/
private lemma continuous_prob_blockedSeam (d l N : ℕ) (p_sw : ℝ) (S : Finset (X d l)) :
    Continuous (fun q : ℝ =>
      ∑ cfg : SwitchCfg d l N × SoftCfg d l,
        if S ⊆ blockedSeam d l (permOf d l N cfg.1) cfg.2 then jointWeight d l N p_sw q cfg else 0) := by
  have hprod : ∀ ξ : SoftCfg d l, Continuous (fun q : ℝ => softWeight d l q ξ) := by
    intro ξ; unfold softWeight
    suffices ∀ s : Finset (X d l), Continuous (fun q : ℝ => ∏ x ∈ s, if ξ x then q else 1 - q) from this univ
    intro s; refine Finset.induction_on s continuous_const fun a s ha ih => ?_
    simp_rw [Finset.prod_insert ha]
    refine Continuous.mul ?_ ih
    cases ξ a
    · exact continuous_const.sub continuous_id
    · exact continuous_id
  suffices ∀ s : Finset (SwitchCfg d l N × SoftCfg d l),
      Continuous (fun q : ℝ => ∑ cfg ∈ s,
        if S ⊆ blockedSeam d l (permOf d l N cfg.1) cfg.2 then jointWeight d l N p_sw q cfg else 0) from this univ
  intro s; refine Finset.induction_on s continuous_const fun a s ha ih => ?_
  simp_rw [Finset.sum_insert ha]
  have hterm : Continuous (fun q => if S ⊆ blockedSeam d l (permOf d l N a.1) a.2 then jointWeight d l N p_sw q a else 0) := by
    by_cases h : S ⊆ blockedSeam d l (permOf d l N a.1) a.2
    · simp only [h, ↓reduceIte, jointWeight]; exact continuous_const.mul (hprod a.2)
    · simp only [h, ↓reduceIte]; exact continuous_const
  exact hterm.add ih

/-- At `q = 1`, `P_1(S ⊆ blockedSeam) = 0` for any nonempty `S`. -/
private lemma prob_blockedSeam_at_one (d l N : ℕ) (p_sw : ℝ) {S : Finset (X d l)} (hS : S.Nonempty) :
    (∑ cfg : SwitchCfg d l N × SoftCfg d l,
      if S ⊆ blockedSeam d l (permOf d l N cfg.1) cfg.2 then jointWeight d l N p_sw 1 cfg else 0) = 0 := by
  obtain ⟨x₀, hx₀⟩ := hS
  apply Finset.sum_eq_zero; intro ⟨ω, ξ⟩ _
  split_ifs with hsub
  · have hξ0 : ξ x₀ = false := (mem_blockedSeam_iff _ _ _ _ x₀).mp (hsub hx₀) x₀ (mem_cycleFinset_self _ x₀)
    have hsw0 : softWeight d l 1 ξ = 0 := by
      unfold softWeight; exact Finset.prod_eq_zero (mem_univ x₀) (by simp [hξ0])
    simp [jointWeight, hsw0]
  · rfl

/-- Helper: `q_min = B_boot * |T| / V ≤ q'` implies `|T| * (V⁻¹ / q') ≤ p_boot / C0_boot`. -/
private lemma card_mul_invV_div_q_le {d l : ℕ} {β q' : ℝ} (hβ : 0 < β) (hq'0 : 0 < q')
    {T : Finset (X d l)} (h1 : B_boot d β * (T.card : ℝ) / (V d l : ℝ) ≤ q') :
    (T.card : ℝ) * ((V d l : ℝ)⁻¹ / q') ≤ p_boot β / C0_boot d := by
  have hVpos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hpb_pos : 0 < p_boot β := p_boot_pos hβ
  have hC0_pos : 0 < C0_boot d := lt_of_lt_of_le zero_lt_one (C0_boot_ge_one d)
  rw [show (T.card : ℝ) * ((V d l : ℝ)⁻¹ / q') = (T.card : ℝ) / (q' * (V d l : ℝ)) by
    field_simp [ne_of_gt hq'0, ne_of_gt hVpos]]
  rw [div_le_div_iff₀ (mul_pos hq'0 hVpos) hC0_pos]
  have h2 := (div_le_iff₀ hVpos).mp h1
  dsimp only [B_boot] at h2; rw [div_mul_eq_mul_div] at h2
  have h3 := (div_le_iff₀ hpb_pos).mp h2
  linarith

/-- Helper: `r_T ≤ p_boot β / 2` implies `P(T ⊆ blockedSeam) / (p_boot β)^|T| ≤ 1 / 2`. -/
private lemma seam_ratio_le_half_of_rT {d l N : ℕ} {β p_sw q' : ℝ}
    (hβ : 0 < β) (hp0 : 0 ≤ p_sw) (hp1 : p_sw ≤ 1) (hq0 : 0 ≤ q') (hq1 : q' ≤ 1)
    {T : Finset (X d l)} (hTne : T.Nonempty)
    (hr_le : (1 / (T.card : ℝ)) * ∑ i ∈ T, ∑ ω : SwitchCfg d l N,
      bernWeight d l N p_sw ω * (1 - q') ^ returnTimeTo (permOf d l N ω) T i ≤ p_boot β / 2) :
    (∑ cfg : SwitchCfg d l N × SoftCfg d l,
      if T ⊆ blockedSeam d l (permOf d l N cfg.1) cfg.2 then jointWeight d l N p_sw q' cfg else 0) /
    (p_boot β) ^ T.card ≤ 1 / 2 := by
  have hpb_pos : 0 < p_boot β := p_boot_pos hβ
  have h5 := prob_subset_blockedSeam_le_eq5 d l N T hTne hp0 hp1 hq0 hq1
  have hr_nn : 0 ≤ (1 / (T.card : ℝ)) * ∑ i ∈ T, ∑ ω : SwitchCfg d l N,
      bernWeight d l N p_sw ω * (1 - q') ^ returnTimeTo (permOf d l N ω) T i :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun ω _ =>
      mul_nonneg (bernWeight_nonneg d l N p_sw hp0 hp1 ω) (pow_nonneg (by linarith) _))
  have hpow5 := pow_le_pow_left₀ hr_nn hr_le T.card
  have hhalf_pow : (1 / 2 : ℝ) ^ T.card ≤ 1 / 2 := by
    simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) hTne.card_pos
  rw [div_le_iff₀ (pow_pos hpb_pos T.card)]
  have hdiv_pow : (p_boot β / 2) ^ T.card = (1 / 2 : ℝ) ^ T.card * (p_boot β) ^ T.card := by
    rw [div_pow, one_div_pow]; ring
  calc _ ≤ (p_boot β / 2) ^ T.card := h5.trans hpow5
    _ = (1 / 2 : ℝ) ^ T.card * (p_boot β) ^ T.card := hdiv_pow
    _ ≤ (1 / 2 : ℝ) * (p_boot β) ^ T.card := mul_le_mul_of_nonneg_right hhalf_pow (pow_nonneg (le_of_lt hpb_pos) _)

/-- Helper: continuity and value at `q = 1` of the finite sup `F(q') = sup_{S ∈ SpSet} P_{q'}(S ⊆ blockedSeam) / p_boot^|S|`. -/
private lemma sup_fS_cont_and_at_one (d l N : ℕ) (p_sw β : ℝ)
    (SpSet : Finset (Finset (X d l))) (hne_mem : ∀ S ∈ SpSet, S.Nonempty) :
    let fS : Finset (X d l) → ℝ → ℝ := fun S q' =>
      (∑ cfg : SwitchCfg d l N × SoftCfg d l,
        if S ⊆ blockedSeam d l (permOf d l N cfg.1) cfg.2 then jointWeight d l N p_sw q' cfg else 0) /
      (p_boot β) ^ S.card
    let F : ℝ → ℝ := fun q' => if h : SpSet.Nonempty then SpSet.sup' h (fun S => fS S q') else 0
    Continuous F ∧ F 1 ≤ 1 / 2 := by
  intro fS F
  constructor
  · dsimp only [F]; split_ifs with hne
    · exact hne.cons_induction (fun S => (continuous_prob_blockedSeam d l N p_sw S).div_const _)
        (fun S s hns hne' ih => by
          have : (fun q' => (s.cons S hns).sup' (Finset.cons_nonempty _) (fun T => fS T q')) =
              fun q' => max (fS S q') (s.sup' hne' (fun T => fS T q')) := by
            funext q'; exact Finset.sup'_cons hne' (fun T => fS T q')
          rw [this]; exact ((continuous_prob_blockedSeam d l N p_sw S).div_const _).max ih)
    · exact continuous_const
  · dsimp only [F]; split_ifs with hne
    · rw [Finset.sup'_le_iff]; intro S hS
      simp only [fS, prob_blockedSeam_at_one d l N p_sw (hne_mem S hS), zero_div]; norm_num
    · norm_num

/-- Section 9.1 Backward Induction Theorem (eq (27)):
For all `3 ≤ d`, `β ≥ β₀_boot d`, `l + 3 ≥ L₀_boot d β`, `N ≥ N₀_boot d l β`,
EVERY `n ≥ k_boot d β`, EVERY `q ∈ [B_boot d β * n / V d l, 1]`, EVERY `k ≤ N`,
and EVERY sparse `S` with `S.card ≤ n`, `P(S ⊆ blockedAtSlice k) ≤ (p_boot β)^S.card`. -/
theorem sparsity_eq27 {d l N : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ : β₀_boot d ≤ β)
    (hL : L₀_boot d β ≤ l + 3) (hN : N₀_boot d l β ≤ N) :
    ∀ (n : ℕ), k_boot d β ≤ n → ∀ (q : ℝ),
      B_boot d β * (n : ℝ) / (V d l : ℝ) ≤ q → q ≤ 1 →
      ∀ (k : ℕ), k ≤ N → ∀ (S : Finset (X d l)),
        IsSparseTorus d l (M0_sp d) α_sp S → S.card ≤ n →
        ∑ cfg : SwitchCfg d l N × SoftCfg d l,
          (if S ⊆ blockedAtSlice d l N cfg.1 cfg.2 k then jointWeight d l N (β / (N : ℝ)) q cfg else 0) ≤
          (p_boot β) ^ S.card := by
  classical
  set p_sw := β / (N : ℝ)
  have hβ1 : 1 ≤ β := by linarith [β₀_boot_ge_16 d]
  have hpb_pos : 0 < p_boot β := p_boot_pos (by linarith)
  have hpeff_pos : 0 < p_eff d β := p_eff_pos d (by linarith)
  have hpeff_th : p_eff d β ≤ p_thresh d := p_eff_le_p_thresh hβ
  have hVpos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hN1 : 1 ≤ N := by
    have : N_nash d l β ≤ N := le_trans (le_max_left _ _) hN
    unfold N_nash at this; omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hp_sw_nn : 0 ≤ p_sw := div_nonneg (by linarith) (le_of_lt hNpos)
  have hp_sw_le1 : p_sw ≤ 1 := by
    dsimp only [p_sw]; rw [div_le_one hNpos]
    have h1 : β ≤ (Nat.ceil β : ℝ) := Nat.le_ceil β
    have h2 : N_nash d l β ≤ N := le_trans (le_max_left _ _) hN
    have h3 : (Nat.ceil β : ℝ) ≤ (N : ℝ) := by unfold N_nash at h2; exact_mod_cast (show Nat.ceil β ≤ N by omega)
    linarith
  obtain ⟨h40A, _, hqN_half, hk_le_Ntop, _⟩ := L0_boot_props hd hβ hL
  -- Prove by downward induction on `r = N_top d l - n` (for `n ∈ [k_boot d β, N_top d l]`):
  have hdown : ∀ r : ℕ, ∀ n : ℕ, k_boot d β ≤ n → n ≤ N_top d l → N_top d l - n ≤ r →
      ∀ q : ℝ, B_boot d β * (n : ℝ) / (V d l : ℝ) ≤ q → q ≤ 1 →
        ∀ S : Finset (X d l), IsSparseTorus d l (M0_sp d) α_sp S → S.card ≤ n →
          ∑ cfg : SwitchCfg d l N × SoftCfg d l,
            (if S ⊆ blockedSeam d l (permOf d l N cfg.1) cfg.2 then jointWeight d l N p_sw q cfg else 0) ≤
            (p_boot β) ^ S.card := by
    intro r
    induction r with
    | zero =>
      intro n hkn hn_top hsub0 q hq_lo hq_hi
      have hneq : n = N_top d l := by omega
      subst hneq
      -- Top layer `n = N_top d l`: continuity bootstrap on `[q_{N_top}, 1]` with `G = fun _ => True`!
      set q_min := B_boot d β * (N_top d l : ℝ) / (V d l : ℝ)
      have hq_min_pos : 0 < q_min := by
        dsimp only [q_min, B_boot]
        have hkpos : 0 < k_boot d β := lt_of_lt_of_le (by omega) (le_max_left _ _)
        have hNtop_pos : 0 < N_top d l := lt_of_lt_of_le hkpos hk_le_Ntop
        have := C0_boot_ge_one d; positivity
      let SpSet : Finset (Finset (X d l)) :=
        univ.filter (fun S : Finset (X d l) => S.Nonempty ∧ IsSparseTorus d l (M0_sp d) α_sp S)
      let fS : Finset (X d l) → ℝ → ℝ := fun S q' =>
        (∑ cfg : SwitchCfg d l N × SoftCfg d l,
          if S ⊆ blockedSeam d l (permOf d l N cfg.1) cfg.2 then jointWeight d l N p_sw q' cfg else 0) /
        (p_boot β) ^ S.card
      let F : ℝ → ℝ := fun q' =>
        if h : SpSet.Nonempty then SpSet.sup' h (fun S => fS S q') else 0
      obtain ⟨hcontF, hF1⟩ := sup_fS_cont_and_at_one d l N p_sw β SpSet (fun S hS => (mem_filter.mp hS).2.1)
      have hstep : ∀ q' ∈ Set.Icc q_min 1, F q' ≤ 1 → F q' ≤ 1 / 2 := by
        intro q' hq' hFq'
        have hq'0 : 0 < q' := lt_of_lt_of_le hq_min_pos hq'.1
        dsimp only [F]; split_ifs with hne
        · rw [Finset.sup'_le_iff]; intro T hT_mem
          have hTne : T.Nonempty := (mem_filter.mp hT_mem).2.1
          have hTsp : IsSparseTorus d l (M0_sp d) α_sp T := (mem_filter.mp hT_mem).2.2
          have hsp_all : ∀ k' ≤ N, ∀ S : Finset (X d l), IsSparseTorus d l (M0_sp d) α_sp S →
              ∑ ex ∈ univ.filter (fun ex : Exposure d l N => True ∧ S ⊆ expBlocked ex (k' * K_edge d l)),
                expProb d l N p_sw q' T ex ≤ (p_eff d β) ^ S.card := by
            intro k' hk' S hSsp
            by_cases hSne : S.Nonempty
            · have hSm : S ∈ SpSet := mem_filter.mpr ⟨mem_univ _, hSne, hSsp⟩
              have hfS_le1 : fS S q' ≤ 1 := by
                have h1 : fS S q' ≤ F q' := by dsimp only [F]; simp only [hne, ↓reduceDIte]; exact Finset.le_sup' (fun U => fS U q') hSm
                exact h1.trans hFq'
              have hseam : (∑ cfg : SwitchCfg d l N × SoftCfg d l,
                  if S ⊆ blockedSeam d l (permOf d l N cfg.1) cfg.2 then jointWeight d l N p_sw q' cfg else 0) ≤
                  (p_boot β) ^ S.card := (div_le_one (pow_pos hpb_pos _)).mp hfS_le1
              have hslice : (∑ cfg : SwitchCfg d l N × SoftCfg d l,
                  if S ⊆ blockedAtSlice d l N cfg.1 cfg.2 k' then jointWeight d l N p_sw q' cfg else 0) ≤
                  (p_boot β) ^ S.card := by
                rw [prob_subset_blockedAtSlice_eq d l N hN1 k' hk' p_sw q' S]; exact hseam
              have hsub_exp : (∑ ex ∈ univ.filter (fun ex : Exposure d l N => True ∧ S ⊆ expBlocked ex (k' * K_edge d l)),
                    expProb d l N p_sw q' T ex) ≤
                  ∑ cfg : SwitchCfg d l N × SoftCfg d l,
                    if S ⊆ blockedAtSlice d l N cfg.1 cfg.2 k' then jointWeight d l N p_sw q' cfg else 0 := by
                rw [Finset.sum_filter]
                have hrew : (∑ ex : Exposure d l N, if True ∧ S ⊆ expBlocked ex (k' * K_edge d l) then expProb d l N p_sw q' T ex else 0) =
                    ∑ ex : Exposure d l N, expProb d l N p_sw q' T ex * if S ⊆ expBlocked ex (k' * K_edge d l) then 1 else 0 :=
                  Finset.sum_congr rfl fun ex _ => by simp only [true_and]; split_ifs <;> ring
                rw [hrew, sum_expProb_mul]
                apply Finset.sum_le_sum; intro cfg _
                have hw := jointWeight_nonneg d l N hp_sw_nn hp_sw_le1 (le_of_lt hq'0) hq'.2 cfg
                split_ifs with h1 h2 h2
                · linarith
                · exact absurd (h1.trans (expBlocked_extractExposure_subset_blockedAtSlice d l N T cfg.1 cfg.2 k' hk')) h2
                · linarith
                · linarith
              exact (hsub_exp.trans hslice).trans (pow_le_pow_left₀ (le_of_lt hpb_pos) (p_boot_le_p_eff d (by linarith)) S.card)
            · have hS0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
              subst hS0; simp only [Finset.empty_subset, and_self, Finset.card_empty, pow_zero]
              have hfilt : (univ : Finset (Exposure d l N)).filter (fun _ => True) = univ := Finset.filter_true _
              rw [hfilt, sum_expProb_eq_one]
          have h17 := sparse_return_prob_eq17 hd (A0_le_A_boot d β) h40A hβ1
            (sixteen_e_d_beta_le_A_boot d β) hq'0 hq'.2 hN (le_of_lt hpeff_pos) hpeff_th T hTne hTsp
            (fun _ => True) (fun k' hk' S hSsp => by convert hsp_all k' hk' S hSsp)
          have hTq : (T.card : ℝ) * ((V d l : ℝ)⁻¹ / q') ≤ p_boot β / C0_boot d :=
            card_mul_invV_div_q_le (by linarith) hq'0
              ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
                (by exact_mod_cast sparse_card_le_N_top hTsp)
                (div_nonneg (le_trans zero_le_one (C0_boot_ge_one d)) (le_of_lt hpb_pos))) (le_of_lt hVpos)).trans hq'.1)
          have hr_le : ((1 / (T.card : ℝ)) * ∑ i ∈ T, ∑ ω : SwitchCfg d l N,
              bernWeight d l N p_sw ω * (1 - q') ^ returnTimeTo (permOf d l N ω) T i) ≤ p_boot β / 2 :=
            h17.trans (eq17_rhs_le_half_p_boot hd hβ hq'0 T hTsp hTq (by simp; positivity))
          exact seam_ratio_le_half_of_rT (by linarith) hp_sw_nn hp_sw_le1 (le_of_lt hq'0) hq'.2 hTne hr_le
        · norm_num
      have hclosed := continuity_bootstrap_Icc (le_trans hqN_half (by norm_num)) hcontF hF1 hstep q ⟨hq_lo, hq_hi⟩
      intro S hSsp _
      by_cases hSne : S.Nonempty
      · have hSm : S ∈ SpSet := mem_filter.mpr ⟨mem_univ _, hSne, hSsp⟩
        have h1 : fS S q ≤ F q := by dsimp only [F]; simp only [show SpSet.Nonempty from ⟨S, hSm⟩, ↓reduceDIte]; exact Finset.le_sup' (fun U => fS U q) hSm
        exact (div_le_one (pow_pos hpb_pos S.card)).mp (h1.trans hclosed)
      · have hS0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
        subst hS0; simp [sum_jointWeight_eq_one]
    | succ r' ih =>
      intro n hkn hn_top hsub q hq_lo hq_hi
      by_cases hle' : N_top d l - n ≤ r'
      · exact ih n hkn hn_top hle' q hq_lo hq_hi
      · -- Inductive step for layer `n < N_top d l`: all layers `m ∈ (n, N_top d l]` are already proved by `ih`!
        set q_min := B_boot d β * (n : ℝ) / (V d l : ℝ)
        have hq_min_pos : 0 < q_min := by
          dsimp only [q_min, B_boot]
          have hkpos : 0 < k_boot d β := lt_of_lt_of_le (by omega) (le_max_left _ _)
          have hn_pos : 0 < n := lt_of_lt_of_le hkpos hkn
          have := C0_boot_ge_one d; positivity
        have hq_min_le1 : q_min ≤ 1 := by
          have h1 : q_min ≤ B_boot d β * (N_top d l : ℝ) / (V d l : ℝ) := by
            dsimp only [q_min]; apply div_le_div_of_nonneg_right _ (le_of_lt hVpos)
            exact mul_le_mul_of_nonneg_left (by exact_mod_cast hn_top)
              (div_nonneg (le_trans zero_le_one (C0_boot_ge_one d)) (le_of_lt hpb_pos))
          linarith
        let SpSet : Finset (Finset (X d l)) :=
          univ.filter (fun S : Finset (X d l) => S.Nonempty ∧ S.card ≤ n ∧ IsSparseTorus d l (M0_sp d) α_sp S)
        let fS : Finset (X d l) → ℝ → ℝ := fun S q' =>
          (∑ cfg : SwitchCfg d l N × SoftCfg d l,
            if S ⊆ blockedSeam d l (permOf d l N cfg.1) cfg.2 then jointWeight d l N p_sw q' cfg else 0) /
          (p_boot β) ^ S.card
        let F : ℝ → ℝ := fun q' =>
          if h : SpSet.Nonempty then SpSet.sup' h (fun S => fS S q') else 0
        obtain ⟨hcontF, hF1⟩ := sup_fS_cont_and_at_one d l N p_sw β SpSet (fun S hS => (mem_filter.mp hS).2.1)
        have hstep : ∀ q' ∈ Set.Icc q_min 1, F q' ≤ 1 → F q' ≤ 1 / 2 := by
          intro q' hq' hFq'
          have hq'0 : 0 < q' := lt_of_lt_of_le hq_min_pos hq'.1
          have hcur_layer : ∀ S : Finset (X d l), IsSparseTorus d l (M0_sp d) α_sp S → S.card ≤ n →
              ∑ cfg : SwitchCfg d l N × SoftCfg d l,
                (if S ⊆ blockedSeam d l (permOf d l N cfg.1) cfg.2 then jointWeight d l N p_sw q' cfg else 0) ≤
                (p_boot β) ^ S.card := by
            intro S hSsp hSn
            by_cases hSne : S.Nonempty
            · have hSm : S ∈ SpSet := mem_filter.mpr ⟨mem_univ _, hSne, hSn, hSsp⟩
              have h1 : fS S q' ≤ F q' := by dsimp only [F]; simp only [show SpSet.Nonempty from ⟨S, hSm⟩, ↓reduceDIte]; exact Finset.le_sup' (fun U => fS U q') hSm
              exact (div_le_one (pow_pos hpb_pos S.card)).mp (h1.trans hFq')
            · have hS0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
              subst hS0; simp [sum_jointWeight_eq_one]
          have hGseam_bd := prob_not_Gseam_of_layer_k hd hβ hL hN (le_of_lt hq'0) hq'.2
            (fun S hSsp hSk => hcur_layer S hSsp (le_trans hSk hkn))
          dsimp only [F]; split_ifs with hne
          · rw [Finset.sup'_le_iff]; intro T hT_mem
            have hTne : T.Nonempty := (mem_filter.mp hT_mem).2.1
            have hTn : T.card ≤ n := (mem_filter.mp hT_mem).2.2.1
            have hTsp : IsSparseTorus d l (M0_sp d) α_sp T := (mem_filter.mp hT_mem).2.2.2
            let G_T : Exposure d l N → Prop := fun ex => (ex.blocked0.card : ℝ) ≤ 4 * p_boot β * (V d l : ℝ)
            have hPG_le : (∑ ex : Exposure d l N, if ¬ G_T ex then expProb d l N p_sw q' T ex else 0) ≤
                (p_boot β) ^ (2 * d) := by
              have hrew : (∑ ex : Exposure d l N, if ¬ G_T ex then expProb d l N p_sw q' T ex else 0) =
                  ∑ ex : Exposure d l N, expProb d l N p_sw q' T ex * if ¬ G_T ex then 1 else 0 :=
                Finset.sum_congr rfl fun ex _ => by split_ifs <;> ring
              rw [hrew, sum_expProb_mul]
              calc (∑ cfg : SwitchCfg d l N × SoftCfg d l,
                      jointWeight d l N p_sw q' cfg * if ¬ G_T (extractExposure d l N T cfg.1 cfg.2) then 1 else 0)
                  ≤ ∑ cfg : SwitchCfg d l N × SoftCfg d l,
                      if 4 * p_boot β * (V d l : ℝ) < ((blockedSeam d l (permOf d l N cfg.1) cfg.2).card : ℝ) then
                        jointWeight d l N p_sw q' cfg else 0 := by
                    apply Finset.sum_le_sum; intro cfg _
                    have hw := jointWeight_nonneg d l N hp_sw_nn hp_sw_le1 (le_of_lt hq'0) hq'.2 cfg
                    have hsub_b : ((extractExposure d l N T cfg.1 cfg.2).blocked0.card : ℝ) ≤
                        ((blockedSeam d l (permOf d l N cfg.1) cfg.2).card : ℝ) := by
                      exact_mod_cast Finset.card_le_card (extractExposure_blocked0_subset_blockedSeam d l N T cfg.1 cfg.2)
                    by_cases h1 : ¬ G_T (extractExposure d l N T cfg.1 cfg.2)
                    · have h2 : 4 * p_boot β * (V d l : ℝ) < ((blockedSeam d l (permOf d l N cfg.1) cfg.2).card : ℝ) := by
                        dsimp only [G_T] at h1; linarith
                      rw [ite_eq_left_iff.mpr (fun hn => absurd h1 hn),
                        ite_eq_left_iff.mpr (fun hn => absurd h2 hn), mul_one]
                    · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h1), mul_zero]
                      by_cases h2 : 4 * p_boot β * (V d l : ℝ) < ((blockedSeam d l (permOf d l N cfg.1) cfg.2).card : ℝ)
                      · rw [ite_eq_left_iff.mpr (fun hn => absurd h2 hn)]; exact hw
                      · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h2)]
                _ ≤ (p_boot β) ^ (2 * d) := hGseam_bd
            -- Verify `G_T`-intersected sparsity for ALL sparse `S` (both `|S| ≤ n` and `|S| > n`)!
            have hsp_GT : ∀ k' ≤ N, ∀ S : Finset (X d l), IsSparseTorus d l (M0_sp d) α_sp S →
                ∑ ex ∈ univ.filter (fun ex : Exposure d l N => G_T ex ∧ S ⊆ expBlocked ex (k' * K_edge d l)),
                  expProb d l N p_sw q' T ex ≤ (p_eff d β) ^ S.card := by
              intro k' hk' S hSsp
              by_cases hSn : S.card ≤ n
              · have hslice : (∑ cfg : SwitchCfg d l N × SoftCfg d l,
                    if S ⊆ blockedAtSlice d l N cfg.1 cfg.2 k' then jointWeight d l N p_sw q' cfg else 0) ≤
                    (p_boot β) ^ S.card := by
                  rw [prob_subset_blockedAtSlice_eq d l N hN1 k' hk' p_sw q' S]
                  exact hcur_layer S hSsp hSn
                have hsub_exp : (∑ ex ∈ univ.filter (fun ex : Exposure d l N => G_T ex ∧ S ⊆ expBlocked ex (k' * K_edge d l)),
                      expProb d l N p_sw q' T ex) ≤
                    ∑ cfg : SwitchCfg d l N × SoftCfg d l,
                      if S ⊆ blockedAtSlice d l N cfg.1 cfg.2 k' then jointWeight d l N p_sw q' cfg else 0 := by
                  rw [Finset.sum_filter]
                  have hrew : (∑ ex : Exposure d l N, if G_T ex ∧ S ⊆ expBlocked ex (k' * K_edge d l) then expProb d l N p_sw q' T ex else 0) =
                      ∑ ex : Exposure d l N, expProb d l N p_sw q' T ex * if G_T ex ∧ S ⊆ expBlocked ex (k' * K_edge d l) then 1 else 0 :=
                    Finset.sum_congr rfl fun ex _ => by split_ifs <;> ring
                  rw [hrew, sum_expProb_mul]
                  apply Finset.sum_le_sum; intro cfg _
                  have hw := jointWeight_nonneg d l N hp_sw_nn hp_sw_le1 (le_of_lt hq'0) hq'.2 cfg
                  split_ifs with h1 h2 h2
                  · linarith
                  · exact absurd (h1.2.trans (expBlocked_extractExposure_subset_blockedAtSlice d l N T cfg.1 cfg.2 k' hk')) h2
                  · linarith
                  · linarith
                exact (hsub_exp.trans hslice).trans (pow_le_pow_left₀ (le_of_lt hpb_pos) (p_boot_le_p_eff d (by linarith)) S.card)
              · -- `m := S.card > n`: use induction hypothesis `ih` at layer `m ≤ N_top d l`!
                have hm_top : S.card ≤ N_top d l := sparse_card_le_N_top hSsp
                have hqm_le1 : B_boot d β * (S.card : ℝ) / (V d l : ℝ) ≤ 1 := by
                  have h1 : B_boot d β * (S.card : ℝ) / (V d l : ℝ) ≤ B_boot d β * (N_top d l : ℝ) / (V d l : ℝ) :=
                    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hm_top)
                      (div_nonneg (le_trans zero_le_one (C0_boot_ge_one d)) (le_of_lt hpb_pos))) (le_of_lt hVpos)
                  linarith
                have hlayer_m : ∑ cfg : SwitchCfg d l N × SoftCfg d l,
                    (if S ⊆ blockedAtSlice d l N cfg.1 cfg.2 k' then
                      jointWeight d l N p_sw (B_boot d β * (S.card : ℝ) / (V d l : ℝ)) cfg else 0) ≤
                    (p_boot β) ^ S.card := by
                  rw [prob_subset_blockedAtSlice_eq d l N hN1 k' hk' p_sw _ S]
                  exact ih S.card (by omega) hm_top (by omega) (B_boot d β * (S.card : ℝ) / (V d l : ℝ))
                    le_rfl hqm_le1 S hSsp le_rfl
                exact transfer_GT_layer_m hd hN1 hβ hL hp_sw_nn hp_sw_le1 (le_of_lt hq'0) hq'.2 T k' hk' S hSsp hlayer_m
            have h17 := sparse_return_prob_eq17 hd (A0_le_A_boot d β) h40A hβ1
              (sixteen_e_d_beta_le_A_boot d β) hq'0 hq'.2 hN (le_of_lt hpeff_pos) hpeff_th T hTne hTsp G_T
              (fun k' hk' S hSsp => by convert hsp_GT k' hk' S hSsp)
            have hTq : (T.card : ℝ) * ((V d l : ℝ)⁻¹ / q') ≤ p_boot β / C0_boot d :=
              card_mul_invV_div_q_le (by linarith) hq'0
                ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hTn)
                  (div_nonneg (le_trans zero_le_one (C0_boot_ge_one d)) (le_of_lt hpb_pos))) (le_of_lt hVpos)).trans hq'.1)
            have hr_le : ((1 / (T.card : ℝ)) * ∑ i ∈ T, ∑ ω : SwitchCfg d l N,
                bernWeight d l N p_sw ω * (1 - q') ^ returnTimeTo (permOf d l N ω) T i) ≤ p_boot β / 2 :=
              h17.trans (eq17_rhs_le_half_p_boot hd hβ hq'0 T hTsp hTq (by convert hPG_le))
            exact seam_ratio_le_half_of_rT (by linarith) hp_sw_nn hp_sw_le1 (le_of_lt hq'0) hq'.2 hTne hr_le
          · norm_num
        have hclosed := continuity_bootstrap_Icc hq_min_le1 hcontF hF1 hstep q ⟨hq_lo, hq_hi⟩
        intro S hSsp hSn
        by_cases hSne : S.Nonempty
        · have hSm : S ∈ SpSet := mem_filter.mpr ⟨mem_univ _, hSne, hSn, hSsp⟩
          have h1 : fS S q ≤ F q := by dsimp only [F]; simp only [show SpSet.Nonempty from ⟨S, hSm⟩, ↓reduceDIte]; exact Finset.le_sup' (fun U => fS U q) hSm
          exact (div_le_one (pow_pos hpb_pos S.card)).mp (h1.trans hclosed)
        · have hS0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
          subst hS0; simp [sum_jointWeight_eq_one]
  -- Finish for arbitrary `n ≥ k_boot d β` and arbitrary slice `k ≤ N`!
  intro n hkn q hq_lo hq_hi k hk S hSsp hSn
  rw [prob_subset_blockedAtSlice_eq d l N hN1 k hk p_sw q S]
  by_cases hn_top : n ≤ N_top d l
  · exact hdown (N_top d l - n) n hkn hn_top le_rfl q hq_lo hq_hi S hSsp hSn
  · have hq_top : B_boot d β * (N_top d l : ℝ) / (V d l : ℝ) ≤ q :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast (show N_top d l ≤ n by omega))
        (div_nonneg (le_trans zero_le_one (C0_boot_ge_one d)) (le_of_lt hpb_pos))) (le_of_lt hVpos)).trans hq_lo
    exact hdown 0 (N_top d l) hk_le_Ntop le_rfl (by omega) q hq_top hq_hi S hSsp (sparse_card_le_N_top hSsp)

/-- Section 5 Continuity Bootstrap (eq (8)) on `[L⁻¹, 1]`:
immediate corollary of `sparsity_eq27` at `n = N_top d l`! -/
theorem sparsity_eq8_high_q {d l N : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ : β₀_boot d ≤ β)
    (hL : L₀_boot d β ≤ l + 3) (hN : N₀_boot d l β ≤ N)
    {q : ℝ} (hq_lo : ((l + 3 : ℝ)⁻¹) ≤ q) (hq_hi : q ≤ 1)
    (k : ℕ) (hk : k ≤ N) (S : Finset (X d l)) (hSsp : IsSparseTorus d l (M0_sp d) α_sp S) :
    ∑ cfg : SwitchCfg d l N × SoftCfg d l,
      (if S ⊆ blockedAtSlice d l N cfg.1 cfg.2 k then jointWeight d l N (β / (N : ℝ)) q cfg else 0) ≤
      (p_boot β) ^ S.card := by
  obtain ⟨_, hqN_le, _, hk_le_Ntop, _⟩ := L0_boot_props hd hβ hL
  exact sparsity_eq27 hd hβ hL hN (N_top d l) hk_le_Ntop q (hqN_le.trans hq_lo) hq_hi k hk S hSsp
    (sparse_card_le_N_top hSsp)

/-- Corollary: `b_L(q) ≤ p_boot β` AND `b_L(q) ≤ 1 / 2` for all `q ∈ [B_boot * k_boot / V, 1]`! -/
theorem bL_le_half_of_q_ge {d l N : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ : β₀_boot d ≤ β)
    (hL : L₀_boot d β ≤ l + 3) (hN : N₀_boot d l β ≤ N)
    {q : ℝ} (hq_lo : B_boot d β * (k_boot d β : ℝ) / (V d l : ℝ) ≤ q) (hq_hi : q ≤ 1) :
    bL d l N (β / (N : ℝ)) q ≤ p_boot β ∧ bL d l N (β / (N : ℝ)) q ≤ 1 / 2 := by
  have hb_sing : ∀ x : X d l, bVertex d l N (β / (N : ℝ)) q x ≤ p_boot β := by
    intro x
    rw [← prob_single_blocked_eq_bVertex]
    have hsp : IsSparseTorus d l (M0_sp d) α_sp ({x} : Finset (X d l)) := by
      intro z u
      have h1 : (({x} : Finset (X d l)).filter (fun y => torusDist d (l + 3) z y ≤ u)).card ≤ 1 :=
        (Finset.card_filter_le _ _).trans (by simp)
      have h2 : (1 : ℝ) ≤ M0_sp d := le_max_right _ _
      have h3 : (1 : ℝ) ≤ (1 + (u : ℝ)) ^ α_sp :=
        Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) u]) (by unfold α_sp; norm_num)
      have h1R : ((({x} : Finset (X d l)).filter (fun y => torusDist d (l + 3) z y ≤ u)).card : ℝ) ≤ 1 := by exact_mod_cast h1
      nlinarith
    have h1k : ({x} : Finset (X d l)).card ≤ k_boot d β := by
      rw [Finset.card_singleton]; have : 2 * d ≤ k_boot d β := le_max_left _ _; omega
    have hN1 : 1 ≤ N := by
      have : N_nash d l β ≤ N := le_trans (le_max_left _ _) hN
      unfold N_nash at this; omega
    have h27 := sparsity_eq27 hd hβ hL hN (k_boot d β) le_rfl q hq_lo hq_hi 0 (Nat.zero_le N) {x} hsp h1k
    rw [prob_subset_blockedAtSlice_eq d l N hN1 0 (Nat.zero_le N) (β / (N : ℝ)) q {x}] at h27
    simp only [Finset.singleton_subset_iff, Finset.card_singleton, pow_one] at h27
    exact h27
  have hbL_le : bL d l N (β / (N : ℝ)) q ≤ p_boot β := by
    rw [bL_eq_avg_bVertex]
    have hVpos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
    calc (1 / (V d l : ℝ)) * ∑ x : X d l, bVertex d l N (β / (N : ℝ)) q x
        ≤ (1 / (V d l : ℝ)) * ∑ _x : X d l, p_boot β :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hb_sing x) (by positivity)
      _ = p_boot β := by
          rw [Finset.sum_const, Finset.card_univ, card_X, nsmul_eq_mul]; field_simp [ne_of_gt hVpos]
  exact ⟨hbL_le, hbL_le.trans (le_trans (p_boot_le_quarter hβ) (by norm_num))⟩

/-- Small-set (`|S| ≤ k_boot`) seam sparsity corollary for `q ≥ B_boot * k_boot / V`. -/
theorem sparsity_small_k_boot {d l N : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ : β₀_boot d ≤ β)
    (hL : L₀_boot d β ≤ l + 3) (hN : N₀_boot d l β ≤ N)
    {q : ℝ} (hq_lo : B_boot d β * (k_boot d β : ℝ) / (V d l : ℝ) ≤ q) (hq_hi : q ≤ 1)
    (S : Finset (X d l)) (hSsp : IsSparseTorus d l (M0_sp d) α_sp S) (hSk : S.card ≤ k_boot d β) :
    ∑ cfg : SwitchCfg d l N × SoftCfg d l,
      (if S ⊆ blockedSeam d l (permOf d l N cfg.1) cfg.2 then jointWeight d l N (β / (N : ℝ)) q cfg else 0) ≤
      (p_boot β) ^ S.card := by
  have hN1 : 1 ≤ N := by
    have : N_nash d l β ≤ N := le_trans (le_max_left _ _) hN
    unfold N_nash at this; omega
  have h := sparsity_eq27 hd hβ hL hN (k_boot d β) le_rfl q hq_lo hq_hi 0 (Nat.zero_le N) S hSsp hSk
  rwa [prob_subset_blockedAtSlice_eq d l N hN1 0 (Nat.zero_le N)] at h

open Classical in
/-- Seam blocked-fraction tail bound: `P(|blockedSeam| > 4 * p_boot β * V) ≤ (p_boot β)^(2 * d)`. -/
theorem prob_blocked_frac_gt_le {d l N : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ : β₀_boot d ≤ β)
    (hL : L₀_boot d β ≤ l + 3) (hN : N₀_boot d l β ≤ N)
    {q : ℝ} (hq_lo : B_boot d β * (k_boot d β : ℝ) / (V d l : ℝ) ≤ q) (hq_hi : q ≤ 1) :
    ∑ cfg : SwitchCfg d l N × SoftCfg d l,
      (if 4 * p_boot β * (V d l : ℝ) < ((blockedSeam d l (permOf d l N cfg.1) cfg.2).card : ℝ) then
        jointWeight d l N (β / (N : ℝ)) q cfg else 0) ≤
      (p_boot β) ^ (2 * d) := by
  have hq0 : 0 ≤ q := le_trans (by
    unfold B_boot; have hC0 : 0 ≤ C0_boot d := le_trans zero_le_one (C0_boot_ge_one d)
    have hpb : 0 < p_boot β := p_boot_pos (by linarith [β₀_boot_ge_16 d]); positivity) hq_lo
  exact prob_not_Gseam_of_layer_k hd hβ hL hN hq0 hq_hi
    (fun S hSsp hSk => sparsity_small_k_boot hd hβ hL hN hq_lo hq_hi S hSsp hSk)

open Classical in
/-- Exposure `G_T` tail bound: for ANY `T`, `P(|expBlocked ex 0| > 4 * p_boot β * V) ≤ (p_boot β)^(2 * d)`. -/
theorem prob_not_GT_le {d l N : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ : β₀_boot d ≤ β)
    (hL : L₀_boot d β ≤ l + 3) (hN : N₀_boot d l β ≤ N)
    {q : ℝ} (hq_lo : B_boot d β * (k_boot d β : ℝ) / (V d l : ℝ) ≤ q) (hq_hi : q ≤ 1)
    (T : Finset (X d l)) :
    ∑ ex : Exposure d l N,
      (if 4 * p_boot β * (V d l : ℝ) < ((expBlocked ex 0).card : ℝ) then
        expProb d l N (β / (N : ℝ)) q T ex else 0) ≤
      (p_boot β) ^ (2 * d) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : N_nash d l β ≤ N := le_trans (le_max_left _ _) hN
    unfold N_nash at this; exact Nat.cast_pos.mpr (by omega)
  have hβ1 : 1 ≤ β := by linarith [β₀_boot_ge_16 d]
  have hp_sw_nn : 0 ≤ β / (N : ℝ) := div_nonneg (by linarith) (le_of_lt hNpos)
  have hp_sw_le1 : β / (N : ℝ) ≤ 1 := by
    rw [div_le_one hNpos]
    have h1 : β ≤ (Nat.ceil β : ℝ) := Nat.le_ceil β
    have h2 : N_nash d l β ≤ N := le_trans (le_max_left _ _) hN
    have h3 : (Nat.ceil β : ℝ) ≤ (N : ℝ) := by unfold N_nash at h2; exact_mod_cast (show Nat.ceil β ≤ N by omega)
    linarith
  have hq0 : 0 ≤ q := le_trans (by
    unfold B_boot; have hC0 : 0 ≤ C0_boot d := le_trans zero_le_one (C0_boot_ge_one d)
    have hpb : 0 < p_boot β := p_boot_pos (by linarith); positivity) hq_lo
  have hrew : (∑ ex : Exposure d l N,
        if 4 * p_boot β * (V d l : ℝ) < ((expBlocked ex 0).card : ℝ) then
          expProb d l N (β / (N : ℝ)) q T ex else 0) =
      ∑ ex : Exposure d l N, expProb d l N (β / (N : ℝ)) q T ex *
        if 4 * p_boot β * (V d l : ℝ) < ((expBlocked ex 0).card : ℝ) then 1 else 0 :=
    Finset.sum_congr rfl fun ex _ => by split_ifs <;> ring
  rw [hrew, sum_expProb_mul]
  calc _ ≤ ∑ cfg : SwitchCfg d l N × SoftCfg d l,
          if 4 * p_boot β * (V d l : ℝ) < ((blockedSeam d l (permOf d l N cfg.1) cfg.2).card : ℝ) then
            jointWeight d l N (β / (N : ℝ)) q cfg else 0 := by
        apply Finset.sum_le_sum; intro cfg _
        have hw := jointWeight_nonneg d l N hp_sw_nn hp_sw_le1 hq0 hq_hi cfg
        have hsub : ((expBlocked (extractExposure d l N T cfg.1 cfg.2) 0).card : ℝ) ≤
            ((blockedSeam d l (permOf d l N cfg.1) cfg.2).card : ℝ) := by
          rw [expBlocked_zero]
          exact_mod_cast Finset.card_le_card (extractExposure_blocked0_subset_blockedSeam d l N T cfg.1 cfg.2)
        split_ifs with h1 h2 h2
        · linarith
        · exfalso; apply h2; linarith
        · linarith
        · linarith
    _ ≤ (p_boot β) ^ (2 * d) := prob_blocked_frac_gt_le hd hβ hL hN hq_lo hq_hi

open Classical in
/-- Unrestricted-size `G_T`-intersected sparsity bound for ANY `T`, ANY slice `k ≤ N`, and ANY sparse `S`
(arbitrary size!) at any `q ∈ [B_boot * k_boot / V, 1]`! -/
theorem sparsity_on_GT_expBlocked_all_sizes {d l N : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ : β₀_boot d ≤ β)
    (hL : L₀_boot d β ≤ l + 3) (hN : N₀_boot d l β ≤ N)
    {q : ℝ} (hq_lo : B_boot d β * (k_boot d β : ℝ) / (V d l : ℝ) ≤ q) (hq_hi : q ≤ 1)
    (T : Finset (X d l)) (k : ℕ) (hk : k ≤ N)
    (S : Finset (X d l)) (hSsp : IsSparseTorus d l (M0_sp d) α_sp S) :
    ∑ ex ∈ univ.filter (fun ex : Exposure d l N =>
        ((expBlocked ex 0).card : ℝ) ≤ 4 * p_boot β * (V d l : ℝ) ∧ S ⊆ expBlocked ex (k * K_edge d l)),
      expProb d l N (β / (N : ℝ)) q T ex ≤ (p_eff d β) ^ S.card := by
  have hN1 : 1 ≤ N := by
    have : N_nash d l β ≤ N := le_trans (le_max_left _ _) hN
    unfold N_nash at this; omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hβ1 : 1 ≤ β := by linarith [β₀_boot_ge_16 d]
  have hp_sw_nn : 0 ≤ β / (N : ℝ) := div_nonneg (by linarith) (le_of_lt hNpos)
  have hp_sw_le1 : β / (N : ℝ) ≤ 1 := by
    rw [div_le_one hNpos]
    have h1 : β ≤ (Nat.ceil β : ℝ) := Nat.le_ceil β
    have h2 : N_nash d l β ≤ N := le_trans (le_max_left _ _) hN
    have h3 : (Nat.ceil β : ℝ) ≤ (N : ℝ) := by unfold N_nash at h2; exact_mod_cast (show Nat.ceil β ≤ N by omega)
    linarith
  have hq0 : 0 ≤ q := le_trans (by
    unfold B_boot; have hC0 : 0 ≤ C0_boot d := le_trans zero_le_one (C0_boot_ge_one d)
    have hpb : 0 < p_boot β := p_boot_pos (by linarith); positivity) hq_lo
  have hpb_pos : 0 < p_boot β := p_boot_pos (by linarith)
  simp_rw [expBlocked_zero]
  by_cases hSk : S.card ≤ k_boot d β
  · have hslice := sparsity_eq27 hd hβ hL hN (k_boot d β) le_rfl q hq_lo hq_hi k hk S hSsp hSk
    have hsub : (∑ ex ∈ univ.filter (fun ex : Exposure d l N =>
          (ex.blocked0.card : ℝ) ≤ 4 * p_boot β * (V d l : ℝ) ∧ S ⊆ expBlocked ex (k * K_edge d l)),
          expProb d l N (β / (N : ℝ)) q T ex) ≤
        ∑ cfg : SwitchCfg d l N × SoftCfg d l,
          if S ⊆ blockedAtSlice d l N cfg.1 cfg.2 k then jointWeight d l N (β / (N : ℝ)) q cfg else 0 := by
      rw [Finset.sum_filter]
      have hrew : (∑ ex : Exposure d l N, if (ex.blocked0.card : ℝ) ≤ 4 * p_boot β * (V d l : ℝ) ∧ S ⊆ expBlocked ex (k * K_edge d l)
            then expProb d l N (β / (N : ℝ)) q T ex else 0) =
          ∑ ex : Exposure d l N, expProb d l N (β / (N : ℝ)) q T ex *
            if (ex.blocked0.card : ℝ) ≤ 4 * p_boot β * (V d l : ℝ) ∧ S ⊆ expBlocked ex (k * K_edge d l) then 1 else 0 :=
        Finset.sum_congr rfl fun ex _ => by split_ifs <;> ring
      rw [hrew, sum_expProb_mul]
      apply Finset.sum_le_sum; intro cfg _
      have hw := jointWeight_nonneg d l N hp_sw_nn hp_sw_le1 hq0 hq_hi cfg
      split_ifs with h1 h2 h2
      · linarith
      · exact absurd (h1.2.trans (expBlocked_extractExposure_subset_blockedAtSlice d l N T cfg.1 cfg.2 k hk)) h2
      · linarith
      · linarith
    exact (hsub.trans hslice).trans (pow_le_pow_left₀ (le_of_lt hpb_pos) (p_boot_le_p_eff d (by linarith)) S.card)
  · have hm_top : S.card ≤ N_top d l := sparse_card_le_N_top hSsp
    have hVpos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
    have hqm_le1 : B_boot d β * (S.card : ℝ) / (V d l : ℝ) ≤ 1 := by
      have h1 : B_boot d β * (S.card : ℝ) / (V d l : ℝ) ≤ B_boot d β * (N_top d l : ℝ) / (V d l : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hm_top)
          (div_nonneg (le_trans zero_le_one (C0_boot_ge_one d)) (le_of_lt hpb_pos))) (le_of_lt hVpos)
      linarith [(L0_boot_props hd hβ hL).2.2.1]
    have hlayer_m := sparsity_eq27 hd hβ hL hN S.card (by omega)
      (B_boot d β * (S.card : ℝ) / (V d l : ℝ)) le_rfl hqm_le1 k hk S hSsp le_rfl
    exact transfer_GT_layer_m hd hN1 hβ hL hp_sw_nn hp_sw_le1 hq0 hq_hi T k hk S hSsp hlayer_m

open Classical in
/-- Unrestricted-size `G_T`-intersected sparsity bound directly on `(ω, ξ) ∼ jointWeight`
(`|blockedSeam| ≤ 4 * p_boot β * V ∧ S ⊆ blockedAtSlice k`) for ALL sparse `S` (arbitrary size)! -/
theorem sparsity_on_GT_all_sizes {d l N : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ : β₀_boot d ≤ β)
    (hL : L₀_boot d β ≤ l + 3) (hN : N₀_boot d l β ≤ N)
    {q : ℝ} (hq_lo : B_boot d β * (k_boot d β : ℝ) / (V d l : ℝ) ≤ q) (hq_hi : q ≤ 1)
    (k : ℕ) (hk : k ≤ N)
    (S : Finset (X d l)) (hSsp : IsSparseTorus d l (M0_sp d) α_sp S) :
    ∑ cfg ∈ univ.filter (fun cfg : SwitchCfg d l N × SoftCfg d l =>
        ((blockedSeam d l (permOf d l N cfg.1) cfg.2).card : ℝ) ≤ 4 * p_boot β * (V d l : ℝ) ∧
        S ⊆ blockedAtSlice d l N cfg.1 cfg.2 k),
      jointWeight d l N (β / (N : ℝ)) q cfg ≤ (p_eff d β) ^ S.card := by
  have h0 := sparsity_on_GT_expBlocked_all_sizes hd hβ hL hN hq_lo hq_hi ∅ k hk S hSsp
  rw [Finset.sum_filter] at h0 ⊢
  have hrew : (∑ ex : Exposure d l N,
        if ((expBlocked ex 0).card : ℝ) ≤ 4 * p_boot β * (V d l : ℝ) ∧ S ⊆ expBlocked ex (k * K_edge d l)
        then expProb d l N (β / (N : ℝ)) q ∅ ex else 0) =
      ∑ ex : Exposure d l N, expProb d l N (β / (N : ℝ)) q ∅ ex *
        if ((expBlocked ex 0).card : ℝ) ≤ 4 * p_boot β * (V d l : ℝ) ∧ S ⊆ expBlocked ex (k * K_edge d l)
        then 1 else 0 :=
    Finset.sum_congr rfl fun ex _ => by split_ifs <;> ring
  rw [hrew, sum_expProb_mul] at h0
  have hmatch : ∀ cfg : SwitchCfg d l N × SoftCfg d l,
      (if ((blockedSeam d l (permOf d l N cfg.1) cfg.2).card : ℝ) ≤ 4 * p_boot β * (V d l : ℝ) ∧
          S ⊆ blockedAtSlice d l N cfg.1 cfg.2 k
       then jointWeight d l N (β / (N : ℝ)) q cfg else 0) =
      jointWeight d l N (β / (N : ℝ)) q cfg *
        if ((expBlocked (extractExposure d l N ∅ cfg.1 cfg.2) 0).card : ℝ) ≤ 4 * p_boot β * (V d l : ℝ) ∧
            S ⊆ expBlocked (extractExposure d l N ∅ cfg.1 cfg.2) (k * K_edge d l)
        then 1 else 0 := by
    intro cfg
    have hB0 : expBlocked (extractExposure d l N ∅ cfg.1 cfg.2) 0 =
        blockedSeam d l (permOf d l N cfg.1) cfg.2 := by
      rw [expBlocked_zero, extractExposure_empty_blocked0]
    have hBk : expBlocked (extractExposure d l N ∅ cfg.1 cfg.2) (k * K_edge d l) =
        blockedAtSlice d l N cfg.1 cfg.2 k := by
      rw [(expBlocked_extractExposure_eq d l N ∅ cfg.1 cfg.2 (k * K_edge d l) (Nat.mul_le_mul_right _ hk)).2,
        partStepPerm_slice d l N cfg.1 k hk, extractExposure_empty_blocked0]; rfl
    rw [hB0, hBk]; split_ifs <;> ring
  simp_rw [hmatch]
  exact h0

end Conjectures.EdgePublic.TothArcDiscrepancyRate.SparsityBootstrap

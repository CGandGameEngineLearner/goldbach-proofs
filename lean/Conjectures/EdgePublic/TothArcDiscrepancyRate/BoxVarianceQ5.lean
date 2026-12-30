import Mathlib
import Conjectures.EdgePublic.TothArcDiscrepancyRate.TorusModel
import Conjectures.EdgePublic.TothArcDiscrepancyRate.TreeSparsity
import Conjectures.EdgePublic.TothArcDiscrepancyRate.LatticeNash
import Conjectures.EdgePublic.TothArcDiscrepancyRate.LatticeNashFlows
import Conjectures.EdgePublic.TothArcDiscrepancyRate.DiscreteExposureBase
import Conjectures.EdgePublic.TothArcDiscrepancyRate.DiscreteExposure
import Conjectures.EdgePublic.TothArcDiscrepancyRate.PhysTrajBwd
import Conjectures.EdgePublic.TothArcDiscrepancyRate.BoxVariancePrep
import Conjectures.EdgePublic.TothArcDiscrepancyRate.CoarseDirtyTail
import Conjectures.EdgePublic.TothArcDiscrepancyRate.CoarseGeometry
import Conjectures.EdgePublic.TothArcDiscrepancyRate.CoarseDetours
import Conjectures.EdgePublic.TothArcDiscrepancyRate.CoarseCapacity
import Conjectures.EdgePublic.TothArcDiscrepancyRate.DetourFlowEnergy
import Conjectures.EdgePublic.TothArcDiscrepancyRate.SparsityBootstrapBase
import Conjectures.EdgePublic.TothArcDiscrepancyRate.SparsityBootstrap
import Conjectures.EdgePublic.TothArcDiscrepancyRate.BoxVarianceAssign
import Conjectures.EdgePublic.TothArcDiscrepancyRate.BoxVarianceAvg

namespace Conjectures.EdgePublic.TothArcDiscrepancyRate.BoxVarianceQ5

open Finset
open Conjectures.EdgePublic.TothArcDiscrepancyRate.TorusModel
open Conjectures.EdgePublic.TothArcDiscrepancyRate.LatticeNashFlows
open Conjectures.EdgePublic.TothArcDiscrepancyRate.DiscreteExposureBase
open Conjectures.EdgePublic.TothArcDiscrepancyRate.DiscreteExposure
open Conjectures.EdgePublic.TothArcDiscrepancyRate.CoarseDirtyTail
open Conjectures.EdgePublic.TothArcDiscrepancyRate.CoarseGeometry
open Conjectures.EdgePublic.TothArcDiscrepancyRate.DetourFlowEnergy
open Conjectures.EdgePublic.TothArcDiscrepancyRate.SparsityBootstrap
open Conjectures.EdgePublic.TothArcDiscrepancyRate.BoxVarianceAvg

/-!
# Section 15.4 Final Assembly: Box-Averaged `sHit` (Q5) and Box Blocked-Fraction Variance

Pure Mathlib (finite sums only):
1. `β₀_Q5`: explicit `d`-dependent threshold ensuring `β₀_boot d ≤ β` and
   `p_eff d β ≤ p0_coarse d (b0_coarse d β)` for all `β ≥ β₀_Q5 d`.
2. `G_seam`: seam blocked-density good event `|blockedSeam| ≤ 4 * p_boot β * V`,
   Chebyshev failure bound `prob_not_Gseam_le_inv_t` (`≤ C / t + O(1 / N)`), and
   `sparsity_Gseam_expBlocked` bridging `SparsityBootstrap.sparsity_on_GT_all_sizes` to
   `CoarseDirtyTail`/`BoxVarianceAvg` for any hard-pin set `T`.
3. `box_sHit_avg_Q5`: full §15.4 eq (Q5) box-averaged hitting-weight bound `O(r^(2-d) + t⁻¹)`.
4. `box_var_blockedFrac_Q5`: box variance of `|blockedSeam ∩ B| / |B|` against `b_L(q)`.
-/

section ThresholdsAndGseam

/-- Linear envelope constant `K_b0 d` such that `b0_coarse d β ≤ K_b0 d * β` for all `β ≥ 1`. -/
noncomputable def K_b0 (d : ℕ) : ℕ :=
  max (max 4 (6 * LatticeNash.M_star d))
    (4 * Nat.ceil (Real.log (2 * (8 : ℝ) ^ d * (d.factorial : ℝ) / q_target d)) + 4) + 48 * d

lemma b0_coarse_le_K_b0_mul {d : ℕ} {β : ℝ} (hβ : 1 ≤ β) :
    (b0_coarse d β : ℝ) ≤ (K_b0 d : ℝ) * β := by
  have hceil : (Nat.ceil β : ℝ) ≤ 2 * β := by
    have hlt := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ β)
    linarith
  have h1 : ((max 4 (6 * LatticeNash.M_star d) : ℕ) : ℝ) ≤ (K_b0 d : ℝ) * β := by
    have hle : max 4 (6 * LatticeNash.M_star d) ≤ K_b0 d := by
      unfold K_b0; exact (le_max_left _ _).trans (Nat.le_add_right _ _)
    calc ((max 4 (6 * LatticeNash.M_star d) : ℕ) : ℝ)
        ≤ (K_b0 d : ℝ) := by exact_mod_cast hle
      _ ≤ (K_b0 d : ℝ) * β := le_mul_of_one_le_right (Nat.cast_nonneg _) hβ
  have h2 : ((4 * Nat.ceil (Real.log (2 * (8 : ℝ) ^ d * (d.factorial : ℝ) / q_target d)) + 4 : ℕ) : ℝ) ≤
      (K_b0 d : ℝ) * β := by
    have hle : 4 * Nat.ceil (Real.log (2 * (8 : ℝ) ^ d * (d.factorial : ℝ) / q_target d)) + 4 ≤ K_b0 d := by
      unfold K_b0; exact (le_max_right _ _).trans (Nat.le_add_right _ _)
    calc ((4 * Nat.ceil (Real.log (2 * (8 : ℝ) ^ d * (d.factorial : ℝ) / q_target d)) + 4 : ℕ) : ℝ)
        ≤ (K_b0 d : ℝ) := by exact_mod_cast hle
      _ ≤ (K_b0 d : ℝ) * β := le_mul_of_one_le_right (Nat.cast_nonneg _) hβ
  have h3 : ((24 * d * Nat.ceil β : ℕ) : ℝ) ≤ (K_b0 d : ℝ) * β := by
    have hle : 48 * d ≤ K_b0 d := by unfold K_b0; exact Nat.le_add_left _ _
    have hR : ((48 * d : ℕ) : ℝ) ≤ (K_b0 d : ℝ) := by exact_mod_cast hle
    push_cast at hR ⊢
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  unfold b0_coarse
  rcases le_total (max 4 (6 * LatticeNash.M_star d))
      (max (24 * d * Nat.ceil β)
        (4 * Nat.ceil (Real.log (2 * (8 : ℝ) ^ d * (d.factorial : ℝ) / q_target d)) + 4)) with hA | hA
  · rw [max_eq_right hA]
    rcases le_total (24 * d * Nat.ceil β)
        (4 * Nat.ceil (Real.log (2 * (8 : ℝ) ^ d * (d.factorial : ℝ) / q_target d)) + 4) with hB | hB
    · rw [max_eq_right hB]; exact h2
    · rw [max_eq_left hB]; exact h3
  · rw [max_eq_left hA]; exact h1

lemma K_b0_pos (d : ℕ) : 0 < K_b0 d := by
  have h : 4 ≤ K_b0 d := by
    unfold K_b0; exact ((le_max_left 4 _).trans (le_max_left _ _)).trans (Nat.le_add_right _ _)
  omega

/-- Lower threshold on `β` (depending only on `d`) ensuring `β₀_boot d ≤ β`, `16 ≤ β`,
and `p_eff d β ≤ p0_coarse d (b0_coarse d β)`! -/
noncomputable def β₀_Q5 (d : ℕ) : ℝ :=
  max (max (β₀_boot d) 16)
    (((Real.exp (8 * C0_boot d) * Real.sqrt (K_b0 d : ℝ)) /
      ((q_target d / (witnessCountCoeff d : ℝ)) ^ ((1 : ℝ) / (2 * (d : ℝ))))) ^ (5 / 2 : ℝ))

lemma β₀_boot_le_β₀_Q5 (d : ℕ) : β₀_boot d ≤ β₀_Q5 d :=
  (le_max_left _ _).trans (le_max_left _ _)

lemma sixteen_le_β₀_Q5 (d : ℕ) : 16 ≤ β₀_Q5 d :=
  (le_max_right _ _).trans (le_max_left _ _)

lemma b0_coarse_ge_4 (d : ℕ) (β : ℝ) : 4 ≤ b0_coarse d β :=
  (le_max_left 4 _).trans (le_max_left _ _)

lemma b0_coarse_mono (d : ℕ) {β₁ β₂ : ℝ} (h : β₁ ≤ β₂) : b0_coarse d β₁ ≤ b0_coarse d β₂ := by
  unfold b0_coarse
  exact max_le_max_left _ (max_le_max_right _ (Nat.mul_le_mul_left (24 * d) (Nat.ceil_mono h)))

lemma p_eff_le_p0_coarse_of_ge {d : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ : β₀_Q5 d ≤ β) :
    p_eff d β ≤ p0_coarse d (b0_coarse d β) := by
  have hβ16 : 16 ≤ β := le_trans (sixteen_le_β₀_Q5 d) hβ
  have hβ_pos : 0 < β := by linarith
  have hβ1 : 1 ≤ β := by linarith
  set c_q : ℝ := (q_target d / (witnessCountCoeff d : ℝ)) ^ ((1 : ℝ) / (2 * (d : ℝ)))
  have hc_q_pos : 0 < c_q :=
    Real.rpow_pos_of_pos (div_pos (q_target_pos d) (Nat.cast_pos.mpr (witnessCountCoeff_pos d))) _
  set A : ℝ := Real.exp (8 * C0_boot d) * Real.sqrt (K_b0 d : ℝ) / c_q
  have hA_pos : 0 < A := div_pos (mul_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (K_b0_pos d)))) hc_q_pos
  have hβ_ge_A : A ^ (5 / 2 : ℝ) ≤ β := (le_max_right _ _).trans hβ
  have hpow25 : A ≤ β ^ (2 / 5 : ℝ) := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hA_pos.le _) hβ_ge_A (by norm_num : (0 : ℝ) ≤ 2 / 5)
    rw [← Real.rpow_mul hA_pos.le] at h1
    norm_num at h1
    exact h1
  have hb_le : Real.sqrt (b0_coarse d β : ℝ) ≤ Real.sqrt (K_b0 d : ℝ) * Real.sqrt β := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
    exact Real.sqrt_le_sqrt (b0_coarse_le_K_b0_mul hβ1)
  have hb_pos : 0 < Real.sqrt (b0_coarse d β : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by have := b0_coarse_ge_4 d β; omega))
  unfold p_eff p0_coarse p_boot
  rw [le_div_iff₀ hb_pos]
  have hβ_split : β ^ (-(9 / 10 : ℝ)) * Real.sqrt β = (β ^ (2 / 5 : ℝ))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hβ_pos, ← Real.rpow_neg hβ_pos.le]
    congr 1; norm_num
  have hA_mul : Real.exp (8 * C0_boot d) * Real.sqrt (K_b0 d : ℝ) ≤ c_q * β ^ (2 / 5 : ℝ) := by
    have := (div_le_iff₀ hc_q_pos).mp hpow25
    linarith
  calc β ^ (-(9 / 10 : ℝ)) * Real.exp (8 * C0_boot d) * Real.sqrt (b0_coarse d β : ℝ)
      ≤ β ^ (-(9 / 10 : ℝ)) * Real.exp (8 * C0_boot d) * (Real.sqrt (K_b0 d : ℝ) * Real.sqrt β) :=
        mul_le_mul_of_nonneg_left hb_le (mul_nonneg (Real.rpow_nonneg hβ_pos.le _) (Real.exp_pos _).le)
    _ = (β ^ (-(9 / 10 : ℝ)) * Real.sqrt β) * (Real.exp (8 * C0_boot d) * Real.sqrt (K_b0 d : ℝ)) := by ring
    _ = (β ^ (2 / 5 : ℝ))⁻¹ * (Real.exp (8 * C0_boot d) * Real.sqrt (K_b0 d : ℝ)) := by rw [hβ_split]
    _ ≤ (β ^ (2 / 5 : ℝ))⁻¹ * (c_q * β ^ (2 / 5 : ℝ)) :=
        mul_le_mul_of_nonneg_left hA_mul (inv_nonneg.mpr (Real.rpow_nonneg hβ_pos.le _))
    _ = c_q := by
        have hne : β ^ (2 / 5 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hβ_pos _).ne'
        field_simp [hne]

/-- Seam blocked-density good event `G_seam`: `|blockedSeam| ≤ 4 * p_boot β * V`. -/
def G_seam (d l N : ℕ) (β : ℝ) (cfg : SwitchCfg d l N × SoftCfg d l) : Prop :=
  ((blockedSeam d l (permOf d l N cfg.1) cfg.2).card : ℝ) ≤ 4 * p_boot β * (V d l : ℝ)

open Classical in
/-- Chebyshev bound on `P(¬ G_seam)` using `DiscreteExposureBase.var_blockedFrac_le` and
`SparsityBootstrap.bL_le_half_of_q_ge`:
`P(¬ G_seam) ≤ (4 / (9 * (p_boot β)^2)) * (q * V)⁻¹ + (8 / (9 * (p_boot β)^2)) * (d * V * β)^2 / N`! -/
theorem prob_not_Gseam_le_inv_t {d l N : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ : β₀_boot d ≤ β)
    (hL : L₀_boot d β ≤ l + 3) (hN : N₀_boot d l β ≤ N)
    {q : ℝ} (hq_lo : B_boot d β * (k_boot d β : ℝ) / (V d l : ℝ) ≤ q) (hq_hi : q ≤ 1) :
    ∑ cfg ∈ univ.filter (fun cfg : SwitchCfg d l N × SoftCfg d l => ¬ G_seam d l N β cfg),
      jointWeight d l N (β / (N : ℝ)) q cfg ≤
      (4 / (9 * (p_boot β) ^ 2)) * (q * (V d l : ℝ))⁻¹ +
      (8 / (9 * (p_boot β) ^ 2)) * ((d : ℝ) * (V d l : ℝ) * β) ^ 2 / (N : ℝ) := by
  have hβ16 : 16 ≤ β := le_trans (β₀_boot_ge_16 d) hβ
  have hβ_pos : 0 < β := by linarith
  have hN1 : 1 ≤ N := by
    have h1 : 100 ≤ SparsityBootstrapBase.N17 d l (SparsityBootstrapBase.A_boot d β) β :=
      (Nat.le_add_left 100 _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have h2 : SparsityBootstrapBase.N17 d l (SparsityBootstrapBase.A_boot d β) β ≤ N := hN
    omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hVpos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  let p := β / (N : ℝ)
  have hp0 : 0 ≤ p := div_nonneg hβ_pos.le hNpos.le
  have hp1 : p ≤ 1 := by
    dsimp only [p]; rw [div_le_one hNpos]
    set E := 500 * (d : ℝ) ^ 3 * (V d l : ℝ) * β ^ 3 * (2 : ℝ) ^ (SparsityBootstrapBase.A_boot d β)
    have hEN : Nat.ceil E ≤ N := by
      have h1 : Nat.ceil E + 100 ≤ SparsityBootstrapBase.N17 d l (SparsityBootstrapBase.A_boot d β) β :=
        (le_max_right _ _).trans (le_max_right _ _)
      have h2 : SparsityBootstrapBase.N17 d l (SparsityBootstrapBase.A_boot d β) β ≤ N := hN
      omega
    have hEN_R : (Nat.ceil E : ℝ) ≤ (N : ℝ) := by exact_mod_cast hEN
    have hβ_le_E : β ≤ E := by
      dsimp only [E]
      have hd1 : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ d by omega))
      have hV1 : (1 : ℝ) ≤ (V d l : ℝ) := by exact_mod_cast V_pos d l
      have h2A : (1 : ℝ) ≤ (2 : ℝ) ^ (SparsityBootstrapBase.A_boot d β) := one_le_pow₀ (by norm_num)
      have hβ2 : (1 : ℝ) ≤ β ^ 2 := one_le_pow₀ (by linarith)
      have hprod : (1 : ℝ) ≤ 500 * (d : ℝ) ^ 3 * (V d l : ℝ) * β ^ 2 * (2 : ℝ) ^ (SparsityBootstrapBase.A_boot d β) := by
        have h1 : (1 : ℝ) ≤ (d : ℝ) ^ 3 * (V d l : ℝ) := one_le_mul_of_one_le_of_one_le hd1 hV1
        have h2 : (1 : ℝ) ≤ β ^ 2 * (2 : ℝ) ^ (SparsityBootstrapBase.A_boot d β) := one_le_mul_of_one_le_of_one_le hβ2 h2A
        have h12 : (1 : ℝ) ≤ ((d : ℝ) ^ 3 * (V d l : ℝ)) * (β ^ 2 * (2 : ℝ) ^ (SparsityBootstrapBase.A_boot d β)) :=
          one_le_mul_of_one_le_of_one_le h1 h2
        linarith
      have hmul := mul_le_mul_of_nonneg_left hprod hβ_pos.le
      linarith
    linarith [Nat.le_ceil E]
  have hpb_pos : 0 < p_boot β := by unfold p_boot; exact Real.rpow_pos_of_pos hβ_pos _
  have hq0 : 0 < q := by
    have hBpos : 0 < B_boot d β := div_pos (lt_of_lt_of_le zero_lt_one (C0_boot_ge_one d)) hpb_pos
    have hkpos : (0 : ℝ) < (k_boot d β : ℝ) := by
      have : 2 * d ≤ k_boot d β := le_max_left _ _
      exact Nat.cast_pos.mpr (by omega)
    exact lt_of_lt_of_le (div_pos (mul_pos hBpos hkpos) hVpos) hq_lo
  have hbL := (bL_le_half_of_q_ge hd hβ hL hN hq_lo hq_hi).1
  have hvar := var_blockedFrac_le d l N hp0 hp1 hq0 hq_hi
  have hmarkov : (9 * (p_boot β) ^ 2) *
      ∑ cfg ∈ univ.filter (fun cfg : SwitchCfg d l N × SoftCfg d l => ¬ G_seam d l N β cfg),
        jointWeight d l N p q cfg ≤
      ∑ cfg : SwitchCfg d l N × SoftCfg d l,
        jointWeight d l N p q cfg *
          ((((blockedSeam d l (permOf d l N cfg.1) cfg.2).card : ℝ) / (V d l : ℝ)) -
            bL d l N p q) ^ 2 := by
    rw [Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_le_sum; intro cfg _
    have hw := jointWeight_nonneg d l N hp0 hp1 hq0.le hq_hi cfg
    by_cases hG : G_seam d l N β cfg
    · rw [if_neg (not_not.mpr hG)]
      exact mul_nonneg hw (sq_nonneg _)
    · rw [if_pos hG]
      unfold G_seam at hG; push Not at hG
      have hdiv_gt : 4 * p_boot β < ((blockedSeam d l (permOf d l N cfg.1) cfg.2).card : ℝ) / (V d l : ℝ) :=
        (lt_div_iff₀ hVpos).mpr hG
      have hdiff : 3 * p_boot β ≤ ((blockedSeam d l (permOf d l N cfg.1) cfg.2).card : ℝ) / (V d l : ℝ) - bL d l N p q := by
        linarith
      have hsq : 9 * (p_boot β) ^ 2 ≤
          ((((blockedSeam d l (permOf d l N cfg.1) cfg.2).card : ℝ) / (V d l : ℝ)) - bL d l N p q) ^ 2 := by
        nlinarith [hpb_pos]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hsq hw
  have h9pos : 0 < 9 * (p_boot β) ^ 2 := by positivity
  have hdiv := (le_div_iff₀' h9pos).mpr (hmarkov.trans hvar)
  refine hdiv.trans (le_of_eq ?_)
  dsimp only [p]
  field_simp [h9pos.ne', hNpos.ne', (mul_pos hq0 hVpos).ne']

open Classical in
/-- Exact `CoarseDirtyTail` / `BoxVarianceAvg` sparsity interface for `expBlocked` on `G_seam`,
for ANY hard-pin set `T : Finset (X d l)` (both `T = {x}` and `T = ∅`)! -/
theorem sparsity_Gseam_expBlocked {d l N : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ : β₀_boot d ≤ β)
    (hL : L₀_boot d β ≤ l + 3) (hN : N₀_boot d l β ≤ N)
    {q : ℝ} (hq_lo : B_boot d β * (k_boot d β : ℝ) / (V d l : ℝ) ≤ q) (hq_hi : q ≤ 1)
    (T : Finset (X d l)) (u : Fin N) (S : Finset (X d l))
    (hS : ∀ (x₀ : X d l) (rad : ℕ), ((S.filter (fun y => torusDist d (l + 3) x₀ y ≤ rad)).card : ℝ) ≤
      M0_sp d * (1 + (rad : ℝ)) ^ alpha_coarse) :
    ∑ cfg ∈ univ.filter (fun cfg : SwitchCfg d l N × SoftCfg d l =>
        G_seam d l N β cfg ∧ S ⊆ expBlocked (extractExposure d l N T cfg.1 cfg.2) (u.val * K_edge d l)),
      jointWeight d l N (β / (N : ℝ)) q cfg ≤ (p_eff d β) ^ S.card := by
  have hβ16 : 16 ≤ β := le_trans (β₀_boot_ge_16 d) hβ
  have hN1 : 1 ≤ N := by
    have h1 : 100 ≤ SparsityBootstrapBase.N17 d l (SparsityBootstrapBase.A_boot d β) β :=
      (Nat.le_add_left 100 _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have h2 : SparsityBootstrapBase.N17 d l (SparsityBootstrapBase.A_boot d β) β ≤ N := hN
    omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hp0 : 0 ≤ β / (N : ℝ) := div_nonneg (by linarith) hNpos.le
  have hp1 : β / (N : ℝ) ≤ 1 := by
    rw [div_le_one hNpos]
    set E := 500 * (d : ℝ) ^ 3 * (V d l : ℝ) * β ^ 3 * (2 : ℝ) ^ (SparsityBootstrapBase.A_boot d β)
    have hEN : Nat.ceil E ≤ N := by
      have h1 : Nat.ceil E + 100 ≤ SparsityBootstrapBase.N17 d l (SparsityBootstrapBase.A_boot d β) β :=
        (le_max_right _ _).trans (le_max_right _ _)
      have h2 : SparsityBootstrapBase.N17 d l (SparsityBootstrapBase.A_boot d β) β ≤ N := hN
      omega
    have hEN_R : (Nat.ceil E : ℝ) ≤ (N : ℝ) := by exact_mod_cast hEN
    have hβ_le_E : β ≤ E := by
      dsimp only [E]
      have hd1 : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ d by omega))
      have hV1 : (1 : ℝ) ≤ (V d l : ℝ) := by exact_mod_cast V_pos d l
      have h2A : (1 : ℝ) ≤ (2 : ℝ) ^ (SparsityBootstrapBase.A_boot d β) := one_le_pow₀ (by norm_num)
      have hβ2 : (1 : ℝ) ≤ β ^ 2 := one_le_pow₀ (by linarith)
      have hprod : (1 : ℝ) ≤ 500 * (d : ℝ) ^ 3 * (V d l : ℝ) * β ^ 2 * (2 : ℝ) ^ (SparsityBootstrapBase.A_boot d β) := by
        have h1 : (1 : ℝ) ≤ (d : ℝ) ^ 3 * (V d l : ℝ) := one_le_mul_of_one_le_of_one_le hd1 hV1
        have h2 : (1 : ℝ) ≤ β ^ 2 * (2 : ℝ) ^ (SparsityBootstrapBase.A_boot d β) := one_le_mul_of_one_le_of_one_le hβ2 h2A
        have h12 : (1 : ℝ) ≤ ((d : ℝ) ^ 3 * (V d l : ℝ)) * (β ^ 2 * (2 : ℝ) ^ (SparsityBootstrapBase.A_boot d β)) :=
          one_le_mul_of_one_le_of_one_le h1 h2
        linarith
      have hmul := mul_le_mul_of_nonneg_left hprod (by linarith : (0 : ℝ) ≤ β)
      linarith
    linarith [Nat.le_ceil E]
  have hq0 : 0 ≤ q := le_trans (by
    unfold B_boot p_boot; have := C0_boot_ge_one d; have := Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < β) (-(9 / 10 : ℝ)); positivity) hq_lo
  have hsub : univ.filter (fun cfg : SwitchCfg d l N × SoftCfg d l =>
        G_seam d l N β cfg ∧ S ⊆ expBlocked (extractExposure d l N T cfg.1 cfg.2) (u.val * K_edge d l)) ⊆
      univ.filter (fun cfg : SwitchCfg d l N × SoftCfg d l =>
        ((blockedSeam d l (permOf d l N cfg.1) cfg.2).card : ℝ) ≤ 4 * p_boot β * (V d l : ℝ) ∧
        S ⊆ blockedAtSlice d l N cfg.1 cfg.2 u.val) := by
    intro cfg hcfg
    rcases (mem_filter.mp hcfg).2 with ⟨hG, hSsub⟩
    exact mem_filter.mpr ⟨mem_univ _, hG,
      hSsub.trans (expBlocked_extractExposure_subset_blockedAtSlice d l N T cfg.1 cfg.2 u.val u.isLt.le)⟩
  have hsp : IsSparseTorus d l (M0_sp d) α_sp S := by
    intro x₀ rad; exact hS x₀ rad
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun cfg _ _ =>
      jointWeight_nonneg d l N hp0 hp1 hq0 hq_hi cfg).trans
    (sparsity_on_GT_all_sizes hd hβ hL hN hq_lo hq_hi u.val u.isLt.le S hsp)

end ThresholdsAndGseam

section FinalQ5AndBoxVariance

/-- Final §15.4 eq (Q5) constant (depending only on `d` and `β`). -/
noncomputable def C_Q5 (d : ℕ) (β : ℝ) : ℝ :=
  let b := b0_coarse d β
  let C_geom : ℝ := (200 : ℝ) ^ (2 * d - 2) * polyExpConst (c_b d) (γ_b d) (2 * d - 2) * (2 * (b : ℝ)) ^ (d - 2)
  C_Q5_abs d b β * (3 + 4 / (9 * (p_boot β) ^ 2) + C_geom)

lemma C_Q5_pos {d : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ : 1 ≤ β) : 0 < C_Q5 d β := by
  unfold C_Q5; dsimp only
  have hb1 : 1 ≤ b0_coarse d β := le_trans (by norm_num) (b0_coarse_ge_4 d β)
  have h1 := C_Q5_abs_pos (b := b0_coarse d β) hd hb1 hβ
  have hpe := polyExpConst_pos (c_b d) (γ_b d) (2 * d - 2)
  have hpb : 0 < p_boot β := by unfold p_boot; exact Real.rpow_pos_of_pos (by linarith) _
  positivity

/-- Required torus side-length threshold for §15.4 eq (Q5). -/
noncomputable def L₀_Q5 (d : ℕ) (β : ℝ) : ℕ :=
  max (L₀_boot d β) (200 * b0_coarse d β)

/-- Required `N` threshold so all finite-`N` discretization terms are dominated by `r^(2-d)`. -/
noncomputable def N_Q5 (d l : ℕ) (β : ℝ) (r : ℕ) (q : ℝ) : ℕ :=
  let b := b0_coarse d β
  let M_grid : ℕ := max 4 (Nat.ceil (max ((r : ℝ) ^ d) (q * (V d l : ℝ))))
  max (max (N₀_boot d l β) b)
    (max (Nat.ceil ((((8 / (9 * (p_boot β) ^ 2)) * ((d : ℝ) * (V d l : ℝ) * β) ^ 2 +
            4 * (d : ℝ) * (V d l : ℝ) * β + 8 * ((d : ℝ) * (V d l : ℝ) * β) ^ 2) *
            (r : ℝ) ^ (d - 2))) + 1)
      (Nat.ceil (Real.sqrt (128 * (d : ℝ) ^ 3 * (V d l : ℝ) * β ^ 3 * (M_grid : ℝ))) + 1))

lemma coarse_badGeom_term_le {d l b r : ℕ} (hd : 3 ≤ d) (hb : 1 ≤ b) (hL : 200 * b ≤ l + 3)
    (hr1 : 1 ≤ r) (hr_hi : r ≤ l + 3) :
    (((l + 3) / b : ℕ) : ℝ) ^ d * Real.exp (-c_b d * ((((l + 3) / b) / 100 : ℕ) : ℝ) ^ (γ_b d)) ≤
      ((200 : ℝ) ^ (2 * d - 2) * polyExpConst (c_b d) (γ_b d) (2 * d - 2) * (2 * (b : ℝ)) ^ (d - 2)) *
        (r : ℝ) ^ (2 - (d : ℝ)) := by
  let m := (l + 3) / b
  let k := m / 100
  have hm200 : 200 ≤ m := (Nat.le_div_iff_mul_le hb).mpr (by omega)
  have hk2 : 2 ≤ k := (Nat.le_div_iff_mul_le (by norm_num : 0 < 100)).mpr (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hm_le_200k : (m : ℝ) ≤ 200 * (k : ℝ) := by
    have h1 : m < (k + 1) * 100 := (Nat.lt_div_mul_add (a := m) (b := 100) (by norm_num)).trans_eq (by ring)
    have h2 : m ≤ 200 * k := by omega
    have h2R : (m : ℝ) ≤ ((200 * k : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at h2R; exact h2R
  have hr_le_2bm : (r : ℝ) ≤ (2 * (b : ℝ)) * (m : ℝ) := by
    have h1 : l + 3 < (m + 1) * b := (Nat.lt_div_mul_add (a := l + 3) (b := b) hb).trans_eq (by ring)
    have h2 : r ≤ (2 * b) * m := by
      have : m + 1 ≤ 2 * m := by omega
      calc r ≤ l + 3 := hr_hi
        _ ≤ (m + 1) * b := h1.le
        _ ≤ (2 * m) * b := Nat.mul_le_mul_right b this
        _ = (2 * b) * m := by ring
    have h2R : (r : ℝ) ≤ (((2 * b) * m : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at h2R; exact h2R
  have hpe := rpow_mul_exp_neg_le (c_b_pos d) (γ_b_pos d) hk_pos.le (2 * d - 2)
  have hm_pow : (m : ℝ) ^ (2 * d - 2) ≤ (200 : ℝ) ^ (2 * d - 2) * (k : ℝ) ^ (2 * d - 2) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hm_pos.le hm_le_200k (2 * d - 2)
  have hr_pow : (r : ℝ) ^ (d - 2) ≤ (2 * (b : ℝ)) ^ (d - 2) * (m : ℝ) ^ (d - 2) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hr_pos.le hr_le_2bm (d - 2)
  have hsplit : (m : ℝ) ^ d * (m : ℝ) ^ (d - 2) = (m : ℝ) ^ (2 * d - 2) := by
    rw [← pow_add]; congr 1; omega
  have hprod : (m : ℝ) ^ d * Real.exp (-c_b d * (k : ℝ) ^ (γ_b d)) * (r : ℝ) ^ (d - 2) ≤
      (200 : ℝ) ^ (2 * d - 2) * polyExpConst (c_b d) (γ_b d) (2 * d - 2) * (2 * (b : ℝ)) ^ (d - 2) := by
    calc (m : ℝ) ^ d * Real.exp (-c_b d * (k : ℝ) ^ (γ_b d)) * (r : ℝ) ^ (d - 2)
        ≤ (m : ℝ) ^ d * Real.exp (-c_b d * (k : ℝ) ^ (γ_b d)) * ((2 * (b : ℝ)) ^ (d - 2) * (m : ℝ) ^ (d - 2)) :=
          mul_le_mul_of_nonneg_left hr_pow (by positivity)
      _ = (2 * (b : ℝ)) ^ (d - 2) * ((m : ℝ) ^ (2 * d - 2) * Real.exp (-c_b d * (k : ℝ) ^ (γ_b d))) := by
          rw [← hsplit]; ring
      _ ≤ (2 * (b : ℝ)) ^ (d - 2) * (((200 : ℝ) ^ (2 * d - 2) * (k : ℝ) ^ (2 * d - 2)) *
            Real.exp (-c_b d * (k : ℝ) ^ (γ_b d))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm_pow (Real.exp_pos _).le) (by positivity)
      _ = (2 * (b : ℝ)) ^ (d - 2) * (200 : ℝ) ^ (2 * d - 2) *
            ((k : ℝ) ^ (2 * d - 2) * Real.exp (-c_b d * (k : ℝ) ^ (γ_b d))) := by ring
      _ ≤ (2 * (b : ℝ)) ^ (d - 2) * (200 : ℝ) ^ (2 * d - 2) * polyExpConst (c_b d) (γ_b d) (2 * d - 2) :=
          mul_le_mul_of_nonneg_left hpe (by positivity)
      _ = _ := by ring
  have hr_inv : (r : ℝ) ^ (2 - (d : ℝ)) = ((r : ℝ) ^ (d - 2))⁻¹ := by
    rw [← Real.rpow_natCast (r : ℝ) (d - 2), ← Real.rpow_neg hr_pos.le]
    congr 1
    have hcast : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := Nat.cast_sub (by omega)
    linarith
  rw [hr_inv, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hr_pos (d - 2))]
  exact hprod

open Classical in
/-- Final Section 15.4 eq (Q5) box-averaged hitting-weight bound:
`(1 / r^d) * ∑ i ∈ (box d l z_box r).erase x, sHit d l N (β / N) q i x ≤ C_Q5 d β * (r^(2-d) + (q * V)⁻¹)`! -/
theorem box_sHit_avg_Q5 {d l N : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ : β₀_Q5 d ≤ β)
    (hL : L₀_Q5 d β ≤ l + 3) {r : ℕ} (hr_lo : 2 * b0_coarse d β ≤ r) (hr_hi : r ≤ l + 3)
    {q : ℝ} (hq_lo : B_boot d β * (k_boot d β : ℝ) / (V d l : ℝ) ≤ q) (hq_hi : q ≤ 1 / 4)
    (hN : N_Q5 d l β r q ≤ N) (z_box x : X d l) :
    (1 / (r : ℝ) ^ d) * ∑ i ∈ (box d l z_box r).erase x, sHit d l N (β / (N : ℝ)) q i x ≤
      C_Q5 d β * ((r : ℝ) ^ (2 - (d : ℝ)) + (q * (V d l : ℝ))⁻¹) := by
  let b := b0_coarse d β
  have hb4 : 4 ≤ b := b0_coarse_ge_4 d β
  have hb1 : 1 ≤ b := by omega
  have hβ_boot : β₀_boot d ≤ β := le_trans (β₀_boot_le_β₀_Q5 d) hβ
  have hβ16 : 16 ≤ β := le_trans (sixteen_le_β₀_Q5 d) hβ
  have hβ1 : 1 ≤ β := by linarith
  have hL_boot : L₀_boot d β ≤ l + 3 := le_trans (le_max_left _ _) hL
  have hL_200 : 200 * b ≤ l + 3 := le_trans (le_max_right _ _) hL
  have hN_boot : N₀_boot d l β ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN_b : b ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hr1 : 1 ≤ r := by omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hpb_pos : 0 < p_boot β := by unfold p_boot; exact Real.rpow_pos_of_pos (by linarith) _
  have hpb_le1 : p_boot β ≤ 1 := by
    unfold p_boot
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hBk_ge1 : 1 ≤ B_boot d β * (k_boot d β : ℝ) := by
    have hB1 : 1 ≤ B_boot d β := by
      unfold B_boot; rw [one_le_div hpb_pos]
      exact le_trans hpb_le1 (C0_boot_ge_one d)
    have hk1 : (1 : ℝ) ≤ (k_boot d β : ℝ) := by
      have : 2 * d ≤ k_boot d β := le_max_left _ _
      exact_mod_cast (show 1 ≤ k_boot d β by omega)
    nlinarith
  have ht1 : 1 ≤ q * (V d l : ℝ) := by
    have h1 := (div_le_iff₀ hV_pos).mp hq_lo
    linarith
  have hq0 : 0 < q := by
    by_contra hle; push Not at hle
    have : q * (V d l : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hV_pos.le
    linarith
  have hpeff0 : 0 ≤ p_eff d β := by unfold p_eff; positivity
  have hpeff_le : p_eff d β ≤ p0_coarse d b := p_eff_le_p0_coarse_of_ge hd hβ
  have hM0 : (2 * (d : ℝ)) ≤ M0_sp d := le_max_left _ _
  haveI : NeZero ((l + 3) / b) := ⟨by
    have := (Nat.le_div_iff_mul_le hb1).mpr hL_200; omega⟩
  -- Check `hN_grid`: `32 * N * d^3 * V * (β / N)^3 ≤ 1 / (4 * M_grid)`
  let M_grid : ℕ := max 4 (Nat.ceil (max ((r : ℝ) ^ d) (q * (V d l : ℝ))))
  have hM_pos : (0 : ℝ) < (M_grid : ℝ) := Nat.cast_pos.mpr (by dsimp only [M_grid]; omega)
  have hN_grid : 32 * (N : ℝ) * (d : ℝ) ^ 3 * (V d l : ℝ) * (β / (N : ℝ)) ^ 3 ≤
      1 / (4 * (M_grid : ℝ)) := by
    have hN_sq_ge : Real.sqrt (128 * (d : ℝ) ^ 3 * (V d l : ℝ) * β ^ 3 * (M_grid : ℝ)) ≤ (N : ℝ) := by
      set E_g : ℝ := Real.sqrt (128 * (d : ℝ) ^ 3 * (V d l : ℝ) * β ^ 3 * (M_grid : ℝ))
      have h1 : Nat.ceil E_g + 1 ≤ N :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
      have h2 : E_g ≤ (Nat.ceil E_g : ℝ) := Nat.le_ceil E_g
      have h3 : (Nat.ceil E_g : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_trans (Nat.le_succ _) h1)
      linarith
    have hsq : 128 * (d : ℝ) ^ 3 * (V d l : ℝ) * β ^ 3 * (M_grid : ℝ) ≤ (N : ℝ) ^ 2 := by
      have hrad_nn : 0 ≤ 128 * (d : ℝ) ^ 3 * (V d l : ℝ) * β ^ 3 * (M_grid : ℝ) := by positivity
      calc 128 * (d : ℝ) ^ 3 * (V d l : ℝ) * β ^ 3 * (M_grid : ℝ)
          = (Real.sqrt (128 * (d : ℝ) ^ 3 * (V d l : ℝ) * β ^ 3 * (M_grid : ℝ))) ^ 2 :=
            (Real.sq_sqrt hrad_nn).symm
        _ ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hN_sq_ge 2
    have hrew : 32 * (N : ℝ) * (d : ℝ) ^ 3 * (V d l : ℝ) * (β / (N : ℝ)) ^ 3 =
        32 * (d : ℝ) ^ 3 * (V d l : ℝ) * β ^ 3 / (N : ℝ) ^ 2 := by
      field_simp [hNpos.ne']
    rw [hrew, div_le_div_iff₀ (pow_pos hNpos 2) (by positivity)]
    linarith
  -- Invoke `box_sHit_avg_of_geom_bounds` with `G := G_seam d l N β`!
  have hG_fail := prob_not_Gseam_le_inv_t hd hβ_boot hL_boot hN_boot hq_lo (by linarith)
  have hsparse : ∀ (u : Fin N) (S : Finset (X d l)),
      (∀ (x₀ : X d l) (rad : ℕ), ((S.filter (fun y => torusDist d (l + 3) x₀ y ≤ rad)).card : ℝ) ≤
        M0_sp d * (1 + (rad : ℝ)) ^ alpha_coarse) →
      ∑ cfg ∈ univ.filter (fun cfg : SwitchCfg d l N × SoftCfg d l =>
        G_seam d l N β cfg ∧ S ⊆ expBlocked (extractExposure d l N {x} cfg.1 cfg.2) (u.val * K_edge d l)),
        jointWeight d l N (β / (N : ℝ)) q cfg ≤ (p_eff d β) ^ S.card :=
    fun u S hS => sparsity_Gseam_expBlocked hd hβ_boot hL_boot hN_boot hq_lo (by linarith) {x} u S hS
  have hmain := box_sHit_avg_of_geom_bounds (d := d) (l := l) (N := N) (b := b)
    hd hβ1 le_rfl hN_b hL_200 hM0 hpeff0 hpeff_le hq0 hq_hi ht1 z_box x hr_lo hr_hi hN_grid
    (G_seam d l N β) hG_fail hsparse
  -- Bound the coarse bad-geometry term and finite-`N` terms by `r^(2-d)`!
  have hbad := coarse_badGeom_term_le hd hb1 hL_200 hr1 hr_hi
  have hN_err : (8 / (9 * (p_boot β) ^ 2)) * ((d : ℝ) * (V d l : ℝ) * β) ^ 2 / (N : ℝ) +
      4 * (d : ℝ) * (V d l : ℝ) * β / (N : ℝ) ≤ (r : ℝ) ^ (2 - (d : ℝ)) := by
    have hN_ge : (((8 / (9 * (p_boot β) ^ 2)) * ((d : ℝ) * (V d l : ℝ) * β) ^ 2 +
        4 * (d : ℝ) * (V d l : ℝ) * β + 8 * ((d : ℝ) * (V d l : ℝ) * β) ^ 2) *
        (r : ℝ) ^ (d - 2)) ≤ (N : ℝ) := by
      set E_n : ℝ := ((8 / (9 * (p_boot β) ^ 2)) * ((d : ℝ) * (V d l : ℝ) * β) ^ 2 +
          4 * (d : ℝ) * (V d l : ℝ) * β + 8 * ((d : ℝ) * (V d l : ℝ) * β) ^ 2) *
          (r : ℝ) ^ (d - 2)
      have h1 : Nat.ceil E_n + 1 ≤ N :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
      have h2 := Nat.le_ceil E_n
      have h3 : (Nat.ceil E_n : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_trans (Nat.le_succ _) h1)
      linarith
    have hr_inv : (r : ℝ) ^ (2 - (d : ℝ)) = ((r : ℝ) ^ (d - 2))⁻¹ := by
      rw [← Real.rpow_natCast (r : ℝ) (d - 2), ← Real.rpow_neg hr_pos.le]
      congr 1; have hcast : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := Nat.cast_sub (by omega); linarith
    rw [hr_inv, ← add_div, div_le_iff₀ hNpos, inv_mul_eq_div, le_div_iff₀ (pow_pos hr_pos (d - 2))]
    have h8_nn : 0 ≤ 8 * ((d : ℝ) * (V d l : ℝ) * β) ^ 2 * (r : ℝ) ^ (d - 2) := by positivity
    linarith
  -- Combine inside `C_Q5_abs d b β * (...)`!
  refine hmain.trans ?_
  unfold C_Q5; dsimp only
  change C_Q5_abs d b β * _ ≤ (C_Q5_abs d b β * _) * _
  rw [mul_assoc (C_Q5_abs d b β)]
  apply mul_le_mul_of_nonneg_left _ (C_Q5_abs_pos hd hb1 hβ1).le
  set C_geom : ℝ := (200 : ℝ) ^ (2 * d - 2) * polyExpConst (c_b d) (γ_b d) (2 * d - 2) * (2 * (b : ℝ)) ^ (d - 2)
  have hCgeom_nn : 0 ≤ C_geom := by
    have := polyExpConst_pos (c_b d) (γ_b d) (2 * d - 2); positivity
  have hr2d_nn : 0 ≤ (r : ℝ) ^ (2 - (d : ℝ)) := Real.rpow_nonneg hr_pos.le _
  have htinv_nn : 0 ≤ (q * (V d l : ℝ))⁻¹ := inv_nonneg.mpr (by linarith)
  have hp4_nn : 0 ≤ 4 / (9 * (p_boot β) ^ 2) := by positivity
  have h1 : (4 / (9 * (p_boot β) ^ 2)) * (q * (V d l : ℝ))⁻¹ + (q * (V d l : ℝ))⁻¹ ≤
      (3 + 4 / (9 * (p_boot β) ^ 2) + C_geom) * (q * (V d l : ℝ))⁻¹ := by
    have : 4 / (9 * (p_boot β) ^ 2) + 1 ≤ 3 + 4 / (9 * (p_boot β) ^ 2) + C_geom := by linarith
    have := mul_le_mul_of_nonneg_right this htinv_nn
    linarith
  have h2 : (2 + C_geom) * (r : ℝ) ^ (2 - (d : ℝ)) ≤
      (3 + 4 / (9 * (p_boot β) ^ 2) + C_geom) * (r : ℝ) ^ (2 - (d : ℝ)) := by
    exact mul_le_mul_of_nonneg_right (by linarith) hr2d_nn
  linarith only [hbad, hN_err, h1, h2]

open Classical in
/-- Section 15.4 Box Blocked-Fraction Variance Bound:
For any box `B = box d l z_box r` with `2 * b0_coarse d β ≤ r ≤ l + 3`,
`E[(|blockedSeam ∩ B| / |B| - b_L(q))^2] ≤ (2 + 3 * C_Q5 d β) * (r^(2-d) + (q * V)⁻¹)`! -/
theorem box_var_blockedFrac_Q5 {d l N : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ : β₀_Q5 d ≤ β)
    (hL : L₀_Q5 d β ≤ l + 3) {r : ℕ} (hr_lo : 2 * b0_coarse d β ≤ r) (hr_hi : r ≤ l + 3)
    {q : ℝ} (hq_lo : B_boot d β * (k_boot d β : ℝ) / (V d l : ℝ) ≤ q) (hq_hi : q ≤ 1 / 4)
    (hN : N_Q5 d l β r q ≤ N) (z_box : X d l) :
    ∑ cfg : SwitchCfg d l N × SoftCfg d l,
      jointWeight d l N (β / (N : ℝ)) q cfg *
        ((((blockedSeam d l (permOf d l N cfg.1) cfg.2 ∩ box d l z_box r).card : ℝ) /
            ((box d l z_box r).card : ℝ)) -
          bL d l N (β / (N : ℝ)) q) ^ 2 ≤
      (2 + 3 * C_Q5 d β) * ((r : ℝ) ^ (2 - (d : ℝ)) + (q * (V d l : ℝ))⁻¹) := by
  let b := b0_coarse d β
  have hb4 : 4 ≤ b := b0_coarse_ge_4 d β
  have hβ_boot : β₀_boot d ≤ β := le_trans (β₀_boot_le_β₀_Q5 d) hβ
  have hβ16 : 16 ≤ β := le_trans (sixteen_le_β₀_Q5 d) hβ
  have hN_boot : N₀_boot d l β ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN_b : b ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hr1 : 1 ≤ r := by omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hpb_pos : 0 < p_boot β := by unfold p_boot; exact Real.rpow_pos_of_pos (by linarith) _
  let p := β / (N : ℝ)
  have hp0 : 0 ≤ p := div_nonneg (by linarith) hNpos.le
  have hp1 : p ≤ 1 := by
    dsimp only [p]; rw [div_le_one hNpos]
    set E := 500 * (d : ℝ) ^ 3 * (V d l : ℝ) * β ^ 3 * (2 : ℝ) ^ (SparsityBootstrapBase.A_boot d β)
    have hEN : Nat.ceil E ≤ N := by
      have h1 : Nat.ceil E + 100 ≤ SparsityBootstrapBase.N17 d l (SparsityBootstrapBase.A_boot d β) β :=
        (le_max_right _ _).trans (le_max_right _ _)
      have h2 : SparsityBootstrapBase.N17 d l (SparsityBootstrapBase.A_boot d β) β ≤ N := hN_boot
      omega
    have hEN_R : (Nat.ceil E : ℝ) ≤ (N : ℝ) := by exact_mod_cast hEN
    have hβ_le_E : β ≤ E := by
      dsimp only [E]
      have hd1 : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ d by omega))
      have hV1 : (1 : ℝ) ≤ (V d l : ℝ) := by exact_mod_cast V_pos d l
      have h2A : (1 : ℝ) ≤ (2 : ℝ) ^ (SparsityBootstrapBase.A_boot d β) := one_le_pow₀ (by norm_num)
      have hβ2 : (1 : ℝ) ≤ β ^ 2 := one_le_pow₀ (by linarith)
      have hprod : (1 : ℝ) ≤ 500 * (d : ℝ) ^ 3 * (V d l : ℝ) * β ^ 2 * (2 : ℝ) ^ (SparsityBootstrapBase.A_boot d β) := by
        have h1 : (1 : ℝ) ≤ (d : ℝ) ^ 3 * (V d l : ℝ) := one_le_mul_of_one_le_of_one_le hd1 hV1
        have h2 : (1 : ℝ) ≤ β ^ 2 * (2 : ℝ) ^ (SparsityBootstrapBase.A_boot d β) := one_le_mul_of_one_le_of_one_le hβ2 h2A
        have h12 : (1 : ℝ) ≤ ((d : ℝ) ^ 3 * (V d l : ℝ)) * (β ^ 2 * (2 : ℝ) ^ (SparsityBootstrapBase.A_boot d β)) :=
          one_le_mul_of_one_le_of_one_le h1 h2
        linarith
      have hmul := mul_le_mul_of_nonneg_left hprod (by linarith : (0 : ℝ) ≤ β)
      linarith
    linarith [Nat.le_ceil E]
  have hq0 : 0 < q := by
    have hBpos : 0 < B_boot d β := div_pos (lt_of_lt_of_le zero_lt_one (C0_boot_ge_one d)) hpb_pos
    have hkpos : (0 : ℝ) < (k_boot d β : ℝ) := by
      have : 2 * d ≤ k_boot d β := le_max_left _ _
      exact Nat.cast_pos.mpr (by omega)
    exact lt_of_lt_of_le (div_pos (mul_pos hBpos hkpos) hV_pos) hq_lo
  have hB_card : (box d l z_box r).card = r ^ d := card_box d l z_box r hr_hi
  have hB_ne : (box d l z_box r).Nonempty := Finset.card_pos.mp (by rw [hB_card]; positivity)
  have hvar := box_var_blockedFrac_le d l N hp0 hp1 hq0 (by linarith) (box d l z_box r) hB_ne
  -- Swap the off-diagonal sum so `box_sHit_avg_Q5` applies directly to each `x ∈ box d l z_box r`!
  have hswap : ∑ i ∈ box d l z_box r, ∑ j ∈ (box d l z_box r).erase i, sHit d l N p q i j =
      ∑ j ∈ box d l z_box r, ∑ i ∈ (box d l z_box r).erase j, sHit d l N p q i j := by
    have hrew : ∀ (f : X d l → X d l → ℝ),
        ∑ i ∈ box d l z_box r, ∑ j ∈ (box d l z_box r).erase i, f i j =
        ∑ i ∈ box d l z_box r, ∑ j ∈ box d l z_box r, if j ≠ i then f i j else 0 := by
      intro f; apply Finset.sum_congr rfl; intro i _
      rw [← Finset.sum_filter]; congr 1; ext j; simp [Finset.mem_erase, Finset.mem_filter, and_comm]
    rw [hrew, Finset.sum_comm, hrew]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro i _
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  have hB_cardR : ((box d l z_box r).card : ℝ) = (r : ℝ) ^ d := by rw [hB_card, Nat.cast_pow]
  have hsum_sHit : (3 / ((box d l z_box r).card : ℝ) ^ 2) *
        ∑ i ∈ box d l z_box r, ∑ j ∈ (box d l z_box r).erase i, sHit d l N p q i j ≤
      3 * C_Q5 d β * ((r : ℝ) ^ (2 - (d : ℝ)) + (q * (V d l : ℝ))⁻¹) := by
    rw [hswap, hB_cardR]
    have hrew : (3 / ((r : ℝ) ^ d) ^ 2) *
          ∑ j ∈ box d l z_box r, ∑ i ∈ (box d l z_box r).erase j, sHit d l N p q i j =
        (3 / (r : ℝ) ^ d) * ∑ j ∈ box d l z_box r,
          ((1 / (r : ℝ) ^ d) * ∑ i ∈ (box d l z_box r).erase j, sHit d l N p q i j) := by
      rw [← Finset.mul_sum]; ring
    rw [hrew]
    calc (3 / (r : ℝ) ^ d) * ∑ j ∈ box d l z_box r,
            ((1 / (r : ℝ) ^ d) * ∑ i ∈ (box d l z_box r).erase j, sHit d l N p q i j)
        ≤ (3 / (r : ℝ) ^ d) * ∑ _j ∈ box d l z_box r,
            (C_Q5 d β * ((r : ℝ) ^ (2 - (d : ℝ)) + (q * (V d l : ℝ))⁻¹)) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j _ => box_sHit_avg_Q5 hd hβ hL hr_lo hr_hi hq_lo hq_hi hN z_box j)
            (by positivity)
      _ = (3 / (r : ℝ) ^ d) * ((r : ℝ) ^ d * (C_Q5 d β * ((r : ℝ) ^ (2 - (d : ℝ)) + (q * (V d l : ℝ))⁻¹))) := by
          rw [Finset.sum_const, nsmul_eq_mul, hB_cardR]
      _ = 3 * C_Q5 d β * ((r : ℝ) ^ (2 - (d : ℝ)) + (q * (V d l : ℝ))⁻¹) := by
          field_simp [(pow_pos hr_pos d).ne']
  have hdiag : 1 / ((box d l z_box r).card : ℝ) ≤ (r : ℝ) ^ (2 - (d : ℝ)) := by
    rw [hB_cardR, one_div]
    have hr_inv : (r : ℝ) ^ (2 - (d : ℝ)) = ((r : ℝ) ^ (d - 2))⁻¹ := by
      rw [← Real.rpow_natCast (r : ℝ) (d - 2), ← Real.rpow_neg hr_pos.le]
      congr 1; have hcast : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := Nat.cast_sub (by omega); linarith
    rw [hr_inv]
    apply inv_anti₀ (pow_pos hr_pos (d - 2))
    exact pow_le_pow_right₀ (by exact_mod_cast hr1) (by omega)
  have hN_var : 8 * (N : ℝ) * (((d : ℝ) * (V d l : ℝ)) * p) ^ 2 ≤ (r : ℝ) ^ (2 - (d : ℝ)) := by
    have hrew : 8 * (N : ℝ) * (((d : ℝ) * (V d l : ℝ)) * p) ^ 2 =
        8 * ((d : ℝ) * (V d l : ℝ) * β) ^ 2 / (N : ℝ) := by
      dsimp only [p]; field_simp [hNpos.ne']
    rw [hrew]
    have hr_inv : (r : ℝ) ^ (2 - (d : ℝ)) = ((r : ℝ) ^ (d - 2))⁻¹ := by
      rw [← Real.rpow_natCast (r : ℝ) (d - 2), ← Real.rpow_neg hr_pos.le]
      congr 1; have hcast : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := Nat.cast_sub (by omega); linarith
    rw [hr_inv, div_le_iff₀ hNpos, inv_mul_eq_div, le_div_iff₀ (pow_pos hr_pos (d - 2))]
    have hN_ge : (((8 / (9 * (p_boot β) ^ 2)) * ((d : ℝ) * (V d l : ℝ) * β) ^ 2 +
        4 * (d : ℝ) * (V d l : ℝ) * β + 8 * ((d : ℝ) * (V d l : ℝ) * β) ^ 2) *
        (r : ℝ) ^ (d - 2)) ≤ (N : ℝ) := by
      set E_n : ℝ := ((8 / (9 * (p_boot β) ^ 2)) * ((d : ℝ) * (V d l : ℝ) * β) ^ 2 +
          4 * (d : ℝ) * (V d l : ℝ) * β + 8 * ((d : ℝ) * (V d l : ℝ) * β) ^ 2) *
          (r : ℝ) ^ (d - 2)
      have h1 : Nat.ceil E_n + 1 ≤ N :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
      have h2 := Nat.le_ceil E_n
      have h3 : (Nat.ceil E_n : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_trans (Nat.le_succ _) h1)
      linarith
    have hrest_nn : 0 ≤ ((8 / (9 * (p_boot β) ^ 2)) * ((d : ℝ) * (V d l : ℝ) * β) ^ 2 +
        4 * (d : ℝ) * (V d l : ℝ) * β) * (r : ℝ) ^ (d - 2) := by positivity
    linarith
  have htinv_nn : 0 ≤ (q * (V d l : ℝ))⁻¹ := inv_nonneg.mpr (mul_pos hq0 hV_pos).le
  refine hvar.trans ?_
  linarith only [hdiag, hsum_sHit, hN_var, htinv_nn]

end FinalQ5AndBoxVariance

end Conjectures.EdgePublic.TothArcDiscrepancyRate.BoxVarianceQ5

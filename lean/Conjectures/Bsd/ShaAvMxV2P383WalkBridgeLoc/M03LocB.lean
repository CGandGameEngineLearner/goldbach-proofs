import Conjectures.Bsd.ShaAvMxV2P383WalkBridgeLoc.M03LocA
import Conjectures.Bsd.ShaAvArenaV2BridgeNoSimpleBad.M02ParamVTimingEncoding

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2025 OpenAI. Adapted for Goldbach-Proofs.

Part B/2 of SAV.MX.LocalizationKit: ParamV/Dimension/Scale margins, full-grid
site configuration, transport to ShaAvMxBaseV1.Draw, and localizationKit_proof.
Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvMxV2P383WalkBridgeLoc.LocMod

open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvApproxBaseV1
open Conjectures.Bsd.ShaAvMxBaseV1
open Conjectures.Bsd.ShaAvCoarseShiftLaw
open Conjectures.Bsd.ShaAvMxU
open Conjectures.Bsd.ShaAvMxU.BgKitsBridge
open Conjectures.Bsd.ShaAvBridgeV1
open Finset Filter Module Matrix MvPowerSeries Real

/-! ## Section 7: Elementary ParamV, Dimension, and Scale Margins (MX.{Sizes, Dimension, Loc.Margins}) -/

section MarginsSec

private lemma exp_1e100_gt : (10 : ℝ) ^ (12 : ℕ) ≤ Real.exp 1e100 := by
  have h1 : (10 : ℝ) ^ (12 : ℕ) ≤ (Real.exp 3) ^ (12 : ℕ) := by
    apply pow_le_pow_left₀ (by norm_num)
    have h2 : (2.71828 : ℝ) ≤ Real.exp 1 := by
      have := Real.exp_one_gt_d9
      linarith
    calc (10 : ℝ) ≤ (2.71828 : ℝ) ^ (3 : ℕ) := by norm_num
      _ ≤ (Real.exp 1) ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) h2 3
      _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
  refine h1.trans ?_
  rw [← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr (by norm_num)

private lemma pv_t_ge_pow (u : ParamV) : (10 : ℝ) ^ (12 : ℕ) ≤ u.t :=
  exp_1e100_gt.trans u.base.t_big

private lemma pv_L_eq (u : ParamV) : u.L = 100 * (u.t : ℝ) * Real.log 2 := by
  unfold ParamV.L Param.L Param.h Param.X
  rw [param_r_eq, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  ring

private lemma pv_L_ge_t (u : ParamV) : (u.t : ℝ) ≤ u.L := by
  have hlog : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  rw [pv_L_eq]
  have ht : (0 : ℝ) ≤ u.t := Nat.cast_nonneg _
  nlinarith

private lemma pv_L_le_100t (u : ParamV) : u.L ≤ 100 * (u.t : ℝ) := by
  have hlog : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  rw [pv_L_eq]
  have ht : (0 : ℝ) ≤ u.t := Nat.cast_nonneg _
  nlinarith

private lemma pv_L_ge_pow (u : ParamV) : (10 : ℝ) ^ (12 : ℕ) ≤ u.L :=
  (pv_t_ge_pow u).trans (pv_L_ge_t u)

private lemma pv_L_pos (u : ParamV) : 0 < u.L :=
  lt_of_lt_of_le (by positivity) (pv_L_ge_pow u)

private lemma pv_L_ge_one (u : ParamV) : (1 : ℝ) ≤ u.L :=
  (by norm_num : (1 : ℝ) ≤ 10 ^ 12).trans (pv_L_ge_pow u)

private lemma pv_Y_le_L (u : ParamV) : (u.Y : ℝ) ≤ u.L :=
  (Nat.cast_le.mpr (pv_Y_le_t u)).trans (pv_L_ge_t u)

private lemma pv_dim_le_Y (u : ParamV) : (u.dim : ℝ) ≤ u.Y := by
  have h : u.dim ≤ stepsAux u.dim := by
    unfold stepsAux Param.B
    have hd := u.dim_pos
    nlinarith
  exact_mod_cast h.trans u.steps_bound

private lemma pv_dim_le_L (u : ParamV) : (u.dim : ℝ) ≤ u.L :=
  (pv_dim_le_Y u).trans (pv_Y_le_L u)

private lemma pv_L_pow_le_X (u : ParamV) {k : ℕ} (hk : k ≤ 1000) :
    u.L ^ k ≤ u.X := by
  have hL : u.L ≤ 100 * (u.t : ℝ) := pv_L_le_100t u
  have ht : (10 : ℝ) ^ (12 : ℕ) ≤ u.t := pv_t_ge_pow u
  have htpos : (0 : ℝ) < u.t := Nat.cast_pos.mpr (pv_t_pos u)
  have h100 : (1 : ℝ) ≤ 100 * (u.t : ℝ) := by linarith [ht]
  have h1 : u.L ^ k ≤ (100 * (u.t : ℝ)) ^ 1000 :=
    (pow_le_pow_left₀ (pv_L_pos u).le hL k).trans (pow_le_pow_right₀ h100 hk)
  have h2 : (100 * (u.t : ℝ)) ^ 1000 ≤ Real.exp ((u.t : ℝ) / 2) := by
    have hlin : (100 * (u.t : ℝ)) ≤ Real.exp ((u.t : ℝ) / 2000) := by
      have hexp := Real.sum_le_exp_of_nonneg (show 0 ≤ (u.t : ℝ) / 2000 by positivity) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial, Nat.cast_one, pow_zero, div_one, pow_one] at hexp
      nlinarith only [hexp, ht]
    calc (100 * (u.t : ℝ)) ^ 1000
        ≤ (Real.exp ((u.t : ℝ) / 2000)) ^ 1000 := pow_le_pow_left₀ (by positivity) hlin 1000
      _ = Real.exp ((u.t : ℝ) / 2) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have h3 : Real.exp ((u.t : ℝ) / 2) ≤ u.X := by
    have hlog : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have hX : u.X = Real.exp ((u.t : ℝ) * Real.log 2) := by
      unfold ParamV.X Param.X
      rw [param_r_eq, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    rw [hX]
    exact Real.exp_le_exp.mpr (by nlinarith only [hlog, htpos])
  exact h1.trans (h2.trans h3)

private lemma pv_X_pow_200_le_P (u : ParamV) : u.X ^ 200 ≤ u.P := by
  rw [pv_P_eq]
  have hX1 : (1 : ℝ) ≤ u.X := (by norm_num : (1 : ℝ) ≤ 2).trans (param_X_ge_two u.base)
  exact pow_le_pow_right₀ hX1 (by have := u.dim_pos; omega)

private lemma pv_L_pow_le_P (u : ParamV) {k : ℕ} (hk : k ≤ 1000) : u.L ^ k ≤ u.P :=
  (pv_L_pow_le_X u hk).trans
    ((le_self_pow₀ ((by norm_num : (1 : ℝ) ≤ 2).trans (param_X_ge_two u.base))
      (by decide : 200 ≠ 0)).trans (pv_X_pow_200_le_P u))

private lemma pv_D_eq_P_pow_B (u : ParamV) : (u.D : ℝ) = u.P ^ Param.B := by
  have hD : u.D = (u.big.r) ^ (100 * Param.B) := param_D_eq u.big
  rw [hD, Nat.cast_pow, pow_mul]
  rfl

private lemma pv_log_D_le (u : ParamV) :
    2 * (u.dim : ℝ) * Real.log (u.D : ℝ) ≤ u.L ^ 2 := by
  have hD : u.D = 2 ^ (100 * Param.B * (u.t * (1 + u.dim))) := rfl
  rw [hD, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hst : (2 * u.dim : ℝ) * (100 * (Param.B : ℝ) * (1 + u.dim)) = (stepsAux u.dim : ℝ) := by
    unfold stepsAux; push_cast; ring
  have hstep_le : (stepsAux u.dim : ℝ) ≤ u.L :=
    (Nat.cast_le.mpr u.steps_bound).trans (pv_Y_le_L u)
  have hL : u.L = 100 * (u.t : ℝ) * Real.log 2 := pv_L_eq u
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have htlog : (u.t : ℝ) * Real.log 2 ≤ u.L := by
    rw [hL]; nlinarith [Nat.cast_nonneg (α := ℝ) u.t]
  calc 2 * (u.dim : ℝ) * (((100 * Param.B * (u.t * (1 + u.dim)) : ℕ) : ℝ) * Real.log 2)
      = ((2 * (u.dim : ℝ)) * (100 * (Param.B : ℝ) * (1 + u.dim))) * ((u.t : ℝ) * Real.log 2) := by
        push_cast; ring
    _ = (stepsAux u.dim : ℝ) * ((u.t : ℝ) * Real.log 2) := by rw [hst]
    _ ≤ u.L * u.L := mul_le_mul hstep_le htlog (by positivity) (pv_L_pos u).le
    _ = u.L ^ 2 := (sq u.L).symm

private lemma pv_level_le_L_sq {u : ParamV} {l : ℕ} (hl : 2 ^ l ∣ u.D) :
    (l : ℝ) ≤ u.L ^ 2 := by
  have hle : 2 ^ l ≤ 2 ^ (100 * Param.B * (u.t * (1 + u.dim))) :=
    Nat.le_of_dvd (pv_D_pos u) hl
  have hl' : l ≤ 100 * Param.B * (u.t * (1 + u.dim)) :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle
  have hs : 100 * Param.B * (1 + u.dim) ≤ stepsAux u.dim := by
    unfold stepsAux
    have hd := u.dim_pos
    calc 100 * Param.B * (1 + u.dim)
        = (100 * (1 + u.dim) * Param.B) * 1 := by ring
      _ ≤ (100 * (1 + u.dim) * Param.B) * (2 * u.dim) :=
          Nat.mul_le_mul_left _ (by omega)
  have hfin : l ≤ u.Y * u.t := by
    calc l ≤ (100 * Param.B * (1 + u.dim)) * u.t := by
            simpa only [mul_assoc, mul_left_comm, mul_comm] using hl'
      _ ≤ stepsAux u.dim * u.t := Nat.mul_le_mul_right _ hs
      _ ≤ u.Y * u.t := Nat.mul_le_mul_right _ u.steps_bound
  have hfin' : (l : ℝ) ≤ (u.Y : ℝ) * (u.t : ℝ) := by exact_mod_cast hfin
  calc (l : ℝ) ≤ (u.Y : ℝ) * (u.t : ℝ) := hfin'
    _ ≤ u.L * u.L := mul_le_mul (pv_Y_le_L u) (pv_L_ge_t u) (Nat.cast_nonneg _) (pv_L_pos u).le
    _ = u.L ^ 2 := (sq u.L).symm

private lemma pv_formalTau_ge_jL (u : ParamV) (j : ℕ) :
    (j : ℝ) * u.L ≤ Conjectures.Bsd.ShaAvArenaV2.Jets.formalTauV u j := by
  unfold Conjectures.Bsd.ShaAvArenaV2.Jets.formalTauV
  have hP1 : (1 : ℝ) ≤ u.P := (by norm_num : (1 : ℝ) ≤ 2).trans (pv_P_ge_two u)
  have hDP : (1 : ℝ) ≤ (u.D : ℝ) ^ 2 / u.P ^ Param.C := by
    rw [pv_D_eq_P_pow_B, ← pow_mul]
    have hle : Param.C ≤ Param.B * 2 := by unfold Param.B Param.C; omega
    generalize u.P = P at hP1 ⊢
    generalize (Param.B * 2 : ℕ) = m at hle ⊢
    generalize (Param.C : ℕ) = c at hle ⊢
    rw [one_le_div (pow_pos (zero_lt_one.trans_le hP1) c)]
    exact pow_le_pow_right₀ hP1 hle
  have hL : u.L ≤ u.L ^ 3000 := le_self_pow₀ (pv_L_ge_one u) (by decide)
  calc (j : ℝ) * u.L = (j : ℝ) * (1 * u.L) := by ring
    _ ≤ (j : ℝ) * (((u.D : ℝ) ^ 2 / u.P ^ Param.C) * u.L ^ 3000) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hDP hL (pv_L_pos u).le (zero_le_one.trans hDP)) (Nat.cast_nonneg _)
    _ = (j : ℝ) * (u.D : ℝ) ^ 2 * u.L ^ 3000 / u.P ^ Param.C := by ring

private lemma pv_formalTau_ge_one (u : ParamV) {j : ℕ} (hj : 1 ≤ j) :
    1 ≤ Conjectures.Bsd.ShaAvArenaV2.Jets.formalTauV u j := by
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  calc (1 : ℝ) = 1 * 1 := by ring
    _ ≤ (j : ℝ) * u.L := mul_le_mul hj1 (pv_L_ge_one u) zero_le_one (Nat.cast_nonneg _)
    _ ≤ Conjectures.Bsd.ShaAvArenaV2.Jets.formalTauV u j := pv_formalTau_ge_jL u j

section DynDimSec

variable {X : AV} (A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X)

private def dynDefect (l : ℕ) : ℝ :=
  if 2 ^ l = A.u.D then 1 / A.u.P ^ (190 * Param.A) else 1 / A.u.L ^ 90

private lemma dynDefect_coarse {l : ℕ} (hl : 2 ^ l ≠ A.u.D) :
    dynDefect A l = 1 / A.u.L ^ 90 := ite_eq_right hl

private lemma dynDefect_full {l : ℕ} (hl : 2 ^ l = A.u.D) :
    dynDefect A l = 1 / A.u.P ^ (190 * Param.A) := ite_eq_left hl

private lemma dynT_coarse {l : ℕ} (hl : 2 ^ l ≠ A.u.D) :
    A.u.L ^ 100 ≤ dynT A l ∧ (dynT A l : ℝ) ≤ 2 * A.u.L ^ 100 := by
  unfold dynT
  rw [ite_eq_right hl]
  have h1 : (1 : ℝ) ≤ A.u.L ^ 100 := one_le_pow₀ (pv_L_ge_one A.u)
  exact ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)⟩

private lemma dynT_full {l : ℕ} (hl : 2 ^ l = A.u.D) :
    A.u.P ^ (200 * Param.A) ≤ dynT A l ∧ (dynT A l : ℝ) ≤ 2 * A.u.P ^ (200 * Param.A) := by
  unfold dynT
  rw [ite_eq_left hl]
  have h1 : (1 : ℝ) ≤ A.u.P ^ (200 * Param.A) :=
    one_le_pow₀ ((by norm_num : (1 : ℝ) ≤ 2).trans (pv_P_ge_two A.u))
  exact ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)⟩

private lemma dynT_ge_L100 (l : ℕ) : A.u.L ^ 100 ≤ dynT A l := by
  by_cases h : 2 ^ l = A.u.D
  · refine le_trans ?_ (dynT_full A h).1
    exact (pv_L_pow_le_P A.u (by decide)).trans
      (le_self_pow₀ ((by norm_num : (1 : ℝ) ≤ 2).trans (pv_P_ge_two A.u)) (by decide))
  · exact (dynT_coarse A h).1

private lemma dynT_ge_100 (l : ℕ) : 100 ≤ dynT A l := by
  have h1 : (100 : ℝ) ≤ A.u.L ^ 100 := by
    have hL2 : (100 : ℝ) ≤ A.u.L := (by norm_num : (100 : ℝ) ≤ 10 ^ 12).trans (pv_L_ge_pow A.u)
    exact hL2.trans (le_self_pow₀ (pv_L_ge_one A.u) (by decide))
  exact_mod_cast h1.trans (dynT_ge_L100 A l)

private lemma dynT_pos (l : ℕ) : 0 < dynT A l := lt_of_lt_of_le (by decide) (dynT_ge_100 A l)

private lemma dynRate_coarse {l : ℕ} (hl : 2 ^ l ≠ A.u.D) : dynRate A l = 20 * A.u.dim :=
  ite_eq_right hl

private lemma dynRate_full {l : ℕ} (hl : 2 ^ l = A.u.D) :
    dynRate A l = 1 / A.u.P ^ (2000 * Param.A) :=
  ite_eq_left hl

private lemma dynRate_pos (l : ℕ) : 0 < dynRate A l := by
  by_cases h : 2 ^ l = A.u.D
  · rw [dynRate_full A h]
    have hP2 := pv_P_ge_two A.u
    generalize A.u.P = P at hP2 ⊢
    generalize (2000 * Param.A : ℕ) = k
    exact div_pos one_pos (pow_pos (by linarith) k)
  · rw [dynRate_coarse A h]
    have := A.u.dim_pos; positivity

private lemma dynDefect_pos (l : ℕ) : 0 < dynDefect A l := by
  by_cases h : 2 ^ l = A.u.D
  · rw [dynDefect_full A h]
    have hP2 := pv_P_ge_two A.u
    generalize A.u.P = P at hP2 ⊢
    generalize (190 * Param.A : ℕ) = k
    exact div_pos one_pos (pow_pos (by linarith) k)
  · rw [dynDefect_coarse A h]
    have hL := pv_L_pos A.u
    generalize A.u.L = L at hL ⊢
    generalize (90 : ℕ) = k
    exact div_pos one_pos (pow_pos hL k)

private lemma dynDefect_le_one (l : ℕ) : dynDefect A l ≤ 1 := by
  by_cases h : 2 ^ l = A.u.D
  · rw [dynDefect_full A h]
    have hP2 := pv_P_ge_two A.u
    generalize A.u.P = P at hP2 ⊢
    generalize (190 * Param.A : ℕ) = k
    exact (div_le_one (pow_pos (by linarith) k)).mpr (one_le_pow₀ (by linarith))
  · rw [dynDefect_coarse A h]
    have hL1 := pv_L_ge_one A.u
    generalize A.u.L = L at hL1 ⊢
    generalize (90 : ℕ) = k
    exact (div_le_one (pow_pos (zero_lt_one.trans_le hL1) k)).mpr (one_le_pow₀ hL1)

private lemma dynMult_all (l j : ℕ) :
    j * dynRate A l / dynT A l ≤ (dynMult A l j : ℝ) + 1 ∧
    (dynMult A l j : ℝ) ≤ j * dynRate A l / dynT A l := by
  unfold dynMult
  have hnn : 0 ≤ (j : ℝ) * dynRate A l / dynT A l :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (dynRate_pos A l).le) (Nat.cast_nonneg _)
  exact ⟨(Nat.lt_floor_add_one _).le, Nat.floor_le hnn⟩

private lemma tendsto_dynMult (l : ℕ) : Tendsto (dynMult A l) atTop atTop :=
  tendsto_nat_floor_atTop.comp <|
    (tendsto_natCast_atTop_atTop.atTop_mul_const (dynRate_pos A l)).atTop_div_const
      (Nat.cast_pos.mpr (dynT_pos A l))

private lemma dynMult_bounds (l : ℕ) : ∀ᶠ (j : ℕ) in atTop,
    (j : ℝ) * dynRate A l / (2 * dynT A l) ≤ dynMult A l j ∧
    (dynMult A l j : ℝ) ≤ j * dynRate A l / dynT A l := by
  filter_upwards [(tendsto_dynMult A l).eventually (eventually_ge_atTop 10)] with j hj
  refine ⟨?_, (dynMult_all A l j).2⟩
  have h1 := (dynMult_all A l j).1
  have h2 : (10 : ℝ) ≤ dynMult A l j := by exact_mod_cast hj
  have hdiv : (j : ℝ) * dynRate A l / (2 * dynT A l) = (j * dynRate A l / dynT A l) / 2 := by ring
  rw [hdiv]
  linarith

private lemma dynH_le_J (l j : ℕ) : dynH A l j ≤ dynJ A l j :=
  Nat.mul_le_mul_right _ (Nat.sub_le_sub_left (by decide) _)

private lemma dynJ_le (l j : ℕ) : (dynJ A l j : ℝ) ≤ j * dynRate A l := by
  unfold dynJ
  have hT : 0 < (dynT A l : ℝ) := Nat.cast_pos.mpr (dynT_pos A l)
  have hsub : ((dynT A l - 1 : ℕ) : ℝ) ≤ dynT A l := by exact_mod_cast Nat.sub_le _ 1
  calc ((dynT A l - 1) * dynMult A l j : ℕ)
      = ((dynT A l - 1 : ℕ) : ℝ) * (dynMult A l j : ℝ) := Nat.cast_mul ..
    _ ≤ (dynT A l : ℝ) * (j * dynRate A l / dynT A l) :=
        mul_le_mul hsub (dynMult_all A l j).2 (Nat.cast_nonneg _) hT.le
    _ = j * dynRate A l := mul_div_cancel₀ _ hT.ne'

private lemma tendsto_dynH (l : ℕ) : Tendsto (dynH A l) atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ (by have := dynT_ge_100 A l; omega))
    (tendsto_dynMult A l)

private lemma dynN_le [ShaAvApproxBaseV1.NNData] (l j : ℕ) :
    dynN A l j ≤ avE X * dynJ A l j :=
  le_trans (Nat.sub_le ..) (Nat.mul_le_mul_left _ (dynH_le_J A l j))

private lemma amplification (l : ℕ) :
    (1 + 24 / (dynT A l : ℝ)) ^ AV.g X ≤ 1 + dynDefect A l := by
  rw [← A.dim]
  let x := 24 / (dynT A l : ℝ)
  have hx : 0 ≤ 1 + x := by positivity
  apply le_trans <| pow_le_pow_left₀ hx
    (show 1 + x ≤ Real.exp x by rw [add_comm]; exact Real.add_one_le_exp _) A.u.dim
  rw [← Real.exp_nat_mul]
  have h₁ : (A.u.dim : ℝ) * x ≤ dynDefect A l / 2 := by
    unfold x
    have hdimL : (A.u.dim : ℝ) ≤ A.u.L := pv_dim_le_L A.u
    have hL1 : (1 : ℝ) ≤ A.u.L := pv_L_ge_one A.u
    have hLbig : (10 : ℝ) ^ (12 : ℕ) ≤ A.u.L := pv_L_ge_pow A.u
    by_cases hl : 2 ^ l = A.u.D
    · rw [dynDefect_full A hl]
      have hT := (dynT_full A hl).1
      have hP2 := pv_P_ge_two A.u
      have hP1 : (1 : ℝ) ≤ A.u.P := by linarith
      have h48 : 48 * (A.u.dim : ℝ) ≤ A.u.P ^ (10 * Param.A) := by
        have h1 : 48 * (A.u.dim : ℝ) ≤ A.u.L ^ 2 := by nlinarith only [hdimL, hLbig]
        exact h1.trans ((pv_L_pow_le_P A.u (by decide)).trans
          (le_self_pow₀ hP1 (by unfold Param.A; omega)))
      have hadd : 200 * Param.A = 10 * Param.A + 190 * Param.A := by omega
      rw [hadd] at hT
      generalize A.u.P = P at hT hP1 h48 ⊢
      generalize (10 * Param.A : ℕ) = a at hT h48 ⊢
      generalize (190 * Param.A : ℕ) = b at hT ⊢
      have hPpos : 0 < P := zero_lt_one.trans_le hP1
      calc (A.u.dim : ℝ) * (24 / (dynT A l : ℝ))
          ≤ (A.u.dim : ℝ) * (24 / P ^ (a + b)) := by gcongr
        _ = (48 * (A.u.dim : ℝ)) / (2 * P ^ (a + b)) := by ring
        _ ≤ P ^ a / (2 * P ^ (a + b)) := by gcongr
        _ = 1 / P ^ b / 2 := by rw [pow_add]; field_simp [hPpos.ne']
    · rw [dynDefect_coarse A hl]
      have hT := (dynT_coarse A hl).1
      have h48 : 48 * (A.u.dim : ℝ) ≤ A.u.L ^ 10 := by
        have h1 : 48 * (A.u.dim : ℝ) ≤ A.u.L ^ 2 := by nlinarith
        exact h1.trans (pow_le_pow_right₀ hL1 (by decide))
      have hLpos := pv_L_pos A.u
      rw [show (100 : ℕ) = 10 + 90 from rfl] at hT
      generalize A.u.L = L at hT h48 hLpos ⊢
      generalize (10 : ℕ) = a at hT h48 ⊢
      generalize (90 : ℕ) = b at hT ⊢
      calc (A.u.dim : ℝ) * (24 / (dynT A l : ℝ))
          ≤ (A.u.dim : ℝ) * (24 / L ^ (a + b)) := by gcongr
        _ = (48 * (A.u.dim : ℝ)) / (2 * L ^ (a + b)) := by ring
        _ ≤ L ^ a / (2 * L ^ (a + b)) := by gcongr
        _ = 1 / L ^ b / 2 := by rw [pow_add]; field_simp [hLpos.ne']
  have hd_pos := dynDefect_pos A l
  have hd_le := dynDefect_le_one A l
  refine le_trans (Real.exp_le_exp.mpr h₁) ?_
  have hinv : Real.exp (dynDefect A l / 2) ≤ (1 - dynDefect A l / 2)⁻¹ := by
    rw [le_inv_comm₀ (Real.exp_pos _) (by linarith), ← Real.exp_neg]
    linarith [Real.add_one_le_exp (-(dynDefect A l / 2))]
  refine hinv.trans ?_
  rw [inv_eq_one_div, div_le_iff₀ (by linarith : 0 < 1 - dynDefect A l / 2)]
  nlinarith

private lemma lower_choose (h g : ℕ) (hh : 1 ≤ h) :
    (h : ℝ) ^ g / g.factorial ≤ ((h - 1 + g).choose g : ℝ) := by
  rw [div_le_iff₀ (by positivity), mul_comm]
  have he := Nat.ascFactorial_eq_factorial_mul_choose (h - 1) g
  rw [Nat.sub_add_cancel hh] at he
  exact_mod_cast (he ▸ Nat.pow_succ_le_ascFactorial h g :
    h ^ g ≤ g.factorial * (h - 1 + g).choose g)

private lemma dim_aux [ShaAvApproxBaseV1.NNData] (l : ℕ) :
    ∀ᶠ j in atTop,
      ∀ n ≤ 4 ^ l * (dynJ A l j + 10 * dynMult A l j),
        ((n + avJetSlack X + AV.g X).choose (AV.g X) : ℝ) ≤
          (1 + dynDefect A l) * ((4 ^ l : ℝ) ^ (AV.g X) * ((dynH A l j - 1 + AV.g X).choose (AV.g X) : ℝ)) := by
  have hT' : 100 ≤ dynT A l := dynT_ge_100 A l
  have hT : (100 : ℝ) ≤ dynT A l := by exact_mod_cast hT'
  filter_upwards [
    (tendsto_dynMult A l).eventually (eventually_ge_atTop (avJetSlack X + AV.g X)),
    (tendsto_dynH A l).eventually (eventually_ge_atTop 1)] with j hj hj' n hn
  let b := 1 + 24 / (dynT A l : ℝ)
  have rnat : n + avJetSlack X + AV.g X ≤ 4 ^ l * (dynJ A l j + 11 * dynMult A l j) := by
    rw [Nat.add_assoc, show 11 * dynMult A l j = 10 * dynMult A l j + dynMult A l j by omega,
      ← Nat.add_assoc (dynJ A l j), Nat.mul_add]
    exact Nat.add_le_add hn (hj.trans (Nat.le_mul_of_pos_left _ (by positivity)))
  have rreal : ((n + avJetSlack X + AV.g X : ℕ) : ℝ) ≤
      4 ^ l * (b * (dynH A l j : ℝ)) := by
    apply le_trans (Nat.cast_le.mpr rnat)
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold dynJ dynH
    push_cast [Nat.cast_sub (show 1 ≤ dynT A l by omega),
      Nat.cast_sub (show 2 ≤ dynT A l by omega)]
    rw [← add_mul, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold b
    have hT0 : (0 : ℝ) < dynT A l := by linarith only [hT]
    rw [one_add_div hT0.ne', div_mul_eq_mul_div, le_div_iff₀ hT0]
    nlinarith only [hT]
  apply le_trans (Nat.choose_le_pow_div _ _)
  apply le_trans <| div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) rreal (AV.g X)) (by positivity)
  rw [mul_pow, mul_pow, mul_div_assoc, mul_div_assoc, mul_left_comm]
  have hd := dynDefect_pos A l
  gcongr
  · exact amplification A l
  · exact lower_choose _ _ hj'

private lemma gridV_card (dim d : ℕ) [NeZero d] :
    Fintype.card (GridV dim d) = d ^ (2 * dim) := by
  rw [Fintype.card_congr GridV.ofCoord.symm.toEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin]

private lemma card_dynIdx [D : ShaAvApproxBaseV1.NNData] (l j : ℕ) (hh : 1 ≤ dynH A l j) :
    Fintype.card (dynIdx A l j) = avE X * (dynH A l j - 1 + AV.g X).choose (AV.g X) := by
  rw [← Nat.card_eq_fintype_card]
  let e : dynIdx A l j ≃
      SAV.Taylor.idx (fun i : Fin (AV.g X) => if i.val + 1 = AV.g X then 1 else avE X)
        (avE X * dynH A l j - 1) :=
    ⟨fun a => ⟨a.val, a.property⟩, fun a => ⟨a.val, a.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr e]
  exact SAV.Taylor.card_idx_last (A.dim ▸ A.u.dim_pos) (D.data X).e_pos hh

private lemma card_dynSlot [ShaAvApproxBaseV1.NNData] (l j : ℕ) :
    Fintype.card (dynSlot A l j) = (4 ^ l) ^ (AV.g X) * Fintype.card (dynIdx A l j) := by
  unfold dynSlot
  rw [Fintype.card_prod, gridV_card, pow_mul, pow_right_comm 2 l 2, A.dim]
  rfl

private lemma dynIdx_card_bound [ShaAvApproxBaseV1.NNData] (l : ℕ) :
    ∀ᶠ j in atTop, (Fintype.card (dynIdx A l j) : ℝ) ≤
      (avE X : ℝ) * dynRate A l ^ (AV.g X) * (j : ℝ) ^ (AV.g X) := by
  filter_upwards [(tendsto_dynH A l).eventually (eventually_ge_atTop 1)] with j hh
  have h : (dynH A l j : ℝ) ≤ dynRate A l * j := by
    rw [mul_comm]
    exact le_trans (Nat.cast_le.mpr (dynH_le_J A l j)) (dynJ_le A l j)
  rw [card_dynIdx A l j hh, Nat.cast_mul, mul_assoc, ← mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  apply le_trans (Nat.cast_le.mpr (Nat.choose_add_le_add_one_pow _ _))
  rw [Nat.sub_add_cancel hh, Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity) h _

private lemma card_slot_bound [ShaAvApproxBaseV1.NNData] (l : ℕ) :
    ∀ᶠ j in atTop, (Fintype.card (dynSlot A l j) : ℝ) ≤ Real.exp j := by
  let c : ℝ := (4 ^ l) ^ (AV.g X) * ((avE X : ℝ) * dynRate A l ^ (AV.g X))
  have ht : ∀ᶠ j : ℕ in atTop, c ≤ Real.exp j / (j : ℝ) ^ (AV.g X) :=
    ((Real.tendsto_exp_div_pow_atTop (AV.g X)).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop c)
  filter_upwards [dynIdx_card_bound A l, eventually_gt_atTop 0, ht] with j hj hj0 he
  rw [card_dynSlot, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  apply le_trans (mul_le_mul_of_nonneg_left hj (by positivity))
  rw [← mul_assoc]
  exact (le_div_iff₀ (by positivity)).mp he

private lemma dimension_bound [ShaAvApproxBaseV1.NNData] [hT : ShaAvApproxBaseV1.NNTheory] (l : ℕ) :
    ∀ᶠ j in atTop,
      ∀ n ≤ 4 ^ l * (dynJ A l j + 10 * dynMult A l j),
        (Module.finrank ℂ (X.forms n) : ℝ) ≤
          (1 + dynDefect A l) * Fintype.card (dynSlot A l j) := by
  filter_upwards [dim_aux A l,
    (tendsto_dynH A l).eventually (eventually_ge_atTop 1)] with j hj hj' n hn
  apply le_trans (Nat.cast_le.mpr (hT.hilbert_upper X n))
  rw [Nat.cast_mul]
  apply le_trans (mul_le_mul_of_nonneg_left (hj n hn) (by positivity))
  rw [card_dynSlot, card_dynIdx A l j hj']
  push_cast
  exact le_of_eq (by ring)

private lemma loc_power (l : ℕ) :
    ∀ᶠ j in atTop, Real.exp (A.u.L ^ 4) ≤ ((4 ^ l * dynMult A l j : ℕ) : ℝ) := by
  filter_upwards [(tendsto_natCast_atTop_atTop.comp (tendsto_dynMult A l)).eventually
    (eventually_ge_atTop (Real.exp (A.u.L ^ 4)))] with j hj
  exact hj.trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (by positivity)))

private lemma four_eq_two_sq (l : ℕ) : 4 ^ l = (2 ^ l) ^ 2 := pow_right_comm 2 2 l

private lemma loc_dim [ShaAvApproxBaseV1.NNData] [ShaAvApproxBaseV1.NNTheory] (l : ℕ) :
    ∀ᶠ j in atTop, ∀ ε : ℝ, dynDefect A l ≤ ε / 2 →
      (finrank ℂ (X.forms (4 ^ l * dynJ A l j + 4 ^ l * dynMult A l j)) : ℝ) ≤
        (1 + ε / 2) * Fintype.card (dynSlot A l j) := by
  filter_upwards [dimension_bound A l] with j hj ε h
  rw [← mul_add]
  exact (hj _ (Nat.mul_le_mul_left _ (by omega))).trans (by gcongr)

/-- Scale for torsion tests. -/
private lemma stationary [D : ShaAvApproxBaseV1.NNData] [ShaAvApproxBaseV1.NNTheory]
    (l : ℕ) (he : (avE X : ℝ) ≤ A.u.L) :
    ∀ᶠ j in atTop, 2 ^ l < A.u.D →
      Scale X.toPV (2 * A.u.dim) (slotRows (avWt X) (dynN A l j) (pGrid A.u (2 ^ l)))
        A.u.L (4 ^ l * dynJ A l j) (4 ^ l * dynMult A l j) 1
        ((1 / 2) / A.u.L ^ 30) (j * A.u.L ^ 3505) (A.u.L ^ 2000 / (2 ^ l : ℕ)) := by
  have hLbig := pv_L_ge_pow A.u
  have hL1 := pv_L_ge_one A.u
  have hLpos := pv_L_pos A.u
  have hdimL := pv_dim_le_L A.u
  have hdim_pos : (1 : ℝ) ≤ A.u.dim := by exact_mod_cast A.u.dim_pos
  filter_upwards [eventually_ge_atTop 1, loc_power A l, dynMult_bounds A l, loc_dim A l,
    card_slot_bound A l] with j hj hp ht hd hc hl
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have h2l_pos : (0 : ℝ) < (2 ^ l : ℕ) := by positivity
  refine {
    eps := by positivity
    eps_le := by
      rw [div_le_one (by positivity)]
      linarith [one_le_pow₀ (n := 30) hL1]
    radius := by positivity
    power := hp
    large := by
      calc A.u.L ^ 5 = 1 * A.u.L ^ 5 := (one_mul _).symm
        _ ≤ (j : ℝ) * A.u.L ^ 3505 :=
            mul_le_mul hj1 (pow_le_pow_right₀ hL1 (by decide)) (by positivity) (by positivity)
    mesh := by
      rw [four_eq_two_sq l, Nat.cast_mul]
      apply le_trans _ (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ht.1 (Nat.cast_nonneg _)) (sq_nonneg _))
      rw [dynRate_coarse A hl.ne]
      have hT := (dynT_coarse A hl.ne).2
      have hgap_eq : (2 ^ l : ℝ) * gap (2 * A.u.dim) ((1 / 2) / A.u.L ^ 30)
          (A.u.L ^ 2000 / (2 ^ l : ℕ)) =
          A.u.L ^ 1970 / (2 * 10 ^ 8 * (2 * (A.u.dim : ℝ) + 1)) := by
        unfold gap
        have h2l' : ((2 ^ l : ℕ) : ℝ) = (2 : ℝ) ^ l := by push_cast; rfl
        rw [h2l', show A.u.L ^ 2000 = A.u.L ^ 30 * A.u.L ^ 1970 by rw [← pow_add]]
        push_cast
        field_simp [hLpos.ne', (pow_pos (by norm_num : (0 : ℝ) < 2) l).ne']
      have hden_le : 4 * 10 ^ 16 * (2 * (A.u.dim : ℝ) + 1) ^ 2 ≤ A.u.L ^ 4 := by
        have h3L : 2 * (A.u.dim : ℝ) + 1 ≤ 3 * A.u.L := by linarith only [hdimL, hL1]
        have hsq : (2 * (A.u.dim : ℝ) + 1) ^ 2 ≤ 9 * A.u.L ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) h3L 2
          linarith only [this, show (3 * A.u.L) ^ 2 = 9 * A.u.L ^ 2 by ring]
        have h36 : (36 : ℝ) * 10 ^ 16 ≤ A.u.L ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hLbig 2
          linarith only [this, show ((10 : ℝ) ^ (12 : ℕ)) ^ 2 = 10 ^ 24 by norm_num]
        calc 4 * 10 ^ 16 * (2 * (A.u.dim : ℝ) + 1) ^ 2
            ≤ (36 * 10 ^ 16) * A.u.L ^ 2 := by nlinarith only [hsq]
          _ ≤ A.u.L ^ 2 * A.u.L ^ 2 := mul_le_mul_of_nonneg_right h36 (sq_nonneg _)
          _ = A.u.L ^ 4 := by ring
      have hgap_sq : A.u.L ^ 3936 ≤
          (((2 ^ l) ^ 2 : ℕ) : ℝ) *
            (gap (2 * A.u.dim) ((1 / 2) / A.u.L ^ 30) (A.u.L ^ 2000 / (2 ^ l : ℕ))) ^ 2 := by
        have hcast : (((2 ^ l) ^ 2 : ℕ) : ℝ) = ((2 ^ l : ℝ)) ^ 2 := by push_cast; rfl
        rw [hcast, ← mul_pow, hgap_eq, div_pow, ← pow_mul]
        rw [le_div_iff₀ (by positivity)]
        have hsq_eq : (2 * (10 : ℝ) ^ 8 * (2 * (A.u.dim : ℝ) + 1)) ^ 2 =
            4 * 10 ^ 16 * (2 * (A.u.dim : ℝ) + 1) ^ 2 := by ring
        rw [hsq_eq]
        calc A.u.L ^ 3936 * (4 * 10 ^ 16 * (2 * (A.u.dim : ℝ) + 1) ^ 2)
            ≤ A.u.L ^ 3936 * A.u.L ^ 4 := mul_le_mul_of_nonneg_left hden_le (by positivity)
          _ = A.u.L ^ (1970 * 2) := by rw [← pow_add]
      have hTpos : (0 : ℝ) < dynT A l := Nat.cast_pos.mpr (dynT_pos A l)
      have hmult_lb : (j : ℝ) / A.u.L ^ 100 ≤
          (j : ℝ) * (20 * A.u.dim) / (2 * (dynT A l : ℝ)) := by
        have h5 : (1 : ℝ) ≤ 5 * (A.u.dim : ℝ) := by linarith only [hdim_pos]
        calc (j : ℝ) / A.u.L ^ 100
            = (j : ℝ) * 1 / A.u.L ^ 100 := by ring
          _ ≤ (j : ℝ) * (5 * (A.u.dim : ℝ)) / A.u.L ^ 100 :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg _)) (pow_nonneg hLpos.le _)
          _ = (j : ℝ) * (20 * A.u.dim) / (2 * (2 * A.u.L ^ 100)) := by ring
          _ ≤ (j : ℝ) * (20 * A.u.dim) / (2 * (dynT A l : ℝ)) :=
              div_le_div_of_nonneg_left (by positivity) (by linarith only [hTpos]) (by linarith only [hT])
      calc (j : ℝ) * A.u.L ^ 3505 * A.u.L ^ 10
          = (j : ℝ) * A.u.L ^ 3515 := by ring
        _ ≤ (j : ℝ) * A.u.L ^ 3836 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (by decide)) (Nat.cast_nonneg _)
        _ = ((j : ℝ) / A.u.L ^ 100) * A.u.L ^ 3936 := by
            rw [show A.u.L ^ 3936 = A.u.L ^ 100 * A.u.L ^ 3836 by rw [← pow_add]]
            field_simp [hLpos.ne']
        _ ≤ ((j : ℝ) * (20 * A.u.dim) / (2 * (dynT A l : ℝ))) *
            ((((2 ^ l) ^ 2 : ℕ) : ℝ) *
              (gap (2 * A.u.dim) ((1 / 2) / A.u.L ^ 30) (A.u.L ^ 2000 / (2 ^ l : ℕ))) ^ 2) :=
            mul_le_mul hmult_lb hgap_sq (by positivity) (by positivity)
        _ = (((2 ^ l) ^ 2 : ℕ) : ℝ) * ((j : ℝ) * (20 * A.u.dim) / (2 * (dynT A l : ℝ))) *
            (gap (2 * A.u.dim) ((1 / 2) / A.u.L ^ 30) (A.u.L ^ 2000 / (2 ^ l : ℕ))) ^ 2 := by ring
    degree := fun i => by
      refine (Nat.cast_le.mpr (slotRows_degree (instFactAvWtPos X).out i)).trans ?_
      have hN : (dynN A l j : ℝ) ≤ (avE X : ℝ) * (dynJ A l j : ℝ) := by
        exact_mod_cast dynN_le A l j
      have hJ : (dynJ A l j : ℝ) ≤ (j : ℝ) * (20 * A.u.L) := by
        refine (dynJ_le A l j).trans ?_
        rw [dynRate_coarse A hl.ne]
        gcongr
      calc (dynN A l j : ℝ) ≤ A.u.L * ((j : ℝ) * (20 * A.u.L)) :=
            hN.trans (mul_le_mul he hJ (Nat.cast_nonneg _) hLpos.le)
        _ = (j : ℝ) * (20 * A.u.L ^ 2) := by ring
        _ ≤ (j : ℝ) * A.u.L ^ 3505 := by
            gcongr
            calc 20 * A.u.L ^ 2 ≤ A.u.L * A.u.L ^ 2 := by gcongr; linarith
              _ = A.u.L ^ 3 := by ring
              _ ≤ A.u.L ^ 3505 := pow_le_pow_right₀ hL1 (by decide)
    card := hc.trans (Real.exp_le_exp.mpr
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hL1)))
    room := by
      rw [Nat.cast_one, one_mul]
      refine hd _ ?_
      rw [dynDefect_coarse A hl.ne]
      have h4 : (4 : ℝ) ≤ A.u.L ^ 60 := (by norm_num : (4 : ℝ) ≤ 10 ^ 12).trans
        (hLbig.trans (le_self_pow₀ hL1 (by decide)))
      rw [show (1 / 2 : ℝ) / A.u.L ^ 30 / 2 = 1 / (4 * A.u.L ^ 30) by ring]
      apply one_div_le_one_div_of_le (by positivity)
      calc 4 * A.u.L ^ 30 ≤ A.u.L ^ 60 * A.u.L ^ 30 := by gcongr
        _ = A.u.L ^ 90 := by rw [← pow_add]
  }

/-- Scale for axis probes. -/
private lemma moving [D : ShaAvApproxBaseV1.NNData] [ShaAvApproxBaseV1.NNTheory]
    (l : ℕ) (he : (avE X : ℝ) ≤ A.u.L) :
    ∀ᶠ j in atTop, 2 ^ l = A.u.D → ∀ k : ℕ,
      (k : ℝ) ≤ Conjectures.Bsd.ShaAvArenaV2.Jets.formalTauV A.u j →
      Scale X.toPV (2 * A.u.dim) (probeRows (avWt X) (dynN A l j) k (pGrid A.u (2 ^ l)))
        A.u.L (4 ^ l * dynJ A l j) (4 ^ l * dynMult A l j) k
        ((1 / 2) / A.u.P ^ (160 * Param.A))
        (Conjectures.Bsd.ShaAvArenaV2.Jets.formalTauV A.u j * A.u.L ^ 5)
        (1 / A.u.P ^ (2000 * Param.A)) := by
  have hLbig := pv_L_ge_pow A.u
  have hL1 := pv_L_ge_one A.u
  have hLpos := pv_L_pos A.u
  have hP2 := pv_P_ge_two A.u
  have hP1 : (1 : ℝ) ≤ A.u.P := by linarith
  have hdimL := pv_dim_le_L A.u
  filter_upwards [eventually_ge_atTop 1, loc_power A l, dynMult_bounds A l, loc_dim A l,
    card_slot_bound A l] with j hj hp ht hd hc hl k hk
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have htau1 : 1 ≤ Conjectures.Bsd.ShaAvArenaV2.Jets.formalTauV A.u j :=
    pv_formalTau_ge_one A.u hj
  refine {
    eps := by
      generalize A.u.P = P at hP1 ⊢
      generalize (160 * Param.A : ℕ) = m
      have : 0 < P := zero_lt_one.trans_le hP1
      positivity
    eps_le := by
      generalize A.u.P = P at hP1 ⊢
      generalize (160 * Param.A : ℕ) = m
      have : 0 < P := zero_lt_one.trans_le hP1
      rw [div_le_one (by positivity)]
      linarith [one_le_pow₀ (n := m) hP1]
    radius := by
      generalize A.u.P = P at hP1 ⊢
      generalize (2000 * Param.A : ℕ) = m
      have : 0 < P := zero_lt_one.trans_le hP1
      positivity
    power := hp
    large := le_mul_of_one_le_left (by positivity) htau1
    mesh := by
      rw [four_eq_two_sq l, hl, Nat.cast_mul]
      apply le_trans _ (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ht.1 (Nat.cast_nonneg _)) (sq_nonneg _))
      rw [dynRate_full A hl]
      have hT := (dynT_full A hl).2
      have hden_le : 16 * 10 ^ 16 * (2 * (A.u.dim : ℝ) + 1) ^ 2 ≤ A.u.L ^ 4 := by
        have h3L : 2 * (A.u.dim : ℝ) + 1 ≤ 3 * A.u.L := by linarith
        have hsq : (2 * (A.u.dim : ℝ) + 1) ^ 2 ≤ 9 * A.u.L ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) h3L 2
          linarith only [this, show (3 * A.u.L) ^ 2 = 9 * A.u.L ^ 2 by ring]
        have h144 : (144 : ℝ) * 10 ^ 16 ≤ A.u.L ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hLbig 2
          linarith only [this, show ((10 : ℝ) ^ (12 : ℕ)) ^ 2 = 10 ^ 24 by norm_num]
        calc 16 * 10 ^ 16 * (2 * (A.u.dim : ℝ) + 1) ^ 2
            ≤ (144 * 10 ^ 16) * A.u.L ^ 2 := by nlinarith only [hsq]
          _ ≤ A.u.L ^ 2 * A.u.L ^ 2 := mul_le_mul_of_nonneg_right h144 (sq_nonneg _)
          _ = A.u.L ^ 4 := by ring
      have hP_lb : A.u.L ^ 1000 ≤ A.u.P := pv_L_pow_le_P A.u (by decide)
      have hCA : 4 ≤ Param.C - 6520 * Param.A := by unfold Param.C Param.A; omega
      have hCA2 : 6520 * Param.A ≤ Param.C := by unfold Param.C Param.A; omega
      unfold Conjectures.Bsd.ShaAvArenaV2.Jets.formalTauV
      generalize A.u.P = P at hP1 hP_lb hT ⊢
      generalize (Param.A : ℕ) = a at hT hCA hCA2 ⊢
      generalize (Param.C : ℕ) = c at hCA hCA2 ⊢
      have hPpos : 0 < P := zero_lt_one.trans_le hP1
      have hL3019 : A.u.L ^ 3015 * (16 * 10 ^ 16 * (2 * (A.u.dim : ℝ) + 1) ^ 2) ≤
          P ^ (c - 6520 * a) := by
        have h1 : A.u.L ^ 3015 * (16 * 10 ^ 16 * (2 * (A.u.dim : ℝ) + 1) ^ 2) ≤ A.u.L ^ 3019 := by
          calc _ ≤ A.u.L ^ 3015 * A.u.L ^ 4 := mul_le_mul_of_nonneg_left hden_le (by positivity)
            _ = A.u.L ^ 3019 := by rw [← pow_add]
        have h2 : A.u.L ^ 3019 ≤ (A.u.L ^ 1000) ^ 4 := by
          rw [← pow_mul]
          exact pow_le_pow_right₀ hL1 (by decide)
        have h3 : (A.u.L ^ 1000) ^ 4 ≤ P ^ 4 :=
          pow_le_pow_left₀ (by positivity) hP_lb 4
        exact h1.trans (h2.trans (h3.trans (pow_le_pow_right₀ hP1 hCA)))
      have hgap_eq : gap (2 * A.u.dim) ((1 / 2) / P ^ (160 * a))
          (1 / P ^ (2000 * a)) =
          1 / (2 * 10 ^ 8 * (2 * (A.u.dim : ℝ) + 1) * P ^ (2160 * a)) := by
        unfold gap
        rw [show P ^ (2160 * a) = P ^ (160 * a) * P ^ (2000 * a) by
          rw [← pow_add]; congr 1; ring]
        push_cast
        field_simp [hPpos.ne']
      have hTpos : (0 : ℝ) < dynT A l := Nat.cast_pos.mpr (dynT_pos A l)
      have hmult_lb : (j : ℝ) / (4 * P ^ (2200 * a)) ≤
          (j : ℝ) * (1 / P ^ (2000 * a)) / (2 * (dynT A l : ℝ)) := by
        have h2T : 2 * (dynT A l : ℝ) ≤ 4 * P ^ (200 * a) := by linarith only [hT]
        calc (j : ℝ) / (4 * P ^ (2200 * a))
            = (j : ℝ) * (1 / P ^ (2000 * a)) / (4 * P ^ (200 * a)) := by
              rw [show P ^ (2200 * a) = P ^ (2000 * a) * P ^ (200 * a) by
                rw [← pow_add]; congr 1; ring]
              field_simp [hPpos.ne']
          _ ≤ (j : ℝ) * (1 / P ^ (2000 * a)) / (2 * (dynT A l : ℝ)) :=
              div_le_div_of_nonneg_left (by positivity) (by linarith only [hTpos]) h2T
      have hratio : A.u.L ^ 3015 / P ^ c ≤
          (1 / (4 * P ^ (2200 * a))) *
            (1 / (2 * 10 ^ 8 * (2 * (A.u.dim : ℝ) + 1) * P ^ (2160 * a))) ^ 2 := by
        rw [div_pow, one_pow, ← mul_div_mul_comm, one_mul,
          div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        have hden_eq : 4 * P ^ (2200 * a) *
            (2 * (10 : ℝ) ^ 8 * (2 * (A.u.dim : ℝ) + 1) * P ^ (2160 * a)) ^ 2 =
            (16 * 10 ^ 16 * (2 * (A.u.dim : ℝ) + 1) ^ 2) * P ^ (6520 * a) := by
          rw [mul_pow, ← pow_mul, mul_assoc, mul_left_comm (P ^ (2200 * a)), ← pow_add]
          rw [show 2200 * a + 2160 * a * 2 = 6520 * a by ring]
          ring
        rw [hden_eq, ← mul_assoc]
        calc A.u.L ^ 3015 * (16 * 10 ^ 16 * (2 * (A.u.dim : ℝ) + 1) ^ 2) * P ^ (6520 * a)
            ≤ P ^ (c - 6520 * a) * P ^ (6520 * a) :=
              mul_le_mul_of_nonneg_right hL3019 (by positivity)
          _ = P ^ c := by rw [← pow_add, Nat.sub_add_cancel hCA2]
      rw [hgap_eq]
      calc (j : ℝ) * (A.u.D : ℝ) ^ 2 * A.u.L ^ 3000 / P ^ c * A.u.L ^ 5 * A.u.L ^ 10
          = ((j : ℝ) * (A.u.D : ℝ) ^ 2) * (A.u.L ^ 3015 / P ^ c) := by ring
        _ ≤ ((j : ℝ) * (A.u.D : ℝ) ^ 2) *
            ((1 / (4 * P ^ (2200 * a))) *
              (1 / (2 * 10 ^ 8 * (2 * (A.u.dim : ℝ) + 1) * P ^ (2160 * a))) ^ 2) :=
            mul_le_mul_of_nonneg_left hratio (by positivity)
        _ = ((A.u.D ^ 2 : ℕ) : ℝ) * ((j : ℝ) / (4 * P ^ (2200 * a))) *
            (1 / (2 * 10 ^ 8 * (2 * (A.u.dim : ℝ) + 1) * P ^ (2160 * a))) ^ 2 := by
            push_cast; ring
        _ ≤ ((A.u.D ^ 2 : ℕ) : ℝ) *
            ((j : ℝ) * (1 / P ^ (2000 * a)) / (2 * (dynT A l : ℝ))) *
            (1 / (2 * 10 ^ 8 * (2 * (A.u.dim : ℝ) + 1) * P ^ (2160 * a))) ^ 2 := by
            gcongr
    degree := fun i => by
      refine (Nat.cast_le.mpr (probeRows_degree (instFactAvWtPos X).out i)).trans ?_
      rw [Nat.cast_add]
      have hN : (dynN A l j : ℝ) ≤ (j : ℝ) * A.u.L := by
        have h1 : (dynN A l j : ℝ) ≤ (avE X : ℝ) * (dynJ A l j : ℝ) := by
          exact_mod_cast dynN_le A l j
        have h2 : (dynJ A l j : ℝ) ≤ (j : ℝ) := by
          refine (dynJ_le A l j).trans ?_
          rw [dynRate_full A hl]
          have : 1 / A.u.P ^ (2000 * Param.A) ≤ 1 := by
            generalize A.u.P = P at hP1 ⊢
            generalize (2000 * Param.A : ℕ) = m
            exact (div_le_one (pow_pos (zero_lt_one.trans_le hP1) m)).mpr (one_le_pow₀ hP1)
          exact mul_le_of_le_one_right (Nat.cast_nonneg _) this
        calc (dynN A l j : ℝ) ≤ A.u.L * (j : ℝ) := h1.trans (mul_le_mul he h2 (Nat.cast_nonneg _) hLpos.le)
          _ = (j : ℝ) * A.u.L := mul_comm _ _
      have hNtau := hN.trans (pv_formalTau_ge_jL A.u j)
      have hL5 : (2 : ℝ) ≤ A.u.L ^ 5 := (by norm_num : (2 : ℝ) ≤ 10 ^ 12).trans
        (hLbig.trans (le_self_pow₀ hL1 (by decide)))
      calc (k : ℝ) + (dynN A l j : ℝ)
          ≤ Conjectures.Bsd.ShaAvArenaV2.Jets.formalTauV A.u j * 2 := by linarith
        _ ≤ Conjectures.Bsd.ShaAvArenaV2.Jets.formalTauV A.u j * A.u.L ^ 5 :=
            mul_le_mul_of_nonneg_left hL5 (by linarith)
    card := by
      rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
      have hk_exp : (k : ℝ) ≤ Real.exp (Conjectures.Bsd.ShaAvArenaV2.Jets.formalTauV A.u j) :=
        hk.trans (by linarith [Real.add_one_le_exp (Conjectures.Bsd.ShaAvArenaV2.Jets.formalTauV A.u j)])
      have hj_le : (j : ℝ) ≤ Conjectures.Bsd.ShaAvArenaV2.Jets.formalTauV A.u j :=
        (le_mul_of_one_le_right (Nat.cast_nonneg _) hL1).trans (pv_formalTau_ge_jL A.u j)
      have hL5 : (2 : ℝ) ≤ A.u.L ^ 5 := (by norm_num : (2 : ℝ) ≤ 10 ^ 12).trans
        (hLbig.trans (le_self_pow₀ hL1 (by decide)))
      calc (Fintype.card (dynSlot A l j) : ℝ) * k
          ≤ Real.exp j * Real.exp (Conjectures.Bsd.ShaAvArenaV2.Jets.formalTauV A.u j) :=
            mul_le_mul hc hk_exp (Nat.cast_nonneg _) (Real.exp_pos _).le
        _ = Real.exp ((j : ℝ) + Conjectures.Bsd.ShaAvArenaV2.Jets.formalTauV A.u j) :=
            (Real.exp_add ..).symm
        _ ≤ Real.exp (Conjectures.Bsd.ShaAvArenaV2.Jets.formalTauV A.u j * A.u.L ^ 5) :=
            Real.exp_le_exp.mpr (by nlinarith only [hj_le, htau1, hL5])
    room := by
      rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, ← mul_assoc, mul_comm (k : ℝ)]
      refine mul_le_mul_of_nonneg_right (hd _ ?_) (Nat.cast_nonneg _)
      rw [dynDefect_full A hl]
      have h30 : 2 ≤ 30 * Param.A := by unfold Param.A; omega
      generalize A.u.P = P at hP2 hP1 ⊢
      generalize (Param.A : ℕ) = a at h30 ⊢
      have hPpos : 0 < P := zero_lt_one.trans_le hP1
      have h4 : (4 : ℝ) ≤ P ^ (30 * a) := by
        calc (4 : ℝ) = 2 ^ 2 := by norm_num
          _ ≤ P ^ 2 := pow_le_pow_left₀ (by norm_num) hP2 2
          _ ≤ P ^ (30 * a) := pow_le_pow_right₀ hP1 h30
      rw [show (1 / 2 : ℝ) / P ^ (160 * a) / 2 =
        1 / (4 * P ^ (160 * a)) by ring]
      apply one_div_le_one_div_of_le (by positivity)
      calc 4 * P ^ (160 * a)
          ≤ P ^ (30 * a) * P ^ (160 * a) := by gcongr
        _ = P ^ (190 * a) := by rw [← pow_add]; congr 1; ring
  }

end DynDimSec
end MarginsSec

/-! ## Section 8: Full grid as site configuration (MX.Loc.Config) -/

section ConfigSec

open Classical

private lemma separated {n d : ℕ} [NeZero d] {x y : GridV n d} (h : x ≠ y) :
    1 / (d : ℝ) ≤ dist x.val y.val := by
  rw [dist_eq_norm, div_le_iff₀' (Nat.cast_pos.mpr (NeZero.pos d) : 0 < (d : ℝ))]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp
    (sub_ne_zero.mpr (show x.val ≠ y.val from fun he => h (Subtype.ext he)))
  have hk : d • (x.val - y.val) i = 0 := congrFun (GridV.val_killed (x - y)) _
  have hord := Nat.le_of_dvd (NeZero.pos d) (addOrderOf_dvd_of_nsmul_eq_zero hk)
  apply (AddCircle.le_add_order_smul_norm_of_isOfFinAddOrder
    (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨_, NeZero.pos d, hk⟩) hi).trans
  rw [nsmul_eq_mul]
  exact mul_le_mul (Nat.cast_le.mpr hord) (norm_le_pi_norm _ _) (norm_nonneg _) (by positivity)

private lemma many_grid (u : ParamV) :
    (Fintype.card (pGrid u u.D) : ℝ) ≤ Real.exp (u.L ^ 3) := by
  rw [gridV_card, Nat.cast_pow,
    ← Real.exp_log (pow_pos (Nat.cast_pos.mpr (pv_D_pos u)) _), Real.log_pow]
  apply Real.exp_le_exp.mpr
  have h1 := pv_log_D_le u
  have hL1 := pv_L_ge_one u
  calc ((2 * u.dim : ℕ) : ℝ) * Real.log (u.D : ℝ)
      = 2 * (u.dim : ℝ) * Real.log (u.D : ℝ) := by push_cast; ring
    _ ≤ u.L ^ 2 := h1
    _ ≤ u.L ^ 3 := pow_le_pow_right₀ hL1 (by decide)

private lemma sep_grid (u : ParamV) {x y : pGrid u u.D} (h : x ≠ y) :
    Real.exp (-u.L ^ 2) ≤ dist x.val y.val := by
  apply le_trans _ (separated h)
  rw [Real.exp_neg, inv_eq_one_div]
  apply one_div_le_one_div_of_le (Nat.cast_pos.mpr (pv_D_pos u))
  rw [← Real.exp_log (Nat.cast_pos.mpr (pv_D_pos u))]
  apply Real.exp_le_exp.mpr
  have h1 := pv_log_D_le u
  have hdim : (1 : ℝ) ≤ 2 * (u.dim : ℝ) := by
    have : 1 ≤ u.dim := u.dim_pos
    have : (1 : ℝ) ≤ u.dim := by exact_mod_cast this
    linarith
  have hlog_nn : 0 ≤ Real.log (u.D : ℝ) :=
    Real.log_nonneg (by exact_mod_cast pv_D_pos u)
  exact (le_mul_of_one_le_left hlog_nn hdim).trans h1

private def address {n d : ℕ} (r : Xtor n ≃+ Xtor n) : GridV n d ↪ GridV n d where
  toFun x := ⟨r x, mem_gridV.mpr (by rw [← map_nsmul, GridV.val_killed, map_zero])⟩
  inj' _ _ h := Subtype.ext (r.injective (congrArg Subtype.val h))

private lemma tiny_le {u : ParamV} {l : ℕ} (hl : 2 ^ l ∣ u.D)
    {s : ℝ} (hs : 1 ≤ s) (hs' : s ≤ u.L) :
    Real.exp (-u.L ^ 4) ≤ (s ^ (l + 1))⁻¹ := by
  have hspos : 0 < s := zero_lt_one.trans_le hs
  rw [Real.exp_neg]
  apply inv_anti₀ (pow_pos hspos _)
  rw [← Real.exp_log (pow_pos hspos _), Real.log_pow]
  apply Real.exp_le_exp.mpr
  have hl' : (l : ℝ) ≤ u.L ^ 2 := pv_level_le_L_sq hl
  have hlog : Real.log s ≤ s := by linarith [Real.log_le_sub_one_of_pos hspos]
  have hLbig := pv_L_ge_pow u
  have hL1 := pv_L_ge_one u
  calc ((l + 1 : ℕ) : ℝ) * Real.log s
      ≤ (u.L ^ 2 + 1) * u.L := by
        push_cast
        exact mul_le_mul (by linarith) (hlog.trans hs') (Real.log_nonneg hs) (by positivity)
    _ ≤ u.L ^ 4 := by
        have h1 : u.L ^ 2 + 1 ≤ 2 * u.L ^ 2 := by nlinarith
        have h2 : 2 * u.L ^ 2 * u.L ≤ u.L ^ 4 := by
          calc 2 * u.L ^ 2 * u.L = u.L ^ 2 * (2 * u.L) := by ring
            _ ≤ u.L ^ 2 * u.L ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
            _ = u.L ^ 4 := by ring
        nlinarith

private lemma dist_castTor {g h : ℕ} (e : g = h) (x y : Xtor g) :
    dist (Conjectures.Bsd.ShaAvArenaV2.MX.DynData.castTor e x)
      (Conjectures.Bsd.ShaAvArenaV2.MX.DynData.castTor e y) = dist x y := by
  subst e; rfl

private lemma arch_apply {X : AV} (A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X)
    (v : Arch A.K) (x : A.K) : A.arch v x = v x := by
  letI := A.num
  exact (Conjectures.Bsd.ShaAvArenaV2.MX.DynData.extendInfinite_arch A.K v).choose_spec x

private lemma eventually_ge_L (X : AV) (r : ℝ) :
    ∀ᶠ A in large X, r ≤ A.u.L := by
  refine ⟨∅, (pv_tendsto_L (g₀ := X.g)).eventually (eventually_ge_atTop r) |>.mono ?_⟩
  intro u hu A hAu _
  show r ≤ A.u.L
  rwa [hAu]

section ArchCfg
variable [ArchTorusKit] {X : AV} [X.Algebraic]

private def torConst (X : AV) [ArchTorusKit] [X.Algebraic] : ℝ :=
  (ArchTorusKit.torus X).choose

private lemma torus_dist_le (A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X)
    (e : AutC) (x y : X.pts) :
    dist (A.torus e x) (A.torus e y) ≤ torConst X * X.toPV.chord (.inf e) x y := by
  unfold Conjectures.Bsd.ShaAvArenaV2.MX.DynData.torus
  rw [AddEquiv.trans_apply, AddEquiv.trans_apply, dist_castTor]
  exact (((ArchTorusKit.torus X).choose_spec.2 e).choose_spec x y).1

/-- Setup scale sufficiently large in terms of fixed geometry. -/
private structure Room (A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X) : Prop where
  ambient : letI : Fintype X.ι := X.fin; (Fintype.card X.ι : ℝ) ≤ A.u.L
  metric : letI : Fintype X.ι := X.fin
    4 * torConst X ^ 2 * (8 * (Fintype.card X.ι + 1 : ℝ)) ≤ A.u.L

private lemma room (X : AV) [X.Algebraic] : ∀ᶠ A in large X, Room A := by
  letI : Fintype X.ι := X.fin
  exact ((eventually_ge_L X _).and (eventually_ge_L X _)).mono fun _ h => ⟨h.1, h.2⟩

variable {A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X}

/-- Site array of the full grid at an embedding. -/
private def config (hrm : Room A) (v : Arch A.K) :
    ArrayData X.toPV (pGrid A.u A.u.D) (2 * A.u.dim) where
  e := A.arch v
  L := A.u.L
  pt x := (A.torus 1).symm x
  pos x := A.lens v x
  large := (by norm_num : (100 : ℝ) ≤ 10 ^ 12).trans (pv_L_ge_pow A.u)
  ambient := hrm.ambient
  many := many_grid A.u
  sep x y h := by
    let f := address (d := A.u.D) (A.lens v)
    have hres := @sep_grid A.u (f x) (f y) (f.injective.ne h)
    change Real.exp (-A.u.L ^ 2) ≤ dist (A.lens v x) (A.lens v y) at hres
    exact hres
  metric x y := by
    letI : Fintype X.ι := X.fin
    let p (g : pGrid A.u A.u.D) := (A.torus 1).symm g
    let c := X.toPV.chord (.inf (A.arch v)) (p x) (p y)
    have h : dist (A.lens v x) (A.lens v y) ≤ torConst X * c :=
      torus_dist_le A (A.arch v) (p x) (p y)
    rw [div_le_div_iff₀ (pv_L_pos A.u) (by positivity)]
    calc
      4 * dist (A.lens v x) (A.lens v y) ^ 2 * (8 * (Fintype.card X.ι + 1 : ℝ))
        ≤ 4 * (torConst X * c) ^ 2 * (8 * (Fintype.card X.ι + 1 : ℝ)) := by gcongr
      _ = c ^ 2 * (4 * torConst X ^ 2 * (8 * (Fintype.card X.ι + 1 : ℝ))) := by ring
      _ ≤ c ^ 2 * A.u.L := mul_le_mul_of_nonneg_left hrm.metric (sq_nonneg _)

/-- Pairing samples in this configuration gives localization in the sense of Raw. -/
private lemma localized {d j D N k : ℕ} {ε τ R : ℝ}
    {ι σ : Type} [Fintype ι] [DecidableEq ι] [Finite σ]
    (hrm : Room A)
    {q : Rows ι (pGrid A.u d) σ}
    (sc : Scale X.toPV (2 * A.u.dim) q A.u.L D N k ε τ R)
    (rev : ι → ℕ) (hr : ∀ i j, q.idx i ≤ q.idx j → rev j ≤ rev i)
    (V : Matrix ι ι ℂ) (t : Xtor A.u.dim)
    (f : ι → X.pts → ℂ) (hf : ∀ j, f j ∈ X.forms D)
    (p : Fin k → MvPowerSeries σ ℂ) (ix : ι → Fin k)
    (B T : ∀ v, (config hrm v).Sample (pGrid A.u d) σ)
    (hs : ∀ v i j, (B v).read q D (p (ix j)) (f j) i = if i = j then 1 else 0)
    (ht : ∀ v i j, (T v).read q D (p (ix j)) (f j) i = V i j)
    (hB : ∀ v g, ((B v).point g).val = g.val)
    (hT : ∀ v g, ((T v).point g).val = g.val + t) :
    letI := A.num; letI := A.gal
    Jets.Raw.Localized A.arena j rev q.site t ε τ R V := by
  letI := A.num; letI := A.gal
  intro v
  refine ⟨(config hrm v).e, arch_apply A v, ?_⟩
  intro a ha hV
  let W (x y : ι) := Real.exp (((j : ℝ) + rev y - rev x) * a)
  have hw : q.Weights W := by
    intro x y h z
    have : (rev x : ℝ) ≤ rev y := Nat.cast_le.mpr (hr _ _ h)
    unfold W
    constructor <;> gcongr
  obtain ⟨l, F, near, rank, bound⟩ := ArrayData.localize (config hrm v).cutoff sc V W hw hV
    (B v) (T v) f hf p ix (hs v) (ht v)
  let addr := address (d := A.u.D) (A.lens v)
  refine ⟨fun g => addr (l ((B v).point g)), fun g => addr (l ((T v).point g)),
    ?_, ?_, ?_, F, rank, ?_⟩
  · intro ht0
    funext g
    rw [show (B v).point g = (T v).point g from Subtype.ext (by rw [hB, hT, ht0, add_zero])]
  · intro g
    rw [← hB v g]
    exact near _
  · intro g
    rw [← hT v g]
    exact near _
  · intro x y
    simp only [EmbeddingLike.apply_eq_iff_eq]
    rw [Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]
    exact bound x y

end ArchCfg
end ConfigSec

/-! ## Section 9: Transport and Kit Assembly (MX.Loc.Kit) -/

section KitSec

private lemma augRes_mvps_eq (σ : Type*) :
    (inferInstance : SAV.Aug (MvPowerSeries σ ℂ)).res =
      (inferInstance : ShaAvApproxBaseV1.Aug (MvPowerSeries σ ℂ)).res := by
  ext f; rfl

private def infToP257 {X : PV} {R : Type*} [CommRing R] [Algebra ℂ R]
    [h₁ : SAV.Aug R] [h₂ : ShaAvApproxBaseV1.Aug R]
    (hres : h₁.res = h₂.res) (ξ : SAV.PV.Inf X R) : ShaAvApproxBaseV1.Inf X R where
  base := ξ.base
  coord := ξ.coord
  reduce i := by rw [← hres]; exact ξ.reduce i
  norm := ξ.norm
  vanish h h' := ξ.vanish h h'

private def infFromP257 {X : PV} {R : Type*} [CommRing R] [Algebra ℂ R]
    [h₁ : ShaAvApproxBaseV1.Aug R] [h₂ : SAV.Aug R]
    (hres : h₁.res = h₂.res) (ξ : ShaAvApproxBaseV1.Inf X R) : SAV.PV.Inf X R where
  base := ξ.base
  coord := ξ.coord
  reduce i := by rw [← hres]; exact ξ.reduce i
  norm := ξ.norm
  vanish h h' := ξ.vanish h h'

private lemma inf_eq_of_coord_eq {X : PV} {R : Type*} [CommRing R] [Algebra ℂ R]
    [ShaAvApproxBaseV1.Aug R] {p q : ShaAvApproxBaseV1.Inf X R}
    (h : ∀ i, p.coord i = q.coord i) : p = q := by
  have hb : p.base = q.base :=
    X.coord_injective (funext fun i => by rw [← p.reduce, ← q.reduce, h])
  have hc := funext h
  cases p; cases q; cases hb; cases hc; rfl

private lemma lift_fromP257 {X : PV} {R : Type*} [CommRing R] [Algebra ℂ R]
    [h₁ : ShaAvApproxBaseV1.Aug R] [h₂ : SAV.Aug R]
    (hres : h₁.res = h₂.res) (x : X.pts) :
    infFromP257 hres (ShaAvApproxBaseV1.Inf.lift X x) = SAV.PV.lift X x :=
  SAV.PV.Inf.ext fun _ => rfl

private lemma add_fromP257 {X : AV} {R : Type*} [CommRing R] [Algebra ℂ R]
    [h₁ : ShaAvApproxBaseV1.Aug R] [h₂ : SAV.Aug R]
    (hres : h₁.res = h₂.res) (p q : ShaAvApproxBaseV1.Inf X.toPV R) :
    infFromP257 hres (ShaAvApproxBaseV1.Inf.add X p q) =
      infFromP257 hres p + infFromP257 hres q :=
  SAV.PV.Inf.ext fun _ => rfl

private lemma rename_fromP257 {X : PV} {σ τ : Type*} (p : ShaAvApproxBaseV1.Arc X σ)
    (f : σ → τ) [TendstoCofinite f] :
    infFromP257 (augRes_mvps_eq τ).symm (arcRename p f) =
      (infFromP257 (augRes_mvps_eq σ).symm p).rename f :=
  SAV.PV.Inf.ext fun _ => rfl

private lemma nsmul_toP257 {X : AV} {σ : Type*} (n : ℕ) (p : SAV.PV.Arc X.toPV σ) :
    infToP257 (augRes_mvps_eq σ) (n • p) =
      arcNsmul X n (infToP257 (augRes_mvps_eq σ) p) := by
  induction n with
  | zero => exact inf_eq_of_coord_eq fun _ => rfl
  | succ n ih =>
    rw [succ_nsmul, arcNsmul, ← ih]
    exact inf_eq_of_coord_eq fun _ => rfl

private lemma nsmul_fromP257 {X : AV} {σ : Type*} (n : ℕ) (p : ShaAvApproxBaseV1.Arc X.toPV σ) :
    infFromP257 (augRes_mvps_eq σ).symm (arcNsmul X n p) =
      n • infFromP257 (augRes_mvps_eq σ).symm p := by
  induction n with
  | zero => exact SAV.PV.Inf.ext fun _ => rfl
  | succ n ih =>
    rw [arcNsmul, succ_nsmul, add_fromP257 (augRes_mvps_eq σ).symm, ih]

private def paramFromP257 {X : AV} (p : ShaAvApproxBaseV1.Params X) : SAV.AV.Params X where
  mat := p.mat
  center := p.center
  sep := p.sep

private lemma arc_fromP257_eq {X : AV} (p : ShaAvApproxBaseV1.Params X) {x : X.pts} (hx : p.Reg x) :
    infFromP257 (augRes_mvps_eq (Fin (SAV.AV.g X))).symm (p.arc x) = (paramFromP257 p).arc x := by
  let _ : SAV.SmoothKit := smoothKit_uncond
  have hex : ∃ ξ, p.IsArc x ξ := by
    obtain ⟨ξ, hbase, hev⟩ := smoothKit_uncond.exists_arc (paramFromP257 p) x hx
    exact ⟨infToP257 (augRes_mvps_eq (Fin (SAV.AV.g X))) ξ, hbase, hev⟩
  have harc : p.IsArc x (p.arc x) := by
    rw [ShaAvApproxBaseV1.Params.arc, dite_eq_left hex]
    exact hex.choose_spec
  have his : (paramFromP257 p).IsArc x
      (infFromP257 (augRes_mvps_eq (Fin (SAV.AV.g X))).symm (p.arc x)) :=
    ⟨harc.1, harc.2⟩
  exact his.eq_arc hx

private lemma paramInc_fromP257_eq {X : AV} (p : ShaAvApproxBaseV1.Params X) (l : ℕ) :
    infFromP257 (augRes_mvps_eq (Fin (SAV.AV.g X))).symm (paramInc p l) =
      (paramFromP257 p).inc l := by
  let _ : SAV.PathKit := pathKit_uncond
  have hex1 : ∃ z : ShaAvApproxBaseV1.Arc X.toPV (Fin (SAV.AV.g X)),
      z.base = (letI := X.add; 0) ∧ arcNsmul X (2 ^ l) z = p.arc (letI := X.add; 0) := by
    refine ⟨infToP257 (augRes_mvps_eq _) ((paramFromP257 p).inc l), ?_, ?_⟩
    · exact SAV.AV.Params.inc_base (paramFromP257 p) l
    · rw [← nsmul_toP257, SAV.PathKit.nsmul_inc (paramFromP257 p) l,
        ← arc_fromP257_eq p (by exact (paramFromP257 p).reg_zero)]
      exact inf_eq_of_coord_eq fun _ => rfl
  have hz : (infFromP257 (augRes_mvps_eq _).symm (paramInc p l)).base = (letI := X.add; 0) := by
    change (paramInc p l).base = _
    rw [paramInc, dite_eq_left hex1]
    exact hex1.choose_spec.1
  have hmul : (2 ^ l : ℕ) • infFromP257 (augRes_mvps_eq _).symm (paramInc p l) =
      (paramFromP257 p).arc (letI := X.add; 0) := by
    rw [← nsmul_fromP257, paramInc, dite_eq_left hex1, hex1.choose_spec.2,
      arc_fromP257_eq p (by exact (paramFromP257 p).reg_zero)]
  exact SAV.PathKit.nsmul_inj (paramFromP257 p) l hz
    (SAV.AV.Params.inc_base (paramFromP257 p) l)
    (hmul.trans (SAV.PathKit.nsmul_inc (paramFromP257 p) l).symm)

private lemma paramAxis_fromP257_eq {X : AV} (p : ShaAvApproxBaseV1.Params X) (i : Fin (SAV.AV.g X)) :
    infFromP257 (augRes_mvps_eq Unit).symm (paramAxis p i) =
      (paramFromP257 p).axis i := by
  let _ : SAV.PathKit := pathKit_uncond
  let a : Fin (SAV.AV.g X) → MvPowerSeries Unit ℂ :=
    fun j => if j = i then MvPowerSeries.X () else 0
  have hsub : HasSubst a := hasSubst_of_constantCoeff_zero fun j => by
    dsimp [a]; split <;> simp
  refine SAV.PV.Inf.ext fun k => ?_
  change ShaAvMxBaseV1.substHom a ((p.arc (letI := X.add; 0)).coord k) =
    SAV.PV.Inf.substHom a (((paramFromP257 p).arc (letI := X.add; 0)).coord k)
  rw [ShaAvMxBaseV1.substHom, SAV.PV.Inf.substHom, dite_eq_left hsub]
  exact congrArg (substAlgHom hsub)
    (congrFun (congrArg SAV.PV.Inf.coord (arc_fromP257_eq p (paramFromP257 p).reg_zero)) k)

private def savNNData (D : ShaAvApproxBaseV1.NNData) : SAV.NNData where
  data X :=
    { e := (D.data X).e
      e_pos := (D.data X).e_pos
      param := paramFromP257 (D.data X).param
      slack := (D.data X).slack }

private lemma savNNTheory (D : ShaAvApproxBaseV1.NNData) (hT : @ShaAvApproxBaseV1.NNTheory D) :
    @SAV.NNTheory (savNNData D) := by
  let _ : ShaAvApproxBaseV1.NNData := D
  let _ : SAV.NNData := savNNData D
  let _ : SAV.SmoothKit := smoothKit_uncond
  have harc0 (X : AV) :
      ((@SAV.AV.param (savNNData D) X).arc (letI := X.add; 0)).coord =
        ((avParam X).arc (letI := X.add; 0)).coord := by
    have h := arc_fromP257_eq (avParam X) (paramFromP257 (avParam X)).reg_zero
    exact (congrArg SAV.PV.Inf.coord h).symm
  exact {
    hilbert_lower := fun X n => hT.hilbert_lower X n
    hilbert_upper := fun X n => hT.hilbert_upper X n
    param_defined := fun X _ hX => hT.param_defined X hX
    jetSurj := fun X _ hX n α => by
      obtain ⟨f, hf, hmem, hcoeff⟩ := hT.jetSurj X hX n α
      refine ⟨f, hf, hmem, fun β hβ => ?_⟩
      rw [harc0 X]; exact hcoeff β hβ
    eventually_goodJet := fun X => by
      filter_upwards [hT.eventually_goodJet X] with p hp v hv F hF n α
      have hv' : ∀ j β, ‖v (MvPowerSeries.coeff β (((avParam X).arc (letI := X.add; 0)).coord j))‖ ≤ 1 := by
        intro j β; rw [← harc0 X]; exact hv j β
      obtain ⟨f, hf, hmem, hcoeff⟩ := hp v hv' F hF n α
      refine ⟨f, hf, hmem, fun β hβ => ?_⟩
      rw [harc0 X]; exact hcoeff β hβ
    detect := fun {X} p {x} hx {d} {f} hf h => by
      let p' : ShaAvApproxBaseV1.Params X := ⟨p.mat, p.center, p.sep⟩
      have ha : (p'.arc x).coord = (p.arc x).coord :=
        congrArg SAV.PV.Inf.coord (arc_fromP257_eq p' hx)
      refine hT.detect p' hx hf ?_
      rw [ha]; exact h
  }

private def idxToSAV [D : ShaAvApproxBaseV1.NNData] {X : AV} {N : ℕ}
    (a : ShaAvMxBaseV1.Taylor.idx (avWt X) N) :
    @SAV.Taylor.idx (Fin (SAV.AV.g X)) (@SAV.AV.wt (savNNData D) X) N :=
  ⟨a.val, a.property⟩

private lemma packetPoint_fromP257 [D : ShaAvApproxBaseV1.NNData] (X : AV) (l : ℕ) (x : X.pts) :
    infFromP257 (augRes_mvps_eq (Fin (SAV.AV.g X))).symm (ShaAvMxBaseV1.packetPoint X l x) =
      @SAV.MX.packetPoint (savNNData D) X l x := by
  let _ : SAV.NNData := savNNData D
  change infFromP257 _ (ShaAvApproxBaseV1.Inf.add X _ _) = _
  rw [add_fromP257, lift_fromP257, paramInc_fromP257_eq]
  rfl

private lemma pathPoint_fromP257 [D : ShaAvApproxBaseV1.NNData] {σ : Type*} [Finite σ]
    (X : AV) (l : ℕ) (t : ShaAvApproxBaseV1.Arc X.toPV σ) :
    infFromP257 (augRes_mvps_eq (σ ⊕ Fin (SAV.AV.g X))).symm (ShaAvMxBaseV1.pathPoint X l t) =
      @SAV.MX.pathPoint (savNNData D) X σ _ l (infFromP257 (augRes_mvps_eq σ).symm t) := by
  let _ : SAV.NNData := savNNData D
  change infFromP257 _ (ShaAvApproxBaseV1.Inf.add X _ _) = _
  rw [add_fromP257, rename_fromP257, rename_fromP257, paramInc_fromP257_eq]
  rfl

private lemma frameEval_fromP257 {σ : Type*} (X : AV) (b : X.ι → ℂ) (l J : ℕ)
    (t : ShaAvApproxBaseV1.Arc X.toPV σ) (f : X.pts → ℂ) :
    ShaAvMxBaseV1.frameEval X b l J t f =
      SAV.MX.frameEval X b l J (infFromP257 (augRes_mvps_eq σ).symm t) f := rfl

private lemma packet_eq_sav [D : ShaAvApproxBaseV1.NNData] (X : AV) (b : X.ι → ℂ)
    (l J : ℕ) (x : X.pts) (f : X.pts → ℂ) :
    ShaAvMxBaseV1.packet X b l J x f =
      @SAV.MX.packet (savNNData D) X b l J x f := by
  unfold ShaAvMxBaseV1.packet SAV.MX.packet
  rw [frameEval_fromP257, packetPoint_fromP257]

private lemma currySeries_eq {σ τ R : Type*} [CommRing R] (f : MvPowerSeries (σ ⊕ τ) R) :
    ShaAvMxBaseV1.currySeries σ τ R f = MvPowerSeries.curry σ τ R f := by
  ext b a; rfl

private lemma pathPacket_eq_sav [D : ShaAvApproxBaseV1.NNData] {σ : Type*} [Finite σ]
    (X : AV) (b : X.ι → ℂ) (l J : ℕ) (t : ShaAvApproxBaseV1.Arc X.toPV σ) (f : X.pts → ℂ) :
    ShaAvMxBaseV1.pathPacket X b l J t f =
      @SAV.MX.pathPacket (savNNData D) X b σ _ l J (infFromP257 (augRes_mvps_eq σ).symm t) f := by
  unfold ShaAvMxBaseV1.pathPacket SAV.MX.pathPacket
  rw [currySeries_eq, frameEval_fromP257, pathPoint_fromP257]

private lemma staticEval_eq_sav [D : ShaAvApproxBaseV1.NNData] {ι κ : Type}
    (X : AV) (b : X.ι → ℂ) (l J N : ℕ) (g : ι → X.pts) (x : X.pts)
    (f : κ → X.pts → ℂ) (i : ι × ShaAvMxBaseV1.Taylor.idx (avWt X) N) (c : κ) :
    ShaAvMxBaseV1.staticEval X b l J N g x f i c =
      @SAV.MX.staticEval (savNNData D) X b ι κ l J N g x f (i.1, idxToSAV i.2) c := by
  change MvPowerSeries.coeff i.2.val (ShaAvMxBaseV1.packet X b l J _ (f c)) =
    MvPowerSeries.coeff i.2.val (@SAV.MX.packet (savNNData D) X b l J _ (f c))
  rw [packet_eq_sav]

private lemma pathEval_eq_sav [D : ShaAvApproxBaseV1.NNData] {σ : Type*} [Finite σ] {ι κ : Type}
    (X : AV) (b : X.ι → ℂ) (l J N : ℕ) (g : ι → X.pts) (x : X.pts)
    (t : ShaAvApproxBaseV1.Arc X.toPV σ) (f : κ → X.pts → ℂ)
    (i : ι × ShaAvMxBaseV1.Taylor.idx (avWt X) N) (c : κ) :
    ShaAvMxBaseV1.pathEval X b l J N g x t f i c =
      @SAV.MX.pathEval (savNNData D) X b σ _ ι κ l J N g x
        (infFromP257 (augRes_mvps_eq σ).symm t) f (i.1, idxToSAV i.2) c := by
  change MvPowerSeries.coeff i.2.val (ShaAvMxBaseV1.pathPacket X b l J _ (f c)) =
    MvPowerSeries.coeff i.2.val (@SAV.MX.pathPacket (savNNData D) X b σ _ l J _ (f c))
  rw [pathPacket_eq_sav, add_fromP257, lift_fromP257]

private lemma atomEval_eq_sav [D : ShaAvApproxBaseV1.NNData] {ι : Type}
    (X : AV) (b : X.ι → ℂ) (l m n N : ℕ) (g : ι → X.pts) (x : X.pts)
    (i : ι × ShaAvMxBaseV1.Taylor.idx (avWt X) N) (a : ShaAvMxBaseV1.Atom X l m n) :
    ShaAvMxBaseV1.atomEval X b l m n N g x i a =
      @SAV.MX.atomEval (savNNData D) X b ι l m n N g x (i.1, idxToSAV i.2) a :=
  staticEval_eq_sav X b l (m + n) N g x (ShaAvMxBaseV1.atom X l m n) i a

section SamplesSec

variable [D : ShaAvApproxBaseV1.NNData] [hT : ShaAvApproxBaseV1.NNTheory]
  [ArchTorusKit] [ShaAvMxBaseV1.PathKit]
  {X : AV} [X.Standard] [X.Algebraic] [NeZero (AV.g X)]
  {A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X}

private def evSlack (X : AV) : Slack :=
  @SAV.MX.evalSlack (savNNData D) X

private lemma sav_evalKit : @SAV.MX.EvalKit (savNNData D) :=
  @SAV.MX.evalKit (savNNData D) (savNNTheory D hT) MetricBuild.metricKit_uncond pathKit_uncond

private lemma draw_col_mem {l : ℕ} (W : Draw A l) (j : ℕ) (c : dynSlot A l j) :
    W.col j c ∈ X.forms (4 ^ l * (W.m + W.n j)) :=
  SAV.MX.columns_mem X (W.R j) c

private lemma draw_center_eq_mul {l : ℕ} (W : Draw A l) (j : ℕ) (z : X.pts) :
    letI := A.num; letI := A.gal; letI := X.fin
    (W.pack j).center z =
      ShaAvMxBaseV1.atomEval X A.b l W.m (W.n j) (dynN A l j) (dynPoint A l) z * W.R j := by
  letI := A.num; letI := A.gal; letI := X.fin; letI : SAV.NNData := savNNData D
  ext i c
  let i' : pGrid A.u (2 ^ l) × ShaAvMxBaseV1.Taylor.idx (avWt X) (dynN A l j) := i
  let c' : dynSlot A l j := c
  change ShaAvMxBaseV1.staticEval X A.b l (W.m + W.n j) (dynN A l j) (dynPoint A l) z
      (ShaAvMxBaseV1.columns X (W.R j)) i' c' =
    (ShaAvMxBaseV1.atomEval X A.b l W.m (W.n j) (dynN A l j) (dynPoint A l) z * W.R j) i' c'
  rw [staticEval_eq_sav]
  change @SAV.MX.staticEval (savNNData D) X A.b _ _ l (W.m + W.n j) (dynN A l j) (dynPoint A l) z
      (SAV.MX.columns X (W.R j)) (i'.1, idxToSAV i'.2) c' = _
  rw [SAV.MX.staticEval_columns, Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [atomEval_eq_sav]

private lemma draw_identity {l : ℕ} (W : Draw A l) :
    letI := A.num; letI := A.gal; letI := X.add
    ∀ᶠ j in atTop, (W.pack j).center 0 = 1 :=
  W.good.mono fun _ h => (draw_center_eq_mul W ..).trans h.identity

private lemma draw_eval_still {l : ℕ} (W : Draw A l) (j : ℕ) (z : X.pts) (x y : dynSlot A l j) :
    letI := A.num; letI := A.gal
    (W.pack j).eval z (dynStill A) x y = PowerSeries.C ((W.pack j).center z x y) := by
  letI := A.num; letI := A.gal; letI : SAV.NNData := savNNData D
  change ShaAvMxBaseV1.pathEval X A.b l (W.m + W.n j) (dynN A l j) (dynPoint A l) z
      (arcZero X) (W.col j) x y = PowerSeries.C _
  rw [pathEval_eq_sav]
  unfold arcZero
  rw [lift_fromP257]
  change @SAV.MX.pathEval (savNNData D) X A.b Unit _ _ _ l (W.m + W.n j) (dynN A l j)
      (dynPoint A l) z (0 : SAV.PV.Arc X.toPV Unit) (W.col j) (x.1, idxToSAV x.2) y =
      PowerSeries.C (ShaAvMxBaseV1.staticEval X A.b l (W.m + W.n j) (dynN A l j)
        (dynPoint A l) z (W.col j) x y)
  rw [staticEval_eq_sav]
  exact SAV.MX.pathEval_zero X A.b l (W.m + W.n j) (dynN A l j)
    (dynPoint A l) z (W.col j) (x.1, idxToSAV x.2) y

private lemma forward_id {l : ℕ} (W : Draw A l) (j : ℕ)
    (hid : letI := A.num; letI := A.gal; letI := X.add; (W.pack j).center 0 = 1) (k : ℕ) :
    letI := A.num; letI := A.gal; letI := X.add
    (W.pack j).forward 0 (dynStill A) k = 1 := by
  letI := A.num; letI := A.gal; letI := X.add
  ext x y
  change (if x.2 ≤ y.2 then PowerSeries.coeff (y.2.val - x.2.val)
    ((W.pack j).eval 0 (dynStill A) x.1 y.1) else 0) = (1 : Matrix _ _ ℂ) x y
  rw [draw_eval_still W j 0 x.1 y.1, hid, Matrix.one_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [hxy, ↓reduceIte]
    by_cases hle : x.2 ≤ y.2
    · simp only [hle, ↓reduceIte]
      by_cases h1 : x.1 = y.1
      · have h2 : x.2 ≠ y.2 := fun h2 => hxy (Prod.ext h1 h2)
        have hsub : y.2.val - x.2.val ≠ 0 := by
          have hlt : x.2.val < y.2.val := lt_of_le_of_ne hle (fun h => h2 (Fin.ext h))
          omega
        simp only [h1, ↓reduceIte, map_one, PowerSeries.coeff_one, hsub]
      · simp only [h1, ↓reduceIte, map_zero]
    · simp only [hle, ↓reduceIte]

private def factor {l : ℕ} (W : Draw A l) (j : ℕ) {σ : Type} (p : SAV.PV.Arc X.toPV σ) :
    MvPowerSeries σ ℂ :=
  (p.form (4 ^ l) (SAV.MX.frame X A.b l))⁻¹ ^ (W.m + W.n j)

private def torSample (hr : Room A) (hs : Slx.bound (evSlack (D := D) X) ≤ A.u.L)
    {l : ℕ} (W : Draw A l) (j : ℕ) (t : pΓ A.u) (v : Arch A.K) :
    (config hr v).Sample (pGrid A.u (2 ^ l)) (Fin (AV.g X)) where
  point g := GridV.inc W.dvd g + A.iso t
  arc g :=
    letI := X.add
    @SAV.MX.packetPoint (savNNData D) X l (dynPoint A l g + (A.tor t).val)
  factor g :=
    letI := X.add
    factor W j (@SAV.MX.packetPoint (savNNData D) X l (dynPoint A l g + (A.tor t).val))
  fits g := by
    letI := X.add
    letI : SAV.NNData := savNNData D
    letI : @SAV.MX.EvalKit (savNNData D) := sav_evalKit
    have hpt : (config hr v).pt (GridV.inc W.dvd g + A.iso t) = dynPoint A l g + (A.tor t).val := by
      change (A.torus 1).symm _ = _
      apply (A.torus 1).injective
      rw [AddEquiv.apply_symm_apply, map_add]
      have h1 : A.torus 1 (dynPoint A l g) = g.val := (A.torus 1).apply_symm_apply g.val
      rw [h1]
      rfl
    refine ⟨(SAV.MX.packetPoint_base X l _).trans hpt.symm, ?_⟩
    intro i hi c
    rw [hpt] at hi
    exact (SAV.MX.packetPoint_gauss X l _ _ hi c).restrict fun _ =>
      tiny_le W.dvd (Sl.one_le _ _) ((Slx.le_bound (evSlack (D := D) X) _).trans hs)

private lemma read_tor (hr : Room A) (hs : Slx.bound (evSlack (D := D) X) ≤ A.u.L)
    {l : ℕ} (W : Draw A l) (j : ℕ) (t : pΓ A.u) (v : Arch A.K) (x y : dynSlot A l j) :
    letI := A.num; letI := A.gal
    (torSample hr hs W j t v).read (slotRows (avWt X) (dynN A l j) (pGrid A.u (2 ^ l)))
        (4 ^ l * (W.m + W.n j)) 1 (W.col j y) x =
      (W.pack j).center ((dynDom A l).tor t) x y := by
  letI := A.num; letI := A.gal; letI := X.add
  rw [ArrayData.Sample.read, mul_one]
  change MvPowerSeries.coeff x.2.val
    (@SAV.MX.packet (savNNData D) X A.b l (W.m + W.n j) (dynPoint A l x.1 + (A.tor t).val)
      (W.col j y)) =
    ShaAvMxBaseV1.staticEval X A.b l (W.m + W.n j) (dynN A l j) (dynPoint A l)
      (A.tor t).val (W.col j) x y
  rw [staticEval_eq_sav]
  rfl

private def pathSample (hr : Room A) (hs : Slx.bound (evSlack (D := D) X) ≤ A.u.L)
    {l : ℕ} (W : Draw A l) (j : ℕ) (p : DynPath A)
    (hp : infFromP257 (augRes_mvps_eq Unit).symm p.1 = 0 ∨
      ∃ a, infFromP257 (augRes_mvps_eq Unit).symm p.1 =
        (@SAV.AV.param (savNNData D) X).axis a)
    (v : Arch A.K) :
    (config hr v).Sample (pGrid A.u (2 ^ l)) (Unit ⊕ Fin (AV.g X)) where
  point := GridV.inc W.dvd
  arc g :=
    letI := X.add
    @SAV.MX.pathPoint (savNNData D) X Unit _ l
      (SAV.PV.lift X.toPV (dynPoint A l g + 0) + infFromP257 (augRes_mvps_eq Unit).symm p.1)
  factor g :=
    letI := X.add
    factor W j (@SAV.MX.pathPoint (savNNData D) X Unit _ l
      (SAV.PV.lift X.toPV (dynPoint A l g + 0) + infFromP257 (augRes_mvps_eq Unit).symm p.1))
  fits g := by
    letI := X.add
    letI : SAV.NNData := savNNData D
    letI : @SAV.MX.EvalKit (savNNData D) := sav_evalKit
    rw [add_zero]
    refine ⟨?_, fun i hi c => ?_⟩
    · rw [SAV.MX.pathPoint_base, SAV.PV.Inf.base_add, SAV.PV.lift_base]
      change dynPoint A l g + p.1.base = (A.torus 1).symm g.val
      rw [p.2.1, add_zero]
      rfl
    · exact (SAV.MX.pathPoint_gauss X l (dynPoint A l g) _ hp hi c).restrict fun _ =>
        tiny_le W.dvd (Sl.one_le _ _) ((Slx.le_bound (evSlack (D := D) X) _).trans hs)

private def mon {g k : ℕ} (i : Fin k) : MvPowerSeries (Unit ⊕ Fin g) ℂ :=
  MvPowerSeries.X (.inl ()) ^ i.rev.val

private lemma read_path (hr : Room A) (hs : Slx.bound (evSlack (D := D) X) ≤ A.u.L)
    {l : ℕ} (W : Draw A l) (j : ℕ) (p : DynPath A)
    (hp : infFromP257 (augRes_mvps_eq Unit).symm p.1 = 0 ∨
      ∃ a, infFromP257 (augRes_mvps_eq Unit).symm p.1 =
        (@SAV.AV.param (savNNData D) X).axis a)
    (v : Arch A.K) (k : ℕ) (x y : dynSlot A l j × Fin k) :
    letI := A.num; letI := A.gal; letI := X.add
    (pathSample hr hs W j p hp v).read
        (probeRows (avWt X) (dynN A l j) k (pGrid A.u (2 ^ l)))
        (4 ^ l * (W.m + W.n j)) (mon y.2) (W.col j y.1) x =
      (W.pack j).forward 0 p k x y := by
  letI := A.num; letI := A.gal; letI := X.add
  change MvPowerSeries.coeff ((Finsupp.single () x.2.rev.val).sumElim x.1.2.val)
    (SAV.MX.frameEval X A.b l (W.m + W.n j) ((pathSample hr hs W j p hp v).arc x.1.1) (W.col j y.1) *
      MvPowerSeries.X (.inl ()) ^ y.2.rev.val) =
    if x.2 ≤ y.2 then PowerSeries.coeff (y.2.val - x.2.val) ((W.pack j).eval 0 p x.1 y.1) else 0
  rw [coeff_probe_shift]
  have heval : MvPowerSeries.coeff x.1.2.val
      (MvPowerSeries.curry Unit (Fin (AV.g X)) ℂ
        (SAV.MX.frameEval X A.b l (W.m + W.n j) ((pathSample hr hs W j p hp v).arc x.1.1)
          (W.col j y.1))) = (W.pack j).eval 0 p x.1 y.1 := by
    change @SAV.MX.pathEval (savNNData D) X A.b Unit _ _ _ l (W.m + W.n j) (dynN A l j)
      (dynPoint A l) 0 (infFromP257 (augRes_mvps_eq Unit).symm p.1) (W.col j)
      (x.1.1, idxToSAV x.1.2) y.1 =
      ShaAvMxBaseV1.pathEval X A.b l (W.m + W.n j) (dynN A l j) (dynPoint A l) 0 p.1 (W.col j) x.1 y.1
    exact (pathEval_eq_sav X A.b l (W.m + W.n j) (dynN A l j) (dynPoint A l) 0 p.1 (W.col j) x.1 y.1).symm
  rw [heval]

private lemma testLoc (hr : Room A) (hs : Slx.bound (evSlack (D := D) X) ≤ A.u.L)
    {l : ℕ} (W : Draw A l) (he : (avE X : ℝ) ≤ A.u.L) :
    letI := A.num; letI := A.gal
    ∀ᶠ j in atTop, Jets.Raw.TestLoc j (W.pack j) (1 / 2) := by
  letI := A.num; letI := A.gal; letI := X.add
  filter_upwards [stationary A l he, moving A l he, W.good, draw_identity W]
    with j htor hpath hg hid
  rw [← hg.degree] at htor hpath
  constructor
  · intro hl t
    refine localized hr (htor hl) (fun _ => 0) (fun _ _ _ => le_rfl) _ _
      (W.col j) (draw_col_mem W j) (fun _ => 1) (fun _ => 0)
      (torSample hr hs W j 0) (torSample hr hs W j t)
      ?_ (read_tor hr hs W j t) ?_ (fun _ _ => rfl)
    · intro v x y
      rw [read_tor hr hs W j 0 v x y, (dynDom A l).tor_zero]
      change (W.pack j).center 0 x y = _
      rw [hid]
      exact Matrix.one_apply
    · intro v g
      change (GridV.inc W.dvd g + A.iso 0).val = g.val
      rw [map_zero, add_zero]
      rfl
  · intro hl i k hk
    have hstill : infFromP257 (augRes_mvps_eq Unit).symm (dynStill A).1 = 0 :=
      lift_fromP257 (augRes_mvps_eq Unit).symm 0
    have haxis : infFromP257 (augRes_mvps_eq Unit).symm (dynAxis A i).1 =
        (@SAV.AV.param (savNNData D) X).axis (i.cast A.dim) :=
      paramAxis_fromP257_eq (avParam X) (i.cast A.dim)
    refine localized hr (hpath hl k hk) (fun x => x.2.val) (fun _ _ => probeRows_rev) _ _
      (fun x => W.col j x.1) (fun x => draw_col_mem W j x.1) mon Prod.snd
      (pathSample hr hs W j (dynStill A) (.inl hstill))
      (pathSample hr hs W j (dynAxis A i) (.inr ⟨i.cast A.dim, haxis⟩))
      ?_ (fun v => read_path hr hs W j (dynAxis A i) (.inr ⟨i.cast A.dim, haxis⟩) v k)
      (fun _ _ => rfl) (fun _ g => (add_zero g.val).symm)
    intro v x y
    rw [read_path hr hs W j (dynStill A) (.inl hstill) v k x y, forward_id W j hid k]
    exact Matrix.one_apply

end SamplesSec
end KitSec

/-! ## Public Goal -/

theorem localizationKit_proof
    [Conjectures.Bsd.ShaAvApproxBaseV1.NNData]
    [Conjectures.Bsd.ShaAvApproxBaseV1.NNTheory]
    [Conjectures.Bsd.ShaAvCoarseV1.SAV.ArchTorusKit]
    [Conjectures.Bsd.ShaAvMxBaseV1.PathKit] :
    Conjectures.Bsd.ShaAvMxBaseV1.LocalizationKit where
  loc X _ _ _ := by
    filter_upwards [room X, eventually_ge_L X (Slx.bound (evSlack X)),
      eventually_ge_L X (avE X : ℝ)] with A hr hs he l W _
    exact testLoc hr hs W he

end Conjectures.Bsd.ShaAvMxV2P383WalkBridgeLoc.LocMod

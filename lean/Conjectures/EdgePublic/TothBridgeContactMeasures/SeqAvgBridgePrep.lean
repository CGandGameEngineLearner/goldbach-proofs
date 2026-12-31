import Mathlib
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.TorusModel
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymRankBasics
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.PoissonInsertion
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.BoxReconnectQ25
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CutSegmentQ26
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.WindowParamsPrep
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.WindowParamsQ31
import Conjectures.EdgePublic.TothBridgeContactMeasures.PoissonBridgeLaw
import Conjectures.EdgePublic.TothBridgeContactMeasures.ArcCutGeometry
import Conjectures.EdgePublic.TothBridgeContactMeasures.ArcMatrixRewire
import Conjectures.EdgePublic.TothBridgeContactMeasures.SeqAvgSplit

open scoped BigOperators Classical
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymRankBasics
open Conjectures.EdgePublic.TothBridgeContactMeasures.PoissonBridgeLaw
open Conjectures.EdgePublic.TothBridgeContactMeasures.ArcCutGeometry
open Conjectures.EdgePublic.TothBridgeContactMeasures.ArcMatrixRewire
open Conjectures.EdgePublic.TothBridgeContactMeasures.SeqAvgSplit

namespace Conjectures.EdgePublic.TothBridgeContactMeasures.SeqAvgBridgePrep

noncomputable section

section BridgeRewiring

/-- Tiny time window `u_q = 1 / ((4 * d^2 * k * r) * √k)` matching `WindowParamsPrep.q25_error_le_three_div_sqrt_k`. -/
def u_q_param (d l : ℕ) : ℝ :=
  1 / ((4 * (d : ℝ) ^ 2 * (WindowParamsQ31.k_param d l : ℝ) * (WindowParamsQ31.r_param d l : ℝ)) *
    Real.sqrt (WindowParamsQ31.k_param d l : ℝ))

lemma u_q_param_pos {d l : ℕ} (hd : 3 ≤ d) : 0 < u_q_param d l := by
  unfold u_q_param
  have hr4 := WindowParamsQ31.r_param_ge_4 d l
  have hk16 := WindowParamsQ31.k_param_ge_16 d l
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℝ) < (WindowParamsQ31.r_param d l : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (WindowParamsQ31.k_param d l : ℝ) := Nat.cast_pos.mpr (by omega)
  positivity

lemma u_q_param_le_inv_sqrt_k {d l : ℕ} (hd : 3 ≤ d) :
    u_q_param d l ≤ 1 / Real.sqrt (WindowParamsQ31.k_param d l : ℝ) := by
  unfold u_q_param
  have hr4 := WindowParamsQ31.r_param_ge_4 d l
  have hk16 := WindowParamsQ31.k_param_ge_16 d l
  have h1 : (1 : ℝ) ≤ 4 * (d : ℝ) ^ 2 * (WindowParamsQ31.k_param d l : ℝ) * (WindowParamsQ31.r_param d l : ℝ) := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
    have hk1 : (1 : ℝ) ≤ (WindowParamsQ31.k_param d l : ℝ) := by exact_mod_cast (by omega : 1 ≤ WindowParamsQ31.k_param d l)
    have hr1 : (1 : ℝ) ≤ (WindowParamsQ31.r_param d l : ℝ) := by exact_mod_cast (by omega : 1 ≤ WindowParamsQ31.r_param d l)
    have hdk : (1 : ℝ) ≤ (d : ℝ) ^ 2 * (WindowParamsQ31.k_param d l : ℝ) := by nlinarith
    nlinarith
  have hsq : 0 < Real.sqrt (WindowParamsQ31.k_param d l : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  exact div_le_div_of_nonneg_left zero_le_one hsq (le_mul_of_one_le_left hsq.le h1)

private lemma q25_u_q_tail_le {d l : ℕ} (hd : 3 ≤ d) (hl6 : 1000000 ≤ l)
    {r k : ℕ} (hr4 : 4 ≤ r) (hk16 : 16 ≤ k)
    (hZV_le_log : CycleWindowQ14.Z_fn (TorusModel.V d l : ℝ) ≤ Real.log (Real.exp 1 + (TorusModel.V d l : ℝ)))
    (hlogV_ge1 : 1 ≤ Real.log (Real.exp 1 + (TorusModel.V d l : ℝ)))
    (hrk_Z : (r : ℝ) * (k : ℝ) ≤ WindowParamsQ31.c_rk d * CycleWindowQ14.Z_fn (TorusModel.V d l : ℝ))
    (hlog_V : 4 * (d : ℝ) ^ 2 * (Real.log (Real.exp 1 + (TorusModel.V d l : ℝ))) ^ 2 ≤ (TorusModel.V d l : ℝ) ^ (1 / 4 : ℝ))
    (hden_lb : (1 / 2 : ℝ) * (TorusModel.V d l : ℝ) ^ (3 / 4 : ℝ) ≤
      (TorusModel.V d l : ℝ) * ((u_q_param d l) ^ (2 * d * k * r) / ((2 * d * k * r).factorial : ℝ))) :
    ((4 * d ^ 2 * k * r : ℕ) : ℝ) /
      Real.sqrt ((TorusModel.V d l : ℝ) * ((u_q_param d l) ^ (2 * d * k * r) / ((2 * d * k * r).factorial : ℝ))) ≤
      1 / Real.sqrt (k : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hV_pos : (0 : ℝ) < (TorusModel.V d l : ℝ) := by unfold TorusModel.V; positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrtk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hu_pos : 0 < u_q_param d l := u_q_param_pos hd
  have hcrk_le1 : WindowParamsQ31.c_rk d ≤ 1 := by
    unfold WindowParamsQ31.c_rk; rw [div_le_one (by positivity)]; linarith
  have hrk_log : (r : ℝ) * (k : ℝ) ≤ Real.log (Real.exp 1 + (TorusModel.V d l : ℝ)) :=
    hrk_Z.trans ((mul_le_mul hcrk_le1 hZV_le_log (CycleWindowQ14.Z_fn_pos (Nat.cast_nonneg _)).le zero_le_one).trans_eq (one_mul _))
  have hrt_log : Real.sqrt (k : ℝ) ≤ Real.log (Real.exp 1 + (TorusModel.V d l : ℝ)) := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    have h1 : Real.sqrt (k : ℝ) ≤ (k : ℝ) := by nlinarith only [hk1, Real.mul_self_sqrt hk_pos.le, Real.sqrt_nonneg (k : ℝ)]
    have h2 : (k : ℝ) ≤ (r : ℝ) * (k : ℝ) := le_mul_of_one_le_left hk_pos.le (by exact_mod_cast (show 1 ≤ r by omega))
    linarith only [h1, h2, hrk_log]
  have hS_le : ((4 * d ^ 2 * k * r : ℕ) : ℝ) * Real.sqrt (k : ℝ) ≤
      4 * (d : ℝ) ^ 2 * (Real.log (Real.exp 1 + (TorusModel.V d l : ℝ))) ^ 2 := by
    have hS_eq : ((4 * d ^ 2 * k * r : ℕ) : ℝ) = 4 * (d : ℝ) ^ 2 * ((r : ℝ) * (k : ℝ)) := by push_cast; ring
    calc ((4 * d ^ 2 * k * r : ℕ) : ℝ) * Real.sqrt (k : ℝ)
        = 4 * (d : ℝ) ^ 2 * ((r : ℝ) * (k : ℝ) * Real.sqrt (k : ℝ)) := by rw [hS_eq]; ring
      _ ≤ 4 * (d : ℝ) ^ 2 * (Real.log (Real.exp 1 + (TorusModel.V d l : ℝ)) * Real.log (Real.exp 1 + (TorusModel.V d l : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hrk_log hrt_log hsqrtk_pos.le (by linarith)) (by positivity)
      _ = 4 * (d : ℝ) ^ 2 * (Real.log (Real.exp 1 + (TorusModel.V d l : ℝ))) ^ 2 := by ring
  have hV14 : (TorusModel.V d l : ℝ) ^ (1 / 4 : ℝ) ≤ Real.sqrt ((1 / 2 : ℝ) * (TorusModel.V d l : ℝ) ^ (3 / 4 : ℝ)) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have hsq : ((TorusModel.V d l : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = (TorusModel.V d l : ℝ) ^ (1 / 2 : ℝ) := by
      rw [sq, ← Real.rpow_add hV_pos]; norm_num
    rw [hsq]
    have h2V : (2 : ℝ) ≤ (TorusModel.V d l : ℝ) ^ (1 / 4 : ℝ) := by
      have h16 : (16 : ℝ) ≤ (TorusModel.V d l : ℝ) := by
        unfold TorusModel.V
        have h16a : 16 ≤ l + 3 := by omega
        have h16b : 16 ≤ (l + 3) ^ d := by
          calc 16 ≤ l + 3 := h16a
            _ = (l + 3) ^ 1 := (pow_one _).symm
            _ ≤ (l + 3) ^ d := Nat.pow_le_pow_right (by omega) (by omega)
        exact_mod_cast h16b
      calc (2 : ℝ) = (16 : ℝ) ^ (1 / 4 : ℝ) := by
            rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (TorusModel.V d l : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by norm_num) h16 (by norm_num)
    have h34 : (TorusModel.V d l : ℝ) ^ (3 / 4 : ℝ) = (TorusModel.V d l : ℝ) ^ (1 / 2 : ℝ) * (TorusModel.V d l : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hV_pos]; norm_num
    rw [h34]
    nlinarith [Real.rpow_pos_of_pos hV_pos (1 / 2)]
  have hsqrt_le := Real.sqrt_le_sqrt hden_lb
  have hden_pos : 0 < Real.sqrt ((TorusModel.V d l : ℝ) * ((u_q_param d l) ^ (2 * d * k * r) / ((2 * d * k * r).factorial : ℝ))) :=
    Real.sqrt_pos.mpr (mul_pos hV_pos (div_pos (pow_pos hu_pos _) (Nat.cast_pos.mpr (Nat.factorial_pos _))))
  rw [div_le_div_iff₀ hden_pos hsqrtk_pos, one_mul]
  exact ((hS_le.trans hlog_V).trans hV14).trans hsqrt_le

/-- Q25 box-reconnection error `≤ 3 / √k` at the tiny time `a = u_q_param d l` for all sufficiently large `l`! -/
lemma exists_N_q25_at_u_q {d : ℕ} (hd : 3 ≤ d) :
    ∃ N_q : ℕ, ∀ l : ℕ, N_q ≤ l →
      WindowParamsQ31.r_param d l ≤ l + 3 ∧
      WindowParamsQ31.k_param d l ≤ (WindowParamsQ31.r_param d l) ^ d ∧
      ∀ (F : Equiv.Perm (TorusModel.X d l) → ℝ), (∀ σ, |F σ| ≤ 1) →
        |(1 / (TorusModel.V d l : ℝ)) * ∑ z : TorusModel.X d l,
            BoxReconnectQ25.boxInjAvg d l (WindowParamsQ31.r_param d l) (WindowParamsQ31.k_param d l) (fun t =>
              (1 / ((WindowParamsQ31.k_param d l).factorial : ℝ)) *
                ∑ τ : Equiv.Perm (Fin (WindowParamsQ31.k_param d l)),
                  TorusModel.avg d l (u_q_param d l) (fun σ =>
                    F (σ * BoxReconnectQ25.liftPerm (BoxReconnectQ25.shiftedCut t z)
                      (BoxReconnectQ25.shiftedCut_injective t z) τ))) -
          TorusModel.avg d l (u_q_param d l) F| ≤ 3 / Real.sqrt (WindowParamsQ31.k_param d l : ℝ) := by
  obtain ⟨N1, hN1⟩ := WindowParamsQ31.exists_N_Z_fn_ge d hd ((16 : ℝ) ^ (d + 2) / WindowParamsQ31.c_rk d + Real.exp (Real.exp 1))
  obtain ⟨N2, hN2⟩ := WindowParamsQ31.exists_N_log_pow_le_rpow d hd (64 * (d : ℝ) ^ 3) 3 (α := 1 / 4) (by norm_num)
  refine ⟨max (max N1 N2) 1000000, fun l hl => ?_⟩
  have hl1 : N1 ≤ l := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hl
  have hl2 : N2 ≤ l := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hl
  have hl6 : 1000000 ≤ l := le_trans (le_max_right _ _) hl
  set r := WindowParamsQ31.r_param d l
  set k := WindowParamsQ31.k_param d l
  have hr4 : 4 ≤ r := WindowParamsQ31.r_param_ge_4 d l
  have hk16 : 16 ≤ k := WindowParamsQ31.k_param_ge_16 d l
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hV_pos : (0 : ℝ) < (TorusModel.V d l : ℝ) := by unfold TorusModel.V; positivity
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrtk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hcrk_pos : 0 < WindowParamsQ31.c_rk d := WindowParamsQ31.c_rk_pos hd
  have hZ_ge : (16 : ℝ) ^ (d + 2) / WindowParamsQ31.c_rk d + Real.exp (Real.exp 1) ≤ CycleWindowQ14.Z_fn (TorusModel.V d l : ℝ) :=
    hN1 l hl1
  set A := WindowParamsQ31.c_rk d * CycleWindowQ14.Z_fn (TorusModel.V d l : ℝ)
  have hA_ge : (16 : ℝ) ^ (d + 2) ≤ A := by
    have h1 : (16 : ℝ) ^ (d + 2) / WindowParamsQ31.c_rk d ≤ CycleWindowQ14.Z_fn (TorusModel.V d l : ℝ) := by
      linarith [Real.exp_pos (Real.exp 1)]
    rwa [div_le_iff₀ hcrk_pos, mul_comm] at h1
  have hA_ge1 : (1 : ℝ) ≤ A := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 16)).trans hA_ge
  have hA_pos : 0 < A := by linarith
  have hA_1d : (16 : ℝ) ≤ A ^ (1 / ((d : ℝ) + 2)) := by
    have h1 : ((16 : ℝ) ^ (d + 2)) ^ (1 / ((d : ℝ) + 2)) ≤ A ^ (1 / ((d : ℝ) + 2)) :=
      Real.rpow_le_rpow (by positivity) hA_ge (by positivity)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 16)] at h1
    have hexp : ((d + 2 : ℕ) : ℝ) * (1 / ((d : ℝ) + 2)) = 1 := by push_cast; field_simp [(by positivity : (d : ℝ) + 2 ≠ 0)]
    rwa [hexp, Real.rpow_one] at h1
  have hA_r_ge16 : (16 : ℝ) ≤ A ^ (4 / ((d : ℝ) + 2)) :=
    hA_1d.trans (Real.rpow_le_rpow_of_exponent_le hA_ge1 (div_le_div_of_nonneg_right (by norm_num) (by positivity)))
  have hA_k_ge16 : (16 : ℝ) ≤ A ^ (((d : ℝ) - 2) / ((d : ℝ) + 2)) :=
    hA_1d.trans (Real.rpow_le_rpow_of_exponent_le hA_ge1 (div_le_div_of_nonneg_right (by linarith) (by positivity)))
  have hr_le_pow : (r : ℝ) ≤ A ^ (4 / ((d : ℝ) + 2)) := by
    dsimp only [r, WindowParamsQ31.r_param]
    rw [Nat.cast_max]; exact max_le (by linarith) (Nat.floor_le (by positivity))
  have hk_le_pow : (k : ℝ) ≤ A ^ (((d : ℝ) - 2) / ((d : ℝ) + 2)) := by
    dsimp only [k, WindowParamsQ31.k_param]
    rw [Nat.cast_max]; exact max_le hA_k_ge16 (Nat.floor_le (by positivity))
  have hrk_Z : (r : ℝ) * (k : ℝ) ≤ A := by
    calc (r : ℝ) * (k : ℝ) ≤ A ^ (4 / ((d : ℝ) + 2)) * A ^ (((d : ℝ) - 2) / ((d : ℝ) + 2)) :=
          mul_le_mul hr_le_pow hk_le_pow hk_pos.le (by positivity)
      _ = A ^ (4 / ((d : ℝ) + 2) + ((d : ℝ) - 2) / ((d : ℝ) + 2)) := (Real.rpow_add hA_pos _ _).symm
      _ = A ^ (1 : ℝ) := by congr 1; field_simp [(by positivity : (d : ℝ) + 2 ≠ 0)]; ring
      _ = A := Real.rpow_one A
  -- Volume and log bounds:
  have hV_ge_ee : Real.exp (Real.exp 1) ≤ (TorusModel.V d l : ℝ) := by
    have hV1 : ((1000003 : ℕ) : ℝ) ^ 3 ≤ (TorusModel.V d l : ℝ) := by
      unfold TorusModel.V; exact_mod_cast (Nat.pow_le_pow_left (by omega : 1000003 ≤ l + 3) 3).trans
        (Nat.pow_le_pow_right (by omega : 1 ≤ l + 3) hd)
    have hee : Real.exp (Real.exp 1) ≤ 100 := by
      have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      calc Real.exp (Real.exp 1) ≤ Real.exp 3 := Real.exp_le_exp.mpr he.le
        _ = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ 3 ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le he.le 3
        _ ≤ 100 := by norm_num
    have h100 : (100 : ℝ) ≤ ((1000003 : ℕ) : ℝ) ^ 3 := by norm_num
    linarith
  have hlogV_ge1 : 1 ≤ Real.log (Real.exp 1 + (TorusModel.V d l : ℝ)) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos 1) (by linarith)
  have hZV_le_log : CycleWindowQ14.Z_fn (TorusModel.V d l : ℝ) ≤ Real.log (Real.exp 1 + (TorusModel.V d l : ℝ)) := by
    unfold CycleWindowQ14.Z_fn
    have hll_ge1 : 1 ≤ Real.log (Real.log (Real.exp (Real.exp 1) + (TorusModel.V d l : ℝ))) := by
      have hin : Real.exp 1 ≤ Real.log (Real.exp (Real.exp 1) + (TorusModel.V d l : ℝ)) := by
        calc Real.exp 1 = Real.log (Real.exp (Real.exp 1)) := (Real.log_exp _).symm
          _ ≤ _ := Real.log_le_log (Real.exp_pos _) (by linarith)
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ _ := Real.log_le_log (Real.exp_pos 1) hin
    exact div_le_self (by linarith) hll_ge1
  have hN2_bd : 64 * (d : ℝ) ^ 3 * (Real.log (Real.exp 1 + (TorusModel.V d l : ℝ))) ^ 3 ≤ ((l + 3 : ℕ) : ℝ) ^ (1 / 4 : ℝ) :=
    hN2 l hl2
  have hLr_ge : (1000000 : ℝ) ≤ ((l + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1000000 ≤ l + 3)
  have hLr_le_V : ((l + 3 : ℕ) : ℝ) ≤ (TorusModel.V d l : ℝ) := by
    unfold TorusModel.V; exact_mod_cast Nat.le_self_pow (by omega : d ≠ 0) (l + 3)
  have hr_le : r ≤ l + 3 := by
    have h1 : (r : ℝ) ≤ ((l + 3 : ℕ) : ℝ) := by
      have hcrk_le1 : WindowParamsQ31.c_rk d ≤ 1 := by
        unfold WindowParamsQ31.c_rk; rw [div_le_one (by positivity)]; linarith
      have hrA : (r : ℝ) ≤ A := hr_le_pow.trans (Real.rpow_le_rpow_of_exponent_le hA_ge1 (by
        rw [div_le_one (by positivity)]; linarith) |>.trans_eq (Real.rpow_one A))
      have hA_log : A ≤ Real.log (Real.exp 1 + (TorusModel.V d l : ℝ)) := by
        dsimp only [A]
        calc WindowParamsQ31.c_rk d * CycleWindowQ14.Z_fn (TorusModel.V d l : ℝ)
            ≤ 1 * Real.log (Real.exp 1 + (TorusModel.V d l : ℝ)) :=
              mul_le_mul hcrk_le1 hZV_le_log (CycleWindowQ14.Z_fn_pos (Nat.cast_nonneg _)).le zero_le_one
          _ = Real.log (Real.exp 1 + (TorusModel.V d l : ℝ)) := one_mul _
      have hlog_le : Real.log (Real.exp 1 + (TorusModel.V d l : ℝ)) ≤ ((l + 3 : ℕ) : ℝ) := by
        have h1 : Real.log (Real.exp 1 + (TorusModel.V d l : ℝ)) ≤ (Real.log (Real.exp 1 + (TorusModel.V d l : ℝ))) ^ 3 :=
          le_self_pow₀ hlogV_ge1 (by norm_num)
        have h2 : (1 : ℝ) ≤ 64 * (d : ℝ) ^ 3 := by
          have : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ (by linarith)
          linarith
        have h3 : ((l + 3 : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤ ((l + 3 : ℕ) : ℝ) :=
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans_eq (Real.rpow_one _)
        nlinarith only [h1, h2, h3, hN2_bd, hlogV_ge1]
      linarith only [hrA, hA_log, hlog_le]
    exact_mod_cast h1
  have hkr : k ≤ r ^ d := by
    have hr_ge_half : (1 / 2 : ℝ) * A ^ (4 / ((d : ℝ) + 2)) ≤ (r : ℝ) := by
      have hf : A ^ (4 / ((d : ℝ) + 2)) - 1 < (Nat.floor (A ^ (4 / ((d : ℝ) + 2))) : ℝ) := Nat.sub_one_lt_floor _
      have hle : (Nat.floor (A ^ (4 / ((d : ℝ) + 2))) : ℝ) ≤ (r : ℝ) := by
        dsimp only [r, WindowParamsQ31.r_param]; exact_mod_cast le_max_right 4 _
      linarith only [hf, hle, hA_r_ge16]
    have hpow : (k : ℝ) ≤ (r : ℝ) ^ d := by
      calc (k : ℝ) ≤ A ^ (((d : ℝ) - 2) / ((d : ℝ) + 2)) := hk_le_pow
        _ ≤ ((1 / 2 : ℝ) * A ^ (4 / ((d : ℝ) + 2))) ^ d := by
            rw [mul_pow, ← Real.rpow_natCast (A ^ _), ← Real.rpow_mul hA_pos.le]
            have h2d : (2 : ℝ) ^ d ≤ A ^ (2 * (d : ℝ) / ((d : ℝ) + 2)) := by
              have h16 : (2 : ℝ) ^ d ≤ (16 : ℝ) ^ (2 * d) := by
                have : (2 : ℝ) ^ d ≤ (2 : ℝ) ^ (8 * d) := pow_le_pow_right₀ (by norm_num) (by omega)
                calc (2 : ℝ) ^ d ≤ (2 : ℝ) ^ (8 * d) := this
                  _ = ((2 : ℝ) ^ 4) ^ (2 * d) := by rw [← pow_mul]; ring_nf
                  _ = (16 : ℝ) ^ (2 * d) := by norm_num
              have h2 : (16 : ℝ) ^ (2 * d) ≤ (A ^ (1 / ((d : ℝ) + 2))) ^ (2 * d) :=
                pow_le_pow_left₀ (by norm_num) hA_1d (2 * d)
              rw [← Real.rpow_natCast (A ^ _), ← Real.rpow_mul hA_pos.le] at h2
              have heq : 1 / ((d : ℝ) + 2) * ((2 * d : ℕ) : ℝ) = 2 * (d : ℝ) / ((d : ℝ) + 2) := by push_cast; ring
              rw [heq] at h2; exact h16.trans h2
            have hexp_eq : 4 / ((d : ℝ) + 2) * (d : ℝ) =
                2 * (d : ℝ) / ((d : ℝ) + 2) + 2 * (d : ℝ) / ((d : ℝ) + 2) := by ring
            rw [hexp_eq, Real.rpow_add hA_pos]
            have hrem : A ^ (((d : ℝ) - 2) / ((d : ℝ) + 2)) ≤ A ^ (2 * (d : ℝ) / ((d : ℝ) + 2)) :=
              Real.rpow_le_rpow_of_exponent_le hA_ge1 (div_le_div_of_nonneg_right (by linarith) (by positivity))
            have h12 : (1 / 2 : ℝ) ^ d * (2 : ℝ) ^ d = 1 := by rw [← mul_pow]; norm_num
            have hle1 : 1 ≤ (1 / 2 : ℝ) ^ d * A ^ (2 * (d : ℝ) / ((d : ℝ) + 2)) := by
              conv_lhs => rw [← h12]
              exact mul_le_mul_of_nonneg_left h2d (by positivity)
            calc A ^ (((d : ℝ) - 2) / ((d : ℝ) + 2))
                = 1 * A ^ (((d : ℝ) - 2) / ((d : ℝ) + 2)) := (one_mul _).symm
              _ ≤ ((1 / 2 : ℝ) ^ d * A ^ (2 * (d : ℝ) / ((d : ℝ) + 2))) * A ^ (2 * (d : ℝ) / ((d : ℝ) + 2)) :=
                  mul_le_mul hle1 hrem (by positivity) (by positivity)
              _ = (1 / 2 : ℝ) ^ d * (A ^ (2 * (d : ℝ) / ((d : ℝ) + 2)) * A ^ (2 * (d : ℝ) / ((d : ℝ) + 2))) := by ring
        _ ≤ (r : ℝ) ^ d := pow_le_pow_left₀ (by positivity) hr_ge_half d
    exact_mod_cast hpow
  refine ⟨hr_le, hkr, fun F hF => ?_⟩
  -- Now run the EXACT `q25_error_le_three_div_sqrt_k` arithmetic at `a = u_q_param d l, u = u_q_param d l`!
  set K_bd : ℕ := 2 * d * k * r
  set S_bd : ℕ := 4 * d ^ 2 * k * r
  have hK_ge1 : 1 ≤ K_bd := Nat.succ_le_of_lt (by dsimp only [K_bd]; positivity)
  have hS_ge1 : 1 ≤ S_bd := Nat.succ_le_of_lt (by dsimp only [S_bd]; positivity)
  have hK_pos : (0 : ℝ) < (K_bd : ℝ) := Nat.cast_pos.mpr hK_ge1
  have hS_pos : (0 : ℝ) < (S_bd : ℝ) := Nat.cast_pos.mpr hS_ge1
  set u_q : ℝ := u_q_param d l
  have hu_eq : u_q = 1 / ((S_bd : ℝ) * Real.sqrt (k : ℝ)) := by
    dsimp only [u_q, u_q_param, S_bd]; push_cast; ring
  have hu_pos : 0 < u_q := u_q_param_pos hd
  have hu_le1 : u_q ≤ 1 := by
    rw [hu_eq, div_le_one (by positivity)]
    have h1 : (1 : ℝ) ≤ (S_bd : ℝ) := by exact_mod_cast hS_ge1
    have h2 : (1 : ℝ) ≤ Real.sqrt (k : ℝ) := by
      rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]; exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ k by omega))
    nlinarith
  have hq25 := BoxReconnectQ25.avg_box_reconnect_diff_le_Q25 hr_le hkr hu_pos hu_le1 le_rfl F hF
  have hterm1 : 2 * (S_bd : ℝ) * u_q = 2 / Real.sqrt (k : ℝ) := by
    rw [hu_eq]; field_simp [hS_pos.ne', hsqrtk_pos.ne']
  have hK_le_Z : (K_bd : ℝ) ≤ (1 / 12 : ℝ) * CycleWindowQ14.Z_fn (TorusModel.V d l : ℝ) := by
    have hK_eq : (K_bd : ℝ) = 2 * (d : ℝ) * ((r : ℝ) * (k : ℝ)) := by dsimp only [K_bd]; push_cast; ring
    rw [hK_eq]
    have h2 : 2 * (d : ℝ) * WindowParamsQ31.c_rk d = 1 / 12 := by
      unfold WindowParamsQ31.c_rk; field_simp [hd_pos.ne']; ring
    calc 2 * (d : ℝ) * ((r : ℝ) * (k : ℝ)) ≤ 2 * (d : ℝ) * A := mul_le_mul_of_nonneg_left hrk_Z (by positivity)
      _ = (2 * (d : ℝ) * WindowParamsQ31.c_rk d) * CycleWindowQ14.Z_fn (TorusModel.V d l : ℝ) := by dsimp only [A]; ring
      _ = (1 / 12 : ℝ) * CycleWindowQ14.Z_fn (TorusModel.V d l : ℝ) := by rw [h2]
  have hS_log : (K_bd : ℝ) / u_q ≤ (Real.log (Real.exp 1 + (TorusModel.V d l : ℝ))) ^ 3 := by
    have heq : (K_bd : ℝ) / u_q = (K_bd : ℝ) * (S_bd : ℝ) * Real.sqrt (k : ℝ) := by
      rw [hu_eq]; field_simp [hS_pos.ne', hsqrtk_pos.ne']
    rw [heq]
    have h1 : (K_bd : ℝ) ≤ (1 / 12 : ℝ) * Real.log (Real.exp 1 + (TorusModel.V d l : ℝ)) :=
      hK_le_Z.trans (mul_le_mul_of_nonneg_left hZV_le_log (by norm_num))
    have h2 : (S_bd : ℝ) ≤ (d : ℝ) * Real.log (Real.exp 1 + (TorusModel.V d l : ℝ)) := by
      have : (S_bd : ℝ) = 2 * (d : ℝ) * (K_bd : ℝ) := by dsimp only [S_bd, K_bd]; push_cast; ring
      rw [this]; nlinarith only [h1, hd_pos, hlogV_ge1]
    have h3 : Real.sqrt (k : ℝ) ≤ (1 / (d : ℝ)) * Real.log (Real.exp 1 + (TorusModel.V d l : ℝ)) := by
      have hkA : (k : ℝ) ≤ A := (le_mul_of_one_le_left hk_pos.le (by exact_mod_cast (show 1 ≤ r by omega))).trans hrk_Z
      have hrt : Real.sqrt (k : ℝ) ≤ (k : ℝ) := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
        nlinarith only [hk1, Real.mul_self_sqrt hk_pos.le, Real.sqrt_nonneg (k : ℝ)]
      have hcrk_inv : WindowParamsQ31.c_rk d ≤ 1 / (d : ℝ) := by
        unfold WindowParamsQ31.c_rk; exact div_le_div_of_nonneg_left zero_le_one hd_pos (by linarith)
      have h4 : A ≤ (1 / (d : ℝ)) * Real.log (Real.exp 1 + (TorusModel.V d l : ℝ)) :=
        mul_le_mul hcrk_inv hZV_le_log (CycleWindowQ14.Z_fn_pos (Nat.cast_nonneg _)).le (by positivity)
      linarith only [hrt, hkA, h4]
    calc (K_bd : ℝ) * (S_bd : ℝ) * Real.sqrt (k : ℝ)
        ≤ ((1 / 12 : ℝ) * Real.log (Real.exp 1 + (TorusModel.V d l : ℝ))) *
            ((d : ℝ) * Real.log (Real.exp 1 + (TorusModel.V d l : ℝ))) *
            ((1 / (d : ℝ)) * Real.log (Real.exp 1 + (TorusModel.V d l : ℝ))) :=
          mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 hsqrtk_pos.le (by positivity)
      _ = (1 / 12 : ℝ) * (Real.log (Real.exp 1 + (TorusModel.V d l : ℝ))) ^ 3 := by field_simp [hd_pos.ne']
      _ ≤ (Real.log (Real.exp 1 + (TorusModel.V d l : ℝ))) ^ 3 := by
          have : 0 ≤ (Real.log (Real.exp 1 + (TorusModel.V d l : ℝ))) ^ 3 := by positivity
          linarith only [this]
  have hlog_V : 4 * (d : ℝ) ^ 2 * (Real.log (Real.exp 1 + (TorusModel.V d l : ℝ))) ^ 2 ≤ (TorusModel.V d l : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : 4 * (d : ℝ) ^ 2 ≤ 64 * (d : ℝ) ^ 3 := by nlinarith only [hd3]
    have h2 : (Real.log (Real.exp 1 + (TorusModel.V d l : ℝ))) ^ 2 ≤ (Real.log (Real.exp 1 + (TorusModel.V d l : ℝ))) ^ 3 := by
      have : 1 ≤ (Real.log (Real.exp 1 + (TorusModel.V d l : ℝ))) ^ 2 := by nlinarith only [hlogV_ge1]
      nlinarith only [hlogV_ge1, this]
    have h3 : ((l + 3 : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤ (TorusModel.V d l : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hLr_le_V (by norm_num)
    have h4 := mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
    linarith only [h4, hN2_bd, h3]
  -- Bound the second term `S_bd / √(V * (u_q^K_bd / K_bd!)) ≤ 1 / √k`:
  have hll_pos : 0 < Real.log (Real.log (Real.exp (Real.exp 1) + (TorusModel.V d l : ℝ))) := by
    have hin : Real.exp 1 ≤ Real.log (Real.exp (Real.exp 1) + (TorusModel.V d l : ℝ)) := by
      calc Real.exp 1 = Real.log (Real.exp (Real.exp 1)) := (Real.log_exp _).symm
        _ ≤ _ := Real.log_le_log (Real.exp_pos _) (by linarith)
    have h1 : 1 ≤ Real.log (Real.log (Real.exp (Real.exp 1) + (TorusModel.V d l : ℝ))) := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ _ := Real.log_le_log (Real.exp_pos 1) hin
    linarith
  have hlog_Ku : Real.log ((K_bd : ℝ) / u_q) ≤ 3 * Real.log (Real.log (Real.exp (Real.exp 1) + (TorusModel.V d l : ℝ))) := by
    have h1 : Real.log ((K_bd : ℝ) / u_q) ≤ Real.log ((Real.log (Real.exp 1 + (TorusModel.V d l : ℝ))) ^ 3) :=
      Real.log_le_log (by positivity) hS_log
    rw [Real.log_pow, Nat.cast_ofNat] at h1
    have h2 : Real.log (Real.exp 1 + (TorusModel.V d l : ℝ)) ≤ Real.log (Real.exp (Real.exp 1) + (TorusModel.V d l : ℝ)) :=
      Real.log_le_log (by positivity) (by linarith [Real.exp_lt_exp.mpr (by linarith [Real.exp_one_gt_d9] : (1 : ℝ) < Real.exp 1)])
    have h3 : Real.log (Real.log (Real.exp 1 + (TorusModel.V d l : ℝ))) ≤
        Real.log (Real.log (Real.exp (Real.exp 1) + (TorusModel.V d l : ℝ))) := Real.log_le_log (by linarith) h2
    linarith
  have hratio_le : (K_bd.factorial : ℝ) / u_q ^ K_bd ≤ 2 * (TorusModel.V d l : ℝ) ^ (1 / 4 : ℝ) := by
    have hfac : (K_bd.factorial : ℝ) ≤ (K_bd : ℝ) ^ K_bd := by exact_mod_cast Nat.factorial_le_pow K_bd
    have h1 : (K_bd.factorial : ℝ) / u_q ^ K_bd ≤ ((K_bd : ℝ) / u_q) ^ K_bd := by
      rw [div_pow]; exact div_le_div_of_nonneg_right hfac (pow_nonneg hu_pos.le K_bd)
    have h2 : ((K_bd : ℝ) / u_q) ^ K_bd = Real.exp ((K_bd : ℝ) * Real.log ((K_bd : ℝ) / u_q)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity), mul_comm]
    have h3 : (K_bd : ℝ) * Real.log ((K_bd : ℝ) / u_q) ≤ (1 / 4 : ℝ) * Real.log (Real.exp 1 + (TorusModel.V d l : ℝ)) := by
      have hlog_nn : 0 ≤ Real.log ((K_bd : ℝ) / u_q) := by
        refine Real.log_nonneg ?_
        rw [one_le_div hu_pos]
        have hK1r : (1 : ℝ) ≤ (K_bd : ℝ) := by exact_mod_cast hK_ge1
        exact hu_le1.trans hK1r
      calc (K_bd : ℝ) * Real.log ((K_bd : ℝ) / u_q)
          ≤ ((1 / 12 : ℝ) * CycleWindowQ14.Z_fn (TorusModel.V d l : ℝ)) *
              (3 * Real.log (Real.log (Real.exp (Real.exp 1) + (TorusModel.V d l : ℝ)))) :=
            mul_le_mul hK_le_Z hlog_Ku hlog_nn (mul_nonneg (by norm_num) (CycleWindowQ14.Z_fn_pos (Nat.cast_nonneg _)).le)
        _ = (1 / 4 : ℝ) * Real.log (Real.exp 1 + (TorusModel.V d l : ℝ)) := by
            unfold CycleWindowQ14.Z_fn; field_simp [hll_pos.ne']; norm_num
    have h4 : (Real.exp 1 + (TorusModel.V d l : ℝ)) ^ (1 / 4 : ℝ) ≤ 2 * (TorusModel.V d l : ℝ) ^ (1 / 4 : ℝ) := by
      have heV : Real.exp 1 + (TorusModel.V d l : ℝ) ≤ 2 * (TorusModel.V d l : ℝ) := by
        have : Real.exp 1 ≤ Real.exp (Real.exp 1) := Real.exp_le_exp.mpr (by linarith [Real.exp_one_gt_d9])
        linarith
      calc (Real.exp 1 + (TorusModel.V d l : ℝ)) ^ (1 / 4 : ℝ)
          ≤ (2 * (TorusModel.V d l : ℝ)) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) heV (by norm_num)
        _ = (2 : ℝ) ^ (1 / 4 : ℝ) * (TorusModel.V d l : ℝ) ^ (1 / 4 : ℝ) := Real.mul_rpow (by norm_num) hV_pos.le
        _ ≤ 2 * (TorusModel.V d l : ℝ) ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans_eq (Real.rpow_one 2))
              (Real.rpow_nonneg hV_pos.le _)
    calc (K_bd.factorial : ℝ) / u_q ^ K_bd
        ≤ Real.exp ((K_bd : ℝ) * Real.log ((K_bd : ℝ) / u_q)) := h1.trans_eq h2
      _ ≤ Real.exp ((1 / 4 : ℝ) * Real.log (Real.exp 1 + (TorusModel.V d l : ℝ))) := Real.exp_le_exp.mpr h3
      _ = (Real.exp 1 + (TorusModel.V d l : ℝ)) ^ (1 / 4 : ℝ) := by rw [Real.rpow_def_of_pos (by positivity), mul_comm]
      _ ≤ 2 * (TorusModel.V d l : ℝ) ^ (1 / 4 : ℝ) := h4
  have hden_lb : (1 / 2 : ℝ) * (TorusModel.V d l : ℝ) ^ (3 / 4 : ℝ) ≤
      (TorusModel.V d l : ℝ) * (u_q ^ K_bd / (K_bd.factorial : ℝ)) := by
    have hKfac_pos : (0 : ℝ) < (K_bd.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos K_bd)
    have hinv : 1 / (2 * (TorusModel.V d l : ℝ) ^ (1 / 4 : ℝ)) ≤ u_q ^ K_bd / (K_bd.factorial : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hKfac_pos, one_mul]
      rw [div_le_iff₀ (pow_pos hu_pos K_bd)] at hratio_le
      linarith
    calc (1 / 2 : ℝ) * (TorusModel.V d l : ℝ) ^ (3 / 4 : ℝ)
        = (TorusModel.V d l : ℝ) * (1 / (2 * (TorusModel.V d l : ℝ) ^ (1 / 4 : ℝ))) := by
          have hpow : (TorusModel.V d l : ℝ) ^ (3 / 4 : ℝ) * (TorusModel.V d l : ℝ) ^ (1 / 4 : ℝ) = (TorusModel.V d l : ℝ) := by
            rw [← Real.rpow_add hV_pos]; norm_num
          rw [mul_one_div, eq_div_iff (by positivity : 2 * (TorusModel.V d l : ℝ) ^ (1 / 4 : ℝ) ≠ 0)]
          linarith
      _ ≤ (TorusModel.V d l : ℝ) * (u_q ^ K_bd / (K_bd.factorial : ℝ)) := mul_le_mul_of_nonneg_left hinv hV_pos.le
  have hterm2 : (S_bd : ℝ) / Real.sqrt ((TorusModel.V d l : ℝ) * (u_q ^ K_bd / (K_bd.factorial : ℝ))) ≤ 1 / Real.sqrt (k : ℝ) :=
    q25_u_q_tail_le hd hl6 hr4 hk16 hZV_le_log hlogV_ge1 hrk_Z hlog_V hden_lb
  refine hq25.trans ?_
  rw [hterm1]
  have : 2 / Real.sqrt (k : ℝ) + 1 / Real.sqrt (k : ℝ) = 3 / Real.sqrt (k : ℝ) := by ring
  linarith

/-- Exact shift identity for `W_H_push` on `Fin.append f₂ f₁`: the `f₁`-part of `W_H_push (append f₂ f₁)`
    coincides identically with `W_H_push f₁`! -/
lemma W_H_push_append_diff_le {d l : ℕ} {β : ℝ} (hβ : 0 < β) (n₂ n₁ : ℕ)
    (f₂ : Fin n₂ → TorusModel.E d l) (f₁ : Fin n₁ → TorusModel.E d l)
    (A B : Finset (TorusModel.X d l)) :
    |(∑ x ∈ A, ∑ y ∈ B, W_H_push d l β (n₂ + n₁) (Fin.append f₂ f₁) x y) -
      (∑ x ∈ A, ∑ y ∈ B, W_H_push d l β n₁ f₁ x y)| ≤
      (n₂ : ℝ) / (β * (d : ℝ) * (TorusModel.V d l : ℝ)) := by
  have hrun_right : ∀ i : Fin n₁,
      runL d l (n₂ + n₁) (Fin.append f₂ f₁) (n₂ + i.val) = runL d l n₁ f₁ i.val * endpL d l n₂ f₂ := fun i => by
    unfold endpL runL
    rw [List.range_add, List.map_append, List.reverse_append, List.prod_append]
    congr 1
    · congr 1; rw [List.map_map]; congr 1
      refine List.map_congr_left fun r hr => ?_
      have hr_lt : r < n₁ := lt_trans (List.mem_range.mp hr) i.isLt
      have hr_tot : n₂ + r < n₂ + n₁ := by omega
      simp only [Function.comp_apply, hr_lt, hr_tot, ↓reduceDIte]
      have heq : (⟨n₂ + r, hr_tot⟩ : Fin (n₂ + n₁)) = Fin.natAdd n₂ ⟨r, hr_lt⟩ := by ext; rfl
      rw [heq, Fin.append_right]
    · congr 1; congr 1
      refine List.map_congr_left fun r hr => ?_
      have hr_lt : r < n₂ := List.mem_range.mp hr
      have hr_tot : r < n₂ + n₁ := by omega
      simp only [hr_lt, hr_tot, ↓reduceDIte]
      have heq : (⟨r, hr_tot⟩ : Fin (n₂ + n₁)) = Fin.castAdd n₁ ⟨r, hr_lt⟩ := by ext; rfl
      rw [heq, Fin.append_left]
  -- Rewrite both sums via `sum_W_H_raw_eq` on `A.image σ⁻¹`, `B.image σ⁻¹`:
  have hpush_sum : ∀ (m : ℕ) (f : Fin m → TorusModel.E d l),
      ∑ x ∈ A, ∑ y ∈ B, W_H_push d l β m f x y =
        (∑ j : Fin m,
          if (endpL d l m f * (runL d l m f j.val)⁻¹) (f j).1 ∈ A ∧
             (endpL d l m f * (runL d l m f j.val)⁻¹) (TorusModel.step d l (f j) (f j).1) ∈ B
          then (1 : ℝ) else 0) / (β * (d : ℝ) * (TorusModel.V d l : ℝ)) := fun m f => by
    unfold W_H_push
    set g := endpL d l m f
    have h1 : ∑ x ∈ A, ∑ y ∈ B, W_H_raw d l β m f (g⁻¹ x) (g⁻¹ y) =
        ∑ x' ∈ A.image (fun x => g⁻¹ x),
        ∑ y' ∈ B.image (fun y => g⁻¹ y), W_H_raw d l β m f x' y' := by
      rw [Finset.sum_image (fun _ _ _ _ h => g⁻¹.injective h)]
      refine Finset.sum_congr rfl fun x _ => (Finset.sum_image (fun _ _ _ _ h => g⁻¹.injective h)).symm
    rw [h1, sum_W_H_raw_eq]
    congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    have hmem : ∀ (S : Finset (TorusModel.X d l)) (z : TorusModel.X d l),
        z ∈ S.image (fun x => g⁻¹ x) ↔ g z ∈ S := fun S z => by
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨w, hw, rfl⟩; simpa using hw
      · intro h; exact ⟨g z, h, by simp⟩
    simp only [hmem, Equiv.Perm.mul_apply]; rfl
  rw [hpush_sum, hpush_sum, ← sub_div]
  -- Split `Fin (n₂ + n₁)` into `Fin.castAdd n₁` (left, `n₂` terms) and `Fin.natAdd n₂` (right, matches `f₁` identically!):
  have hsplit : (∑ j : Fin (n₂ + n₁),
        if (endpL d l (n₂ + n₁) (Fin.append f₂ f₁) * (runL d l (n₂ + n₁) (Fin.append f₂ f₁) j.val)⁻¹) (Fin.append f₂ f₁ j).1 ∈ A ∧
           (endpL d l (n₂ + n₁) (Fin.append f₂ f₁) * (runL d l (n₂ + n₁) (Fin.append f₂ f₁) j.val)⁻¹)
             (TorusModel.step d l (Fin.append f₂ f₁ j) (Fin.append f₂ f₁ j).1) ∈ B
        then (1 : ℝ) else 0) =
      (∑ i : Fin n₂,
        if (endpL d l (n₂ + n₁) (Fin.append f₂ f₁) * (runL d l (n₂ + n₁) (Fin.append f₂ f₁) i.val)⁻¹) (f₂ i).1 ∈ A ∧
           (endpL d l (n₂ + n₁) (Fin.append f₂ f₁) * (runL d l (n₂ + n₁) (Fin.append f₂ f₁) i.val)⁻¹)
             (TorusModel.step d l (f₂ i) (f₂ i).1) ∈ B
        then (1 : ℝ) else 0) +
      (∑ i : Fin n₁,
        if (endpL d l n₁ f₁ * (runL d l n₁ f₁ i.val)⁻¹) (f₁ i).1 ∈ A ∧
           (endpL d l n₁ f₁ * (runL d l n₁ f₁ i.val)⁻¹) (TorusModel.step d l (f₁ i) (f₁ i).1) ∈ B
        then (1 : ℝ) else 0) := by
    rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => by simp only [Fin.val_castAdd, Fin.append_left]
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Fin.val_natAdd, Fin.append_right, endpL_append, hrun_right i]
      have hcancel : endpL d l n₁ f₁ * endpL d l n₂ f₂ * (runL d l n₁ f₁ i.val * endpL d l n₂ f₂)⁻¹ =
          endpL d l n₁ f₁ * (runL d l n₁ f₁ i.val)⁻¹ := by
        rw [mul_inv_rev, mul_assoc, ← mul_assoc (endpL d l n₂ f₂), mul_inv_cancel, one_mul]
      rw [hcancel]
  rw [hsplit, add_sub_cancel_right, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ β * (d : ℝ) * (TorusModel.V d l : ℝ))]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)]
  calc _ ≤ ∑ _i : Fin n₂, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
    _ = (n₂ : ℝ) := by simp

/-- Exponential upper bound `|(arcDevH)^2| ≤ 100000 * 2^n`. -/
lemma arcDevH_sq_poly {d l : ℕ} (hd : 1 ≤ d) {β η lam mix : ℝ}
    (hβ : 1 ≤ β) (hη_lo : 1 / 8 ≤ η) (hlam : |lam| ≤ 1) (hmix : |mix| ≤ 1)
    (n : ℕ) (f : Fin n → TorusModel.E d l) :
    |(arcDevH d l β η lam mix n f) ^ 2| ≤ 100000 * (2 : ℝ) ^ n := by
  rw [abs_of_nonneg (sq_nonneg _), arcDevH_eq_arcDevMat]
  have hnn : 0 ≤ arcDevMat d l (endpL d l n f) (W_H_raw d l β n f) η (2 * mix) lam :=
    Real.sSup_nonneg fun _ ⟨_, _, _, _, _, _, hv⟩ => hv ▸ abs_nonneg _
  have hle : arcDevMat d l (endpL d l n f) (W_H_raw d l β n f) η (2 * mix) lam ≤ 73 * ((n : ℝ) + 2) := by
    have hcap_n : ∀ x, ∑ y : TorusModel.X d l, W_H_raw d l β n f x y ≤ ((n : ℝ) + 2) / (TorusModel.V d l : ℝ) := fun x => by
      unfold W_H_raw
      rw [← Finset.mul_sum, Finset.sum_comm]
      have h1 : ∑ j : Fin n, ∑ y : TorusModel.X d l,
          (if (runL d l n f j.val)⁻¹ (f j).1 = x ∧ (runL d l n f j.val)⁻¹ (TorusModel.step d l (f j) (f j).1) = y then (1 : ℝ) else 0) ≤ (n : ℝ) := by
        calc _ ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
              by_cases hx : (runL d l n f j.val)⁻¹ (f j).1 = x
              · simp only [hx, true_and, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, le_rfl]
              · simp only [hx, false_and, ↓reduceIte, Finset.sum_const_zero, zero_le_one]
          _ = (n : ℝ) := by simp
      have hd1r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hβd : (1 : ℝ) ≤ β * (d : ℝ) := by nlinarith
      have hV_pos : (0 : ℝ) < (TorusModel.V d l : ℝ) := by unfold TorusModel.V; positivity
      calc (1 / (β * (d : ℝ) * (TorusModel.V d l : ℝ))) * _
          ≤ (1 / (β * (d : ℝ) * (TorusModel.V d l : ℝ))) * (n : ℝ) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (n : ℝ) / ((β * (d : ℝ)) * (TorusModel.V d l : ℝ)) := by ring
        _ ≤ ((n : ℝ) + 2) / (1 * (TorusModel.V d l : ℝ)) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
            have hle1 : (n : ℝ) ≤ (n : ℝ) + 2 := by linarith
            have hle2 : (TorusModel.V d l : ℝ) ≤ β * (d : ℝ) * (TorusModel.V d l : ℝ) := by nlinarith
            exact mul_le_mul hle1 hle2 hV_pos.le (by positivity)
        _ = ((n : ℝ) + 2) / (TorusModel.V d l : ℝ) := by rw [one_mul]
    exact arcDevMat_le_of_cap _ _ (by positivity) hη_lo
      (by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith [Nat.cast_nonneg (α := ℝ) n])
      (by linarith [Nat.cast_nonneg (α := ℝ) n])
      (fun _ _ => by unfold W_H_raw; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)) hcap_n
  have hsq := pow_le_pow_left₀ hnn hle 2
  have hn2 : ((n : ℝ) + 2) ^ 2 ≤ 16 * (2 : ℝ) ^ n := by
    clear hsq hle hnn f
    induction n with
    | zero => norm_num
    | succ m ih =>
      by_cases hm : m ≤ 3
      · interval_cases m <;> norm_num
      · push_cast
        have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 4 ≤ m)
        have h2m : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := pow_succ' 2 m
        rw [h2m]; nlinarith only [ih, hm4]
  calc _ ≤ (73 * ((n : ℝ) + 2)) ^ 2 := hsq
    _ = 5329 * ((n : ℝ) + 2) ^ 2 := by ring
    _ ≤ 5329 * (16 * (2 : ℝ) ^ n) := mul_le_mul_of_nonneg_left hn2 (by norm_num)
    _ ≤ 100000 * (2 : ℝ) ^ n := by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n]

/-- Pointwise truncation bound for `arcDevH (Fin.append f₁ f₂)` into `arcDevMat (W_H_trunc f₁)`, `n₂/(β d V)`, and `hopTailMass f₁`. -/
lemma arcDevH_append_sq_le {d l K_cap : ℕ} {β η lam mix : ℝ} (hβ : 0 < β)
    (n₁ n₂ : ℕ) (f₁ : Fin n₁ → TorusModel.E d l) (f₂ : Fin n₂ → TorusModel.E d l) :
    (arcDevH d l β η lam mix (n₁ + n₂) (Fin.append f₁ f₂)) ^ 2 ≤
      3 * (arcDevMat d l (endpL d l n₂ f₂ * endpL d l n₁ f₁) (W_H_trunc d l β K_cap n₁ f₁) η (2 * mix) lam) ^ 2 +
      3 * ((n₂ : ℝ) / (β * (d : ℝ) * (TorusModel.V d l : ℝ))) ^ 2 +
      3 * (hopTailMass d l β K_cap n₁ f₁) ^ 2 := by
  rw [arcDevH_eq_arcDevMat, endpL_append]
  set σ_tot := endpL d l n₂ f₂ * endpL d l n₁ f₁
  have hlin : arcDevMat d l σ_tot (W_H_raw d l β (n₁ + n₂) (Fin.append f₁ f₂)) η (2 * mix) lam ≤
      arcDevMat d l σ_tot (W_H_trunc d l β K_cap n₁ f₁) η (2 * mix) lam +
      (n₂ : ℝ) / (β * (d : ℝ) * (TorusModel.V d l : ℝ)) +
      hopTailMass d l β K_cap n₁ f₁ := by
    have hM_nn : 0 ≤ arcDevMat d l σ_tot (W_H_trunc d l β K_cap n₁ f₁) η (2 * mix) lam :=
      Real.sSup_nonneg fun _ ⟨_, _, _, _, _, _, hv⟩ => hv ▸ abs_nonneg _
    have hT_nn : 0 ≤ hopTailMass d l β K_cap n₁ f₁ := by
      unfold hopTailMass; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
    refine Real.sSup_le ?_ (by positivity)
    rintro v ⟨x, y, m₁, m₂, hm₁, hm₂, rfl⟩
    set A := arcP d l σ_tot x m₁; set B := arcP d l σ_tot y m₂
    have h1 : |(∑ a ∈ A, ∑ b ∈ B, W_H_raw d l β (n₁ + n₂) (Fin.append f₁ f₂) a b) -
        (∑ a ∈ A, ∑ b ∈ B, W_H_raw d l β n₁ f₁ a b)| ≤ (n₂ : ℝ) / (β * (d : ℝ) * (TorusModel.V d l : ℝ)) := by
      rw [sum_W_H_raw_eq, sum_W_H_raw_eq, ← sub_div, Fin.sum_univ_add]
      have hleft_eq : ∑ i : Fin n₁,
            (if (runL d l (n₁ + n₂) (Fin.append f₁ f₂) (Fin.castAdd n₂ i).val)⁻¹ (Fin.append f₁ f₂ (Fin.castAdd n₂ i)).1 ∈ A ∧
                (runL d l (n₁ + n₂) (Fin.append f₁ f₂) (Fin.castAdd n₂ i).val)⁻¹
                  (TorusModel.step d l (Fin.append f₁ f₂ (Fin.castAdd n₂ i)) (Fin.append f₁ f₂ (Fin.castAdd n₂ i)).1) ∈ B
             then (1 : ℝ) else 0) =
          ∑ i : Fin n₁,
            (if (runL d l n₁ f₁ i.val)⁻¹ (f₁ i).1 ∈ A ∧
                (runL d l n₁ f₁ i.val)⁻¹ (TorusModel.step d l (f₁ i) (f₁ i).1) ∈ B then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun i _ => by simp [Fin.append_left, runL_append_left d l n₁ n₂ f₁ f₂ i.isLt.le]
      rw [hleft_eq, add_sub_cancel_left, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ β * (d : ℝ) * (TorusModel.V d l : ℝ))]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)]
      calc _ ≤ ∑ _j : Fin n₂, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
        _ = (n₂ : ℝ) := by simp
    have h2 := sum_sub_W_H_trunc_le hβ K_cap n₁ f₁ A B
    have hle_sup : devMat_val d l (W_H_trunc d l β K_cap n₁ f₁) η (2 * mix) lam A B ≤
        arcDevMat d l σ_tot (W_H_trunc d l β K_cap n₁ f₁) η (2 * mix) lam := by
      have hfin : {v : ℝ | ∃ x y : TorusModel.X d l, ∃ m₁ m₂ : ℕ,
          m₁ ≤ TorusModel.len d l σ_tot x ∧ m₂ ≤ TorusModel.len d l σ_tot y ∧
          v = devMat_val d l (W_H_trunc d l β K_cap n₁ f₁) η (2 * mix) lam (arcP d l σ_tot x m₁) (arcP d l σ_tot y m₂)}.Finite := by
        refine Set.Finite.subset ((Set.toFinite (Set.univ : Set ((TorusModel.X d l × TorusModel.X d l) ×
            (Fin (TorusModel.V d l + 1) × Fin (TorusModel.V d l + 1))))).image
            (fun p => devMat_val d l (W_H_trunc d l β K_cap n₁ f₁) η (2 * mix) lam
              (arcP d l σ_tot p.1.1 p.2.1.val) (arcP d l σ_tot p.1.2 p.2.2.val))) ?_
        rintro _ ⟨x', y', a₁, a₂, ha₁, ha₂, rfl⟩
        exact ⟨((x', y'), (⟨a₁, Nat.lt_succ_of_le (ha₁.trans (PoissonBridgeLaw.len_le_V d l σ_tot x'))⟩,
          ⟨a₂, Nat.lt_succ_of_le (ha₂.trans (PoissonBridgeLaw.len_le_V d l σ_tot y'))⟩)), Set.mem_univ _, rfl⟩
      exact le_csSup hfin.bddAbove ⟨x, y, m₁, m₂, hm₁, hm₂, rfl⟩
    unfold devMat_val at hle_sup ⊢
    set s_full := ∑ a ∈ A, ∑ b ∈ B, W_H_raw d l β (n₁ + n₂) (Fin.append f₁ f₂) a b
    set s_raw := ∑ a ∈ A, ∑ b ∈ B, W_H_raw d l β n₁ f₁ a b
    set s_tr := ∑ a ∈ A, ∑ b ∈ B, W_H_trunc d l β K_cap n₁ f₁ a b
    set tgt := lam / η ^ 2 * (A.card : ℝ) * (B.card : ℝ) / (TorusModel.V d l : ℝ) ^ 2 +
      2 * mix * (((A ∩ B).card : ℝ) / (TorusModel.V d l : ℝ) / η)
    have htri : |s_full - lam / η ^ 2 * (A.card : ℝ) * (B.card : ℝ) / (TorusModel.V d l : ℝ) ^ 2 -
          2 * mix * (((A ∩ B).card : ℝ) / (TorusModel.V d l : ℝ) / η)| ≤
        |s_tr - lam / η ^ 2 * (A.card : ℝ) * (B.card : ℝ) / (TorusModel.V d l : ℝ) ^ 2 -
          2 * mix * (((A ∩ B).card : ℝ) / (TorusModel.V d l : ℝ) / η)| + |s_full - s_raw| + |s_raw - s_tr| := by
      have ht1 := abs_add_le (s_tr - tgt) ((s_full - s_raw) + (s_raw - s_tr))
      have ht2 := abs_add_le (s_full - s_raw) (s_raw - s_tr)
      have heq1 : s_tr - tgt + (s_full - s_raw + (s_raw - s_tr)) = s_full - tgt := by ring
      have heq2 : s_full - lam / η ^ 2 * (A.card : ℝ) * (B.card : ℝ) / (TorusModel.V d l : ℝ) ^ 2 -
          2 * mix * (((A ∩ B).card : ℝ) / (TorusModel.V d l : ℝ) / η) = s_full - tgt := by dsimp only [tgt]; ring
      have heq3 : s_tr - lam / η ^ 2 * (A.card : ℝ) * (B.card : ℝ) / (TorusModel.V d l : ℝ) ^ 2 -
          2 * mix * (((A ∩ B).card : ℝ) / (TorusModel.V d l : ℝ) / η) = s_tr - tgt := by dsimp only [tgt]; ring
      rw [heq2, heq3, ← heq1]; linarith
    linarith
  have hnn0 : 0 ≤ arcDevMat d l σ_tot (W_H_raw d l β (n₁ + n₂) (Fin.append f₁ f₂)) η (2 * mix) lam :=
    Real.sSup_nonneg fun _ ⟨_, _, _, _, _, _, hv⟩ => hv ▸ abs_nonneg _
  have hsq := pow_le_pow_left₀ hnn0 hlin 2
  nlinarith [sq_nonneg (arcDevMat d l σ_tot (W_H_trunc d l β K_cap n₁ f₁) η (2 * mix) lam - (n₂ : ℝ) / (β * (d : ℝ) * (TorusModel.V d l : ℝ))),
    sq_nonneg (arcDevMat d l σ_tot (W_H_trunc d l β K_cap n₁ f₁) η (2 * mix) lam - hopTailMass d l β K_cap n₁ f₁),
    sq_nonneg ((n₂ : ℝ) / (β * (d : ℝ) * (TorusModel.V d l : ℝ)) - hopTailMass d l β K_cap n₁ f₁)]

/-- Rewiring bound on `TorusModel.avg d l (u_q_param d l)` for fixed `(n₁, f₁)` via Q25 at `u_q` + `conj_cut_invariants`. -/
lemma avg_u_q_arcDevMat_trunc_le {d l K_cap : ℕ} (hd : 3 ≤ d) (hK : 2 ≤ K_cap)
    {β M C_p c_lam_lo η lam mix : ℝ}
    (hβ : 1 ≤ β) (hη_lo : 1 / 8 ≤ η) (hη_hi : η ≤ 1) (hlam : |lam| ≤ 1) (hmix : |mix| ≤ 1)
    (hSpec : WindowParamsQ31.WindowParamsSpec d l hd β M C_p c_lam_lo)
    (hQ25_u : ∀ (F : Equiv.Perm (TorusModel.X d l) → ℝ), (∀ σ, |F σ| ≤ 1) →
        |(1 / (TorusModel.V d l : ℝ)) * ∑ z : TorusModel.X d l,
            BoxReconnectQ25.boxInjAvg d l (WindowParamsQ31.r_param d l) (WindowParamsQ31.k_param d l) (fun t =>
              (1 / ((WindowParamsQ31.k_param d l).factorial : ℝ)) *
                ∑ τ : Equiv.Perm (Fin (WindowParamsQ31.k_param d l)),
                  TorusModel.avg d l (u_q_param d l) (fun σ =>
                    F (σ * BoxReconnectQ25.liftPerm (BoxReconnectQ25.shiftedCut t z)
                      (BoxReconnectQ25.shiftedCut_injective t z) τ))) -
          TorusModel.avg d l (u_q_param d l) F| ≤ 3 / Real.sqrt (WindowParamsQ31.k_param d l : ℝ))
    (n₁ : ℕ) (f₁ : Fin n₁ → TorusModel.E d l) :
    let r := WindowParamsQ31.r_param d l
    let k := WindowParamsQ31.k_param d l
    TorusModel.avg d l (u_q_param d l) (fun σ_tail =>
      (arcDevMat d l (σ_tail * endpL d l n₁ f₁) (W_H_trunc d l β K_cap n₁ f₁) η (2 * mix) lam) ^ 2) ≤
    16000 * (K_cap : ℝ) ^ 2 / Real.sqrt (k : ℝ) +
    (10 ^ 10 : ℝ) * (K_cap : ℝ) ^ 2 *
      ((1 / (TorusModel.V d l : ℝ)) * ∑ z : TorusModel.X d l,
        BoxReconnectQ25.boxInjAvg d l r k (fun t =>
          TorusModel.avg d l (u_q_param d l) (fun σ_tail =>
            ((Nat.clog 2 (k + 1) : ℝ) ^ 4) *
              (∑ j : Fin k, CutSegmentQ26.segWeight (endpL d l n₁ f₁ * σ_tail) (BoxReconnectQ25.shiftedCut t z)
                (BoxReconnectQ25.shiftedCut_injective t z) j ^ 2 + 1 / (k : ℝ)) +
            CutSegmentQ26.maxUncut (endpL d l n₁ f₁ * σ_tail) (BoxReconnectQ25.shiftedCut t z) +
            (2 * |CutSegmentQ26.cutMass (endpL d l n₁ f₁ * σ_tail) (BoxReconnectQ25.shiftedCut t z)
                (BoxReconnectQ25.shiftedCut_injective t z) - LocalRateAndBoxQ3.eta_L d l β| +
             2 * (LocalRateAndBoxQ3.eta_L d l β - η) ^ 2) +
            (W_same_cut (endpL d l n₁ f₁ * σ_tail) (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z)
              (fun x y => W_H_trunc d l β K_cap n₁ f₁ ((endpL d l n₁ f₁)⁻¹ x) ((endpL d l n₁ f₁)⁻¹ y)) - 2 * mix) ^ 2 +
            (W_diff_cut (endpL d l n₁ f₁ * σ_tail) (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z)
              (fun x y => W_H_trunc d l β K_cap n₁ f₁ ((endpL d l n₁ f₁)⁻¹ x) ((endpL d l n₁ f₁)⁻¹ y)) - lam) ^ 2))) := by
  intro r k
  have hd1 : 1 ≤ d := by omega
  have hV_pos : (0 : ℝ) < (TorusModel.V d l : ℝ) := by unfold TorusModel.V; positivity
  have hcardV : Fintype.card (TorusModel.X d l) = TorusModel.V d l := by
    simp [TorusModel.X, TorusModel.V, ZMod.card]
  have hK1 : (1 : ℝ) ≤ (K_cap : ℝ) := by exact_mod_cast (show 1 ≤ K_cap by omega)
  have hK2 : (2 : ℝ) ≤ (K_cap : ℝ) := by exact_mod_cast hK
  have hws_K : |2 * mix| ≤ (K_cap : ℝ) := by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith
  have hwd_K : |lam| ≤ (K_cap : ℝ) := by linarith
  have hsqrtk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by have := hSpec.hk_ge16; omega))
  set u_q : ℝ := u_q_param d l
  have hu_pos : 0 < u_q := u_q_param_pos hd
  set σ₁ := endpL d l n₁ f₁
  set W₁ := W_H_trunc d l β K_cap n₁ f₁
  have hW1_nn := W_H_trunc_nonneg d l (by linarith : 0 ≤ β) K_cap n₁ f₁
  have hW1_row := W_H_trunc_row_le hd1 hβ K_cap n₁ f₁
  have hW1_col := W_H_trunc_col_le hd1 hβ K_cap n₁ f₁
  set M_K : ℝ := 5329 * (K_cap : ℝ) ^ 2
  have hMK_pos : 0 < M_K := by positivity
  have hcap : ∀ σ_tail, |(arcDevMat d l (σ_tail * σ₁) W₁ η (2 * mix) lam) ^ 2 / M_K| ≤ 1 := fun σ_tail => by
    have hnn : 0 ≤ arcDevMat d l (σ_tail * σ₁) W₁ η (2 * mix) lam :=
      Real.sSup_nonneg fun _ ⟨_, _, _, _, _, _, hv⟩ => hv ▸ abs_nonneg _
    have hle := arcDevMat_le_of_cap (σ_tail * σ₁) W₁ (Nat.cast_nonneg _) hη_lo hws_K hwd_K hW1_nn hW1_row
    rw [abs_of_nonneg (by positivity), div_le_one hMK_pos]
    have hsq := pow_le_pow_left₀ hnn hle 2
    dsimp only [M_K]; nlinarith
  have hQ := hQ25_u (fun σ_tail => (arcDevMat d l (σ_tail * σ₁) W₁ η (2 * mix) lam) ^ 2 / M_K) hcap
  have hstep1 : TorusModel.avg d l u_q (fun σ_tail => (arcDevMat d l (σ_tail * σ₁) W₁ η (2 * mix) lam) ^ 2) ≤
      16000 * (K_cap : ℝ) ^ 2 / Real.sqrt (k : ℝ) +
      (1 / (TorusModel.V d l : ℝ)) * ∑ z : TorusModel.X d l,
        BoxReconnectQ25.boxInjAvg d l r k (fun t =>
          TorusModel.avg d l u_q (fun σ_tail =>
            unifK k (fun τ =>
              (arcDevMat d l ((σ_tail * σ₁) * BoxReconnectQ25.liftPerm
                (fun i => σ₁⁻¹ (BoxReconnectQ25.shiftedCut t z i))
                (σ₁⁻¹.injective.comp (BoxReconnectQ25.shiftedCut_injective t z)) τ) W₁ η (2 * mix) lam) ^ 2))) := by
    have h1 : TorusModel.avg d l u_q (fun σ_tail => (arcDevMat d l (σ_tail * σ₁) W₁ η (2 * mix) lam) ^ 2 / M_K) ≤
        3 / Real.sqrt (k : ℝ) +
        (1 / (TorusModel.V d l : ℝ)) * ∑ z : TorusModel.X d l,
          BoxReconnectQ25.boxInjAvg d l r k (fun t =>
            (1 / (k.factorial : ℝ)) * ∑ τ : Equiv.Perm (Fin k),
              TorusModel.avg d l u_q (fun σ_tail =>
                (arcDevMat d l ((σ_tail * BoxReconnectQ25.liftPerm (BoxReconnectQ25.shiftedCut t z)
                  (BoxReconnectQ25.shiftedCut_injective t z) τ) * σ₁) W₁ η (2 * mix) lam) ^ 2 / M_K)) := by
      linarith [(abs_le.mp hQ).1]
    have hmul := mul_le_mul_of_nonneg_left h1 hMK_pos.le
    have hL : M_K * TorusModel.avg d l u_q (fun σ_tail => (arcDevMat d l (σ_tail * σ₁) W₁ η (2 * mix) lam) ^ 2 / M_K) =
        TorusModel.avg d l u_q (fun σ_tail => (arcDevMat d l (σ_tail * σ₁) W₁ η (2 * mix) lam) ^ 2) := by
      rw [← PoissonInsertion.avg_mul_const]; congr 1; ext σ; field_simp [hMK_pos.ne']
    have hR1 : M_K * (3 / Real.sqrt (k : ℝ)) ≤ 16000 * (K_cap : ℝ) ^ 2 / Real.sqrt (k : ℝ) := by
      dsimp only [M_K]
      rw [show 5329 * (K_cap : ℝ) ^ 2 * (3 / Real.sqrt (k : ℝ)) = 15987 * (K_cap : ℝ) ^ 2 / Real.sqrt (k : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (K_cap : ℝ)]) hsqrtk_pos.le
    have hR2 : M_K * ((1 / (TorusModel.V d l : ℝ)) * ∑ z : TorusModel.X d l,
        BoxReconnectQ25.boxInjAvg d l r k (fun t =>
          (1 / (k.factorial : ℝ)) * ∑ τ : Equiv.Perm (Fin k),
            TorusModel.avg d l u_q (fun σ_tail =>
              (arcDevMat d l ((σ_tail * BoxReconnectQ25.liftPerm (BoxReconnectQ25.shiftedCut t z)
                (BoxReconnectQ25.shiftedCut_injective t z) τ) * σ₁) W₁ η (2 * mix) lam) ^ 2 / M_K))) =
        (1 / (TorusModel.V d l : ℝ)) * ∑ z : TorusModel.X d l,
          BoxReconnectQ25.boxInjAvg d l r k (fun t =>
            TorusModel.avg d l u_q (fun σ_tail =>
              unifK k (fun τ =>
                (arcDevMat d l ((σ_tail * σ₁) * BoxReconnectQ25.liftPerm
                  (fun i => σ₁⁻¹ (BoxReconnectQ25.shiftedCut t z i))
                  (σ₁⁻¹.injective.comp (BoxReconnectQ25.shiftedCut_injective t z)) τ) W₁ η (2 * mix) lam) ^ 2))) := by
      rw [← mul_assoc, mul_comm M_K, mul_assoc, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun z _ => ?_
      rw [← boxInjAvg_mul_const]; congr 1; ext t
      rw [← mul_assoc, mul_comm M_K, mul_assoc, Finset.mul_sum]
      unfold unifK
      rw [PoissonInsertion.avg_mul_const, PoissonInsertion.avg_sum, one_div]
      congr 1; refine Finset.sum_congr rfl fun τ _ => ?_
      rw [← PoissonInsertion.avg_mul_const]; congr 1; ext σ_tail
      rw [mul_liftPerm_mul_eq]; field_simp [hMK_pos.ne']
    rw [hL, mul_add, hR2] at hmul; linarith
  refine hstep1.trans ?_
  have hpt_z : ∀ (z : TorusModel.X d l) (t : BoxReconnectQ25.BoxInj d l r k) (σ_tail : Equiv.Perm (TorusModel.X d l)),
      unifK k (fun τ =>
        (arcDevMat d l ((σ_tail * σ₁) * BoxReconnectQ25.liftPerm
          (fun i => σ₁⁻¹ (BoxReconnectQ25.shiftedCut t z i))
          (σ₁⁻¹.injective.comp (BoxReconnectQ25.shiftedCut_injective t z)) τ) W₁ η (2 * mix) lam) ^ 2) ≤
      (10 ^ 10 : ℝ) * (K_cap : ℝ) ^ 2 *
        (((Nat.clog 2 (k + 1) : ℝ) ^ 4) *
          (∑ j : Fin k, CutSegmentQ26.segWeight (σ₁ * σ_tail) (BoxReconnectQ25.shiftedCut t z)
            (BoxReconnectQ25.shiftedCut_injective t z) j ^ 2 + 1 / (k : ℝ)) +
         CutSegmentQ26.maxUncut (σ₁ * σ_tail) (BoxReconnectQ25.shiftedCut t z) +
         (2 * |CutSegmentQ26.cutMass (σ₁ * σ_tail) (BoxReconnectQ25.shiftedCut t z)
            (BoxReconnectQ25.shiftedCut_injective t z) - LocalRateAndBoxQ3.eta_L d l β| +
          2 * (LocalRateAndBoxQ3.eta_L d l β - η) ^ 2) +
         (W_same_cut (σ₁ * σ_tail) (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z)
           (fun x y => W₁ (σ₁⁻¹ x) (σ₁⁻¹ y)) - 2 * mix) ^ 2 +
         (W_diff_cut (σ₁ * σ_tail) (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z)
           (fun x y => W₁ (σ₁⁻¹ x) (σ₁⁻¹ y)) - lam) ^ 2) := by
    intro z t σ_tail
    have hdet := unifK_arcDevMat_sq_le hSpec.hk_ge16 (σ_tail * σ₁)
      (fun i => σ₁⁻¹ (BoxReconnectQ25.shiftedCut t z i))
      (σ₁⁻¹.injective.comp (BoxReconnectQ25.shiftedCut_injective t z)) W₁
      hK1 hη_lo hη_hi hws_K hwd_K hW1_nn hW1_row hW1_col
    have hconj := conj_cut_invariants (σ₁ * σ_tail) σ₁ (BoxReconnectQ25.shiftedCut t z)
      (BoxReconnectQ25.shiftedCut_injective t z) W₁
    have hsig : σ₁⁻¹ * (σ₁ * σ_tail) * σ₁ = σ_tail * σ₁ := by group
    rw [hsig] at hconj
    rcases hconj with ⟨_, hsw, hcm, hmu, hWs, hWd⟩
    rw [hcm, hmu, hWs, hWd] at hdet
    have hsw_sum : (∑ j : Fin k, CutSegmentQ26.segWeight (σ_tail * σ₁)
        (fun i => σ₁⁻¹ (BoxReconnectQ25.shiftedCut t z i))
        (σ₁⁻¹.injective.comp (BoxReconnectQ25.shiftedCut_injective t z)) j ^ 2) =
      ∑ j : Fin k, CutSegmentQ26.segWeight (σ₁ * σ_tail) (BoxReconnectQ25.shiftedCut t z)
        (BoxReconnectQ25.shiftedCut_injective t z) j ^ 2 :=
      Finset.sum_congr rfl fun j _ => by rw [hsw j]
    rw [hsw_sum] at hdet
    refine hdet.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hmu_nn : 0 ≤ CutSegmentQ26.maxUncut (σ₁ * σ_tail) (BoxReconnectQ25.shiftedCut t z) := by
      unfold CutSegmentQ26.maxUncut; positivity
    have hmu_le1 : CutSegmentQ26.maxUncut (σ₁ * σ_tail) (BoxReconnectQ25.shiftedCut t z) ≤ 1 := by
      unfold CutSegmentQ26.maxUncut; rw [div_le_one hV_pos]
      exact_mod_cast Finset.sup_le fun v _ => PoissonBridgeLaw.len_le_V d l (σ₁ * σ_tail) v
    have hcm_nn : 0 ≤ CutSegmentQ26.cutMass (σ₁ * σ_tail) (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z) := by
      unfold CutSegmentQ26.cutMass CutSegmentQ26.segWeight; exact Finset.sum_nonneg fun _ _ => by positivity
    have hcm_le1 : CutSegmentQ26.cutMass (σ₁ * σ_tail) (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z) ≤ 1 := by
      unfold CutSegmentQ26.cutMass CutSegmentQ26.segWeight
      rw [← Finset.sum_div, div_le_one hV_pos]
      have hsum : ∑ j : Fin k, CutSegmentQ26.inLen (σ₁ * σ_tail) (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z) j ≤
          TorusModel.V d l := by
        simp_rw [← CutSegmentQ26.card_inArc]
        rw [← Finset.card_biUnion (fun a _ b _ hab => CutSegmentQ26.inArc_disjoint _ _ _ hab)]
        exact (Finset.card_le_univ _).trans_eq hcardV
      exact_mod_cast hsum
    have hmu_sq : (CutSegmentQ26.maxUncut (σ₁ * σ_tail) (BoxReconnectQ25.shiftedCut t z)) ^ 2 ≤
        CutSegmentQ26.maxUncut (σ₁ * σ_tail) (BoxReconnectQ25.shiftedCut t z) := by nlinarith
    have hcm_sq : (CutSegmentQ26.cutMass (σ₁ * σ_tail) (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z) - η) ^ 2 ≤
        2 * |CutSegmentQ26.cutMass (σ₁ * σ_tail) (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z) - LocalRateAndBoxQ3.eta_L d l β| +
        2 * (LocalRateAndBoxQ3.eta_L d l β - η) ^ 2 := by
      set cm := CutSegmentQ26.cutMass (σ₁ * σ_tail) (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z)
      set eL := LocalRateAndBoxQ3.eta_L d l β
      have h1 : (cm - η) ^ 2 ≤ 2 * (cm - eL) ^ 2 + 2 * (eL - η) ^ 2 := by nlinarith only [sq_nonneg ((cm - eL) - (eL - η))]
      have habs1 : |cm - eL| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hSpec.heta_lo, hSpec.heta_hi]
      have h2 : (cm - eL) ^ 2 ≤ |cm - eL| := by rw [← sq_abs (cm - eL)]; nlinarith only [habs1, abs_nonneg (cm - eL)]
      linarith only [h1, h2]
    linarith only [hmu_sq, hcm_sq]
  have havg_z := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := Finset.univ) fun z _ => boxInjAvg_mono fun t => TorusModel.avg_mono d l u_q hu_pos.le _ _ (hpt_z z t))
    (div_nonneg zero_le_one hV_pos.le)
  simp only [PoissonInsertion.avg_mul_const, boxInjAvg_mul_const, ← Finset.mul_sum] at havg_z
  have hpull : (1 / (TorusModel.V d l : ℝ)) * ((10 ^ 10 : ℝ) * (K_cap : ℝ) ^ 2 *
      ∑ z : TorusModel.X d l, BoxReconnectQ25.boxInjAvg d l r k (fun t =>
        TorusModel.avg d l u_q (fun σ_tail =>
          ((Nat.clog 2 (k + 1) : ℝ) ^ 4) *
            (∑ j : Fin k, CutSegmentQ26.segWeight (σ₁ * σ_tail) (BoxReconnectQ25.shiftedCut t z)
              (BoxReconnectQ25.shiftedCut_injective t z) j ^ 2 + 1 / (k : ℝ)) +
          CutSegmentQ26.maxUncut (σ₁ * σ_tail) (BoxReconnectQ25.shiftedCut t z) +
          (2 * |CutSegmentQ26.cutMass (σ₁ * σ_tail) (BoxReconnectQ25.shiftedCut t z)
              (BoxReconnectQ25.shiftedCut_injective t z) - LocalRateAndBoxQ3.eta_L d l β| +
           2 * (LocalRateAndBoxQ3.eta_L d l β - η) ^ 2) +
          (W_same_cut (σ₁ * σ_tail) (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z)
            (fun x y => W₁ (σ₁⁻¹ x) (σ₁⁻¹ y)) - 2 * mix) ^ 2 +
          (W_diff_cut (σ₁ * σ_tail) (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z)
            (fun x y => W₁ (σ₁⁻¹ x) (σ₁⁻¹ y)) - lam) ^ 2))) =
    (10 ^ 10 : ℝ) * (K_cap : ℝ) ^ 2 * ((1 / (TorusModel.V d l : ℝ)) *
      ∑ z : TorusModel.X d l, BoxReconnectQ25.boxInjAvg d l r k (fun t =>
        TorusModel.avg d l u_q (fun σ_tail =>
          ((Nat.clog 2 (k + 1) : ℝ) ^ 4) *
            (∑ j : Fin k, CutSegmentQ26.segWeight (σ₁ * σ_tail) (BoxReconnectQ25.shiftedCut t z)
              (BoxReconnectQ25.shiftedCut_injective t z) j ^ 2 + 1 / (k : ℝ)) +
          CutSegmentQ26.maxUncut (σ₁ * σ_tail) (BoxReconnectQ25.shiftedCut t z) +
          (2 * |CutSegmentQ26.cutMass (σ₁ * σ_tail) (BoxReconnectQ25.shiftedCut t z)
              (BoxReconnectQ25.shiftedCut_injective t z) - LocalRateAndBoxQ3.eta_L d l β| +
           2 * (LocalRateAndBoxQ3.eta_L d l β - η) ^ 2) +
          (W_same_cut (σ₁ * σ_tail) (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z)
            (fun x y => W₁ (σ₁⁻¹ x) (σ₁⁻¹ y)) - 2 * mix) ^ 2 +
          (W_diff_cut (σ₁ * σ_tail) (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z)
            (fun x y => W₁ (σ₁⁻¹ x) (σ₁⁻¹ y)) - lam) ^ 2))) := by ring
  linarith

/-- Trimming bound for `W_same_cut` from pushed `W_H_trunc f₁` to untruncated `W_H_push (append f₂ f₁)`. -/
lemma W_same_cut_trunc_trim_le {d l k K_cap : ℕ} {β c : ℝ} (hβ : 0 < β)
    (n₁ n₂ : ℕ) (f₁ : Fin n₁ → TorusModel.E d l) (f₂ : Fin n₂ → TorusModel.E d l)
    (T : Fin k → TorusModel.X d l) (hT : Function.Injective T) :
    (W_same_cut (endpL d l n₁ f₁ * endpL d l n₂ f₂) T hT
      (fun x y => W_H_trunc d l β K_cap n₁ f₁ ((endpL d l n₁ f₁)⁻¹ x) ((endpL d l n₁ f₁)⁻¹ y)) - c) ^ 2 ≤
    3 * (W_same_cut (endpL d l (n₂ + n₁) (Fin.append f₂ f₁)) T hT
      (W_H_push d l β (n₂ + n₁) (Fin.append f₂ f₁)) - c) ^ 2 +
    3 * ((n₂ : ℝ) / (β * (d : ℝ) * (TorusModel.V d l : ℝ))) ^ 2 +
    3 * (hopTailMass d l β K_cap n₁ f₁) ^ 2 := by
  set σ_tot := endpL d l n₁ f₁ * endpL d l n₂ f₂
  have hσ_eq : endpL d l (n₂ + n₁) (Fin.append f₂ f₁) = σ_tot := endpL_append d l n₂ n₁ f₂ f₁
  rw [hσ_eq]
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin k)) (CutSegmentQ26.inArc σ_tot T hT) :=
    fun a _ b _ hab => CutSegmentQ26.inArc_disjoint _ _ _ hab
  have hdiff_tr : |W_same_cut σ_tot T hT (W_H_push d l β n₁ f₁) -
      W_same_cut σ_tot T hT (fun x y => W_H_trunc d l β K_cap n₁ f₁ ((endpL d l n₁ f₁)⁻¹ x) ((endpL d l n₁ f₁)⁻¹ y))| ≤
      hopTailMass d l β K_cap n₁ f₁ := by
    unfold W_same_cut W_H_push
    set g := endpL d l n₁ f₁
    have hpt_nn : ∀ x y, 0 ≤ W_H_raw d l β n₁ f₁ (g⁻¹ x) (g⁻¹ y) - W_H_trunc d l β K_cap n₁ f₁ (g⁻¹ x) (g⁻¹ y) := fun x y => by
      unfold W_H_raw W_H_trunc; rw [← mul_sub, ← Finset.sum_sub_distrib]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> simp_all)
    rw [← Finset.sum_sub_distrib]
    have hrew : ∀ j : Fin k,
        (∑ x ∈ CutSegmentQ26.inArc σ_tot T hT j, ∑ y ∈ CutSegmentQ26.inArc σ_tot T hT j, W_H_raw d l β n₁ f₁ (g⁻¹ x) (g⁻¹ y)) -
        (∑ x ∈ CutSegmentQ26.inArc σ_tot T hT j, ∑ y ∈ CutSegmentQ26.inArc σ_tot T hT j, W_H_trunc d l β K_cap n₁ f₁ (g⁻¹ x) (g⁻¹ y)) =
        ∑ x ∈ CutSegmentQ26.inArc σ_tot T hT j, ∑ y ∈ CutSegmentQ26.inArc σ_tot T hT j,
          (W_H_raw d l β n₁ f₁ (g⁻¹ x) (g⁻¹ y) - W_H_trunc d l β K_cap n₁ f₁ (g⁻¹ x) (g⁻¹ y)) := fun j => by
      simp_rw [← Finset.sum_sub_distrib]
    simp_rw [hrew]
    rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hpt_nn _ _)]
    calc _ ≤ ∑ j : Fin k, ∑ x ∈ CutSegmentQ26.inArc σ_tot T hT j, ∑ y : TorusModel.X d l,
            (W_H_raw d l β n₁ f₁ (g⁻¹ x) (g⁻¹ y) - W_H_trunc d l β K_cap n₁ f₁ (g⁻¹ x) (g⁻¹ y)) :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun x _ => Finset.sum_le_univ_sum_of_nonneg fun y => hpt_nn x y
      _ = ∑ x ∈ Finset.univ.biUnion (CutSegmentQ26.inArc σ_tot T hT), ∑ y : TorusModel.X d l,
            (W_H_raw d l β n₁ f₁ (g⁻¹ x) (g⁻¹ y) - W_H_trunc d l β K_cap n₁ f₁ (g⁻¹ x) (g⁻¹ y)) := (Finset.sum_biUnion hdisj).symm
      _ ≤ ∑ x : TorusModel.X d l, ∑ y : TorusModel.X d l,
            (W_H_raw d l β n₁ f₁ (g⁻¹ x) (g⁻¹ y) - W_H_trunc d l β K_cap n₁ f₁ (g⁻¹ x) (g⁻¹ y)) :=
          Finset.sum_le_univ_sum_of_nonneg fun x => Finset.sum_nonneg fun y _ => hpt_nn x y
      _ = ∑ x : TorusModel.X d l, ∑ y : TorusModel.X d l, (W_H_raw d l β n₁ f₁ x y - W_H_trunc d l β K_cap n₁ f₁ x y) := by
          trans ∑ x : TorusModel.X d l, ∑ y : TorusModel.X d l, (W_H_raw d l β n₁ f₁ (g⁻¹ x) y - W_H_trunc d l β K_cap n₁ f₁ (g⁻¹ x) y)
          · refine Finset.sum_congr rfl fun x _ => Equiv.sum_comp g⁻¹ (fun y => W_H_raw d l β n₁ f₁ (g⁻¹ x) y - W_H_trunc d l β K_cap n₁ f₁ (g⁻¹ x) y)
          · exact Equiv.sum_comp g⁻¹ (fun x => ∑ y : TorusModel.X d l, (W_H_raw d l β n₁ f₁ x y - W_H_trunc d l β K_cap n₁ f₁ x y))
      _ ≤ hopTailMass d l β K_cap n₁ f₁ := by
          have := sum_sub_W_H_trunc_le hβ K_cap n₁ f₁ Finset.univ Finset.univ
          simp_rw [← Finset.sum_sub_distrib] at this
          exact (le_abs_self _).trans this
  have hge : ∀ x y, W_H_push d l β n₁ f₁ x y ≤ W_H_push d l β (n₂ + n₁) (Fin.append f₂ f₁) x y := fun x y => by
    unfold W_H_push W_H_raw
    rw [Fin.sum_univ_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hright_eq : ∑ i : Fin n₁,
        (if (runL d l (n₂ + n₁) (Fin.append f₂ f₁) (Fin.natAdd n₂ i).val)⁻¹ (Fin.append f₂ f₁ (Fin.natAdd n₂ i)).1 =
            (endpL d l (n₂ + n₁) (Fin.append f₂ f₁))⁻¹ x ∧
          (runL d l (n₂ + n₁) (Fin.append f₂ f₁) (Fin.natAdd n₂ i).val)⁻¹
            (TorusModel.step d l (Fin.append f₂ f₁ (Fin.natAdd n₂ i)) (Fin.append f₂ f₁ (Fin.natAdd n₂ i)).1) =
            (endpL d l (n₂ + n₁) (Fin.append f₂ f₁))⁻¹ y then (1 : ℝ) else 0) =
        ∑ i : Fin n₁,
        (if (runL d l n₁ f₁ i.val)⁻¹ (f₁ i).1 = (endpL d l n₁ f₁)⁻¹ x ∧
          (runL d l n₁ f₁ i.val)⁻¹ (TorusModel.step d l (f₁ i) (f₁ i).1) = (endpL d l n₁ f₁)⁻¹ y then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hrun_r : runL d l (n₂ + n₁) (Fin.append f₂ f₁) (n₂ + i.val) = runL d l n₁ f₁ i.val * endpL d l n₂ f₂ := by
        unfold endpL runL; rw [List.range_add, List.map_append, List.reverse_append, List.prod_append]
        congr 1
        · congr 1; rw [List.map_map]; congr 1; refine List.map_congr_left fun r hr => ?_
          have hr_lt : r < n₁ := lt_trans (List.mem_range.mp hr) i.isLt
          have hr_tot : n₂ + r < n₂ + n₁ := by omega
          simp only [Function.comp_apply, hr_lt, hr_tot, ↓reduceDIte]
          have heq : (⟨n₂ + r, hr_tot⟩ : Fin (n₂ + n₁)) = Fin.natAdd n₂ ⟨r, hr_lt⟩ := by ext; rfl
          rw [heq, Fin.append_right]
        · congr 1; congr 1; refine List.map_congr_left fun r hr => ?_
          have hr_lt : r < n₂ := List.mem_range.mp hr
          have hr_tot : r < n₂ + n₁ := by omega
          simp only [hr_lt, hr_tot, ↓reduceDIte]
          have heq : (⟨r, hr_tot⟩ : Fin (n₂ + n₁)) = Fin.castAdd n₁ ⟨r, hr_lt⟩ := by ext; rfl
          rw [heq, Fin.append_left]
      simp only [Fin.val_natAdd, Fin.append_right, endpL_append, hrun_r, mul_inv_rev, Equiv.Perm.mul_apply,
        (endpL d l n₂ f₂)⁻¹.injective.eq_iff]
    rw [hright_eq]
    have hnn : 0 ≤ ∑ i : Fin n₂,
        if (runL d l (n₂ + n₁) (Fin.append f₂ f₁) (Fin.castAdd n₁ i).val)⁻¹ (Fin.append f₂ f₁ (Fin.castAdd n₁ i)).1 =
            (endpL d l (n₂ + n₁) (Fin.append f₂ f₁))⁻¹ x ∧
          (runL d l (n₂ + n₁) (Fin.append f₂ f₁) (Fin.castAdd n₁ i).val)⁻¹
            (TorusModel.step d l (Fin.append f₂ f₁ (Fin.castAdd n₁ i)) (Fin.append f₂ f₁ (Fin.castAdd n₁ i)).1) =
            (endpL d l (n₂ + n₁) (Fin.append f₂ f₁))⁻¹ y then (1 : ℝ) else 0 :=
      Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    linarith
  have hdiff_app : |W_same_cut σ_tot T hT (W_H_push d l β (n₂ + n₁) (Fin.append f₂ f₁)) -
      W_same_cut σ_tot T hT (W_H_push d l β n₁ f₁)| ≤ (n₂ : ℝ) / (β * (d : ℝ) * (TorusModel.V d l : ℝ)) := by
    unfold W_same_cut
    rw [← Finset.sum_sub_distrib]
    have hrew : ∀ j : Fin k,
        (∑ x ∈ CutSegmentQ26.inArc σ_tot T hT j, ∑ y ∈ CutSegmentQ26.inArc σ_tot T hT j, W_H_push d l β (n₂ + n₁) (Fin.append f₂ f₁) x y) -
        (∑ x ∈ CutSegmentQ26.inArc σ_tot T hT j, ∑ y ∈ CutSegmentQ26.inArc σ_tot T hT j, W_H_push d l β n₁ f₁ x y) =
        ∑ x ∈ CutSegmentQ26.inArc σ_tot T hT j, ∑ y ∈ CutSegmentQ26.inArc σ_tot T hT j,
          (W_H_push d l β (n₂ + n₁) (Fin.append f₂ f₁) x y - W_H_push d l β n₁ f₁ x y) := fun j => by
      simp_rw [← Finset.sum_sub_distrib]
    simp_rw [hrew]
    rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sub_nonneg.mpr (hge _ _))]
    calc _ ≤ ∑ j : Fin k, ∑ x ∈ CutSegmentQ26.inArc σ_tot T hT j, ∑ y : TorusModel.X d l,
            (W_H_push d l β (n₂ + n₁) (Fin.append f₂ f₁) x y - W_H_push d l β n₁ f₁ x y) :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun x _ => Finset.sum_le_univ_sum_of_nonneg fun y => sub_nonneg.mpr (hge x y)
      _ = ∑ x ∈ Finset.univ.biUnion (CutSegmentQ26.inArc σ_tot T hT), ∑ y : TorusModel.X d l,
            (W_H_push d l β (n₂ + n₁) (Fin.append f₂ f₁) x y - W_H_push d l β n₁ f₁ x y) := (Finset.sum_biUnion hdisj).symm
      _ ≤ ∑ x : TorusModel.X d l, ∑ y : TorusModel.X d l,
            (W_H_push d l β (n₂ + n₁) (Fin.append f₂ f₁) x y - W_H_push d l β n₁ f₁ x y) :=
          Finset.sum_le_univ_sum_of_nonneg fun x => Finset.sum_nonneg fun y _ => sub_nonneg.mpr (hge x y)
      _ ≤ (n₂ : ℝ) / (β * (d : ℝ) * (TorusModel.V d l : ℝ)) := by
          have := W_H_push_append_diff_le hβ n₂ n₁ f₂ f₁ Finset.univ Finset.univ
          simp_rw [← Finset.sum_sub_distrib] at this
          exact (le_abs_self _).trans this
  set a := W_same_cut σ_tot T hT (fun x y => W_H_trunc d l β K_cap n₁ f₁ ((endpL d l n₁ f₁)⁻¹ x) ((endpL d l n₁ f₁)⁻¹ y)) - c
  set b := W_same_cut σ_tot T hT (W_H_push d l β (n₂ + n₁) (Fin.append f₂ f₁)) - c
  set c' := W_same_cut σ_tot T hT (W_H_push d l β (n₂ + n₁) (Fin.append f₂ f₁)) - W_same_cut σ_tot T hT (W_H_push d l β n₁ f₁)
  set e := W_same_cut σ_tot T hT (W_H_push d l β n₁ f₁) -
    W_same_cut σ_tot T hT (fun x y => W_H_trunc d l β K_cap n₁ f₁ ((endpL d l n₁ f₁)⁻¹ x) ((endpL d l n₁ f₁)⁻¹ y))
  have ha_eq : a = b - c' - e := by dsimp only [a, b, c', e]; ring
  have hsq3 : a ^ 2 ≤ 3 * b ^ 2 + 3 * c' ^ 2 + 3 * e ^ 2 := by
    rw [ha_eq]; nlinarith [sq_nonneg (b + c'), sq_nonneg (b + e), sq_nonneg (c' - e)]
  have hc_sq : c' ^ 2 ≤ ((n₂ : ℝ) / (β * (d : ℝ) * (TorusModel.V d l : ℝ))) ^ 2 := by
    rw [← sq_abs c']; exact pow_le_pow_left₀ (abs_nonneg c') hdiff_app 2
  have he_sq : e ^ 2 ≤ (hopTailMass d l β K_cap n₁ f₁) ^ 2 := by
    rw [← sq_abs e]; exact pow_le_pow_left₀ (abs_nonneg e) hdiff_tr 2
  linarith only [hsq3, hc_sq, he_sq]

/-- Trimming bound for `W_diff_cut` from pushed `W_H_trunc f₁` to untruncated `W_H_push (append f₂ f₁)`. -/
lemma W_diff_cut_trunc_trim_le {d l k K_cap : ℕ} {β c : ℝ} (hβ : 0 < β)
    (n₁ n₂ : ℕ) (f₁ : Fin n₁ → TorusModel.E d l) (f₂ : Fin n₂ → TorusModel.E d l)
    (T : Fin k → TorusModel.X d l) (hT : Function.Injective T) :
    (W_diff_cut (endpL d l n₁ f₁ * endpL d l n₂ f₂) T hT
      (fun x y => W_H_trunc d l β K_cap n₁ f₁ ((endpL d l n₁ f₁)⁻¹ x) ((endpL d l n₁ f₁)⁻¹ y)) - c) ^ 2 ≤
    3 * (W_diff_cut (endpL d l (n₂ + n₁) (Fin.append f₂ f₁)) T hT
      (W_H_push d l β (n₂ + n₁) (Fin.append f₂ f₁)) - c) ^ 2 +
    3 * ((n₂ : ℝ) / (β * (d : ℝ) * (TorusModel.V d l : ℝ))) ^ 2 +
    3 * (hopTailMass d l β K_cap n₁ f₁) ^ 2 := by
  set σ_tot := endpL d l n₁ f₁ * endpL d l n₂ f₂
  have hσ_eq : endpL d l (n₂ + n₁) (Fin.append f₂ f₁) = σ_tot := endpL_append d l n₂ n₁ f₂ f₁
  rw [hσ_eq]
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin k)) (CutSegmentQ26.inArc σ_tot T hT) :=
    fun a _ b _ hab => CutSegmentQ26.inArc_disjoint _ _ _ hab
  have hdiff_tr : |W_diff_cut σ_tot T hT (W_H_push d l β n₁ f₁) -
      W_diff_cut σ_tot T hT (fun x y => W_H_trunc d l β K_cap n₁ f₁ ((endpL d l n₁ f₁)⁻¹ x) ((endpL d l n₁ f₁)⁻¹ y))| ≤
      hopTailMass d l β K_cap n₁ f₁ := by
    unfold W_diff_cut W_H_push
    set g := endpL d l n₁ f₁
    have hpt_nn : ∀ x y, 0 ≤ W_H_raw d l β n₁ f₁ (g⁻¹ x) (g⁻¹ y) - W_H_trunc d l β K_cap n₁ f₁ (g⁻¹ x) (g⁻¹ y) := fun x y => by
      unfold W_H_raw W_H_trunc; rw [← mul_sub, ← Finset.sum_sub_distrib]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> simp_all)
    rw [← Finset.sum_sub_distrib]
    have hrew : ∀ i : Fin k,
        (∑ j ∈ Finset.univ.erase i, ∑ x ∈ CutSegmentQ26.inArc σ_tot T hT i, ∑ y ∈ CutSegmentQ26.inArc σ_tot T hT j,
          W_H_raw d l β n₁ f₁ (g⁻¹ x) (g⁻¹ y)) -
        (∑ j ∈ Finset.univ.erase i, ∑ x ∈ CutSegmentQ26.inArc σ_tot T hT i, ∑ y ∈ CutSegmentQ26.inArc σ_tot T hT j,
          W_H_trunc d l β K_cap n₁ f₁ (g⁻¹ x) (g⁻¹ y)) =
        ∑ j ∈ Finset.univ.erase i, ∑ x ∈ CutSegmentQ26.inArc σ_tot T hT i, ∑ y ∈ CutSegmentQ26.inArc σ_tot T hT j,
          (W_H_raw d l β n₁ f₁ (g⁻¹ x) (g⁻¹ y) - W_H_trunc d l β K_cap n₁ f₁ (g⁻¹ x) (g⁻¹ y)) := fun i => by
      simp_rw [← Finset.sum_sub_distrib]
    simp_rw [hrew]
    rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hpt_nn _ _)]
    have hinner : ∀ i : Fin k,
        ∑ j ∈ Finset.univ.erase i, ∑ x ∈ CutSegmentQ26.inArc σ_tot T hT i, ∑ y ∈ CutSegmentQ26.inArc σ_tot T hT j,
          (W_H_raw d l β n₁ f₁ (g⁻¹ x) (g⁻¹ y) - W_H_trunc d l β K_cap n₁ f₁ (g⁻¹ x) (g⁻¹ y)) ≤
        ∑ x ∈ CutSegmentQ26.inArc σ_tot T hT i, ∑ y : TorusModel.X d l,
          (W_H_raw d l β n₁ f₁ (g⁻¹ x) (g⁻¹ y) - W_H_trunc d l β K_cap n₁ f₁ (g⁻¹ x) (g⁻¹ y)) := fun i => by
      rw [Finset.sum_comm]; refine Finset.sum_le_sum fun x _ => ?_
      rw [← Finset.sum_biUnion (fun a _ b _ hab => CutSegmentQ26.inArc_disjoint _ _ _ hab)]
      exact Finset.sum_le_univ_sum_of_nonneg fun y => hpt_nn x y
    calc _ ≤ ∑ i : Fin k, ∑ x ∈ CutSegmentQ26.inArc σ_tot T hT i, ∑ y : TorusModel.X d l,
            (W_H_raw d l β n₁ f₁ (g⁻¹ x) (g⁻¹ y) - W_H_trunc d l β K_cap n₁ f₁ (g⁻¹ x) (g⁻¹ y)) := Finset.sum_le_sum fun i _ => hinner i
      _ = ∑ x ∈ Finset.univ.biUnion (CutSegmentQ26.inArc σ_tot T hT), ∑ y : TorusModel.X d l,
            (W_H_raw d l β n₁ f₁ (g⁻¹ x) (g⁻¹ y) - W_H_trunc d l β K_cap n₁ f₁ (g⁻¹ x) (g⁻¹ y)) := (Finset.sum_biUnion hdisj).symm
      _ ≤ ∑ x : TorusModel.X d l, ∑ y : TorusModel.X d l,
            (W_H_raw d l β n₁ f₁ (g⁻¹ x) (g⁻¹ y) - W_H_trunc d l β K_cap n₁ f₁ (g⁻¹ x) (g⁻¹ y)) :=
          Finset.sum_le_univ_sum_of_nonneg fun x => Finset.sum_nonneg fun y _ => hpt_nn x y
      _ = ∑ x : TorusModel.X d l, ∑ y : TorusModel.X d l, (W_H_raw d l β n₁ f₁ x y - W_H_trunc d l β K_cap n₁ f₁ x y) := by
          trans ∑ x : TorusModel.X d l, ∑ y : TorusModel.X d l, (W_H_raw d l β n₁ f₁ (g⁻¹ x) y - W_H_trunc d l β K_cap n₁ f₁ (g⁻¹ x) y)
          · refine Finset.sum_congr rfl fun x _ => Equiv.sum_comp g⁻¹ (fun y => W_H_raw d l β n₁ f₁ (g⁻¹ x) y - W_H_trunc d l β K_cap n₁ f₁ (g⁻¹ x) y)
          · exact Equiv.sum_comp g⁻¹ (fun x => ∑ y : TorusModel.X d l, (W_H_raw d l β n₁ f₁ x y - W_H_trunc d l β K_cap n₁ f₁ x y))
      _ ≤ hopTailMass d l β K_cap n₁ f₁ := by
          have := sum_sub_W_H_trunc_le hβ K_cap n₁ f₁ Finset.univ Finset.univ
          simp_rw [← Finset.sum_sub_distrib] at this
          exact (le_abs_self _).trans this
  have hge : ∀ x y, W_H_push d l β n₁ f₁ x y ≤ W_H_push d l β (n₂ + n₁) (Fin.append f₂ f₁) x y := fun x y => by
    unfold W_H_push W_H_raw
    rw [Fin.sum_univ_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hright_eq : ∑ i : Fin n₁,
        (if (runL d l (n₂ + n₁) (Fin.append f₂ f₁) (Fin.natAdd n₂ i).val)⁻¹ (Fin.append f₂ f₁ (Fin.natAdd n₂ i)).1 =
            (endpL d l (n₂ + n₁) (Fin.append f₂ f₁))⁻¹ x ∧
          (runL d l (n₂ + n₁) (Fin.append f₂ f₁) (Fin.natAdd n₂ i).val)⁻¹
            (TorusModel.step d l (Fin.append f₂ f₁ (Fin.natAdd n₂ i)) (Fin.append f₂ f₁ (Fin.natAdd n₂ i)).1) =
            (endpL d l (n₂ + n₁) (Fin.append f₂ f₁))⁻¹ y then (1 : ℝ) else 0) =
        ∑ i : Fin n₁,
        (if (runL d l n₁ f₁ i.val)⁻¹ (f₁ i).1 = (endpL d l n₁ f₁)⁻¹ x ∧
          (runL d l n₁ f₁ i.val)⁻¹ (TorusModel.step d l (f₁ i) (f₁ i).1) = (endpL d l n₁ f₁)⁻¹ y then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hrun_r : runL d l (n₂ + n₁) (Fin.append f₂ f₁) (n₂ + i.val) = runL d l n₁ f₁ i.val * endpL d l n₂ f₂ := by
        unfold endpL runL; rw [List.range_add, List.map_append, List.reverse_append, List.prod_append]
        congr 1
        · congr 1; rw [List.map_map]; congr 1; refine List.map_congr_left fun r hr => ?_
          have hr_lt : r < n₁ := lt_trans (List.mem_range.mp hr) i.isLt
          have hr_tot : n₂ + r < n₂ + n₁ := by omega
          simp only [Function.comp_apply, hr_lt, hr_tot, ↓reduceDIte]
          have heq : (⟨n₂ + r, hr_tot⟩ : Fin (n₂ + n₁)) = Fin.natAdd n₂ ⟨r, hr_lt⟩ := by ext; rfl
          rw [heq, Fin.append_right]
        · congr 1; congr 1; refine List.map_congr_left fun r hr => ?_
          have hr_lt : r < n₂ := List.mem_range.mp hr
          have hr_tot : r < n₂ + n₁ := by omega
          simp only [hr_lt, hr_tot, ↓reduceDIte]
          have heq : (⟨r, hr_tot⟩ : Fin (n₂ + n₁)) = Fin.castAdd n₁ ⟨r, hr_lt⟩ := by ext; rfl
          rw [heq, Fin.append_left]
      simp only [Fin.val_natAdd, Fin.append_right, endpL_append, hrun_r, mul_inv_rev, Equiv.Perm.mul_apply,
        (endpL d l n₂ f₂)⁻¹.injective.eq_iff]
    rw [hright_eq]
    have hnn : 0 ≤ ∑ i : Fin n₂,
        if (runL d l (n₂ + n₁) (Fin.append f₂ f₁) (Fin.castAdd n₁ i).val)⁻¹ (Fin.append f₂ f₁ (Fin.castAdd n₁ i)).1 =
            (endpL d l (n₂ + n₁) (Fin.append f₂ f₁))⁻¹ x ∧
          (runL d l (n₂ + n₁) (Fin.append f₂ f₁) (Fin.castAdd n₁ i).val)⁻¹
            (TorusModel.step d l (Fin.append f₂ f₁ (Fin.castAdd n₁ i)) (Fin.append f₂ f₁ (Fin.castAdd n₁ i)).1) =
            (endpL d l (n₂ + n₁) (Fin.append f₂ f₁))⁻¹ y then (1 : ℝ) else 0 :=
      Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    linarith
  have hdiff_app : |W_diff_cut σ_tot T hT (W_H_push d l β (n₂ + n₁) (Fin.append f₂ f₁)) -
      W_diff_cut σ_tot T hT (W_H_push d l β n₁ f₁)| ≤ (n₂ : ℝ) / (β * (d : ℝ) * (TorusModel.V d l : ℝ)) := by
    unfold W_diff_cut
    rw [← Finset.sum_sub_distrib]
    have hrew : ∀ i : Fin k,
        (∑ j ∈ Finset.univ.erase i, ∑ x ∈ CutSegmentQ26.inArc σ_tot T hT i, ∑ y ∈ CutSegmentQ26.inArc σ_tot T hT j,
          W_H_push d l β (n₂ + n₁) (Fin.append f₂ f₁) x y) -
        (∑ j ∈ Finset.univ.erase i, ∑ x ∈ CutSegmentQ26.inArc σ_tot T hT i, ∑ y ∈ CutSegmentQ26.inArc σ_tot T hT j,
          W_H_push d l β n₁ f₁ x y) =
        ∑ j ∈ Finset.univ.erase i, ∑ x ∈ CutSegmentQ26.inArc σ_tot T hT i, ∑ y ∈ CutSegmentQ26.inArc σ_tot T hT j,
          (W_H_push d l β (n₂ + n₁) (Fin.append f₂ f₁) x y - W_H_push d l β n₁ f₁ x y) := fun i => by
      simp_rw [← Finset.sum_sub_distrib]
    simp_rw [hrew]
    rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sub_nonneg.mpr (hge _ _))]
    have hinner : ∀ i : Fin k,
        ∑ j ∈ Finset.univ.erase i, ∑ x ∈ CutSegmentQ26.inArc σ_tot T hT i, ∑ y ∈ CutSegmentQ26.inArc σ_tot T hT j,
          (W_H_push d l β (n₂ + n₁) (Fin.append f₂ f₁) x y - W_H_push d l β n₁ f₁ x y) ≤
        ∑ x ∈ CutSegmentQ26.inArc σ_tot T hT i, ∑ y : TorusModel.X d l,
          (W_H_push d l β (n₂ + n₁) (Fin.append f₂ f₁) x y - W_H_push d l β n₁ f₁ x y) := fun i => by
      rw [Finset.sum_comm]; refine Finset.sum_le_sum fun x _ => ?_
      rw [← Finset.sum_biUnion (fun a _ b _ hab => CutSegmentQ26.inArc_disjoint _ _ _ hab)]
      exact Finset.sum_le_univ_sum_of_nonneg fun y => sub_nonneg.mpr (hge x y)
    calc _ ≤ ∑ i : Fin k, ∑ x ∈ CutSegmentQ26.inArc σ_tot T hT i, ∑ y : TorusModel.X d l,
            (W_H_push d l β (n₂ + n₁) (Fin.append f₂ f₁) x y - W_H_push d l β n₁ f₁ x y) := Finset.sum_le_sum fun i _ => hinner i
      _ = ∑ x ∈ Finset.univ.biUnion (CutSegmentQ26.inArc σ_tot T hT), ∑ y : TorusModel.X d l,
            (W_H_push d l β (n₂ + n₁) (Fin.append f₂ f₁) x y - W_H_push d l β n₁ f₁ x y) := (Finset.sum_biUnion hdisj).symm
      _ ≤ ∑ x : TorusModel.X d l, ∑ y : TorusModel.X d l,
            (W_H_push d l β (n₂ + n₁) (Fin.append f₂ f₁) x y - W_H_push d l β n₁ f₁ x y) :=
          Finset.sum_le_univ_sum_of_nonneg fun x => Finset.sum_nonneg fun y _ => sub_nonneg.mpr (hge x y)
      _ ≤ (n₂ : ℝ) / (β * (d : ℝ) * (TorusModel.V d l : ℝ)) := by
          have := W_H_push_append_diff_le hβ n₂ n₁ f₂ f₁ Finset.univ Finset.univ
          simp_rw [← Finset.sum_sub_distrib] at this
          exact (le_abs_self _).trans this
  set a := W_diff_cut σ_tot T hT (fun x y => W_H_trunc d l β K_cap n₁ f₁ ((endpL d l n₁ f₁)⁻¹ x) ((endpL d l n₁ f₁)⁻¹ y)) - c
  set b := W_diff_cut σ_tot T hT (W_H_push d l β (n₂ + n₁) (Fin.append f₂ f₁)) - c
  set c' := W_diff_cut σ_tot T hT (W_H_push d l β (n₂ + n₁) (Fin.append f₂ f₁)) - W_diff_cut σ_tot T hT (W_H_push d l β n₁ f₁)
  set e := W_diff_cut σ_tot T hT (W_H_push d l β n₁ f₁) -
    W_diff_cut σ_tot T hT (fun x y => W_H_trunc d l β K_cap n₁ f₁ ((endpL d l n₁ f₁)⁻¹ x) ((endpL d l n₁ f₁)⁻¹ y))
  have ha_eq : a = b - c' - e := by dsimp only [a, b, c', e]; ring
  have hsq3 : a ^ 2 ≤ 3 * b ^ 2 + 3 * c' ^ 2 + 3 * e ^ 2 := by
    rw [ha_eq]; nlinarith [sq_nonneg (b + c'), sq_nonneg (b + e), sq_nonneg (c' - e)]
  have hc_sq : c' ^ 2 ≤ ((n₂ : ℝ) / (β * (d : ℝ) * (TorusModel.V d l : ℝ))) ^ 2 := by
    rw [← sq_abs c']; exact pow_le_pow_left₀ (abs_nonneg c') hdiff_app 2
  have he_sq : e ^ 2 ≤ (hopTailMass d l β K_cap n₁ f₁) ^ 2 := by
    rw [← sq_abs e]; exact pow_le_pow_left₀ (abs_nonneg e) hdiff_tr 2
  linarith only [hsq3, hc_sq, he_sq]

lemma W_same_cut_sub_le {d l k : ℕ} (σ : Equiv.Perm (TorusModel.X d l))
    (T : Fin k → TorusModel.X d l) (hT : Function.Injective T)
    (W : TorusModel.X d l → TorusModel.X d l → ℝ) (hW : ∀ x y, 0 ≤ W x y)
    {c : ℝ} (hc : |c| ≤ 2) :
    |W_same_cut σ T hT W - c| ≤ (∑ x, ∑ y, W x y) + 2 := by
  have h1 : 0 ≤ W_same_cut σ T hT W :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hW _ _
  have h2 : W_same_cut σ T hT W ≤ ∑ x, ∑ y, W x y := by
    unfold W_same_cut
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin k)) (CutSegmentQ26.inArc σ T hT) :=
      fun a _ b _ hab => CutSegmentQ26.inArc_disjoint _ _ _ hab
    calc _ ≤ ∑ j : Fin k, ∑ x ∈ CutSegmentQ26.inArc σ T hT j, ∑ y : TorusModel.X d l, W x y :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun x _ => Finset.sum_le_univ_sum_of_nonneg (hW x)
      _ = ∑ x ∈ Finset.univ.biUnion (CutSegmentQ26.inArc σ T hT), ∑ y : TorusModel.X d l, W x y := (Finset.sum_biUnion hdisj).symm
      _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun x => Finset.sum_nonneg fun y _ => hW x y
  exact (abs_sub _ _).trans (by rw [abs_of_nonneg h1]; linarith)

lemma W_diff_cut_sub_le {d l k : ℕ} (σ : Equiv.Perm (TorusModel.X d l))
    (T : Fin k → TorusModel.X d l) (hT : Function.Injective T)
    (W : TorusModel.X d l → TorusModel.X d l → ℝ) (hW : ∀ x y, 0 ≤ W x y)
    {c : ℝ} (hc : |c| ≤ 2) :
    |W_diff_cut σ T hT W - c| ≤ (∑ x, ∑ y, W x y) + 2 := by
  have h1 : 0 ≤ W_diff_cut σ T hT W :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hW _ _
  have h2 : W_diff_cut σ T hT W ≤ ∑ x, ∑ y, W x y := by
    unfold W_diff_cut
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin k)) (CutSegmentQ26.inArc σ T hT) :=
      fun a _ b _ hab => CutSegmentQ26.inArc_disjoint _ _ _ hab
    have hin : ∀ i : Fin k, ∑ j ∈ Finset.univ.erase i, ∑ x ∈ CutSegmentQ26.inArc σ T hT i, ∑ y ∈ CutSegmentQ26.inArc σ T hT j, W x y ≤
        ∑ x ∈ CutSegmentQ26.inArc σ T hT i, ∑ y : TorusModel.X d l, W x y := fun i => by
      rw [Finset.sum_comm]; refine Finset.sum_le_sum fun x _ => ?_
      rw [← Finset.sum_biUnion (fun a _ b _ hab => CutSegmentQ26.inArc_disjoint _ _ _ hab)]
      exact Finset.sum_le_univ_sum_of_nonneg (hW x)
    calc _ ≤ ∑ i : Fin k, ∑ x ∈ CutSegmentQ26.inArc σ T hT i, ∑ y : TorusModel.X d l, W x y := Finset.sum_le_sum fun i _ => hin i
      _ = ∑ x ∈ Finset.univ.biUnion (CutSegmentQ26.inArc σ T hT), ∑ y : TorusModel.X d l, W x y := (Finset.sum_biUnion hdisj).symm
      _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun x => Finset.sum_nonneg fun y _ => hW x y
  exact (abs_sub _ _).trans (by rw [abs_of_nonneg h1]; linarith)

lemma W_H_push_sq_poly {d l : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ : 1 ≤ β)
    (G : Equiv.Perm (TorusModel.X d l) → (TorusModel.X d l → TorusModel.X d l → ℝ) → ℝ)
    (hG : ∀ σ W, (∀ x y, 0 ≤ W x y) → |G σ W| ≤ (∑ x, ∑ y, W x y) + 2)
    (n : ℕ) (f : Fin n → TorusModel.E d l) :
    |(G (endpL d l n f) (W_H_push d l β n f)) ^ 2| ≤ 16 * (2 : ℝ) ^ n := by
  rw [abs_of_nonneg (sq_nonneg _)]
  have hnn : ∀ x y, 0 ≤ W_H_push d l β n f x y := fun x y => by
    unfold W_H_push W_H_raw; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
  have htot : ∑ x : TorusModel.X d l, ∑ y : TorusModel.X d l, W_H_push d l β n f x y ≤ (n : ℝ) := by
    unfold W_H_push
    have hbij_tot : ∑ x : TorusModel.X d l, ∑ y : TorusModel.X d l, W_H_raw d l β n f ((endpL d l n f)⁻¹ x) ((endpL d l n f)⁻¹ y) =
        ∑ x : TorusModel.X d l, ∑ y : TorusModel.X d l, W_H_raw d l β n f x y := by
      trans ∑ x : TorusModel.X d l, ∑ y : TorusModel.X d l, W_H_raw d l β n f ((endpL d l n f)⁻¹ x) y
      · refine Finset.sum_congr rfl fun x _ => Equiv.sum_comp (endpL d l n f)⁻¹ (fun y => W_H_raw d l β n f ((endpL d l n f)⁻¹ x) y)
      · exact Equiv.sum_comp (endpL d l n f)⁻¹ (fun x => ∑ y : TorusModel.X d l, W_H_raw d l β n f x y)
    rw [hbij_tot, sum_W_H_raw_eq]
    have h1 : (∑ j : Fin n, if (runL d l n f j.val)⁻¹ (f j).1 ∈ (Finset.univ : Finset _) ∧
        (runL d l n f j.val)⁻¹ (TorusModel.step d l (f j) (f j).1) ∈ (Finset.univ : Finset _) then (1 : ℝ) else 0) = (n : ℝ) := by simp
    rw [h1]
    have hden1 : (1 : ℝ) ≤ β * (d : ℝ) * (TorusModel.V d l : ℝ) := by
      have hV1 : (1 : ℝ) ≤ (TorusModel.V d l : ℝ) := by unfold TorusModel.V; exact_mod_cast Nat.one_le_pow d (l + 3) (by omega)
      have hd1r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hβd : (1 : ℝ) ≤ β * (d : ℝ) := by nlinarith
      nlinarith
    exact (div_le_div_of_nonneg_left (Nat.cast_nonneg n) zero_lt_one hden1).trans_eq (div_one _)
  have h1 : |G (endpL d l n f) (W_H_push d l β n f)| ≤ (n : ℝ) + 2 := (hG _ _ hnn).trans (by linarith)
  have h2 : (G (endpL d l n f) (W_H_push d l β n f)) ^ 2 ≤ ((n : ℝ) + 2) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hn2 : ((n : ℝ) + 2) ^ 2 ≤ 16 * (2 : ℝ) ^ n := by
    clear h2 h1 htot hnn f
    induction n with
    | zero => norm_num
    | succ m ih =>
      by_cases hm : m ≤ 3
      · interval_cases m <;> norm_num
      · push_cast
        have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 4 ≤ m)
        have h2m : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := pow_succ' 2 m
        rw [h2m]; nlinarith only [ih, hm4]
  exact h2.trans hn2

lemma seqAvg_pow_exp_bd {d l : ℕ} {u B : ℝ} (hu : 0 ≤ u) (hB : 0 ≤ B)
    (φ : ∀ n : ℕ, (Fin n → TorusModel.E d l) → ℝ)
    (hnn : ∀ n f, 0 ≤ φ n f) (hφ : ∀ n f, φ n f ≤ B * (2 : ℝ) ^ n) :
    |PoissonInsertion.seqAvg d l u φ| ≤ B * Real.exp ((d : ℝ) * (TorusModel.V d l : ℝ) * u) := by
  have hpos_avg : 0 ≤ PoissonInsertion.seqAvg d l u φ := by
    unfold PoissonInsertion.seqAvg
    exact mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun n => mul_nonneg (by positivity) (Finset.sum_nonneg fun f _ => hnn n f))
  rw [abs_of_nonneg hpos_avg]
  have hcardE : Fintype.card (TorusModel.E d l) = d * TorusModel.V d l := by
    simp [TorusModel.E, TorusModel.X, TorusModel.V, ZMod.card, mul_comm]
  unfold PoissonInsertion.seqAvg
  have hts1 := summable_seqAvg_of_pow_bound d l u φ hB (by norm_num : (0 : ℝ) ≤ 2) (fun n f => by rw [abs_of_nonneg (hnn n f)]; exact hφ n f)
  have hts2 : Summable (fun n : ℕ => B * ((2 * (d : ℝ) * (TorusModel.V d l : ℝ) * u) ^ n / (n.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial _).mul_left B
  have hsum := hts1.tsum_le_tsum (fun n => by
    calc u ^ n / (n.factorial : ℝ) * ∑ f : Fin n → TorusModel.E d l, φ n f
        ≤ u ^ n / (n.factorial : ℝ) * ∑ _f : Fin n → TorusModel.E d l, (B * (2 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun f _ => hφ n f) (by positivity)
      _ = B * ((2 * (d : ℝ) * (TorusModel.V d l : ℝ) * u) ^ n / (n.factorial : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, hcardE, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_pow, Nat.cast_mul, mul_pow, mul_pow, mul_pow]; ring) hts2
  have hexp_eq : Real.exp (2 * (d : ℝ) * (TorusModel.V d l : ℝ) * u) =
      ∑' n : ℕ, (2 * (d : ℝ) * (TorusModel.V d l : ℝ) * u) ^ n / (n.factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [tsum_mul_left, ← hexp_eq] at hsum
  calc Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * u) * _
      ≤ Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * u) * (B * Real.exp (2 * (d : ℝ) * (TorusModel.V d l : ℝ) * u)) :=
        mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
    _ = B * Real.exp ((d : ℝ) * (TorusModel.V d l : ℝ) * u) := by
        rw [← mul_assoc, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]; congr 1; ring_nf

end BridgeRewiring

end

end Conjectures.EdgePublic.TothBridgeContactMeasures.SeqAvgBridgePrep

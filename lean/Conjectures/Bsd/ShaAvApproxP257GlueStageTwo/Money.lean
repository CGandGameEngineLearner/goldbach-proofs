import Mathlib
import Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Schedule

/-!
Hand-proved asymptotic facts about the platform scale `ParamV`, replacing the
custom `money` tactic of OAI `ShaAV/Seed`.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Asym

open Conjectures.Bsd.ShaAvCoarseV1.SAV Filter Real

variable (u : ParamV)

/-- Increment large enough for log relative degrees. -/
def stepCost : ℝ := u.L ^ (1.02 : ℝ)

set_option maxRecDepth 100000 in
theorem L_eq_logX : u.L = 100 * Real.log u.X := by
  change u.base.h * 100 = _
  change Real.log u.base.X * 100 = _
  ring

set_option maxRecDepth 100000 in
theorem t_le_L : (u.t : ℝ) ≤ u.L := by
  change (u.t : ℝ) ≤ u.base.h * 100
  rw [p_h_eq]
  have : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have ht : (0 : ℝ) ≤ u.t := by positivity
  nlinarith

set_option maxRecDepth 100000 in
theorem L_le_t : u.L ≤ 70 * u.t := by
  change u.base.h * 100 ≤ 70 * (u.t : ℝ)
  rw [p_h_eq]
  have : Real.log 2 ≤ 7 / 10 := by
    have := Real.log_two_lt_d9; linarith
  have ht : (0 : ℝ) ≤ u.t := by positivity
  change (u.base.t : ℝ) * Real.log 2 * 100 ≤ 70 * (u.base.t : ℝ)
  nlinarith

set_option maxRecDepth 100000 in
theorem t_ge_exp : Real.exp 1e100 ≤ (u.t : ℝ) := u.base.t_big

set_option maxRecDepth 100000 in
theorem one_le_t : (1 : ℝ) ≤ u.t := le_trans (one_le_pow₀ (by norm_num)) (V.t_ge u)

set_option maxRecDepth 100000 in
theorem one_le_L : 1 ≤ u.L := (one_le_t u).trans (t_le_L u)

set_option maxRecDepth 100000 in
theorem Y_le_L : (u.Y : ℝ) ≤ u.L := (V.Y_le_t u).trans (t_le_L u)

set_option maxRecDepth 100000 in
theorem one_le_Y : (1 : ℝ) ≤ u.Y := le_trans (one_le_pow₀ (by norm_num)) (V.Y_ge u)

set_option maxRecDepth 100000 in
/-- The key smallness of `Y`: `Y ≤ L ^ 1e-8`. -/
theorem Y_le_Lrpow : (u.Y : ℝ) ≤ u.L ^ (1e-8 : ℝ) :=
  u.y_small.trans (Real.rpow_le_rpow (by positivity) (t_le_L u) (by norm_num))

set_option maxRecDepth 100000 in
theorem X_ge : (10 : ℝ) ^ 100 ≤ u.X := (V.t_ge u).trans (V.t_lt_X u).le

set_option maxRecDepth 100000 in
theorem L_le_sqrtX : u.L ≤ 200 * Real.sqrt u.X := by
  rw [L_eq_logX]
  have hX := V.X_pos u
  have := Real.log_le_rpow_div hX.le (show (0 : ℝ) < 1 / 2 by norm_num)
  rw [← Real.sqrt_eq_rpow] at this
  linarith

set_option maxRecDepth 100000 in
theorem L_sq_le_X : u.L ^ 2 ≤ 40000 * u.X := by
  have h1 := L_le_sqrtX u
  have h0 : 0 ≤ u.L := (L_pos_aux u).le
  have hs : Real.sqrt u.X ^ 2 = u.X := Real.sq_sqrt (V.X_pos u).le
  calc u.L ^ 2 ≤ (200 * Real.sqrt u.X) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = 40000 * u.X := by rw [mul_pow, hs]; norm_num
where L_pos_aux (u : ParamV) : 0 < u.L := V.L_pos u

set_option maxRecDepth 100000 in
theorem L_le_X : u.L ≤ u.X := by
  have h1 := L_sq_le_X u
  have hX := X_ge u
  have hX0 := V.X_pos u
  have h0 : 0 ≤ u.L := (V.L_pos u).le
  have : 40000 * u.X ≤ u.X ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith [show (40000 : ℝ) ≤ 10 ^ 100 by norm_num]) hX0.le
  nlinarith

set_option maxRecDepth 100000 in
theorem two_le_dim1 : (2 : ℝ) ≤ 1 + u.dim := by
  have : (1 : ℝ) ≤ u.dim := by exact_mod_cast u.dim_pos
  linarith

set_option maxRecDepth 100000 in
theorem logP_eq' : Real.log u.P = (1 + u.dim) * u.L := by
  rw [V.logP_eq]
  change ((100 * (1 + u.dim) : ℕ) : ℝ) * u.base.h = (1 + u.dim) * (u.base.h * 100)
  push_cast; ring

set_option maxRecDepth 100000 in
theorem L_le_logP : u.L ≤ Real.log u.P := by
  rw [logP_eq']
  have := two_le_dim1 u
  have := (V.L_pos u).le
  nlinarith

set_option maxRecDepth 100000 in
theorem dim1_le_Y : (1 + u.dim : ℝ) ≤ 2 * u.Y := by
  have h1 : (u.dim : ℝ) ≤ u.Y := by exact_mod_cast V.dim_le_Y u
  have := one_le_Y u
  linarith

set_option maxRecDepth 100000 in
theorem logP_le : Real.log u.P ≤ 2 * u.Y * u.L := by
  rw [logP_eq']
  exact mul_le_mul_of_nonneg_right (dim1_le_Y u) (V.L_pos u).le

set_option maxRecDepth 100000 in
theorem X200_le_P : u.X ^ 200 ≤ u.P := by
  rw [V.P_eq]
  exact pow_le_pow_right₀ (V.one_le_X u) (by have := u.dim_pos; omega)

set_option maxRecDepth 100000 in
theorem X2_le_P : u.X ^ 2 ≤ u.P :=
  (pow_le_pow_right₀ (V.one_le_X u) (by norm_num)).trans (X200_le_P u)

set_option maxRecDepth 100000 in
/-- A generous comparison: `c * X ^ 2 ≤ P` for `c ≤ X ^ 100`. -/
theorem mulX2_le_P {c : ℝ} (hc : c ≤ u.X ^ 100) : c * u.X ^ 2 ≤ u.P := by
  have hX := V.one_le_X u
  calc c * u.X ^ 2 ≤ u.X ^ 100 * u.X ^ 2 :=
        mul_le_mul_of_nonneg_right hc (by positivity)
    _ = u.X ^ 102 := by rw [← pow_add]
    _ ≤ u.X ^ 200 := pow_le_pow_right₀ hX (by norm_num)
    _ ≤ u.P := X200_le_P u

set_option maxRecDepth 100000 in
theorem L_le_P : u.L ≤ u.P := (L_le_X u).trans (V.X_le_P u)

set_option maxRecDepth 100000 in
theorem Y_le_P : (u.Y : ℝ) ≤ u.P := (V.Y_lt_P u).le

set_option maxRecDepth 100000 in
theorem two_le_P : (2 : ℝ) ≤ u.P := by
  have := V.Y_lt_P u; have := one_le_Y u
  have := V.Y_ge u
  have : (2 : ℝ) ≤ 10 ^ 100 := by norm_num
  linarith

/-! ## Powers of `P` -/

set_option maxRecDepth 100000 in
theorem P_pow_mono {a b : ℕ} (h : a ≤ b) : u.P ^ a ≤ u.P ^ b :=
  pow_le_pow_right₀ (V.one_le_P u) h

set_option maxRecDepth 100000 in
/-- `P ^ a + P ^ a ≤ P ^ (a + 1)` and friends. -/
theorem P_pow_add_le {a b c : ℕ} (ha : a < c) (hb : b < c) :
    u.P ^ a + u.P ^ b ≤ u.P ^ c := by
  have hP := two_le_P u
  have h1 : u.P ^ a ≤ u.P ^ (c - 1) := P_pow_mono u (by omega)
  have h2 : u.P ^ b ≤ u.P ^ (c - 1) := P_pow_mono u (by omega)
  have h3 : u.P ^ c = u.P ^ (c - 1) * u.P := by
    rw [← pow_succ]; congr 1; omega
  have h4 : 0 ≤ u.P ^ (c - 1) := by positivity
  rw [h3]; nlinarith

set_option maxRecDepth 100000 in
theorem Y_mul_P_pow_le {a b : ℕ} (h : a < b) : (u.Y : ℝ) * u.P ^ a ≤ u.P ^ b := by
  calc (u.Y : ℝ) * u.P ^ a ≤ u.P * u.P ^ a :=
        mul_le_mul_of_nonneg_right (Y_le_P u) (by have := V.P_pos u; positivity)
    _ = u.P ^ (a + 1) := by rw [pow_succ']
    _ ≤ u.P ^ b := P_pow_mono u h


set_option maxRecDepth 100000 in
theorem one_add_X2_le_P : 1 + u.X ^ 2 ≤ u.P := by
  have hX := V.one_le_X u
  have h2 : (2 : ℝ) ≤ u.X ^ 2 := by
    have := X_ge u
    have h3 : (10 : ℝ) ^ 100 ≤ u.X ^ 2 := this.trans (le_self_pow₀ hX (by norm_num))
    linarith [show (2 : ℝ) ≤ 10 ^ 100 by norm_num]
  have h8 : u.X ^ 2 * u.X ^ 2 ≤ u.X ^ 200 := by
    rw [← pow_add]; exact pow_le_pow_right₀ hX (by norm_num)
  nlinarith [X200_le_P u]

set_option maxRecDepth 100000 in
theorem P_pow_add_X2 {a c : ℕ} (h : a < c) : u.P ^ a + u.X ^ 2 ≤ u.P ^ c := by
  have hP := V.one_le_P u
  have h1 : u.P ^ (a + 1) ≤ u.P ^ c := P_pow_mono u h
  have h2 : (1 : ℝ) ≤ u.P ^ a := one_le_pow₀ hP
  have h3 := one_add_X2_le_P u
  rw [pow_succ] at h1
  nlinarith

/-! ## Powers of `L` -/

set_option maxRecDepth 100000 in
theorem L_rpow_mono {a b : ℝ} (h : a ≤ b) : u.L ^ a ≤ u.L ^ b :=
  Real.rpow_le_rpow_of_exponent_le (one_le_L u) h

set_option maxRecDepth 100000 in
theorem L_rpow_pos (a : ℝ) : 0 < u.L ^ a := Real.rpow_pos_of_pos (V.L_pos u) a

set_option maxRecDepth 100000 in
/-- `L ^ 0.01` is huge. -/
theorem big_L_rpow : (10 : ℝ) ^ 12 ≤ u.L ^ (1e-8 : ℝ) := by
  have hY := V.Y_ge u
  have := Y_le_Lrpow u
  have : (10 : ℝ) ^ 12 ≤ 10 ^ 100 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  linarith

set_option maxRecDepth 100000 in
/-- Absorb a constant factor `c ≤ 10 ^ 12` into a gap of exponents `≥ 1e-8`. -/
theorem L_rpow_absorb {a b c : ℝ} (hab : a + 1e-8 ≤ b) (hc : c ≤ 10 ^ 12) :
    c * u.L ^ a ≤ u.L ^ b := by
  have hL := V.L_pos u
  have h1 : u.L ^ b = u.L ^ (1e-8 : ℝ) * u.L ^ (b - 1e-8) := by
    rw [← Real.rpow_add hL]; congr 1; ring
  have h2 : u.L ^ a ≤ u.L ^ (b - 1e-8) := L_rpow_mono u (by linarith)
  rw [h1]
  have h3 := big_L_rpow u
  have h4 := L_rpow_pos u a
  calc c * u.L ^ a ≤ 10 ^ 12 * u.L ^ a := by nlinarith
    _ ≤ u.L ^ (1e-8 : ℝ) * u.L ^ (b - 1e-8) :=
        mul_le_mul h3 h2 h4.le (L_rpow_pos u _).le

set_option maxRecDepth 100000 in
theorem L_eq_rpow_one : u.L = u.L ^ (1 : ℝ) := (Real.rpow_one _).symm

set_option maxRecDepth 100000 in
theorem Y_mul_L_rpow {a b : ℝ} (hab : a + 1e-8 ≤ b) : (u.Y : ℝ) * u.L ^ a ≤ u.L ^ b := by
  have hL := V.L_pos u
  calc (u.Y : ℝ) * u.L ^ a ≤ u.L ^ (1e-8 : ℝ) * u.L ^ a :=
        mul_le_mul_of_nonneg_right (Y_le_Lrpow u) (L_rpow_pos u a).le
    _ = u.L ^ (1e-8 + a) := by rw [← Real.rpow_add hL]
    _ ≤ u.L ^ b := L_rpow_mono u (by linarith)

set_option maxRecDepth 100000 in
theorem stepCost_pos : 0 < stepCost u := L_rpow_pos u _

set_option maxRecDepth 100000 in
theorem L_le_stepCost : u.L ≤ stepCost u := by
  rw [stepCost]; conv_lhs => rw [L_eq_rpow_one u]
  exact L_rpow_mono u (by norm_num)

set_option maxRecDepth 100000 in
theorem Y_le_stepCost : (u.Y : ℝ) ≤ stepCost u := (Y_le_L u).trans (L_le_stepCost u)

set_option maxRecDepth 100000 in
theorem L_rpow_le_X2 {a : ℝ} (ha : a ≤ 2) : u.L ^ a ≤ u.X ^ 2 := by
  have h1 : u.L ^ a ≤ u.L ^ (2 : ℝ) := L_rpow_mono u ha
  rw [Real.rpow_two] at h1
  exact h1.trans (pow_le_pow_left₀ (V.L_pos u).le (L_le_X u) 2)

set_option maxRecDepth 100000 in
theorem L_rpow_le_P {a : ℝ} (ha : a ≤ 2) : u.L ^ a ≤ u.P :=
  (L_rpow_le_X2 u ha).trans (X2_le_P u)

set_option maxRecDepth 100000 in
theorem stepCost_le_P : stepCost u ≤ u.P := L_rpow_le_P u (by norm_num)

set_option maxRecDepth 100000 in
theorem L_mul_sqrtL : u.L * Real.sqrt u.L = u.L ^ (1.5 : ℝ) := by
  have hL := V.L_pos u
  rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hL.le (by norm_num)]
  norm_num

end Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Asym

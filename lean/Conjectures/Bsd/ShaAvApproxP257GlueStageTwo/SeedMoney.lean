import Mathlib
import Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Budget

/-!
Hand-proved asymptotic inequalities replacing the `money` calls of OAI
`ShaAV/Seed/{Prelim,Center,Pay,Extract,Harvest,GlobalTuple,Roots,End}`.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Asym

open Conjectures.Bsd.ShaAvCoarseV1.SAV Filter Real

variable (u : ParamV)

set_option maxRecDepth 100000 in
theorem Y_pow_le (k : ℕ) : (u.Y : ℝ) ^ k ≤ u.L ^ ((k : ℝ) * 1e-8) := by
  have hL := (V.L_pos u).le
  calc (u.Y : ℝ) ^ k ≤ (u.L ^ (1e-8 : ℝ)) ^ k :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (Y_le_Lrpow u) k
    _ = u.L ^ ((k : ℝ) * 1e-8) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hL, mul_comm]

set_option maxRecDepth 100000 in
theorem cYL_le {k : ℕ} {c a b : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 10 ^ 12)
    (hab : a + (k : ℝ) * 1e-8 + 1e-8 ≤ b) : c * (u.Y : ℝ) ^ k * u.L ^ a ≤ u.L ^ b := by
  have hL := V.L_pos u
  have h1 : c * (u.Y : ℝ) ^ k * u.L ^ a ≤ c * u.L ^ ((k : ℝ) * 1e-8) * u.L ^ a :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Y_pow_le u k) hc0)
      (Real.rpow_nonneg hL.le _)
  have h2 : c * u.L ^ ((k : ℝ) * 1e-8) * u.L ^ a = c * u.L ^ ((k : ℝ) * 1e-8 + a) := by
    rw [mul_assoc, ← Real.rpow_add hL]
  rw [h2] at h1
  exact h1.trans (L_rpow_absorb u (by linarith) hc)

set_option maxRecDepth 100000 in
theorem Y_mul_Y_le_L : (u.Y : ℝ) * u.Y ≤ u.L := by
  have h := cYL_le u (k := 2) (c := 1) (a := 0) (b := 1) (by norm_num) (by norm_num)
    (by norm_num)
  rw [Real.rpow_zero, Real.rpow_one, one_mul, mul_one, sq] at h
  exact h

set_option maxRecDepth 100000 in
theorem cY_le_L {c : ℝ} (hc : c ≤ 10 ^ 100) : c * u.Y ≤ u.L := by
  have hY := V.Y_ge u
  have h0 : (0 : ℝ) ≤ u.Y := Nat.cast_nonneg _
  have : c * u.Y ≤ u.Y * u.Y := mul_le_mul_of_nonneg_right (hc.trans hY) h0
  exact this.trans (Y_mul_Y_le_L u)

set_option maxRecDepth 100000 in
theorem cY_le_X {c : ℝ} (hc : c ≤ 10 ^ 100) : c * u.Y ≤ u.X :=
  (cY_le_L u hc).trans (L_le_X u)

set_option maxRecDepth 100000 in
theorem le_X_pow {c : ℝ} (hc : c ≤ 10 ^ 100) {n : ℕ} (hn : 1 ≤ n) : c ≤ u.X ^ n :=
  hc.trans ((X_ge u).trans (le_self_pow₀ (V.one_le_X u) (by omega)))

set_option maxRecDepth 100000 in
theorem big_P : (10 : ℝ) ^ 100 ≤ u.P := (V.Y_ge u).trans (Y_le_P u)

set_option maxRecDepth 100000 in
theorem Y_lt_ell : (u.Y : ℝ) < ell u := by
  rw [ell_eq]
  exact (V.Y_lt_P u).trans_le (le_self_pow₀ (V.one_le_P u) (by norm_num))

set_option maxRecDepth 100000 in
theorem Y_lt_ell_nat : u.Y < ell u := by exact_mod_cast Y_lt_ell u

set_option maxRecDepth 100000 in
theorem Y_le_ell_nat : u.Y ≤ ell u := (Y_lt_ell_nat u).le

set_option maxRecDepth 100000 in
theorem ell_sub_Y_pos : 0 < ell u - u.Y := Nat.sub_pos_of_lt (Y_lt_ell_nat u)

set_option maxRecDepth 100000 in
theorem one_le_ell : (1 : ℝ) ≤ ell u := Nat.one_le_cast.mpr (ell_pos u)

set_option maxRecDepth 100000 in
theorem Y_ordSw_le : u.Y * (ordSw u + 1) ≤ ell u := by
  have h : ((u.Y * (ordSw u + 1) : ℕ) : ℝ) ≤ ell u := by
    push_cast
    rw [ell_ordSw]
    have ho : (1 : ℝ) ≤ ordSw u := Nat.one_le_cast.mpr (ordSw_pos u)
    have h2 : 2 * (u.Y : ℝ) ≤ u.X ^ 100 :=
      (cY_le_X u (by norm_num)).trans (le_self_pow₀ (V.one_le_X u) (by norm_num))
    have h0 : (0 : ℝ) ≤ u.Y := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ ordSw u),
      mul_le_mul_of_nonneg_left ho h0]
  exact_mod_cast h

set_option maxRecDepth 100000 in
theorem cP_le_ell {c : ℝ} (hc : c ≤ 10 ^ 100) : c * u.P ≤ ell u := by
  rw [ell_eq]
  have hP := V.P_pos u
  calc c * u.P ≤ u.P * u.P := mul_le_mul_of_nonneg_right (hc.trans (big_P u)) hP.le
    _ = u.P ^ 2 := (sq _).symm
    _ ≤ u.P ^ 300 := P_pow_mono u (by norm_num)

set_option maxRecDepth 100000 in
theorem one_le_D : (1 : ℝ) ≤ u.D := Nat.one_le_cast.mpr (V.D_pos u)

set_option maxRecDepth 100000 in
theorem D2_pos : (0 : ℝ) < (u.D : ℝ) ^ 2 := pow_pos (by linarith [one_le_D u]) 2

set_option maxRecDepth 100000 in
theorem inv_D2_le_one : ((u.D : ℝ) ^ 2)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_D u))

set_option maxRecDepth 100000 in
theorem ord_height {a b : ℝ} (ha : a ≤ ((u.D : ℝ) ^ 2)⁻¹)
    (hb : (u.D : ℝ) ^ 2 * b ≤ u.X ^ 2 * u.P) : 2 * (a + b) ≤ u.P ^ 2 / (u.D : ℝ) ^ 2 := by
  have hD := D2_pos u
  rw [le_div_iff₀ hD]
  have h1 : a * (u.D : ℝ) ^ 2 ≤ 1 := by
    calc a * (u.D : ℝ) ^ 2 ≤ ((u.D : ℝ) ^ 2)⁻¹ * (u.D : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right ha hD.le
      _ = 1 := inv_mul_cancel₀ hD.ne'
  have h4 : 4 * u.X ^ 2 ≤ u.P := mulX2_le_P u (le_X_pow u (by norm_num) (by norm_num))
  have hP := V.P_pos u
  have h2 := two_le_P u
  have h5 : 4 * u.X ^ 2 * u.P ≤ u.P * u.P := mul_le_mul_of_nonneg_right h4 hP.le
  have h6 : 2 * 2 ≤ u.P * u.P := mul_le_mul h2 h2 (by norm_num) hP.le
  have e : 2 * (a + b) * (u.D : ℝ) ^ 2 = 2 * (a * (u.D : ℝ) ^ 2) + 2 * ((u.D : ℝ) ^ 2 * b) := by
    ring
  rw [e, sq u.P]
  nlinarith

set_option maxRecDepth 100000 in
theorem sw_height {a b : ℝ} (ha : a ≤ ((u.D : ℝ) ^ 2)⁻¹) (hb : b ≤ u.X ^ 2 * 1) :
    2 * (a + b) ≤ u.X ^ 20 := by
  have h1 := inv_D2_le_one u
  have hX := V.one_le_X u
  have h2 : (1 : ℝ) ≤ u.X ^ 2 := one_le_pow₀ hX
  have h3 : 4 * u.X ^ 2 ≤ u.X ^ 20 := by
    have : (4 : ℝ) ≤ u.X ^ 18 := le_X_pow u (by norm_num) (by norm_num)
    calc 4 * u.X ^ 2 ≤ u.X ^ 18 * u.X ^ 2 := mul_le_mul_of_nonneg_right this (by positivity)
      _ = u.X ^ 20 := by rw [← pow_add]
  linarith

set_option maxRecDepth 100000 in
theorem one_sub_P200_nonneg : 0 ≤ 1 - (u.P ^ 200)⁻¹ :=
  sub_nonneg.mpr (inv_le_one_of_one_le₀ (one_le_pow₀ (V.one_le_P u)))

set_option maxRecDepth 100000 in
theorem half_le_one_sub_loss : (1 : ℝ) / 2 ≤ 1 - loss u := by
  have h : (2 : ℝ) ≤ u.P ^ 210 :=
    (two_le_P u).trans (le_self_pow₀ (V.one_le_P u) (by norm_num))
  have : loss u ≤ 1 / 2 := by
    unfold loss
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h
  linarith

set_option maxRecDepth 100000 in
theorem log_ell_le_ell : Real.log (ell u) ≤ ell u :=
  (Real.log_le_sub_one_of_pos (by linarith [one_le_ell u])).trans (by linarith)

set_option maxRecDepth 100000 in
theorem harvest_final {C R : ℝ} (hc' : C ≤ u.Y) (hr : 1 ≤ R) :
    C * (4 * u.X * R * ell u) ≤ (1 - loss u) * ell u * (u.X ^ 2 * R) := by
  have hX := V.X_pos u
  have hK : 0 ≤ u.X * R * ell u :=
    mul_nonneg (mul_nonneg hX.le (by linarith)) (Nat.cast_nonneg _)
  have h8 : 8 * C ≤ u.X :=
    (by linarith : 8 * C ≤ 8 * (u.Y : ℝ)).trans (cY_le_X u (by norm_num))
  have hl := half_le_one_sub_loss u
  have e1 : C * (4 * u.X * R * ell u) = (4 * C) * (u.X * R * ell u) := by ring
  have e2 : (1 - loss u) * ell u * (u.X ^ 2 * R) =
      ((1 - loss u) * u.X) * (u.X * R * ell u) := by ring
  rw [e1, e2]
  apply mul_le_mul_of_nonneg_right _ hK
  nlinarith [mul_le_mul_of_nonneg_right hl hX.le]

set_option maxRecDepth 100000 in
theorem log_ell : Real.log (ell u) ≤ u.L ^ (1.01 : ℝ) := by
  rw [ell_eq, Real.log_pow]
  have h1 := logP_le u
  have h2 := cYL_le u (k := 1) (c := 600) (a := 1) (b := 1.01) (by norm_num) (by norm_num)
    (by norm_num)
  rw [pow_one, Real.rpow_one] at h2
  push_cast
  nlinarith

set_option maxRecDepth 100000 in
theorem root_logdeg {e : ℕ} (he0 : 0 < e) (he : e ≤ u.Y) :
    Real.log ((e : ℝ) * (ell u : ℝ) ^ u.dim) ≤ stepCost u := by
  have hepos : (0 : ℝ) < e := by exact_mod_cast he0
  have hl : (0 : ℝ) < ell u := by linarith [one_le_ell u]
  rw [Real.log_mul hepos.ne' (pow_pos hl _).ne', Real.log_pow]
  have heY : (e : ℝ) ≤ u.Y := by exact_mod_cast he
  have h1 : Real.log e ≤ u.Y := (Real.log_le_sub_one_of_pos hepos).trans (by linarith)
  have h2 : (u.dim : ℝ) * Real.log (ell u) ≤ u.Y * u.L ^ (1.01 : ℝ) :=
    mul_le_mul (by exact_mod_cast V.dim_le_Y u) (log_ell u)
      (Real.log_nonneg (one_le_ell u)) (Nat.cast_nonneg _)
  have h3 : (1 : ℝ) ≤ u.L ^ (1.01 : ℝ) := Real.one_le_rpow (one_le_L u) (by norm_num)
  have h4 : (u.Y : ℝ) ≤ u.Y * u.L ^ (1.01 : ℝ) := le_mul_of_one_le_right (Nat.cast_nonneg _) h3
  have h5 := cYL_le u (k := 1) (c := 2) (a := 1.01) (b := 1.02) (by norm_num) (by norm_num)
    (by norm_num)
  rw [pow_one] at h5
  unfold stepCost
  linarith

set_option maxRecDepth 100000 in
theorem two_X_le_P : 2 * u.X ≤ u.P := by
  have hX := X_ge u
  have : 2 * u.X ≤ u.X ^ 2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by linarith [show (2 : ℝ) ≤ 10 ^ 100 by norm_num])
      (V.X_pos u).le
  exact this.trans (X2_le_P u)

set_option maxRecDepth 100000 in
theorem root_cost {C R h A : ℝ} (hc : 1 ≤ C) (hc' : C ≤ u.Y) (hr : 1 ≤ R) (hr' : R ≤ u.P)
    (hA0 : 0 ≤ A) (hA : A ≤ ell u) (hh0 : 0 ≤ h) (hh : h ≤ u.X ^ 2 * R) :
    C * (A + 2 * u.X * R * ell u + ell u * h + Real.log (ell u) ^ 2) ≤ u.P ^ 320 := by
  have hP := V.one_le_P u
  have hP0 := V.P_pos u
  have hE : (ell u : ℝ) = u.P ^ 300 := ell_eq u
  have hX2 := X2_le_P u
  have h2X := two_X_le_P u
  have hl0 : 0 ≤ Real.log (ell u) := Real.log_nonneg (one_le_ell u)
  have hlog : Real.log (ell u) ≤ u.P := (log_ell u).trans (L_rpow_le_P u (by norm_num))
  have hE0 : (0 : ℝ) ≤ ell u := Nat.cast_nonneg _
  have hR0 : (0 : ℝ) ≤ R := by linarith
  have t1 : 2 * u.X * R ≤ u.P * u.P := mul_le_mul h2X hr' hR0 hP0.le
  have t1' : 2 * u.X * R * ell u ≤ u.P * u.P * ell u := mul_le_mul_of_nonneg_right t1 hE0
  have t2 : u.X ^ 2 * R ≤ u.P * u.P := mul_le_mul hX2 hr' hR0 hP0.le
  have t2' : ell u * h ≤ ell u * (u.P * u.P) := mul_le_mul_of_nonneg_left (hh.trans t2) hE0
  have t3 : Real.log (ell u) ^ 2 ≤ u.P ^ 2 := pow_le_pow_left₀ hl0 hlog 2
  have q1 : u.P * u.P * ell u = u.P ^ 302 := by rw [hE, ← sq, ← pow_add]
  have q2 : ell u * (u.P * u.P) = u.P ^ 302 := by rw [hE, ← sq, ← pow_add]
  have q3 : u.P ^ 2 ≤ u.P ^ 302 := P_pow_mono u (by norm_num)
  have q4 : u.P ^ 300 ≤ u.P ^ 302 := P_pow_mono u (by norm_num)
  have hS0 : 0 ≤ A + 2 * u.X * R * ell u + ell u * h + Real.log (ell u) ^ 2 := by
    have : 0 ≤ 2 * u.X * R * ell u := mul_nonneg (mul_nonneg (by linarith [V.X_pos u]) hR0) hE0
    have : 0 ≤ ell u * h := mul_nonneg hE0 hh0
    positivity
  have hS : A + 2 * u.X * R * ell u + ell u * h + Real.log (ell u) ^ 2 ≤ 4 * u.P ^ 302 := by
    rw [hE] at hA
    linarith
  have h4 : 4 * u.P ^ 302 ≤ u.P ^ 303 := by
    rw [pow_succ]
    have : (4 : ℝ) ≤ u.P := (show (4 : ℝ) ≤ 10 ^ 100 by norm_num).trans (big_P u)
    have : (0 : ℝ) ≤ u.P ^ 302 := by positivity
    nlinarith
  have hY : (u.Y : ℝ) ≤ u.P := Y_le_P u
  calc C * (A + 2 * u.X * R * ell u + ell u * h + Real.log (ell u) ^ 2)
      ≤ u.P * (u.P ^ 303) := mul_le_mul (hc'.trans hY) (hS.trans h4) hS0 hP0.le
    _ = u.P ^ 304 := by rw [← pow_succ']
    _ ≤ u.P ^ 320 := P_pow_mono u (by norm_num)

set_option maxRecDepth 100000 in
theorem round_dim {k : ℕ} (hk : k ≤ u.Y) :
    (k : ℝ) * Real.log ((ell u : ℝ) + 1) ≤ ell u := by
  have hE1 := one_le_ell u
  have hlog : Real.log ((ell u : ℝ) + 1) ≤ 1 + u.L ^ (1.01 : ℝ) := by
    have h1 : Real.log ((ell u : ℝ) + 1) ≤ Real.log (2 * ell u) :=
      Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at h1
    have := Real.log_two_lt_d9
    have := log_ell u
    linarith
  have hl0 : 0 ≤ Real.log ((ell u : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hkY : (k : ℝ) ≤ u.Y := by exact_mod_cast hk
  have h1 : (k : ℝ) * Real.log ((ell u : ℝ) + 1) ≤ u.Y * (1 + u.L ^ (1.01 : ℝ)) :=
    mul_le_mul hkY hlog hl0 (Nat.cast_nonneg _)
  have h3 : (1 : ℝ) ≤ u.L ^ (1.01 : ℝ) := Real.one_le_rpow (one_le_L u) (by norm_num)
  have h5 := cYL_le u (k := 1) (c := 2) (a := 1.01) (b := 1.02) (by norm_num) (by norm_num)
    (by norm_num)
  rw [pow_one] at h5
  have h6 : u.L ^ (1.02 : ℝ) ≤ u.P := L_rpow_le_P u (by norm_num)
  have h7 : u.P ≤ ell u := by
    have := cP_le_ell u (c := 1) (by norm_num)
    linarith
  have h8 : (u.Y : ℝ) ≤ u.Y * u.L ^ (1.01 : ℝ) := le_mul_of_one_le_right (Nat.cast_nonneg _) h3
  nlinarith

set_option maxRecDepth 100000 in
theorem four_ell_le {R : ℝ} (hr : 1 ≤ R) : 4 * ell u ≤ u.X * R * ell u := by
  have hE0 : (0 : ℝ) ≤ ell u := Nat.cast_nonneg _
  have h4 : (4 : ℝ) ≤ u.X := le_X_pow u (n := 1) (by norm_num) le_rfl |>.trans_eq (pow_one _)
  have : 4 ≤ u.X * R := by nlinarith [mul_le_mul_of_nonneg_left hr (V.X_pos u).le]
  exact mul_le_mul_of_nonneg_right this hE0

set_option maxRecDepth 100000 in
theorem two_logp_le {p : ℕ} (hp : Real.log p ≤ 2 * u.P) : 2 * Real.log p ≤ ell u := by
  have := cP_le_ell u (c := 4) (by norm_num)
  linarith

set_option maxRecDepth 100000 in
theorem two_logq_le {q : ℕ} (hq : Real.log q ≤ u.Y) : 2 * Real.log q ≤ ell u := by
  have := cP_le_ell u (c := 2) (by norm_num)
  have := Y_le_P u
  linarith

set_option maxRecDepth 100000 in
theorem end_mono {c : ℕ} (hc : c ≤ u.Y) : (c : ℝ) * ell u ≤ u.X * 1 * ell u := by
  have hcY : (c : ℝ) ≤ u.Y := by exact_mod_cast hc
  have := (V.Y_lt_X u).le
  rw [mul_one]
  exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

set_option maxRecDepth 100000 in
theorem pay_bound {m e : ℕ} {C : ℝ} {p : ℕ} (hc : C ≤ u.Y) (he : e ≤ u.Y)
    (hp : Real.log p ≤ 2 * u.P) (hp0 : 0 ≤ Real.log p) (hm : m ≤ ell u) :
    ((m * e : ℕ) : ℝ) * Real.log p + C * ell u ≤ u.X * u.P * ell u := by
  have hE0 : (0 : ℝ) ≤ ell u := Nat.cast_nonneg _
  have hY0 : (0 : ℝ) ≤ u.Y := Nat.cast_nonneg _
  have hP := V.one_le_P u
  have hme : ((m * e : ℕ) : ℝ) ≤ ell u * u.Y := by
    push_cast
    exact mul_le_mul (by exact_mod_cast hm) (by exact_mod_cast he) (Nat.cast_nonneg _) hE0
  have t1 : ((m * e : ℕ) : ℝ) * Real.log p ≤ (ell u * u.Y) * (2 * u.P) :=
    mul_le_mul hme hp hp0 (mul_nonneg hE0 hY0)
  have t2 : C * ell u ≤ u.Y * ell u := mul_le_mul_of_nonneg_right hc hE0
  have t3 : (u.Y : ℝ) * ell u ≤ u.Y * ell u * u.P := le_mul_of_one_le_right (mul_nonneg hY0 hE0) hP
  have t4 : 3 * (u.Y : ℝ) ≤ u.X := cY_le_X u (by norm_num)
  have t5 : 3 * (u.Y : ℝ) * (u.P * ell u) ≤ u.X * (u.P * ell u) :=
    mul_le_mul_of_nonneg_right t4 (mul_nonneg (by linarith) hE0)
  nlinarith

set_option maxRecDepth 100000 in
theorem input_money {C : ℝ} {M : ℕ} (hc : C ≤ u.Y) (hlog : Real.log M ≤ u.P ^ 103)
    (hM : 1 ≤ M) : C * (1 + Real.log M) ^ 2 ≤ u.P ^ 207 := by
  have hl0 : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
  have hP := V.one_le_P u
  have h1 : (1 : ℝ) ≤ u.P ^ 103 := one_le_pow₀ hP
  have h2 : (1 + Real.log M) ^ 2 ≤ (2 * u.P ^ 103) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h3 : (2 * u.P ^ 103) ^ 2 = 4 * u.P ^ 206 := by ring
  have h4 : 4 * (u.Y : ℝ) ≤ u.P := (cY_le_X u (by norm_num)).trans (V.X_le_P u)
  have hY0 : (0 : ℝ) ≤ u.Y := Nat.cast_nonneg _
  have h5 : (0 : ℝ) ≤ u.P ^ 206 := by positivity
  calc C * (1 + Real.log M) ^ 2 ≤ u.Y * (4 * u.P ^ 206) :=
        mul_le_mul hc (h2.trans_eq h3) (by positivity) hY0
    _ = (4 * u.Y) * u.P ^ 206 := by ring
    _ ≤ u.P * u.P ^ 206 := mul_le_mul_of_nonneg_right h4 h5
    _ = u.P ^ 207 := by rw [← pow_succ']

set_option maxRecDepth 100000 in
/-- `log D = B * log P`. -/
theorem log_D : Real.log (u.D : ℝ) = (Param.B : ℝ) * Real.log u.P := by
  rw [V.D_real, Real.log_pow]

set_option maxRecDepth 100000 in
theorem log_D_le : Real.log (u.D : ℝ) ≤ 4 * 10 ^ 8 * u.Y * u.L := by
  rw [log_D]
  have h1 := logP_le u
  have hB : (Param.B : ℝ) = 2 * 10 ^ 8 := by unfold Param.B; norm_num
  rw [hB]
  have hl : 0 ≤ Real.log u.P := Real.log_nonneg (V.one_le_P u)
  nlinarith

set_option maxRecDepth 100000 in
theorem log_D_nonneg : 0 ≤ Real.log (u.D : ℝ) := Real.log_nonneg (one_le_D u)

set_option maxRecDepth 100000 in
theorem log_grid_aux : ((2 * u.dim) ^ 2 : ℕ) * Real.log (u.D : ℝ) ≤ stepCost u := by
  have hdY : (u.dim : ℝ) ≤ u.Y := by exact_mod_cast V.dim_le_Y u
  have hd0 : (0 : ℝ) ≤ u.dim := Nat.cast_nonneg _
  have h1 : (((2 * u.dim) ^ 2 : ℕ) : ℝ) ≤ 4 * (u.Y : ℝ) ^ 2 := by
    push_cast
    nlinarith [mul_le_mul hdY hdY hd0 (by linarith)]
  have h2 := log_D_le u
  have h3 := log_D_nonneg u
  have h4 : (((2 * u.dim) ^ 2 : ℕ) : ℝ) * Real.log (u.D : ℝ) ≤
      (4 * (u.Y : ℝ) ^ 2) * (4 * 10 ^ 8 * u.Y * u.L) :=
    mul_le_mul h1 h2 h3 (by positivity)
  have h5 := cYL_le u (k := 3) (c := 16 * 10 ^ 8) (a := 1) (b := 1.02) (by norm_num)
    (by norm_num) (by norm_num)
  rw [Real.rpow_one] at h5
  unfold stepCost
  have e : (4 * (u.Y : ℝ) ^ 2) * (4 * 10 ^ 8 * u.Y * u.L) = 16 * 10 ^ 8 * (u.Y : ℝ) ^ 3 * u.L := by
    ring
  linarith

set_option maxRecDepth 100000 in
theorem log_grid : Real.log ((u.D ^ ((2 * u.dim) ^ 2) : ℕ) : ℝ) ≤ stepCost u := by
  rw [Nat.cast_pow, Real.log_pow]
  exact log_grid_aux u

set_option maxRecDepth 100000 in
theorem log_division : Real.log ((u.D ^ (2 * u.dim) : ℕ) : ℝ) ≤ stepCost u := by
  rw [Nat.cast_pow, Real.log_pow]
  refine le_trans ?_ (log_grid_aux u)
  apply mul_le_mul_of_nonneg_right _ (log_D_nonneg u)
  have : 2 * u.dim ≤ (2 * u.dim) ^ 2 := Nat.le_self_pow (by norm_num) _
  exact_mod_cast this

set_option maxRecDepth 100000 in
theorem log_size {c : ℕ} (hc : c ≤ u.Y) :
    (c : ℝ) * Real.log ((ell u : ℝ) * u.D + 2) < u.P := by
  have hE1 := one_le_ell u
  have hD1 := one_le_D u
  have hl : Real.log ((ell u : ℝ) * u.D + 2) ≤ 3 + Real.log (ell u) + Real.log u.D := by
    have h1 : (ell u : ℝ) * u.D + 2 ≤ 4 * ((ell u : ℝ) * u.D) := by nlinarith
    have h2 : Real.log ((ell u : ℝ) * u.D + 2) ≤ Real.log (4 * ((ell u : ℝ) * u.D)) :=
      Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity)]
      at h2
    have : Real.log 4 ≤ 3 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
      linarith
    linarith
  have hl0 : 0 ≤ Real.log ((ell u : ℝ) * u.D + 2) := Real.log_nonneg (by nlinarith)
  have h3 := log_ell u
  have h4 := log_D_le u
  have h5 : (1 : ℝ) ≤ u.L ^ (1.01 : ℝ) := Real.one_le_rpow (one_le_L u) (by norm_num)
  have h6 : u.L ≤ u.L ^ (1.01 : ℝ) := by
    conv_lhs => rw [L_eq_rpow_one u]
    exact L_rpow_mono u (by norm_num)
  have hY1 : (1 : ℝ) ≤ u.Y := one_le_Y u
  -- log (ell D + 2) ≤ 3 + L^1.01 + 4e8 Y L ≤ (2 + 1 + 4e8) * Y * L^1.01
  have h7 : Real.log ((ell u : ℝ) * u.D + 2) ≤ 5 * 10 ^ 8 * u.Y * u.L ^ (1.01 : ℝ) := by
    have hYL : u.L ^ (1.01 : ℝ) ≤ u.Y * u.L ^ (1.01 : ℝ) := le_mul_of_one_le_left (by linarith) hY1
    have hYL' : (u.Y : ℝ) * u.L ≤ u.Y * u.L ^ (1.01 : ℝ) :=
      mul_le_mul_of_nonneg_left h6 (by linarith)
    nlinarith
  have hcY : (c : ℝ) ≤ u.Y := by exact_mod_cast hc
  have h8 : (c : ℝ) * Real.log ((ell u : ℝ) * u.D + 2) ≤
      (u.Y : ℝ) * (5 * 10 ^ 8 * u.Y * u.L ^ (1.01 : ℝ)) :=
    mul_le_mul hcY h7 hl0 (Nat.cast_nonneg _)
  have h9 := cYL_le u (k := 2) (c := 5 * 10 ^ 8) (a := 1.01) (b := 1.1) (by norm_num)
    (by norm_num) (by norm_num)
  have h10 : u.L ^ (1.1 : ℝ) ≤ u.X ^ 2 := L_rpow_le_X2 u (by norm_num)
  have h11 : u.X ^ 2 < u.P := by
    have hX := X_ge u
    have : u.X ^ 2 < u.X ^ 3 := pow_lt_pow_right₀ (by linarith [show (1 : ℝ) < 10 ^ 100 by norm_num])
      (by norm_num)
    exact this.trans_le ((pow_le_pow_right₀ (V.one_le_X u) (by norm_num)).trans (X200_le_P u))
  have e : (u.Y : ℝ) * (5 * 10 ^ 8 * u.Y * u.L ^ (1.01 : ℝ)) =
      5 * 10 ^ 8 * (u.Y : ℝ) ^ 2 * u.L ^ (1.01 : ℝ) := by ring
  linarith

set_option maxRecDepth 100000 in
theorem input_height_aux {M : ℕ} {p : ℕ} {r : ℝ} (hr : (M : ℝ) ^ 2 * r ≤ u.P ^ 207)
    (hlow : u.P ≤ Real.log p) (hple : p ≤ M) (hp : 0 < p) : r ≤ ((u.D : ℝ) ^ 2)⁻¹ := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hM : (0 : ℝ) < M := by exact_mod_cast (hp.trans_le hple)
  have hM2 : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
  have hD := D2_pos u
  have hP := V.P_pos u
  -- P^207 * D^2 ≤ M^2
  have key : u.P ^ 207 * (u.D : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by
    have hlogM : u.P ≤ Real.log M :=
      hlow.trans (Real.log_le_log hp' (by exact_mod_cast hple))
    have hlhs : Real.log (u.P ^ 207 * (u.D : ℝ) ^ 2) ≤ Real.log ((M : ℝ) ^ 2) := by
      rw [Real.log_mul (by positivity) hD.ne', Real.log_pow, Real.log_pow, Real.log_pow, log_D]
      have hB : (Param.B : ℝ) = 2 * 10 ^ 8 := by unfold Param.B; norm_num
      rw [hB]
      have h1 := logP_le u
      have hl : 0 ≤ Real.log u.P := Real.log_nonneg (V.one_le_P u)
      -- log P ≤ 2 Y L ≤ 2 L^2 ≤ 2 X^2, and 10^9 X^2 ≤ P
      have h2 : (u.Y : ℝ) * u.L ≤ u.X ^ 2 := by
        have := cYL_le u (k := 1) (c := 1) (a := 1) (b := 2) (by norm_num) (by norm_num)
          (by norm_num)
        rw [one_mul, pow_one, Real.rpow_one] at this
        exact this.trans (by
          have := L_rpow_le_X2 u (a := 2) le_rfl
          exact this)
      have h3 : 10 ^ 10 * u.X ^ 2 ≤ u.P := mulX2_le_P u (le_X_pow u (by norm_num) (by norm_num))
      push_cast
      nlinarith
    have := Real.exp_le_exp.mpr hlhs
    rwa [Real.exp_log (by positivity), Real.exp_log hM2] at this
  have h1 : r ≤ u.P ^ 207 / (M : ℝ) ^ 2 := by
    rw [le_div_iff₀ hM2]; linarith
  refine h1.trans ?_
  rw [div_le_iff₀ hM2, ← div_eq_inv_mul, le_div_iff₀ hD]
  linarith

end Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Asym

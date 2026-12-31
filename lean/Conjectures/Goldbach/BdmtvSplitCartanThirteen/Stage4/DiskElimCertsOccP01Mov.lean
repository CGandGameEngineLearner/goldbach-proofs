import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DiskElimCertOccLift

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 4 Disk Elimination — Occupied Disks `P0`/`P1` Moving Cubics
-/

namespace BdmtvSplitCartan13.Stage4

open Filter Topology Stage2
open scoped Matrix Polynomial

/-! ## Section 1: Occupied Disk `P0` (`H₂` mod `49`, `g₁ = 5 mod 7`) -/
def p0_cw2_013_Q4 : TruncSerQ 4 := ⟨![0, 0, 0, (-97 : ℚ)]⟩
def p0_cw2_013_M5 : ModSerN 5 := ⟨![0, 0, 0, 16710, 1666]⟩
def p0_cw3_013_Q5 : TruncSerQ 5 := ⟨![0, 0, 0, 0, 83]⟩
def p0_cw3_013_M5 : ModSerN 5 := ⟨![0, 0, 0, 0, 83]⟩

lemma p0_t2ChowW_013_ne (m : ℤ_[7]) (hm : m ≠ 0) :
    qcT2ChowW (0 : ℚ_[7]) 1 3 (diskParam .P0 m).1 (diskParam .P0 m).2.1 (diskParam .P0 m).2.2 ≠ 0 := by
  let pPS : PowerSeries ℤ_[7] := qcT2ChowW 0 1 3 (diskSpec .P0).xPS (diskSpec .P0).yPS (diskSpec .P0).zPS
  have hQ : toTruncSerQ7Hom 4 pPS = truncSerQToQ7 4 p0_cw2_013_Q4 := by
    have h : toTruncSerQ7Hom 4 pPS = truncSerQToQ7 4 (qcT2ChowW 0 1 3 1 (TruncSerQ.lin 4 0) wQ4_P0) := by
      simp only [pPS, qcT2ChowW, t2DenW, t2E1yw, t2E1w, t2E2yw, t2E2w, qcT2M11w, t2E3yw, qcT2M12w, qcT2M21w, t2E3w,
        map_add, map_sub, map_neg, map_mul, map_pow, map_zero, map_one, map_ofNat,
        toTruncSerQ7_P0_4.1, toTruncSerQ7_P0_4.2.1, toTruncSerQ7_P0_4.2.2]
    rw [h]; congr 1
    simp only [qcT2ChowW, zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 2 ≠ 0), zero_mul, zero_add, one_pow, one_mul, mul_one]
    have hC2_x2 : (1 : TruncSerQ 4) ^ 2 = ⟨![1, 0, 0, 0]⟩ := by apply truncSerQ_eq_of_coeff; decide +kernel
    have hC2_x3 : (1 : TruncSerQ 4) ^ 3 = ⟨![1, 0, 0, 0]⟩ := by rw [pow_succ, hC2_x2]; apply truncSerQ_eq_of_coeff; decide +kernel
    have hC2_x4 : (1 : TruncSerQ 4) ^ 4 = ⟨![1, 0, 0, 0]⟩ := by rw [pow_succ, hC2_x3]; apply truncSerQ_eq_of_coeff; decide +kernel
    have hC2_y2 : ((TruncSerQ.lin 4 0) : TruncSerQ 4) ^ 2 = ⟨![0, 0, 1, 0]⟩ := by apply truncSerQ_eq_of_coeff; decide +kernel
    have hC2_y3 : ((TruncSerQ.lin 4 0) : TruncSerQ 4) ^ 3 = ⟨![0, 0, 0, 1]⟩ := by rw [pow_succ, hC2_y2]; apply truncSerQ_eq_of_coeff; decide +kernel
    have hC2_y4 : ((TruncSerQ.lin 4 0) : TruncSerQ 4) ^ 4 = ⟨![0, 0, 0, 0]⟩ := by rw [pow_succ, hC2_y3]; apply truncSerQ_eq_of_coeff; decide +kernel
    have hC2_z2 : (wQ4_P0 : TruncSerQ 4) ^ 2 = ⟨![0, 0, 0, 0]⟩ := by apply truncSerQ_eq_of_coeff; decide +kernel
    have hC2_z3 : (wQ4_P0 : TruncSerQ 4) ^ 3 = ⟨![0, 0, 0, 0]⟩ := by rw [pow_succ, hC2_z2]; apply truncSerQ_eq_of_coeff; decide +kernel
    have hC2_z4 : (wQ4_P0 : TruncSerQ 4) ^ 4 = ⟨![0, 0, 0, 0]⟩ := by rw [pow_succ, hC2_z3]; apply truncSerQ_eq_of_coeff; decide +kernel
    dsimp only [t2E3yw, qcT2M12w, qcT2M21w, t2E3w]
    rw [hC2_x2, hC2_y2, hC2_y3, hC2_y4, hC2_z2, hC2_z3, hC2_z4]
    simp only [truncSerQ_ofNat]
    apply truncSerQ_eq_of_coeff; decide +kernel
  have hM : toModSerN 5 pPS = p0_cw2_013_M5 := by
    rcases toModSer5_coords .P0 with ⟨hx, hy, hz⟩
    have h5 : toModSer5 pPS = qcT2ChowW 0 1 3 (diskX5 .P0) (diskY5 .P0) (diskZ5 .P0) := by
      simp only [pPS, qcT2ChowW, t2DenW, t2E1yw, t2E1w, t2E2yw, t2E2w, qcT2M11w, t2E3yw, qcT2M12w, qcT2M21w, t2E3w,
        map_add, map_sub, map_neg, map_mul, map_pow, map_zero, map_one, map_ofNat, hx, hy, hz]
    rw [toModSerN5_of_toModSer5 h5]
    simp only [qcT2ChowW, zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 2 ≠ 0), zero_mul, zero_add, one_pow, one_mul, mul_one]
    apply modSerN_eq_of_coeff; decide +kernel
  rcases certify_divXPowPS_N (k := 3) (M := 2) (by omega) (by omega) pPS p0_cw2_013_Q4 hQ (by decide) p0_cw2_013_M5 hM (by decide) with
    ⟨hlt, hu, _, _, hev⟩
  have hcoe : qcT2ChowW (0 : ℚ_[7]) 1 3 (diskParam .P0 m).1 (diskParam .P0 m).2.1 (diskParam .P0 m).2.2 =
      ((evalPS (7 * m) (dvd_mul_right 7 m) pPS : ℤ_[7]) : ℚ_[7]) := by
    have h : qcT2ChowW (0 : ℤ_[7]) 1 3 (diskParam .P0 m).1 (diskParam .P0 m).2.1 (diskParam .P0 m).2.2 =
        evalPS (7 * m) (dvd_mul_right 7 m) pPS := by
      simp only [pPS, qcT2ChowW, t2DenW, t2E1yw, t2E1w, t2E2yw, t2E2w, qcT2M11w, t2E3yw, qcT2M12w, qcT2M21w, t2E3w,
        map_add, map_sub, map_neg, map_mul, map_pow, map_zero, map_one, map_ofNat]; rfl
    rw [← h]
    have hcoe_fn : ∀ a : ℤ_[7], (a : ℚ_[7]) = algebraMap ℤ_[7] ℚ_[7] a := fun _ => rfl
    simp only [hcoe_fn, qcT2ChowW, t2DenW, t2E1yw, t2E1w, t2E2yw, t2E2w, qcT2M11w, t2E3yw, qcT2M12w, qcT2M21w, t2E3w,
      map_add, map_sub, map_neg, map_mul, map_pow, map_zero, map_one, map_ofNat]
  rw [hcoe, hev m, PadicInt.coe_mul, PadicInt.coe_pow]
  refine mul_ne_zero (pow_ne_zero 3 (PadicInt.coe_ne_zero.mpr (mul_ne_zero (by norm_num) hm))) fun h0 => ?_
  exact hu (by rw [← toZMod_evalPS (dvd_mul_right 7 m) _, PadicInt.coe_eq_zero.mp h0, map_zero])

lemma p0_t3ChowW_013_ne (m : ℤ_[7]) (hm : m ≠ 0) :
    qcT3ChowW (0 : ℚ_[7]) 1 3 (diskParam .P0 m).1 (diskParam .P0 m).2.1 (diskParam .P0 m).2.2 ≠ 0 := by
  let pPS : PowerSeries ℤ_[7] := qcT3ChowW 0 1 3 (diskSpec .P0).xPS (diskSpec .P0).yPS (diskSpec .P0).zPS
  have hQ : toTruncSerQ7Hom 5 pPS = truncSerQToQ7 5 p0_cw3_013_Q5 := by
    have hx := toTruncSerQ7_trunc (by decide : 5 ≤ 9) _ _ toTruncSerQ7_P0_9.1
    have hy := toTruncSerQ7_trunc (by decide : 5 ≤ 9) _ _ toTruncSerQ7_P0_9.2.1
    have hz := toTruncSerQ7_trunc (by decide : 5 ≤ 9) _ _ toTruncSerQ7_P0_9.2.2
    have h : toTruncSerQ7Hom 5 pPS = truncSerQToQ7 5 (qcT3ChowW 0 1 3
        (TruncSerQ.trunc (by decide : 5 ≤ 9) 1) (TruncSerQ.trunc (by decide : 5 ≤ 9) (TruncSerQ.lin 9 0))
        (TruncSerQ.trunc (by decide : 5 ≤ 9) wQ9_P0)) := by
      simp only [pPS, qcT3ChowW, map_add, map_mul, map_pow, map_zero, map_one, map_ofNat]
      simp only [map_qcEvalDeg5_fn (toTruncSerQ7Hom 5) (map_zero _) (map_add _) (map_mul _) (map_one _) (map_intCast _),
        map_qcEvalDeg5_fn (truncSerQToQ7 5) (map_zero _) (map_add _) (map_mul _) (map_one _) (map_intCast _), hx, hy, hz]
    rw [h]; congr 1
    simp only [qcT3ChowW, zero_pow (by decide : 4 ≠ 0), zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 2 ≠ 0), zero_mul, zero_add, one_pow, one_mul, mul_one]
    have hC3_x2 : ((TruncSerQ.trunc (by decide : 5 ≤ 9) 1) : TruncSerQ 5) ^ 2 = ⟨![1, 0, 0, 0, 0]⟩ := by apply truncSerQ_eq_of_coeff; decide +kernel
    have hC3_x3 : ((TruncSerQ.trunc (by decide : 5 ≤ 9) 1) : TruncSerQ 5) ^ 3 = ⟨![1, 0, 0, 0, 0]⟩ := by rw [pow_succ, hC3_x2]; apply truncSerQ_eq_of_coeff; decide +kernel
    have hC3_x4 : ((TruncSerQ.trunc (by decide : 5 ≤ 9) 1) : TruncSerQ 5) ^ 4 = ⟨![1, 0, 0, 0, 0]⟩ := by rw [pow_succ, hC3_x3]; apply truncSerQ_eq_of_coeff; decide +kernel
    have hC3_x5 : ((TruncSerQ.trunc (by decide : 5 ≤ 9) 1) : TruncSerQ 5) ^ 5 = ⟨![1, 0, 0, 0, 0]⟩ := by rw [pow_succ, hC3_x4]; apply truncSerQ_eq_of_coeff; decide +kernel
    have hC3_y2 : ((TruncSerQ.trunc (by decide : 5 ≤ 9) (TruncSerQ.lin 9 0)) : TruncSerQ 5) ^ 2 = ⟨![0, 0, 1, 0, 0]⟩ := by apply truncSerQ_eq_of_coeff; decide +kernel
    have hC3_y3 : ((TruncSerQ.trunc (by decide : 5 ≤ 9) (TruncSerQ.lin 9 0)) : TruncSerQ 5) ^ 3 = ⟨![0, 0, 0, 1, 0]⟩ := by rw [pow_succ, hC3_y2]; apply truncSerQ_eq_of_coeff; decide +kernel
    have hC3_y4 : ((TruncSerQ.trunc (by decide : 5 ≤ 9) (TruncSerQ.lin 9 0)) : TruncSerQ 5) ^ 4 = ⟨![0, 0, 0, 0, 1]⟩ := by rw [pow_succ, hC3_y3]; apply truncSerQ_eq_of_coeff; decide +kernel
    have hC3_y5 : ((TruncSerQ.trunc (by decide : 5 ≤ 9) (TruncSerQ.lin 9 0)) : TruncSerQ 5) ^ 5 = ⟨![0, 0, 0, 0, 0]⟩ := by rw [pow_succ, hC3_y4]; apply truncSerQ_eq_of_coeff; decide +kernel
    have hC3_z2 : ((TruncSerQ.trunc (by decide : 5 ≤ 9) wQ9_P0) : TruncSerQ 5) ^ 2 = ⟨![0, 0, 0, 0, 1]⟩ := by apply truncSerQ_eq_of_coeff; decide +kernel
    have hC3_z3 : ((TruncSerQ.trunc (by decide : 5 ≤ 9) wQ9_P0) : TruncSerQ 5) ^ 3 = ⟨![0, 0, 0, 0, 0]⟩ := by rw [pow_succ, hC3_z2]; apply truncSerQ_eq_of_coeff; decide +kernel
    have hC3_z4 : ((TruncSerQ.trunc (by decide : 5 ≤ 9) wQ9_P0) : TruncSerQ 5) ^ 4 = ⟨![0, 0, 0, 0, 0]⟩ := by rw [pow_succ, hC3_z3]; apply truncSerQ_eq_of_coeff; decide +kernel
    have hC3_z5 : ((TruncSerQ.trunc (by decide : 5 ≤ 9) wQ9_P0) : TruncSerQ 5) ^ 5 = ⟨![0, 0, 0, 0, 0]⟩ := by rw [pow_succ, hC3_z4]; apply truncSerQ_eq_of_coeff; decide +kernel
    have hC3_mon5 : ∀ k : Fin 18, qcMon5Val ((TruncSerQ.trunc (by decide : 5 ≤ 9) 1) : TruncSerQ 5) (TruncSerQ.trunc (by decide : 5 ≤ 9) (TruncSerQ.lin 9 0)) (TruncSerQ.trunc (by decide : 5 ≤ 9) wQ9_P0) k = (![⟨![1, 0, 0, 0, 0]⟩, ⟨![0, 1, 0, 0, 0]⟩, ⟨![0, 0, 1, 0, 0]⟩, ⟨![0, 0, 0, 1, 0]⟩, ⟨![0, 0, 0, 0, 1]⟩, ⟨![0, 0, 0, 0, 0]⟩, ⟨![0, 0, 0, 0, 0]⟩, ⟨![0, 0, 0, 0, 1]⟩, ⟨![0, 0, 0, 0, 0]⟩, ⟨![0, 0, 0, 0, 0]⟩, ⟨![0, 0, 0, 0, 0]⟩, ⟨![0, 0, 0, 0, 0]⟩, ⟨![0, 0, 0, 0, 0]⟩, ⟨![0, 0, 0, 0, 0]⟩, ⟨![0, 0, 0, 0, 0]⟩, ⟨![0, 0, 0, 0, 0]⟩, ⟨![0, 0, 0, 0, 0]⟩, ⟨![0, 0, 0, 0, 0]⟩] : Fin 18 → TruncSerQ 5) k := fun k => by
      fin_cases k
      · dsimp only [qcMon5Val]; rw [hC3_x5]; apply truncSerQ_eq_of_coeff; decide +kernel
      · dsimp only [qcMon5Val]; rw [hC3_x4]; apply truncSerQ_eq_of_coeff; decide +kernel
      · dsimp only [qcMon5Val]; rw [hC3_x3, hC3_y2]; apply truncSerQ_eq_of_coeff; decide +kernel
      · dsimp only [qcMon5Val]; rw [hC3_x2, hC3_y3]; apply truncSerQ_eq_of_coeff; decide +kernel
      · dsimp only [qcMon5Val]; rw [hC3_x2, hC3_y2]; apply truncSerQ_eq_of_coeff; decide +kernel
      · dsimp only [qcMon5Val]; rw [hC3_x2, hC3_z2]; apply truncSerQ_eq_of_coeff; decide +kernel
      · dsimp only [qcMon5Val]; rw [hC3_x2, hC3_z3]; apply truncSerQ_eq_of_coeff; decide +kernel
      · dsimp only [qcMon5Val]; rw [hC3_y4]; apply truncSerQ_eq_of_coeff; decide +kernel
      · dsimp only [qcMon5Val]; rw [hC3_y3]; apply truncSerQ_eq_of_coeff; decide +kernel
      · dsimp only [qcMon5Val]; rw [hC3_y2, hC3_z2]; apply truncSerQ_eq_of_coeff; decide +kernel
      · dsimp only [qcMon5Val]; rw [hC3_z3]; apply truncSerQ_eq_of_coeff; decide +kernel
      · dsimp only [qcMon5Val]; rw [hC3_z4]; apply truncSerQ_eq_of_coeff; decide +kernel
      · dsimp only [qcMon5Val]; rw [hC3_y5]; apply truncSerQ_eq_of_coeff; decide +kernel
      · dsimp only [qcMon5Val]; rw [hC3_y4]; apply truncSerQ_eq_of_coeff; decide +kernel
      · dsimp only [qcMon5Val]; rw [hC3_y3, hC3_z2]; apply truncSerQ_eq_of_coeff; decide +kernel
      · dsimp only [qcMon5Val]; rw [hC3_y2, hC3_z3]; apply truncSerQ_eq_of_coeff; decide +kernel
      · dsimp only [qcMon5Val]; rw [hC3_z4]; apply truncSerQ_eq_of_coeff; decide +kernel
      · dsimp only [qcMon5Val]; rw [hC3_z5]; apply truncSerQ_eq_of_coeff; decide +kernel
    dsimp only [qcEvalDeg5]
    simp only [hC3_mon5, truncSerQ_ofNat, truncSerQ_intCast]
    apply truncSerQ_eq_of_coeff; decide +kernel
  have hM : toModSerN 5 pPS = p0_cw3_013_M5 := by
    rcases toModSer5_coords .P0 with ⟨hx, hy, hz⟩
    have h5 : toModSer5 pPS = qcT3ChowW 0 1 3 (diskX5 .P0) (diskY5 .P0) (diskZ5 .P0) := by
      simp only [pPS, qcT3ChowW, map_add, map_mul, map_pow, map_zero, map_one, map_ofNat]
      simp only [map_qcEvalDeg5_fn toModSer5 (map_zero _) (map_add _) (map_mul _) (map_one _) (map_intCast _), hx, hy, hz]
    rw [toModSerN5_of_toModSer5 h5]
    simp only [qcT3ChowW, zero_pow (by decide : 4 ≠ 0), zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 2 ≠ 0), zero_mul, zero_add, one_pow, one_mul, mul_one]
    apply modSerN_eq_of_coeff; decide +kernel
  rcases certify_divXPowPS_N (k := 4) (M := 1) (by omega) (by omega) pPS p0_cw3_013_Q5 hQ (by decide) p0_cw3_013_M5 hM (by decide) with
    ⟨hlt, hu, _, _, hev⟩
  have hcoe : qcT3ChowW (0 : ℚ_[7]) 1 3 (diskParam .P0 m).1 (diskParam .P0 m).2.1 (diskParam .P0 m).2.2 =
      ((evalPS (7 * m) (dvd_mul_right 7 m) pPS : ℤ_[7]) : ℚ_[7]) := by
    have h : qcT3ChowW (0 : ℤ_[7]) 1 3 (diskParam .P0 m).1 (diskParam .P0 m).2.1 (diskParam .P0 m).2.2 =
        evalPS (7 * m) (dvd_mul_right 7 m) pPS := by
      simp only [pPS, qcT3ChowW, map_add, map_mul, map_pow, map_zero, map_one, map_ofNat]
      simp only [map_qcEvalDeg5_fn (evalPS (7 * m) (dvd_mul_right 7 m)) (map_zero _) (map_add _) (map_mul _) (map_one _) (map_intCast _)]
      rfl
    rw [← h]
    have hcoe_fn : ∀ a : ℤ_[7], (a : ℚ_[7]) = algebraMap ℤ_[7] ℚ_[7] a := fun _ => rfl
    simp only [hcoe_fn, qcT3ChowW, map_add, map_mul, map_pow, map_zero, map_one, map_ofNat]
    simp only [map_qcEvalDeg5_fn (algebraMap ℤ_[7] ℚ_[7]) (map_zero _) (map_add _) (map_mul _) (map_one _) (map_intCast _)]
  rw [hcoe, hev m, PadicInt.coe_mul, PadicInt.coe_pow]
  refine mul_ne_zero (pow_ne_zero 4 (PadicInt.coe_ne_zero.mpr (mul_ne_zero (by norm_num) hm))) fun h0 => ?_
  exact hu (by rw [← toZMod_evalPS (dvd_mul_right 7 m) _, PadicInt.coe_eq_zero.mp h0, map_zero])

/-! ### Moving Cubic `t2P0` (`T2` on `P0`, `r=3, M=5, lam=0, rlines=[0, 3], fix=[], B3=['P1', 'P2', 'P4']`) -/
def t2P0_e0 : Stage2.V 3 ℤ := mkV3 0 (-1) (-3) (-1) (-1) 6 0 0 0 0
def t2P0_b : Fin 3 → Stage2.V 3 ℤ := ![
  mkV3 9 27 (-27) (-56) (-72) 0 (-2) 13 0 0,
  mkV3 3 9 (-9) (-23) (-37) 0 (-5) 0 26 0,
  mkV3 21 50 (-102) (-148) (-220) 0 (-9) 0 0 156]
def t2P0_invDN : ModSerN 8 := ⟨![7104, 1245, 13567, 4362, 15935, 178, 13582, 11892]⟩
def t2P0_pwN : Fin 3 → ModSerN 8 := ![⟨![0, 0, 0, 1, 16802, 7, 27, 16653]⟩, ⟨![0, 16806, 5, 16801, 16777, 168, 16638, 15335]⟩, ⟨![0, 2, 16790, 28, 93, 16161, 1004, 4338]⟩]
def t2P0_qvN : Fin 3 → ModSerN 8 := ![⟨![0, 0, 0, 0, 2, 16800, 5, 58]⟩, ⟨![0, 0, 16805, 4, 6, 16735, 160, 308]⟩, ⟨![0, 2, 0, 16781, 87, 12, 15771, 3238]⟩]
def t2P0_invUM : ModSerN 5 := ⟨![12605, 8400, 4167, 16581, 11390]⟩
def t2P0_vaM : Fin 3 → ModSerN 5 := ![⟨![0, 0, 0, 0, 7]⟩, ⟨![0, 0, 16800, 4, 16747]⟩, ⟨![1, 3, 17, 1, 70]⟩]
def t2P0_pw5 : Fin 3 → ModSer5 := ![⟨0, 0, 0, 1, 16802⟩, ⟨0, 16806, 5, 16801, 16777⟩, ⟨0, 2, 16790, 28, 93⟩]
def t2P0_va5 : Fin 3 → ModSer5 := ![⟨0, 0, 0, 0, 7⟩, ⟨0, 0, 16800, 4, 16747⟩, ⟨1, 3, 17, 1, 70⟩]
def t2P0_M5 : Matrix (Fin 3) (Fin 3) ModSer5 := ![![⟨9, 0, 0, 16753, 372⟩, ⟨3, 0, 0, 16802, 85⟩, ⟨21, 0, 0, 16629, 842⟩], ![⟨0, 54, 16435, 2049, 15874⟩, ⟨0, 5, 16722, 748, 15846⟩, ⟨16794, 178, 15965, 4235, 16697⟩], ![⟨16670, 16759, 813, 10042, 6684⟩, ⟨16757, 23, 89, 14474, 4438⟩, ⟨16457, 16526, 2053, 2751, 9044⟩]]
def t2P0_invM7 : Matrix (Fin 3) (Fin 3) (ZMod 7) := ![![2, 0, 6], ![6, 0, 3], ![0, 1, 0]]
def t2P0_rhs5 : Fin 3 → ModSer5 := ![⟨0, 0, 0, 7, 16784⟩, ⟨1, 16800, 23, 16766, 16782⟩, ⟨2, 14, 16737, 97, 232⟩]
def t2P0_beta5 : Fin 3 → ModSer5 := ![⟨1293, 15514, 3879, 6032, 9486⟩, ⟨9050, 11635, 15516, 14646, 6918⟩, ⟨7757, 1293, 12928, 12930, 2149⟩]
def t2P0_fA5 : Stage2.V 3 ModSer5 := mkV3 ⟨0, 0, 0, 2, 16801⟩ ⟨0, 16805, 6, 16793, 5659⟩ ⟨0, 16801, 18, 16741, 242⟩ ⟨0, 0, 0, 16795, 38⟩ ⟨2, 0, 0, 11190, 50⟩ ⟨6, 0, 0, 0, 0⟩ ⟨0, 2, 16801, 20, 11132⟩ ⟨2, 16805, 6, 11188, 5669⟩ ⟨2, 16791, 48, 11042, 11798⟩ ⟨16795, 24, 16735, 240, 15911⟩
def t2P0_B3 : Fin 3 → Disk11 := ![.P1, .P2, .P4]
def t2P0_m4 : Fin 3 → ℕ := ![0, 0, 0]
def t2P0_s5 : Fin 3 → ModSer5 := ![⟨0, 16806, 1, 16804, 8⟩, ⟨0, 0, 0, 16806, 1⟩, ⟨0, 0, 0, 16806, 1⟩]
def t2P0_pwQ : Fin 3 → TruncSerQ 7 := ![⟨![0, 0, 0, 1, (-5 : ℚ), 7, 27]⟩, ⟨![0, (-1 : ℚ), 5, (-6 : ℚ), (-30 : ℚ), 168, (-169 : ℚ)]⟩, ⟨![0, 2, (-17 : ℚ), 28, 93, (-646 : ℚ), 1004]⟩]
def t2P0_qvQ : Fin 3 → TruncSerQ 7 := ![⟨![0, 0, 0, 0, 2, (-7 : ℚ), 5]⟩, ⟨![0, 0, (-2 : ℚ), 4, 6, (-72 : ℚ), 160]⟩, ⟨![0, 2, 0, (-26 : ℚ), 87, 12, (-1036 : ℚ)]⟩]
def t2P0_vaQ : Fin 3 → TruncSerQ 4 := ![⟨![0, 0, 0, 0]⟩, ⟨![0, 0, (-7 : ℚ), 4]⟩, ⟨![1, 3, 17, 1]⟩]
def t2P0_pwQK : Fin 3 → TruncSerQ 4 := ![⟨![0, 0, 0, 1]⟩, ⟨![0, (-1 : ℚ), 5, (-6 : ℚ)]⟩, ⟨![0, 2, (-17 : ℚ), 28]⟩]
def t2P0_MQ : Matrix (Fin 3) (Fin 3) (TruncSerQ 4) := ![![⟨![9, 0, 0, (-54 : ℚ)]⟩, ⟨![3, 0, 0, (-5 : ℚ)]⟩, ⟨![21, 0, 0, (-178 : ℚ)]⟩], ![⟨![0, 54, (-372 : ℚ), 2049]⟩, ⟨![0, 5, (-85 : ℚ), 748]⟩, ⟨![(-13 : ℚ), 178, (-842 : ℚ), 4235]⟩], ![⟨![(-137 : ℚ), (-48 : ℚ), 813, (-6765 : ℚ)]⟩, ⟨![(-50 : ℚ), 23, 89, (-2333 : ℚ)]⟩, ⟨![(-350 : ℚ), (-281 : ℚ), 2053, (-14056 : ℚ)]⟩]]
def t2P0_rhsQ : Fin 3 → TruncSerQ 4 := ![⟨![0, 0, 0, 7]⟩, ⟨![1, (-7 : ℚ), 23, (-41 : ℚ)]⟩, ⟨![2, 14, (-70 : ℚ), 97]⟩]
def t2P0_betaQ : Fin 3 → TruncSerQ 4 := ![⟨![((2 : ℚ) / 13), ((-2 : ℚ) / 13), ((6 : ℚ) / 13), ((-50 : ℚ) / 39)]⟩, ⟨![((1 : ℚ) / 13), ((-8 : ℚ) / 13), ((24 : ℚ) / 13), ((-244 : ℚ) / 39)]⟩, ⟨![((-1 : ℚ) / 13), ((2 : ℚ) / 13), ((-6 : ℚ) / 13), ((20 : ℚ) / 13)]⟩]
def t2P0_fAQ : Stage2.V 3 (TruncSerQ 4) := mkV3 ⟨![0, 0, 0, 2]⟩ ⟨![0, (-2 : ℚ), 6, (-14 : ℚ)]⟩ ⟨![0, (-6 : ℚ), 18, (-66 : ℚ)]⟩ ⟨![0, 0, 0, (-12 : ℚ)]⟩ ⟨![2, 0, 0, ((-44 : ℚ) / 3)]⟩ ⟨![6, 0, 0, 0]⟩ ⟨![0, 2, (-6 : ℚ), 20]⟩ ⟨![2, (-2 : ℚ), 6, ((-50 : ℚ) / 3)]⟩ ⟨![2, (-16 : ℚ), 48, ((-488 : ℚ) / 3)]⟩ ⟨![(-12 : ℚ), 24, (-72 : ℚ), 240]⟩
def t2P0Q_mon (m : Stage2.ReducedMon 3) : Fin 3 → TruncSerQ 4 :=
  match m.1.1, m.1.2.1, m.1.2.2 with
  | 3, 0, 0 => ![⟨![1, 0, 0, (-5 : ℚ)]⟩, ⟨![(-3 : ℚ), 5, 11, (-5 : ℚ)]⟩, ⟨![0, (-19 : ℚ), (-24 : ℚ), 62]⟩]
  | 2, 1, 0 => ![⟨![0, 0, 0, 1]⟩, ⟨![1, (-1 : ℚ), (-4 : ℚ), 16]⟩, ⟨![(-2 : ℚ), 4, 9, (-75 : ℚ)]⟩]
  | 2, 0, 1 => ![⟨![0, 0, 0, 2]⟩, ⟨![0, (-2 : ℚ), 1, (-3 : ℚ)]⟩, ⟨![1, 6, (-6 : ℚ), 0]⟩]
  | 1, 2, 0 => ![⟨![0, 0, 0, 1]⟩, ⟨![0, (-1 : ℚ), 7, (-19 : ℚ)]⟩, ⟨![1, 1, (-19 : ℚ), 62]⟩]
  | 1, 1, 1 => ![⟨![0, 0, 0, (-1 : ℚ)]⟩, ⟨![0, 1, (-1 : ℚ), (-5 : ℚ)]⟩, ⟨![0, (-3 : ℚ), 6, 20]⟩]
  | 1, 0, 2 => ![⟨![0, 0, 0, 0]⟩, ⟨![0, 0, (-3 : ℚ), 4]⟩, ⟨![0, 1, 8, (-15 : ℚ)]⟩]
  | 0, 3, 0 => ![⟨![0, 0, 0, (-1 : ℚ)]⟩, ⟨![0, 1, (-5 : ℚ), 6]⟩, ⟨![0, (-2 : ℚ), 17, (-28 : ℚ)]⟩]
  | 0, 2, 1 => ![⟨![0, 0, 0, 0]⟩, ⟨![0, 0, (-2 : ℚ), 13]⟩, ⟨![0, 1, 2, (-34 : ℚ)]⟩]
  | 0, 1, 2 => ![⟨![0, 0, 0, 0]⟩, ⟨![0, 0, 1, 0]⟩, ⟨![0, 0, (-4 : ℚ), 7]⟩]
  | 0, 0, 3 => ![⟨![0, 0, 0, 0]⟩, ⟨![0, 0, 0, (-4 : ℚ)]⟩, ⟨![0, 0, 1, 11]⟩]
  | _, _, _ => 0
def t2P0Q_x1 : Fin 3 → TruncSerQ 4 := ![⟨![1, 0, 0, 0]⟩, ⟨![(-1 : ℚ), 0, 7, (-4 : ℚ)]⟩, ⟨![(-1 : ℚ), (-3 : ℚ), (-17 : ℚ), (-1 : ℚ)]⟩]
def t2P0Q_y1 : Fin 3 → TruncSerQ 4 := ![⟨![0, 0, 0, 0]⟩, ⟨![1, 0, 0, 0]⟩, ⟨![0, 0, 0, 0]⟩]
def t2P0Q_x2 : Fin 3 → TruncSerQ 4 := ![⟨![1, 0, 0, (-2 : ℚ)]⟩, ⟨![(-2 : ℚ), 2, 8, 8]⟩, ⟨![(-1 : ℚ), (-9 : ℚ), (-21 : ℚ), (-13 : ℚ)]⟩]
def t2P0Q_x3 : Fin 3 → TruncSerQ 4 := ![⟨![1, 0, 0, (-5 : ℚ)]⟩, ⟨![(-3 : ℚ), 5, 11, (-5 : ℚ)]⟩, ⟨![0, (-19 : ℚ), (-24 : ℚ), 62]⟩]
def t2P0Q_y2 : Fin 3 → TruncSerQ 4 := ![⟨![0, 0, 0, 0]⟩, ⟨![0, 0, 0, 0]⟩, ⟨![1, 0, 0, 0]⟩]
def t2P0Q_y3 : Fin 3 → TruncSerQ 4 := ![⟨![0, 0, 0, (-1 : ℚ)]⟩, ⟨![0, 1, (-5 : ℚ), 6]⟩, ⟨![0, (-2 : ℚ), 17, (-28 : ℚ)]⟩]
def t2P0Q_z2 : Fin 3 → TruncSerQ 4 := ![⟨![0, 0, 0, 0]⟩, ⟨![0, 0, (-2 : ℚ), 0]⟩, ⟨![0, 1, 5, 3]⟩]
def t2P0Q_z3 : Fin 3 → TruncSerQ 4 := ![⟨![0, 0, 0, 0]⟩, ⟨![0, 0, 0, (-4 : ℚ)]⟩, ⟨![0, 0, 1, 11]⟩]
def t2P0Q_xy : Fin 3 → TruncSerQ 4 := ![⟨![0, 0, 0, 1]⟩, ⟨![1, (-1 : ℚ), 2, (-8 : ℚ)]⟩, ⟨![(-1 : ℚ), 2, (-4 : ℚ), 7]⟩]
lemma t2P0Q_pows :
    (quotOne - quotW + ((0 - 1 : ℤ) : TruncSerQ 4) • t2P0_vaQ) = t2P0Q_x1 ∧
    (quotW - ((0 : ℤ) : TruncSerQ 4) • t2P0_vaQ) = t2P0Q_y1 ∧
    quotPow t2P0_pwQK t2P0Q_x1 2 = t2P0Q_x2 ∧ quotPow t2P0_pwQK t2P0Q_x1 3 = t2P0Q_x3 ∧
    quotPow t2P0_pwQK t2P0Q_y1 2 = t2P0Q_y2 ∧ quotPow t2P0_pwQK t2P0Q_y1 3 = t2P0Q_y3 ∧
    quotPow t2P0_pwQK t2P0_vaQ 2 = t2P0Q_z2 ∧ quotPow t2P0_pwQK t2P0_vaQ 3 = t2P0Q_z3 ∧
    quotMul t2P0_pwQK t2P0Q_x1 t2P0Q_y1 = t2P0Q_xy := by
  have hx2 : quotPow t2P0_pwQK t2P0Q_x1 2 = t2P0Q_x2 := by rw [quotPow_two_occ]; funext k; fin_cases k <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
  have hy2 : quotPow t2P0_pwQK t2P0Q_y1 2 = t2P0Q_y2 := by rw [quotPow_two_occ]; funext k; fin_cases k <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
  have hz2 : quotPow t2P0_pwQK t2P0_vaQ 2 = t2P0Q_z2 := by rw [quotPow_two_occ]; funext k; fin_cases k <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
  refine ⟨by funext k; fin_cases k <;> (simp only [truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel),
    by funext k; fin_cases k <;> (simp only [truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel), hx2,
    by rw [quotPow_three_occ, hx2]; funext k; fin_cases k <;> (apply truncSerQ_eq_of_coeff; decide +kernel), hy2,
    by rw [quotPow_three_occ, hy2]; funext k; fin_cases k <;> (apply truncSerQ_eq_of_coeff; decide +kernel), hz2,
    by rw [quotPow_three_occ, hz2]; funext k; fin_cases k <;> (apply truncSerQ_eq_of_coeff; decide +kernel),
    by funext k; fin_cases k <;> (apply truncSerQ_eq_of_coeff; decide +kernel)⟩
lemma t2P0Q_hmon_a (i : Fin 3) :
    quotMul t2P0_pwQK t2P0Q_x2 t2P0Q_y1 i = t2P0Q_mon ⟨(2, 1, 0), by decide⟩ i ∧
    quotMul t2P0_pwQK t2P0Q_x2 t2P0_vaQ i = t2P0Q_mon ⟨(2, 0, 1), by decide⟩ i ∧
    quotMul t2P0_pwQK t2P0Q_x1 t2P0Q_y2 i = t2P0Q_mon ⟨(1, 2, 0), by decide⟩ i ∧
    quotMul t2P0_pwQK t2P0Q_xy t2P0_vaQ i = t2P0Q_mon ⟨(1, 1, 1), by decide⟩ i := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (fin_cases i <;> (apply truncSerQ_eq_of_coeff; decide +kernel))
lemma t2P0Q_hmon_b (i : Fin 3) :
    quotMul t2P0_pwQK t2P0Q_x1 t2P0Q_z2 i = t2P0Q_mon ⟨(1, 0, 2), by decide⟩ i ∧
    quotMul t2P0_pwQK t2P0Q_y2 t2P0_vaQ i = t2P0Q_mon ⟨(0, 2, 1), by decide⟩ i ∧
    quotMul t2P0_pwQK t2P0Q_y1 t2P0Q_z2 i = t2P0Q_mon ⟨(0, 1, 2), by decide⟩ i := by
  refine ⟨?_, ?_, ?_⟩ <;> (fin_cases i <;> (apply truncSerQ_eq_of_coeff; decide +kernel))
lemma t2P0Q_hmon (m : Stage2.ReducedMon 3) (i : Fin 3) :
    let xQ : Fin 3 → TruncSerQ 4 := quotOne - quotW + ((0 - 1 : ℤ) : TruncSerQ 4) • t2P0_vaQ
    let yQ : Fin 3 → TruncSerQ 4 := quotW - ((0 : ℤ) : TruncSerQ 4) • t2P0_vaQ
    quotMul t2P0_pwQK (quotMul t2P0_pwQK (quotPow t2P0_pwQK xQ m.1.1) (quotPow t2P0_pwQK yQ m.1.2.1))
      (quotPow t2P0_pwQK t2P0_vaQ m.1.2.2) i = t2P0Q_mon m i := by
  dsimp only
  rcases t2P0Q_pows with ⟨hxQ, hyQ, hx2, hx3, hy2, hy3, hz2, hz3, hxy⟩
  rw [hxQ, hyQ]
  rcases m with ⟨⟨a, b, c⟩, hm⟩
  rcases reducedMon3_cases ⟨(a, b, c), hm⟩ with h | h | h | h | h | h | h | h | h | h <;>
    (injection h with ha hb; injection hb with hb hc; subst ha; subst hb; subst hc)
  · simp only [hx3, quotPow_zero_occ, quotMul_quotOne]; rfl
  · simp only [hx2, quotPow_one_occ, quotPow_zero_occ, quotMul_quotOne]; exact (t2P0Q_hmon_a i).1
  · simp only [hx2, quotPow_zero_occ, quotMul_quotOne, quotPow_one_occ]; exact (t2P0Q_hmon_a i).2.1
  · simp only [quotPow_one_occ, hy2, quotPow_zero_occ, quotMul_quotOne]; exact (t2P0Q_hmon_a i).2.2.1
  · simp only [quotPow_one_occ, hxy]; exact (t2P0Q_hmon_a i).2.2.2
  · simp only [quotPow_one_occ, quotPow_zero_occ, quotMul_quotOne, hz2]; exact (t2P0Q_hmon_b i).1
  · simp only [quotPow_zero_occ, hy3, quotOne_quotMul (by omega : 0 < 3), quotMul_quotOne]; rfl
  · simp only [quotPow_zero_occ, hy2, quotOne_quotMul (by omega : 0 < 3), quotPow_one_occ]; exact (t2P0Q_hmon_b i).2.1
  · simp only [quotPow_zero_occ, quotPow_one_occ, quotOne_quotMul (by omega : 0 < 3), hz2]; exact (t2P0Q_hmon_b i).2.2
  · simp only [quotPow_zero_occ, quotOne_quotMul (by omega : 0 < 3), hz3]; rfl
lemma t2P0_he0_R : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t2P0_e0) ∈
    Stage2.homSpace 3 (([0, 3].map (RLineF ℚ_[7])).sum + ([].map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum) :=
  mem_homSpace_occ [0, 3] (by decide) [] (by decide) t2P0_e0 (fun l hl => by rcases List.mem_cons.mp hl with rfl | hl; exact RLine_mul_eq_of_int 0 t2P0_e0 1 (by decide) (mkV3 0 0 (-1) 0 (-1) 2 0 0 0 0) (by decide +kernel); rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 3 t2P0_e0 1 (by decide) (mkV3 0 (-1) (-3) 0 1 3 0 0 0 0) (by decide +kernel)) (fun bk hbk _ => by simp at hbk)
lemma t2P0_hb_R (s : Fin 3) : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t2P0_b s)) ∈
    Stage2.homSpace 3 (([0, 3].map (RLineF ℚ_[7])).sum + ([].map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum) := by
  fin_cases s
  · exact mem_homSpace_occ [0, 3] (by decide) [] (by decide) (t2P0_b 0) (fun l hl => by rcases List.mem_cons.mp hl with rfl | hl; exact RLine_mul_eq_of_int 0 (t2P0_b 0) 1 (by decide) (mkV3 0 9 0 (-9) (-29) (-3) 0 (-2) 10 (-3)) (by decide +kernel); rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 3 (t2P0_b 0) 1 (by decide) (mkV3 9 18 (-54) (-38) (-9) 27 0 2 (-45) 18) (by decide +kernel)) (fun bk hbk _ => by simp at hbk)
  · exact mem_homSpace_occ [0, 3] (by decide) [] (by decide) (t2P0_b 1) (fun l hl => by rcases List.mem_cons.mp hl with rfl | hl; exact RLine_mul_eq_of_int 0 (t2P0_b 1) 1 (by decide) (mkV3 0 3 0 (-3) (-14) (-1) 0 (-5) 12 (-1)) (by decide +kernel); rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 3 (t2P0_b 1) 1 (by decide) (mkV3 3 6 (-18) (-17) (-16) 9 0 5 (-2) 6) (by decide +kernel)) (fun bk hbk _ => by simp at hbk)
  · exact mem_homSpace_occ [0, 3] (by decide) [] (by decide) (t2P0_b 2) (fun l hl => by rcases List.mem_cons.mp hl with rfl | hl; exact RLine_mul_eq_of_int 0 (t2P0_b 2) 1 (by decide) (mkV3 0 21 (-13) (-21) (-85) (-7) 0 (-9) 6 45) (by decide +kernel); rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 3 (t2P0_b 2) 1 (by decide) (mkV3 21 29 (-165) (-93) (-47) 24 0 9 (-66) 120) (by decide +kernel)) (fun bk hbk _ => by simp at hbk)
lemma t2P0_disj (m : ℤ_[7]) (hm : m ≠ 0) (E : Stage2.Div ℚ_[7])
    (hE : IsChowWDiv 3 E (t2DenW (diskParam .P0 m).1 (diskParam .P0 m).2.1 (diskParam .P0 m).2.2)
      (fun a b c => qcT2ChowW a b c (diskParam .P0 m).1 (diskParam .P0 m).2.1 (diskParam .P0 m).2.2)) :
    Disjoint (([0, 3].map (RLineF ℚ_[7])).sum + (([] : List (Disk11 × ℤ)).map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum).support E.support ∧
    ∀ (j : Fin 3) (m' : ℤ_[7]), Stage2.ptPlace (diskParamPt (t2P0_B3 j) m') ∉ E.support := by
  have hpoly : ∃ chowP : Polynomial (Polynomial ℚ_[7]), ∀ t c : ℚ_[7],
      qcT2ChowW (-t) 1 c (diskParam .P0 m).1 (diskParam .P0 m).2.1 (diskParam .P0 m).2.2 = (chowP.eval (Polynomial.C c)).eval t :=
    let ⟨P, hP, _, _⟩ := t2_chow_poly_spec .P0 0 m; ⟨P, hP⟩
  constructor
  · refine disjoint_R_eff_E ([0, 3] : List (Fin 4)) ([] : List (Disk11 × ℤ)) E ?_ ?_
    · intro l hl; rcases List.mem_cons.mp hl with rfl | hl
      · exact (hE.disjoint_RLineF_of_chowW_ne_zero hpoly 0 0 3 1 one_ne_zero goldLine_Q7_eq_smul_0 (by simpa using p0_t2ChowW_013_ne m hm)).symm
      · rcases List.mem_singleton.mp hl with rfl
        exact (hE.disjoint_RLineF3_of_chowW_ne_zero hpoly (qcT2ChowW_poly_b_occ _ _ _) (qcT2ChowW_homog_occ _ _ _) (by simpa using t2ChowW_ne_zero_of_mod7 .P0 m 1 0 (-3) (by decide +kernel))).symm
    · intro bk hbk; simp at hbk
  · intro j m'; fin_cases j
    · exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P1 m' (0 : ℚ_[7]) (by simpa using t2ChowW_pt_ne_zero_of_mod7 .P0 .P1 m m' 0 (by decide +kernel))
    · exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P2 m' (0 : ℚ_[7]) (by simpa using t2ChowW_pt_ne_zero_of_mod7 .P0 .P2 m m' 0 (by decide +kernel))
    · exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P4 m' (0 : ℚ_[7]) (by simpa using t2ChowW_pt_ne_zero_of_mod7 .P0 .P4 m m' 0 (by decide +kernel))
lemma t2P0_pwqv_mod :
    (∀ i, toModSerN 8 (t2PwPS .P0 0 i) = t2P0_pwN i) ∧ (∀ i, toModSerN 8 (t2QvPS .P0 0 i) = t2P0_qvN i) := by
  let xL : ModSerN 8 := ⟨![1, 0, 0, 0, 0, 0, 0, 0]⟩
  let yL : ModSerN 8 := ⟨![0, 1, 0, 0, 0, 0, 0, 0]⟩
  let zL : ModSerN 8 := ⟨![0, 0, 1, 16806, 3, 16799, 23, 16735]⟩
  have hcL : toModSerN 8 (diskSpec .P0).xPS = xL ∧ toModSerN 8 (diskSpec .P0).yPS = yL ∧ toModSerN 8 (diskSpec .P0).zPS = zL := by
    have hc0 : toModSerN 8 (diskSpec .P0).xPS = (1 : ModSerN 8) ∧ toModSerN 8 (diskSpec .P0).yPS = (ModSerN.lin 8 0) ∧ toModSerN 8 (diskSpec .P0).zPS = w8_P0_occ := toModSerN8_coords_P0
    exact ⟨hc0.1.trans (by apply modSerN_eq_of_coeff; decide +kernel), hc0.2.1.trans (by apply modSerN_eq_of_coeff; decide +kernel), hc0.2.2.trans (by apply modSerN_eq_of_coeff; decide +kernel)⟩
  have hM_x2 : (xL : ModSerN 8) ^ 2 = ⟨![1, 0, 0, 0, 0, 0, 0, 0]⟩ := by apply modSerN_eq_of_coeff; decide +kernel
  have hM_x3 : (xL : ModSerN 8) ^ 3 = ⟨![1, 0, 0, 0, 0, 0, 0, 0]⟩ := by rw [pow_succ, hM_x2]; apply modSerN_eq_of_coeff; decide +kernel
  have hM_x4 : (xL : ModSerN 8) ^ 4 = ⟨![1, 0, 0, 0, 0, 0, 0, 0]⟩ := by rw [pow_succ, hM_x3]; apply modSerN_eq_of_coeff; decide +kernel
  have hM_y2 : (yL : ModSerN 8) ^ 2 = ⟨![0, 0, 1, 0, 0, 0, 0, 0]⟩ := by apply modSerN_eq_of_coeff; decide +kernel
  have hM_y3 : (yL : ModSerN 8) ^ 3 = ⟨![0, 0, 0, 1, 0, 0, 0, 0]⟩ := by rw [pow_succ, hM_y2]; apply modSerN_eq_of_coeff; decide +kernel
  have hM_y4 : (yL : ModSerN 8) ^ 4 = ⟨![0, 0, 0, 0, 1, 0, 0, 0]⟩ := by rw [pow_succ, hM_y3]; apply modSerN_eq_of_coeff; decide +kernel
  have hM_z2 : (zL : ModSerN 8) ^ 2 = ⟨![0, 0, 0, 0, 1, 16805, 7, 16785]⟩ := by apply modSerN_eq_of_coeff; decide +kernel
  have hM_z3 : (zL : ModSerN 8) ^ 3 = ⟨![0, 0, 0, 0, 0, 0, 1, 16804]⟩ := by rw [pow_succ, hM_z2]; apply modSerN_eq_of_coeff; decide +kernel
  have hM_z4 : (zL : ModSerN 8) ^ 4 = ⟨![0, 0, 0, 0, 0, 0, 0, 0]⟩ := by rw [pow_succ, hM_z3]; apply modSerN_eq_of_coeff; decide +kernel
  have hM_den : t2DenW (xL : ModSerN 8) yL zL = ⟨![97, 274, 635, 15661, 13616, 6915, 7279, 2874]⟩ := by
    dsimp only [t2DenW]; rw [hM_x2, hM_x3, hM_x4, hM_y2, hM_y3, hM_y4, hM_z2, hM_z3, hM_z4]; simp only [modSerN_ofNat]; apply modSerN_eq_of_coeff; decide +kernel
  have hM_e1 : t2E1w (xL : ModSerN 8) yL zL = ⟨![0, 194, 548, 15555, 15830, 2110, 1667, 2050]⟩ := by
    dsimp only [t2E1w]; rw [hM_x2, hM_x3, hM_y2, hM_y3, hM_y4, hM_z2, hM_z3, hM_z4]; simp only [modSerN_ofNat]; apply modSerN_eq_of_coeff; decide +kernel
  have hM_e2 : t2E2w (xL : ModSerN 8) yL zL = ⟨![0, 0, 97, 16693, 16540, 645, 16673, 2320]⟩ := by
    dsimp only [t2E2w]; rw [hM_x2, hM_y2, hM_y3, hM_y4, hM_z2, hM_z3, hM_z4]; simp only [modSerN_ofNat]; apply modSerN_eq_of_coeff; decide +kernel
  have hM_e3 : t2E3w (xL : ModSerN 8) yL zL = ⟨![0, 0, 0, 0, 0, 0, 97, 16693]⟩ := by
    dsimp only [t2E3w]; rw [hM_x2, hM_y2, hM_y3, hM_y4, hM_z2, hM_z3, hM_z4]; simp only [modSerN_ofNat]; apply modSerN_eq_of_coeff; decide +kernel
  have hM_e1y : t2E1yw (xL : ModSerN 8) yL zL = ⟨![0, 16613, 1101, 672, 13201, 6300, 1379, 13251]⟩ := by
    dsimp only [t2E1yw]; rw [hM_x2, hM_x3, hM_y2, hM_y3, hM_y4, hM_z2, hM_z3, hM_z4]; simp only [modSerN_ofNat]; apply modSerN_eq_of_coeff; decide +kernel
  have hM_e2y : t2E2yw (xL : ModSerN 8) yL zL = ⟨![0, 16710, 211, 153, 16574, 1727, 11402, 15219]⟩ := by
    dsimp only [t2E2yw]; rw [hM_x2, hM_x3, hM_y2, hM_y3, hM_y4, hM_z2, hM_z3, hM_z4]; simp only [modSerN_ofNat]; apply modSerN_eq_of_coeff; decide +kernel
  have hM_e3y : t2E3yw (xL : ModSerN 8) yL zL = ⟨![0, 0, 0, 16710, 211, 56, 16591, 556]⟩ := by
    dsimp only [t2E3yw]; rw [hM_x2, hM_y2, hM_y3, hM_y4, hM_z2, hM_z3, hM_z4]; simp only [modSerN_ofNat]; apply modSerN_eq_of_coeff; decide +kernel
  have hM_m11 : qcT2M11w (xL : ModSerN 8) yL zL = ⟨![0, 0, 194, 160, 16399, 508, 15407, 5474]⟩ := by
    dsimp only [qcT2M11w]; rw [hM_x2, hM_y2, hM_y3, hM_y4, hM_z2, hM_z3, hM_z4]; simp only [modSerN_ofNat]; apply modSerN_eq_of_coeff; decide +kernel
  have hM_m12 : qcT2M12w (xL : ModSerN 8) yL zL = ⟨![0, 0, 0, 0, 194, 16676, 16644, 259]⟩ := by
    dsimp only [qcT2M12w]; rw [hM_x2, hM_y2, hM_y3, hM_y4, hM_z2, hM_z3, hM_z4]; simp only [modSerN_ofNat]; apply modSerN_eq_of_coeff; decide +kernel
  have hM_m21 : qcT2M21w (xL : ModSerN 8) yL zL = ⟨![0, 0, 0, 0, 97, 16693, 218, 16494]⟩ := by
    dsimp only [qcT2M21w]; rw [hM_x2, hM_y2, hM_y3, hM_y4, hM_z2, hM_z3, hM_z4]; simp only [modSerN_ofNat]; apply modSerN_eq_of_coeff; decide +kernel
  exact toModSerN_t2PwQv (by omega : 0 < 8) .P0 0 xL yL zL t2P0_invDN hcL (by rw [hM_den]; apply modSerN_eq_of_coeff; decide +kernel) t2P0_pwN t2P0_qvN (fun i => match i with | 0 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; rw [hM_e3y, hM_m12, hM_m21, hM_e3]; simp only [modSerN_intCast]; apply modSerN_eq_of_coeff; decide +kernel | 1 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; rw [hM_e2y, hM_m11, hM_e2]; simp only [modSerN_intCast]; apply modSerN_eq_of_coeff; decide +kernel | 2 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; rw [hM_e1y, hM_e1]; simp only [modSerN_intCast]; apply modSerN_eq_of_coeff; decide +kernel) (fun i => match i with | 0 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; rw [hM_m12, hM_m21, hM_e3]; simp only [modSerN_ofNat, modSerN_intCast]; apply modSerN_eq_of_coeff; decide +kernel | 1 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; rw [hM_m11, hM_e2]; simp only [modSerN_ofNat, modSerN_intCast]; apply modSerN_eq_of_coeff; decide +kernel | 2 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; rw [hM_e1]; apply modSerN_eq_of_coeff; decide +kernel)
lemma t2P0_pwqv_q :
    (∀ i, toTruncSerQ7Hom 7 (t2PwPS .P0 0 i) = truncSerQToQ7 7 (t2P0_pwQ i)) ∧ (∀ i, toTruncSerQ7Hom 7 (t2QvPS .P0 0 i) = truncSerQToQ7 7 (t2P0_qvQ i)) := by
  let xL : TruncSerQ 7 := ⟨![1, 0, 0, 0, 0, 0, 0]⟩
  let yL : TruncSerQ 7 := ⟨![0, 1, 0, 0, 0, 0, 0]⟩
  let zL : TruncSerQ 7 := ⟨![0, 0, 1, (-1 : ℚ), 3, (-8 : ℚ), 23]⟩
  have hcL : toTruncSerQ7Hom 7 (diskSpec .P0).xPS = truncSerQToQ7 7 xL ∧ toTruncSerQ7Hom 7 (diskSpec .P0).yPS = truncSerQToQ7 7 yL ∧ toTruncSerQ7Hom 7 (diskSpec .P0).zPS = truncSerQToQ7 7 zL := by
    have hc0 : toTruncSerQ7Hom 7 (diskSpec .P0).xPS = truncSerQToQ7 7 (TruncSerQ.trunc (by decide : 7 ≤ 9) 1) ∧ toTruncSerQ7Hom 7 (diskSpec .P0).yPS = truncSerQToQ7 7 (TruncSerQ.trunc (by decide : 7 ≤ 9) (TruncSerQ.lin 9 0)) ∧ toTruncSerQ7Hom 7 (diskSpec .P0).zPS = truncSerQToQ7 7 (TruncSerQ.trunc (by decide : 7 ≤ 9) wQ9_P0) := ⟨toTruncSerQ7_trunc (by decide : 7 ≤ 9) _ _ toTruncSerQ7_P0_9.1, toTruncSerQ7_trunc (by decide : 7 ≤ 9) _ _ toTruncSerQ7_P0_9.2.1, toTruncSerQ7_trunc (by decide : 7 ≤ 9) _ _ toTruncSerQ7_P0_9.2.2⟩
    exact ⟨hc0.1.trans (congrArg (truncSerQToQ7 7) (by apply truncSerQ_eq_of_coeff; decide +kernel)), hc0.2.1.trans (congrArg (truncSerQToQ7 7) (by apply truncSerQ_eq_of_coeff; decide +kernel)), hc0.2.2.trans (congrArg (truncSerQToQ7 7) (by apply truncSerQ_eq_of_coeff; decide +kernel))⟩
  have hQ_x2 : (xL : TruncSerQ 7) ^ 2 = ⟨![1, 0, 0, 0, 0, 0, 0]⟩ := by apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_x3 : (xL : TruncSerQ 7) ^ 3 = ⟨![1, 0, 0, 0, 0, 0, 0]⟩ := by rw [pow_succ, hQ_x2]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_x4 : (xL : TruncSerQ 7) ^ 4 = ⟨![1, 0, 0, 0, 0, 0, 0]⟩ := by rw [pow_succ, hQ_x3]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_y2 : (yL : TruncSerQ 7) ^ 2 = ⟨![0, 0, 1, 0, 0, 0, 0]⟩ := by apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_y3 : (yL : TruncSerQ 7) ^ 3 = ⟨![0, 0, 0, 1, 0, 0, 0]⟩ := by rw [pow_succ, hQ_y2]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_y4 : (yL : TruncSerQ 7) ^ 4 = ⟨![0, 0, 0, 0, 1, 0, 0]⟩ := by rw [pow_succ, hQ_y3]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_z2 : (zL : TruncSerQ 7) ^ 2 = ⟨![0, 0, 0, 0, 1, (-2 : ℚ), 7]⟩ := by apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_z3 : (zL : TruncSerQ 7) ^ 3 = ⟨![0, 0, 0, 0, 0, 0, 1]⟩ := by rw [pow_succ, hQ_z2]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_z4 : (zL : TruncSerQ 7) ^ 4 = ⟨![0, 0, 0, 0, 0, 0, 0]⟩ := by rw [pow_succ, hQ_z3]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_den : t2DenW (xL : TruncSerQ 7) yL zL = ⟨![97, 274, 635, (-1146 : ℚ), (-3191 : ℚ), 6915, (-9528 : ℚ)]⟩ := by
    dsimp only [t2DenW]; rw [hQ_x2, hQ_x3, hQ_x4, hQ_y2, hQ_y3, hQ_y4, hQ_z2, hQ_z3, hQ_z4]; simp only [truncSerQ_ofNat]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_e1 : t2E1w (xL : TruncSerQ 7) yL zL = ⟨![0, 194, 548, (-1252 : ℚ), (-977 : ℚ), 2110, 1667]⟩ := by
    dsimp only [t2E1w]; rw [hQ_x2, hQ_x3, hQ_y2, hQ_y3, hQ_y4, hQ_z2, hQ_z3, hQ_z4]; simp only [truncSerQ_ofNat]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_e2 : t2E2w (xL : TruncSerQ 7) yL zL = ⟨![0, 0, 97, (-114 : ℚ), (-267 : ℚ), 645, (-134 : ℚ)]⟩ := by
    dsimp only [t2E2w]; rw [hQ_x2, hQ_y2, hQ_y3, hQ_y4, hQ_z2, hQ_z3, hQ_z4]; simp only [truncSerQ_ofNat]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_e3 : t2E3w (xL : TruncSerQ 7) yL zL = ⟨![0, 0, 0, 0, 0, 0, 97]⟩ := by
    dsimp only [t2E3w]; rw [hQ_x2, hQ_y2, hQ_y3, hQ_y4, hQ_z2, hQ_z3, hQ_z4]; simp only [truncSerQ_ofNat]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_e1y : t2E1yw (xL : TruncSerQ 7) yL zL = ⟨![0, (-194 : ℚ), 1101, 672, (-3606 : ℚ), 6300, (-15428 : ℚ)]⟩ := by
    dsimp only [t2E1yw]; rw [hQ_x2, hQ_x3, hQ_y2, hQ_y3, hQ_y4, hQ_z2, hQ_z3, hQ_z4]; simp only [truncSerQ_ofNat]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_e2y : t2E2yw (xL : TruncSerQ 7) yL zL = ⟨![0, (-97 : ℚ), 211, 153, (-233 : ℚ), 1727, (-5405 : ℚ)]⟩ := by
    dsimp only [t2E2yw]; rw [hQ_x2, hQ_x3, hQ_y2, hQ_y3, hQ_y4, hQ_z2, hQ_z3, hQ_z4]; simp only [truncSerQ_ofNat]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_e3y : t2E3yw (xL : TruncSerQ 7) yL zL = ⟨![0, 0, 0, (-97 : ℚ), 211, 56, (-216 : ℚ)]⟩ := by
    dsimp only [t2E3yw]; rw [hQ_x2, hQ_y2, hQ_y3, hQ_y4, hQ_z2, hQ_z3, hQ_z4]; simp only [truncSerQ_ofNat]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_m11 : qcT2M11w (xL : TruncSerQ 7) yL zL = ⟨![0, 0, 194, 160, (-408 : ℚ), 508, (-1400 : ℚ)]⟩ := by
    dsimp only [qcT2M11w]; rw [hQ_x2, hQ_y2, hQ_y3, hQ_y4, hQ_z2, hQ_z3, hQ_z4]; simp only [truncSerQ_ofNat]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_m12 : qcT2M12w (xL : TruncSerQ 7) yL zL = ⟨![0, 0, 0, 0, 194, (-131 : ℚ), (-163 : ℚ)]⟩ := by
    dsimp only [qcT2M12w]; rw [hQ_x2, hQ_y2, hQ_y3, hQ_y4, hQ_z2, hQ_z3, hQ_z4]; simp only [truncSerQ_ofNat]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_m21 : qcT2M21w (xL : TruncSerQ 7) yL zL = ⟨![0, 0, 0, 0, 97, (-114 : ℚ), 218]⟩ := by
    dsimp only [qcT2M21w]; rw [hQ_x2, hQ_y2, hQ_y3, hQ_y4, hQ_z2, hQ_z3, hQ_z4]; simp only [truncSerQ_ofNat]; apply truncSerQ_eq_of_coeff; decide +kernel
  exact toTruncSerQ7_t2PwQv_mul .P0 0 xL yL zL hcL t2P0_pwQ t2P0_qvQ (fun i => match i with | 0 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; rw [hQ_den, hQ_e3y, hQ_m12, hQ_m21, hQ_e3]; simp only [truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 1 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; rw [hQ_den, hQ_e2y, hQ_m11, hQ_e2]; simp only [truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 2 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; rw [hQ_den, hQ_e1y, hQ_e1]; simp only [truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel) (fun i => match i with | 0 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; rw [hQ_den, hQ_m12, hQ_m21, hQ_e3]; simp only [truncSerQ_ofNat, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 1 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; rw [hQ_den, hQ_m11, hQ_e2]; simp only [truncSerQ_ofNat, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 2 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; rw [hQ_den, hQ_e1]; apply truncSerQ_eq_of_coeff; decide +kernel)
def t2P0_pwQr : Fin 3 → TruncSerQ 3 := ![⟨![0, 0, 0]⟩, ⟨![0, (-1 : ℚ), 5]⟩, ⟨![0, 2, (-17 : ℚ)]⟩]
def t2P0_qvQr : Fin 3 → TruncSerQ 3 := ![⟨![0, 0, 0]⟩, ⟨![0, 0, (-2 : ℚ)]⟩, ⟨![0, 2, 0]⟩]
def t2P0_qm_Qr : Matrix (Fin 3) (Fin 3) (TruncSerQ 3) := ![![⟨![0, (-1 : ℚ), 5]⟩, ⟨![0, 0, 0]⟩, ⟨![0, 0, 0]⟩], ![⟨![0, 4, (-34 : ℚ)]⟩, ⟨![0, 2, (-10 : ℚ)]⟩, ⟨![0, 0, (-2 : ℚ)]⟩], ![⟨![3, 0, 0]⟩, ⟨![0, (-2 : ℚ), 17]⟩, ⟨![0, 2, (-6 : ℚ)]⟩]]
def t2P0_adj_Qr : Matrix (Fin 3) (Fin 3) (TruncSerQ 3) := ![![⟨![0, 0, 4]⟩, ⟨![0, 0, 0]⟩, ⟨![0, 0, 0]⟩], ![⟨![0, 0, (-14 : ℚ)]⟩, ⟨![0, 0, (-2 : ℚ)]⟩, ⟨![0, 0, 0]⟩], ![⟨![0, (-6 : ℚ), 22]⟩, ⟨![0, 0, (-2 : ℚ)]⟩, ⟨![0, 0, (-2 : ℚ)]⟩]]
lemma t2P0_chow_Qr :
    (quotMulMat t2P0_pwQr (quotDeriv t2P0_pwQr)).det = 0 ∧ ∀ i, quotAdj t2P0_pwQr (quotDeriv t2P0_pwQr) t2P0_qvQr i = 0 := by
  have hQM_Qr : quotMulMat t2P0_pwQr (quotDeriv t2P0_pwQr) = t2P0_qm_Qr := by
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
  have hAdj_Qr : t2P0_qm_Qr.adjugate = t2P0_adj_Qr := by
    rw [Matrix.adjugate_fin_three]; apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
  have hDet_Qr : t2P0_qm_Qr.det = (t2P0_qm_Qr * t2P0_adj_Qr) 0 0 := by
    rw [← hAdj_Qr, Matrix.mul_adjugate]; simp
  exact ⟨by rw [hQM_Qr, hDet_Qr]; apply truncSerQ_eq_of_coeff; decide +kernel, fun i => by unfold quotAdj; rw [hQM_Qr, hAdj_Qr]; fin_cases i <;> (apply truncSerQ_eq_of_coeff; decide +kernel)⟩
def t2P0_qm_M : Matrix (Fin 3) (Fin 3) (ModSerN 8) := ![![⟨![0, 16806, 5, 16801, 16777, 168, 16638, 15335]⟩, ⟨![0, 0, 0, 16804, 15, 16786, 16726, 462]⟩, ⟨![0, 0, 0, 0, 2, 16780, 127, 16695]⟩], ![⟨![0, 4, 16773, 56, 186, 15515, 2008, 8676]⟩, ⟨![0, 2, 16797, 12, 60, 16471, 338, 2944]⟩, ⟨![0, 0, 16805, 24, 16697, 68, 1708, 8443]⟩], ![⟨![3, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨![0, 16805, 17, 16779, 16714, 646, 15803, 12469]⟩, ⟨![0, 2, 16801, 16751, 461, 15891, 12183, 518]⟩]]
def t2P0_adj_M : Matrix (Fin 3) (Fin 3) (ModSerN 8) := ![![⟨![0, 0, 4, 16771, 54, 846, 11153, 7480]⟩, ⟨![0, 0, 0, 0, 6, 16755, 52, 1490]⟩, ⟨![0, 0, 0, 0, 0, 2, 16779, 184]⟩], ![⟨![0, 0, 16793, 164, 16385, 13227, 14491, 2320]⟩, ⟨![0, 0, 16805, 16, 8, 16123, 3692, 14755]⟩, ⟨![0, 0, 0, 16805, 34, 16573, 526, 3302]⟩], ![⟨![0, 16801, 22, 100, 15825, 2168, 8910, 12827]⟩, ⟨![0, 0, 16805, 18, 16727, 26, 1546, 9367]⟩, ⟨![0, 0, 16805, 20, 16745, 16645, 1962, 11379]⟩]]
lemma t2P0_chow_M :
    ModSerN.divXPow 3 (quotMulMat t2P0_pwN (quotDeriv t2P0_pwN)).det * t2P0_invUM = 1 ∧ ∀ i, t2P0_invUM * ModSerN.divXPow 3 (quotAdj t2P0_pwN (quotDeriv t2P0_pwN) t2P0_qvN i) = t2P0_vaM i := by
  have hQM_M : quotMulMat t2P0_pwN (quotDeriv t2P0_pwN) = t2P0_qm_M := by
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> (apply modSerN_eq_of_coeff; decide +kernel)
  have hAdj_M : t2P0_qm_M.adjugate = t2P0_adj_M := by
    rw [Matrix.adjugate_fin_three]; apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> (apply modSerN_eq_of_coeff; decide +kernel)
  have hDet_M : t2P0_qm_M.det = (t2P0_qm_M * t2P0_adj_M) 0 0 := by
    rw [← hAdj_M, Matrix.mul_adjugate]; simp
  have hdivD_M : ModSerN.divXPow 3 t2P0_qm_M.det = (⟨![16803, 56, 16579, 15831, 14176]⟩ : ModSerN 5) := by
    rw [hDet_M]; apply modSerN_eq_of_coeff; decide +kernel
  have hdivR_M : ∀ i : Fin 3, ModSerN.divXPow 3 (t2P0_adj_M.mulVec t2P0_qvN i) = (![⟨![0, 0, 0, 0, 16779]⟩, ⟨![0, 0, 28, 16399, 2060]⟩, ⟨![16803, 44, 16679, 16095, 7148]⟩] : Fin 3 → ModSerN 5) i := fun i => by
    fin_cases i <;> (apply modSerN_eq_of_coeff; decide +kernel)
  exact ⟨by rw [hQM_M, hdivD_M]; apply modSerN_eq_of_coeff; decide +kernel, fun i => by unfold quotAdj; rw [hQM_M, hAdj_M, hdivR_M i]; fin_cases i <;> (apply modSerN_eq_of_coeff; decide +kernel)⟩
def t2P0_qm_Qfull : Matrix (Fin 3) (Fin 3) (TruncSerQ 7) := ![![⟨![0, (-1 : ℚ), 5, (-6 : ℚ), (-30 : ℚ), 168, (-169 : ℚ)]⟩, ⟨![0, 0, 0, (-3 : ℚ), 15, (-21 : ℚ), (-81 : ℚ)]⟩, ⟨![0, 0, 0, 0, 2, (-27 : ℚ), 127]⟩], ![⟨![0, 4, (-34 : ℚ), 56, 186, (-1292 : ℚ), 2008]⟩, ⟨![0, 2, (-10 : ℚ), 12, 60, (-336 : ℚ), 338]⟩, ⟨![0, 0, (-2 : ℚ), 24, (-110 : ℚ), 68, 1708]⟩], ![⟨![3, 0, 0, 0, 0, 0, 0]⟩, ⟨![0, (-2 : ℚ), 17, (-28 : ℚ), (-93 : ℚ), 646, (-1004 : ℚ)]⟩, ⟨![0, 2, (-6 : ℚ), (-56 : ℚ), 461, (-916 : ℚ), (-4624 : ℚ)]⟩]]
def t2P0_adj_Qfull : Matrix (Fin 3) (Fin 3) (TruncSerQ 7) := ![![⟨![0, 0, 4, (-36 : ℚ), 54, 846, (-5654 : ℚ)]⟩, ⟨![0, 0, 0, 0, 6, (-52 : ℚ), 52]⟩, ⟨![0, 0, 0, 0, 0, 2, (-28 : ℚ)]⟩], ![⟨![0, 0, (-14 : ℚ), 164, (-422 : ℚ), (-3580 : ℚ), 31298]⟩, ⟨![0, 0, (-2 : ℚ), 16, 8, (-684 : ℚ), 3692]⟩, ⟨![0, 0, 0, (-2 : ℚ), 34, (-234 : ℚ), 526]⟩], ![⟨![0, (-6 : ℚ), 22, 100, (-982 : ℚ), 2168, 8910]⟩, ⟨![0, 0, (-2 : ℚ), 18, (-80 : ℚ), 26, 1546]⟩, ⟨![0, 0, (-2 : ℚ), 20, (-62 : ℚ), (-162 : ℚ), 1962]⟩]]
lemma t2P0_chow_Qfull :
    ∀ i, TruncSerQ.divXPow 3 (quotMulMat t2P0_pwQ (quotDeriv t2P0_pwQ)).det * t2P0_vaQ i = TruncSerQ.divXPow 3 (quotAdj t2P0_pwQ (quotDeriv t2P0_pwQ) t2P0_qvQ i) := by
  have hQM_Qfull : quotMulMat t2P0_pwQ (quotDeriv t2P0_pwQ) = t2P0_qm_Qfull := by
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
  have hAdj_Qfull : t2P0_qm_Qfull.adjugate = t2P0_adj_Qfull := by
    rw [Matrix.adjugate_fin_three]; apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
  have hDet_Qfull : t2P0_qm_Qfull.det = (t2P0_qm_Qfull * t2P0_adj_Qfull) 0 0 := by
    rw [← hAdj_Qfull, Matrix.mul_adjugate]; simp
  have hdivD_Qfull : TruncSerQ.divXPow 3 t2P0_qm_Qfull.det = (⟨![(-4 : ℚ), 56, (-228 : ℚ), (-976 : ℚ)]⟩ : TruncSerQ 4) := by
    rw [hDet_Qfull]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hdivR_Qfull : ∀ i : Fin 3, TruncSerQ.divXPow 3 (t2P0_adj_Qfull.mulVec t2P0_qvQ i) = (![⟨![0, 0, 0, 0]⟩, ⟨![0, 0, 28, (-408 : ℚ)]⟩, ⟨![(-4 : ℚ), 44, (-128 : ℚ), (-712 : ℚ)]⟩] : Fin 3 → TruncSerQ 4) i := fun i => by
    fin_cases i <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
  intro i; unfold quotAdj; rw [hQM_Qfull, hAdj_Qfull, hdivD_Qfull, hdivR_Qfull i]; fin_cases i <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
theorem t2P0_cert :
    ∃ (vA : Fin 3 → PowerSeries ℤ_[7])
      (hM_det : PadicInt.toZMod (PowerSeries.constantCoeff (chowEvalMat 0 (t2PwPS .P0 0) vA (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t2P0_b s))).det) ≠ 0)
      (m0 : Fin 3 → ℤ_[7])
      (h0 : ∀ j, evalPS (7 * m0 j) (dvd_mul_right 7 (m0 j)) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff (chowMovingF 0 (t2PwPS .P0 0) vA (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t2P0_e0) (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t2P0_b s)) hM_det)) (t2P0_B3 j)) = 0)
      (h1 : ∀ j, PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS (m0 j) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff (chowMovingF 0 (t2PwPS .P0 0) vA (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t2P0_e0) (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t2P0_b s)) hM_det)) (t2P0_B3 j)))) ≠ 0),
      let fA := chowMovingF 0 (t2PwPS .P0 0) vA (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t2P0_e0) (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t2P0_b s)) hM_det
      (∀ e, toModSer5 (fA e) = t2P0_fA5 e) ∧
      (∀ j, PadicInt.toZModPow 4 (m0 j) = (t2P0_m4 j : ZMod (7 ^ 4))) ∧
      (∀ j, toModSer5 (henselRootPSFrom 3 fA (t2P0_B3 j) (m0 j) (h0 j) (h1 j)) = t2P0_s5 j) ∧
      (∀ e, toTruncSerQ7Hom 4 (fA e) = truncSerQToQ7 4 (t2P0_fAQ e)) ∧
      (∀ (m : ℤ_[7]), m ≠ 0 → ∀ (E : Stage2.Div ℚ_[7]) (hE : IsChowWDiv 3 E (t2DenW (diskParam .P0 m).1 (diskParam .P0 m).2.1 (diskParam .P0 m).2.2) (fun a b c => qcT2ChowW a b c (diskParam .P0 m).1 (diskParam .P0 m).2.1 (diskParam .P0 m).2.2)), (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA (diskSpec .P0).xPS (diskSpec .P0).yPS (diskSpec .P0).zPS) : ℚ_[7]) ≠ 0 → (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA 1 0 0) : ℚ_[7]) ≠ 0 → let mB : Fin 3 → ℤ_[7] := fun j => m0 j + m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSFromTilde 3 fA (t2P0_B3 j) (m0 j) (h0 j) (h1 j)); (∀ j : Fin 3, mod5To4 (PadicInt.toZModPow 5 (mB j)) = mod5To4 (henselM5 (t2P0_m4 j) (t2P0_s5 j) (PadicInt.toZModPow 5 m))) ∧ Disjoint (ptDiv0Q7 .P0 m).1.support (subD0Q7 3 E hE.deg).1.support ∧ h7LocQ7 (ptDiv0Q7 .P0 m) (subD0Q7 3 E hE.deg) = log7 (((evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA (diskSpec .P0).xPS (diskSpec .P0).yPS (diskSpec .P0).zPS) : ℚ_[7]) / (((diskParam .P0 m).1 : ℚ_[7]) + (diskParam .P0 m).2.1 + (diskParam .P0 m).2.2) ^ 3) / (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA 1 0 0) : ℚ_[7])) + (([0, 3].length : ℤ) - 3) * h7LocQ7 (ptDiv0Q7 .P0 m) baseOffsetQ7 + ([0, 3].map (fun l => h7LocQ7 (ptDiv0Q7 .P0 m) (rlineWDiv l))).sum - ([].map (fun (bk : Disk11 × ℤ) => (bk.2 : ℤ_[7]) * h7LocQ7 (ptDiv0Q7 .P0 m) (baseAltQ7 bk.1))).sum - ∑ j : Fin 3, (h7LocQ7 (ptDiv0Q7 .P0 m) (baseAltQ7 (t2P0_B3 j)) + h7LocQ7 (ptDiv0Q7 .P0 m) ⟨tinyDiv [(t2P0_B3 j, mB j, 0)], degDiv_tinyDiv _⟩)) := by
  rcases t2P0_pwqv_mod with ⟨hPwN, hQvN⟩
  rcases t2P0_pwqv_q with ⟨hPwQ_full, hQvQ_full⟩
  have hPwQ_r : ∀ i, toTruncSerQ7Hom 3 (t2PwPS .P0 0 i) = truncSerQToQ7 3 (t2P0_pwQr i) := fun i => by
    rw [toTruncSerQ7_trunc (by decide : 3 ≤ 7) _ _ (hPwQ_full i)]; congr 1; fin_cases i <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
  have hQvQ_r : ∀ i, toTruncSerQ7Hom 3 (t2QvPS .P0 0 i) = truncSerQToQ7 3 (t2P0_qvQr i) := fun i => by
    rw [toTruncSerQ7_trunc (by decide : 3 ≤ 7) _ _ (hQvQ_full i)]; congr 1; fin_cases i <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
  rcases certify_chowVA_pos (by omega : 0 < 5) (t2PwPS .P0 0) (t2QvPS .P0 0) t2P0_pwQr t2P0_qvQr hPwQ_r hQvQ_r t2P0_chow_Qr.1 t2P0_chow_Qr.2 t2P0_pwN t2P0_qvN hPwN hQvN t2P0_invUM t2P0_vaM t2P0_chow_M.1 t2P0_chow_M.2 with ⟨hD_lt, hD_u, hR_lt, hVAM, hVA_pos⟩
  let vA := chowVA 3 (t2PwPS .P0 0) (t2QvPS .P0 0) hD_lt hD_u hR_lt
  have hPw5 : ∀ i, toModSer5 (t2PwPS .P0 0 i) = t2P0_pw5 i := fun i => (toModSer5_of_toModSerN (by omega) (hPwN i)).trans (by fin_cases i <;> decide +kernel)
  have hVA5 : ∀ i, toModSer5 (vA i) = t2P0_va5 i := fun i => (toModSer5_of_toModSerN (by omega) (hVAM i)).trans (by fin_cases i <;> decide +kernel)
  rcases moving_chow_cubic_cert_occ (by omega) (by omega) .P0 0 (t2PwPS .P0 0) vA t2P0_pw5 t2P0_va5 hPw5 hVA5
    (fun m hm => ⟨(hVA_pos m hm).1, fun _ _ => trivial⟩) (t2QvPS .P0 0) (fun m hm => (hVA_pos m hm).2) [0, 3] [] t2P0_B3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    t2P0_e0 t2P0_b t2P0_he0_R t2P0_hb_R t2P0_M5 t2P0_rhs5 t2P0_beta5 t2P0_fA5
    (by dsimp only; intro i j; fin_cases i <;> fin_cases j <;> decide +kernel) (by dsimp only; intro i; fin_cases i <;> decide +kernel)
    (mod5To7_det_ne_zero_of_inv t2P0_M5 t2P0_invM7 (by intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by funext i; fin_cases i <;> decide +kernel) (by intro e; revert e; decide +kernel)
    ⟨⟨(1, 1, 1), by decide⟩, by decide⟩
    t2P0_m4 t2P0_s5 (by decide) (by intro j; fin_cases j <;> decide +kernel) (by intro j; fin_cases j <;> decide +kernel)
    (by intro j; fin_cases j <;> decide +kernel) (by intro j; fin_cases j <;> decide +kernel)
    (fun j m' => notMem_R_eff_pt [0, 3] [] (t2P0_B3 j) m' (by fin_cases j <;> decide)) with
    ⟨hM_det, m0, h0, h1, hfA5, hm4, hs5, hall⟩
  have hVAQ : ∀ i, toTruncSerQ7Hom 4 (vA i) = truncSerQToQ7 4 (t2P0_vaQ i) :=
    toTruncSerQ7_chowVA (t2PwPS .P0 0) (t2QvPS .P0 0) _ hD_u _ t2P0_pwQ t2P0_qvQ hPwQ_full hQvQ_full t2P0_vaQ t2P0_chow_Qfull
  have hPwQK : ∀ i, toTruncSerQ7Hom 4 (t2PwPS .P0 0 i) = truncSerQToQ7 4 (t2P0_pwQK i) := fun i => by
    rw [toTruncSerQ7_trunc (by decide : 4 ≤ 7) _ _ (hPwQ_full i)]; congr 1; fin_cases i <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
  have hfAQ := toTruncSerQ7_chowMovingF 0 (t2PwPS .P0 0) vA t2P0_e0 t2P0_b hM_det t2P0_pwQK t2P0_vaQ hPwQK hVAQ t2P0_MQ t2P0_rhsQ t2P0_betaQ t2P0_fAQ
    (by dsimp only; intro i j; rw [evalV3_quot_eq_of_mon_R _ _ _ _ _ t2P0Q_mon t2P0Q_hmon]; fin_cases i <;> fin_cases j <;> (simp only [Stage2.mapV, eq_intCast, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel)) (by dsimp only; intro i; rw [evalV3_quot_eq_of_mon_R _ _ _ _ _ t2P0Q_mon t2P0Q_hmon]; fin_cases i <;> (simp only [Stage2.mapV, eq_intCast, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel)) (by funext i; fin_cases i <;> (apply truncSerQ_eq_of_coeff; decide +kernel)) (by intro e; apply truncSerQ_eq_of_coeff; intro j; simp only [truncSerQ_intCast]; revert e j; decide +kernel)
  exact ⟨vA, hM_det, m0, h0, h1, hfA5, hm4, hs5, hfAQ, (fun m hm E hE hfQ hfP0 => let h := hall m hm E _ _ hE (t2_chow_poly_spec .P0 0 m) (t2P0_disj m hm E hE).1 (t2P0_disj m hm E hE).2 hfQ hfP0; ⟨h.2.1, h.2.2.1, h.2.2.2⟩)⟩

/-! ## Section 2: Occupied Disk `P1` (`H₁` and `H₂` mod `49`, `N = 4`, `g₁ = 5 mod 7`) -/
/-! ### Moving Cubic `t2P1` (`T2` on `P1`, `r=0, M=5, lam=0, rlines=[1], fix=[('P4', 1), ('P5', 1), ('P6', 1)], B3=['P3', 'V0', 'V3']`) -/
def t2P1_e0 : Stage2.V 3 ℤ := mkV3 (-17) 90 38 (-120) (-225) 99 135 0 0 0
def t2P1_b : Fin 3 → Stage2.V 3 ℤ := ![
  mkV3 (-1) 0 19 (-15) 0 (-48) 0 45 0 0,
  mkV3 (-3) 5 12 0 (-20) (-9) 0 0 15 0,
  mkV3 (-2) 0 13 0 0 (-26) 0 0 0 15]
def t2P1_invD5 : ModSer5 := ⟨2406, 646, 809, 114, 11540⟩
def t2P1_pw5 : Fin 3 → ModSer5 := ![⟨16212, 3460, 1934, 4670, 15002⟩, ⟨6396, 6791, 13970, 2937, 14157⟩, ⟨2230, 13459, 858, 6692, 6849⟩]
def t2P1_qv5 : Fin 3 → ModSer5 := ![⟨15766, 7432, 15808, 4468, 6353⟩, ⟨11898, 13190, 2237, 5033, 14207⟩, ⟨4017, 13194, 11490, 4318, 9656⟩]
def t2P1_invDisc5 : ModSer5 := ⟨10693, 1499, 13009, 8272, 7606⟩
def t2P1_va5 : Fin 3 → ModSer5 := ![⟨13173, 7256, 8050, 5779, 7214⟩, ⟨11358, 656, 2322, 16701, 15886⟩, ⟨13170, 14542, 6183, 4660, 4246⟩]
def t2P1_M5 : Matrix (Fin 3) (Fin 3) ModSer5 := ![![⟨15822, 8913, 15103, 3750, 32⟩, ⟨12328, 6522, 8623, 1223, 676⟩, ⟨2322, 12959, 14887, 4351, 4122⟩], ![⟨12368, 15369, 1470, 7633, 927⟩, ⟨3399, 2427, 13555, 13251, 9903⟩, ⟨7508, 12603, 5943, 2119, 3137⟩], ![⟨971, 4392, 588, 13149, 14050⟩, ⟨12479, 2611, 4137, 1083, 10454⟩, ⟨5588, 6037, 13862, 6191, 2267⟩]]
def t2P1_invM7 : Matrix (Fin 3) (Fin 3) (ZMod 7) := ![![5, 5, 2], ![6, 0, 6], ![4, 5, 5]]
def t2P1_rhs5 : Fin 3 → ModSer5 := ![⟨8812, 13057, 11123, 490, 16720⟩, ⟨4280, 398, 10635, 2239, 13059⟩, ⟨4869, 16255, 12590, 14514, 15414⟩]
def t2P1_beta5 : Fin 3 → ModSer5 := ![⟨4, 2307, 13162, 15527, 15845⟩, ⟨16762, 11301, 13552, 6869, 1648⟩, ⟨8438, 144, 8137, 11211, 3285⟩]
def t2P1_fA5 : Stage2.V 3 ModSer5 := mkV3 ⟨45, 13923, 13943, 8672, 6255⟩ ⟨16672, 6084, 532, 731, 8240⟩ ⟨8426, 13247, 14273, 2167, 10589⟩ ⟨16627, 15816, 4254, 2393, 14430⟩ ⟨675, 9278, 14679, 13883, 654⟩ ⟨16222, 2302, 9500, 10659, 13162⟩ ⟨135, 0, 0, 0, 0⟩ ⟨180, 2973, 4045, 9628, 7131⟩ ⟨16132, 1445, 1596, 2193, 7913⟩ ⟨8921, 2160, 4406, 95, 15661⟩
def t2P1_B3 : Fin 3 → Disk11 := ![.P3, .V0, .V3]
def t2P1_m4 : Fin 3 → ℕ := ![0, 1501, 1751]
def t2P1_s5 : Fin 3 → ModSer5 := ![⟨0, 12230, 9527, 3325, 3680⟩, ⟨0, 151, 7777, 322, 9278⟩, ⟨0, 12228, 12834, 10520, 3991⟩]
def t2P1_pwQ : Fin 3 → TruncSerQ 1 := ![⟨![((-7 : ℚ) / 113)]⟩, ⟨![((47 : ℚ) / 113)]⟩, ⟨![((-115 : ℚ) / 113)]⟩]
def t2P1_qvQ : Fin 3 → TruncSerQ 1 := ![⟨![((16 : ℚ) / 113)]⟩, ⟨![((-86 : ℚ) / 113)]⟩, ⟨![((132 : ℚ) / 113)]⟩]
def t2P1_vaQ : Fin 3 → TruncSerQ 1 := ![⟨![((-2 : ℚ) / 37)]⟩, ⟨![((71 : ℚ) / 37)]⟩, ⟨![((-113 : ℚ) / 37)]⟩]
def t2P1_fA0Q : Stage2.V 3 ℚ := mkV3 45 (-135 : ℚ) ((45 : ℚ) / 2) (-180 : ℚ) 675 (-585 : ℚ) 135 180 (-675 : ℚ) ((1035 : ℚ) / 2)
lemma t2P1_he0_R : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t2P1_e0) ∈
    Stage2.homSpace 3 (([1].map (RLineF ℚ_[7])).sum + ([(.P4, 1), (.P5, 1), (.P6, 1)].map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum) :=
  mem_homSpace_occ [1] (by decide) [(.P4, 1), (.P5, 1), (.P6, 1)] (by decide) t2P1_e0 (fun l hl => by rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 1 t2P1_e0 1 (by decide) (mkV3 0 0 (-62) 45 90 (-13) (-45) 15 (-45) 15) (by decide +kernel)) (fun bk hbk hfQ => by rcases List.mem_cons.mp hbk with rfl | hbk; exact pt_le_divHom_k1_int .P4 1 1 1 1 (by simpa using rat_coords_P4) t2P1_e0 hfQ (by decide); rcases List.mem_cons.mp hbk with rfl | hbk; exact pt_le_divHom_k1_int .P5 1 (-1) 1 1 (by simpa using rat_coords_P5) t2P1_e0 hfQ (by decide); rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_k1_int .P6 5 3 2 5 (by norm_num [rat_coords_P6]) t2P1_e0 hfQ (by decide))
lemma t2P1_hb_R (s : Fin 3) : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t2P1_b s)) ∈
    Stage2.homSpace 3 (([1].map (RLineF ℚ_[7])).sum + ([(.P4, 1), (.P5, 1), (.P6, 1)].map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum) := by
  fin_cases s
  · exact mem_homSpace_occ [1] (by decide) [(.P4, 1), (.P5, 1), (.P6, 1)] (by decide) (t2P1_b 0) (fun l hl => by rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 1 (t2P1_b 0) 1 (by decide) (mkV3 0 0 (-1) 0 0 16 0 (-15) 0 0) (by decide +kernel)) (fun bk hbk hfQ => by rcases List.mem_cons.mp hbk with rfl | hbk; exact pt_le_divHom_k1_int .P4 1 1 1 1 (by simpa using rat_coords_P4) (t2P1_b 0) hfQ (by decide); rcases List.mem_cons.mp hbk with rfl | hbk; exact pt_le_divHom_k1_int .P5 1 (-1) 1 1 (by simpa using rat_coords_P5) (t2P1_b 0) hfQ (by decide); rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_k1_int .P6 5 3 2 5 (by norm_num [rat_coords_P6]) (t2P1_b 0) hfQ (by decide))
  · exact mem_homSpace_occ [1] (by decide) [(.P4, 1), (.P5, 1), (.P6, 1)] (by decide) (t2P1_b 1) (fun l hl => by rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 1 (t2P1_b 1) 1 (by decide) (mkV3 0 0 (-3) 0 5 3 0 0 (-5) 0) (by decide +kernel)) (fun bk hbk hfQ => by rcases List.mem_cons.mp hbk with rfl | hbk; exact pt_le_divHom_k1_int .P4 1 1 1 1 (by simpa using rat_coords_P4) (t2P1_b 1) hfQ (by decide); rcases List.mem_cons.mp hbk with rfl | hbk; exact pt_le_divHom_k1_int .P5 1 (-1) 1 1 (by simpa using rat_coords_P5) (t2P1_b 1) hfQ (by decide); rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_k1_int .P6 5 3 2 5 (by norm_num [rat_coords_P6]) (t2P1_b 1) hfQ (by decide))
  · exact mem_homSpace_occ [1] (by decide) [(.P4, 1), (.P5, 1), (.P6, 1)] (by decide) (t2P1_b 2) (fun l hl => by rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 1 (t2P1_b 2) 1 (by decide) (mkV3 0 0 (-2) 0 0 7 0 0 0 (-5)) (by decide +kernel)) (fun bk hbk hfQ => by rcases List.mem_cons.mp hbk with rfl | hbk; exact pt_le_divHom_k1_int .P4 1 1 1 1 (by simpa using rat_coords_P4) (t2P1_b 2) hfQ (by decide); rcases List.mem_cons.mp hbk with rfl | hbk; exact pt_le_divHom_k1_int .P5 1 (-1) 1 1 (by simpa using rat_coords_P5) (t2P1_b 2) hfQ (by decide); rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_k1_int .P6 5 3 2 5 (by norm_num [rat_coords_P6]) (t2P1_b 2) hfQ (by decide))
lemma t2P1_disj (m : ℤ_[7]) (E : Stage2.Div ℚ_[7])
    (hE : IsChowWDiv 3 E (t2DenW (diskParam .P1 m).1 (diskParam .P1 m).2.1 (diskParam .P1 m).2.2)
      (fun a b c => qcT2ChowW a b c (diskParam .P1 m).1 (diskParam .P1 m).2.1 (diskParam .P1 m).2.2)) :
    Disjoint (([1].map (RLineF ℚ_[7])).sum + (([(.P4, 1), (.P5, 1), (.P6, 1)] : List (Disk11 × ℤ)).map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum).support E.support ∧
    ∀ (j : Fin 3) (m' : ℤ_[7]), Stage2.ptPlace (diskParamPt (t2P1_B3 j) m') ∉ E.support := by
  have hpoly : ∃ chowP : Polynomial (Polynomial ℚ_[7]), ∀ t c : ℚ_[7],
      qcT2ChowW (-t) 1 c (diskParam .P1 m).1 (diskParam .P1 m).2.1 (diskParam .P1 m).2.2 = (chowP.eval (Polynomial.C c)).eval t :=
    let ⟨P, hP, _, _⟩ := t2_chow_poly_spec .P1 0 m; ⟨P, hP⟩
  constructor
  · refine disjoint_R_eff_E ([1] : List (Fin 4)) ([(.P4, 1), (.P5, 1), (.P6, 1)] : List (Disk11 × ℤ)) E ?_ ?_
    · intro l hl; rcases List.mem_singleton.mp hl with rfl
      exact (hE.disjoint_RLineF_of_chowW_ne_zero hpoly 1 1 4 (-1) (by norm_num) goldLine_Q7_eq_smul_1 (by simpa using t2ChowW_ne_zero_of_mod7 .P1 m (-1) 1 4 (by decide +kernel))).symm
    · intro bk hbk; rcases List.mem_cons.mp hbk with rfl | hbk
      · exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P4 0 (0 : ℚ_[7]) (by simpa using t2ChowW_pt_ne_zero_of_mod7 .P1 .P4 m 0 0 (by decide +kernel))
      · rcases List.mem_cons.mp hbk with rfl | hbk
        · exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P5 0 (0 : ℚ_[7]) (by simpa using t2ChowW_pt_ne_zero_of_mod7 .P1 .P5 m 0 0 (by decide +kernel))
        · rcases List.mem_singleton.mp hbk with rfl
          exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P6 0 (0 : ℚ_[7]) (by simpa using t2ChowW_pt_ne_zero_of_mod7 .P1 .P6 m 0 0 (by decide +kernel))
  · intro j m'; fin_cases j
    · exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P3 m' (1 : ℚ_[7]) (by simpa using t2ChowW_pt_ne_zero_of_mod7 .P1 .P3 m m' 1 (by decide +kernel))
    · exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .V0 m' (1 : ℚ_[7]) (by simpa using t2ChowW_pt_ne_zero_of_mod7 .P1 .V0 m m' 1 (by decide +kernel))
    · exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .V3 m' (0 : ℚ_[7]) (by simpa using t2ChowW_pt_ne_zero_of_mod7 .P1 .V3 m m' 0 (by decide +kernel))
theorem t2P1_cert :
    ∃ (vA : Fin 3 → PowerSeries ℤ_[7])
      (hM_det : PadicInt.toZMod (PowerSeries.constantCoeff (chowEvalMat 0 (t2PwPS .P1 0) vA (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t2P1_b s))).det) ≠ 0)
      (m0 : Fin 3 → ℤ_[7])
      (h0 : ∀ j, evalPS (7 * m0 j) (dvd_mul_right 7 (m0 j)) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff (chowMovingF 0 (t2PwPS .P1 0) vA (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t2P1_e0) (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t2P1_b s)) hM_det)) (t2P1_B3 j)) = 0)
      (h1 : ∀ j, PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS (m0 j) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff (chowMovingF 0 (t2PwPS .P1 0) vA (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t2P1_e0) (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t2P1_b s)) hM_det)) (t2P1_B3 j)))) ≠ 0),
      let fA := chowMovingF 0 (t2PwPS .P1 0) vA (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t2P1_e0) (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t2P1_b s)) hM_det
      (∀ e, toModSer5 (fA e) = t2P1_fA5 e) ∧
      (∀ j, PadicInt.toZModPow 4 (m0 j) = (t2P1_m4 j : ZMod (7 ^ 4))) ∧
      (∀ j, toModSer5 (henselRootPSFrom 3 fA (t2P1_B3 j) (m0 j) (h0 j) (h1 j)) = t2P1_s5 j) ∧
      (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 PowerSeries.constantCoeff fA) = Stage2.mapV 3 (Rat.castHom ℚ_[7]) t2P1_fA0Q) ∧
      (∀ (E0 : Stage2.Div ℚ_[7]), IsChowWDiv 3 E0 (t2DenW (diskParam .P1 0).1 (diskParam .P1 0).2.1 (diskParam .P1 0).2.2) (fun a b c => qcT2ChowW a b c (diskParam .P1 0).1 (diskParam .P1 0).2.1 (diskParam .P1 0).2.2) → let fA0Q := Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 PowerSeries.constantCoeff fA); ∃ hfA0Q : fA0Q ≠ 0, Stage2.divHom 3 fA0Q hfA0Q = ([1].map (RLineF ℚ_[7])).sum + ([(.P4, 1), (.P5, 1), (.P6, 1)].map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum + E0 + ∑ j : Fin 3, Finsupp.single (Stage2.ptPlace (diskParamPt (t2P1_B3 j) (m0 j))) 1) ∧
      (∀ (m : ℤ_[7]), m ≠ 0 → ∀ (E : Stage2.Div ℚ_[7]) (hE : IsChowWDiv 3 E (t2DenW (diskParam .P1 m).1 (diskParam .P1 m).2.1 (diskParam .P1 m).2.2) (fun a b c => qcT2ChowW a b c (diskParam .P1 m).1 (diskParam .P1 m).2.1 (diskParam .P1 m).2.2)), (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA (diskSpec .P1).xPS (diskSpec .P1).yPS (diskSpec .P1).zPS) : ℚ_[7]) ≠ 0 → (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA 1 0 0) : ℚ_[7]) ≠ 0 → let mB : Fin 3 → ℤ_[7] := fun j => m0 j + m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSFromTilde 3 fA (t2P1_B3 j) (m0 j) (h0 j) (h1 j)); (∀ j : Fin 3, mod5To4 (PadicInt.toZModPow 5 (mB j)) = mod5To4 (henselM5 (t2P1_m4 j) (t2P1_s5 j) (PadicInt.toZModPow 5 m))) ∧ Disjoint (ptDiv0Q7 .P1 m).1.support (subD0Q7 3 E hE.deg).1.support ∧ h7LocQ7 (ptDiv0Q7 .P1 m) (subD0Q7 3 E hE.deg) = log7 (((evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA (diskSpec .P1).xPS (diskSpec .P1).yPS (diskSpec .P1).zPS) : ℚ_[7]) / (((diskParam .P1 m).1 : ℚ_[7]) + (diskParam .P1 m).2.1 + (diskParam .P1 m).2.2) ^ 3) / (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA 1 0 0) : ℚ_[7])) + (([1].length : ℤ) - 3) * h7LocQ7 (ptDiv0Q7 .P1 m) baseOffsetQ7 + ([1].map (fun l => h7LocQ7 (ptDiv0Q7 .P1 m) (rlineWDiv l))).sum - ([(.P4, 1), (.P5, 1), (.P6, 1)].map (fun (bk : Disk11 × ℤ) => (bk.2 : ℤ_[7]) * h7LocQ7 (ptDiv0Q7 .P1 m) (baseAltQ7 bk.1))).sum - ∑ j : Fin 3, (h7LocQ7 (ptDiv0Q7 .P1 m) (baseAltQ7 (t2P1_B3 j)) + h7LocQ7 (ptDiv0Q7 .P1 m) ⟨tinyDiv [(t2P1_B3 j, mB j, 0)], degDiv_tinyDiv _⟩)) := by
  rcases toModSer5_t2PwQv .P1 0 t2P1_invD5 (by decide +kernel) t2P1_pw5 t2P1_qv5 (by intro i; fin_cases i <;> decide +kernel) (by intro i; fin_cases i <;> decide +kernel) with ⟨hPw5, hQv5⟩
  rcases certify_chowVA0 (t2PwPS .P1 0) (t2QvPS .P1 0) t2P1_pw5 t2P1_qv5 t2P1_invDisc5 t2P1_va5 hPw5 hQv5 (by decide +kernel) (by intro i; fin_cases i <;> decide +kernel) with ⟨hD_u, hVA5, hVA_all⟩
  let vA := chowVA 0 (t2PwPS .P1 0) (t2QvPS .P1 0) (fun _ h => by omega) hD_u (fun _ _ h => by omega)
  rcases moving_chow_cubic_cert_occ (by omega) (by omega) .P1 0 (t2PwPS .P1 0) vA t2P1_pw5 t2P1_va5 hPw5 hVA5
    (fun m _ => ⟨(hVA_all m).1, fun _ _ => trivial⟩) (t2QvPS .P1 0) (fun m _ => (hVA_all m).2) [1] [(.P4, 1), (.P5, 1), (.P6, 1)] t2P1_B3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    t2P1_e0 t2P1_b t2P1_he0_R t2P1_hb_R t2P1_M5 t2P1_rhs5 t2P1_beta5 t2P1_fA5
    (by dsimp only; intro i j; fin_cases i <;> fin_cases j <;> decide +kernel) (by dsimp only; intro i; fin_cases i <;> decide +kernel)
    (mod5To7_det_ne_zero_of_inv t2P1_M5 t2P1_invM7 (by intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by funext i; fin_cases i <;> decide +kernel) (by intro e; revert e; decide +kernel)
    ⟨⟨(3, 0, 0), by decide⟩, by decide⟩
    t2P1_m4 t2P1_s5 (by decide) (by intro j; fin_cases j <;> decide +kernel) (by intro j; fin_cases j <;> decide +kernel)
    (by intro j; fin_cases j <;> decide +kernel) (by intro j; fin_cases j <;> decide +kernel)
    (fun j m' => notMem_R_eff_pt [1] [(.P4, 1), (.P5, 1), (.P6, 1)] (t2P1_B3 j) m' (by fin_cases j <;> decide)) with
    ⟨hM_det, m0, h0, h1, hfA5, hm4, hs5, hall⟩
  rcases toTruncSerQ7_t2PwQv_mul .P1 0 (TruncSerQ.trunc (by decide : 1 ≤ 6) wQ6_P1) (TruncSerQ.trunc (by decide : 1 ≤ 6) 1) (TruncSerQ.trunc (by decide : 1 ≤ 6) (TruncSerQ.lin 6 0)) ⟨toTruncSerQ7_trunc (by decide : 1 ≤ 6) _ _ toTruncSerQ7_P1_6.1, toTruncSerQ7_trunc (by decide : 1 ≤ 6) _ _ toTruncSerQ7_P1_6.2.1, toTruncSerQ7_trunc (by decide : 1 ≤ 6) _ _ toTruncSerQ7_P1_6.2.2⟩ t2P1_pwQ t2P1_qvQ (fun i => match i with | 0 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, t2DenW, t2E1w, t2E2w, t2E3w, t2E1yw, t2E2yw, t2E3yw, qcT2M11w, qcT2M12w, qcT2M21w]; simp only [truncSerQ_ofNat, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 1 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, t2DenW, t2E1w, t2E2w, t2E3w, t2E1yw, t2E2yw, t2E3yw, qcT2M11w, qcT2M12w, qcT2M21w]; simp only [truncSerQ_ofNat, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 2 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, t2DenW, t2E1w, t2E2w, t2E3w, t2E1yw, t2E2yw, t2E3yw, qcT2M11w, qcT2M12w, qcT2M21w]; simp only [truncSerQ_ofNat, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel) (fun i => match i with | 0 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, t2DenW, t2E1w, t2E2w, t2E3w, t2E1yw, t2E2yw, t2E3yw, qcT2M11w, qcT2M12w, qcT2M21w]; simp only [truncSerQ_ofNat, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 1 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, t2DenW, t2E1w, t2E2w, t2E3w, t2E1yw, t2E2yw, t2E3yw, qcT2M11w, qcT2M12w, qcT2M21w]; simp only [truncSerQ_ofNat, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 2 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, t2DenW, t2E1w, t2E2w, t2E3w, t2E1yw, t2E2yw, t2E3yw, qcT2M11w, qcT2M12w, qcT2M21w]; simp only [truncSerQ_ofNat]; apply truncSerQ_eq_of_coeff; decide +kernel) with ⟨hPwQ_full, hQvQ_full⟩
  have hVAQ : ∀ i, toTruncSerQ7Hom 1 (vA i) = truncSerQToQ7 1 (t2P1_vaQ i) :=
    toTruncSerQ7_chowVA (t2PwPS .P1 0) (t2QvPS .P1 0) _ hD_u _ t2P1_pwQ t2P1_qvQ hPwQ_full hQvQ_full t2P1_vaQ (by intro i; fin_cases i <;> (apply truncSerQ_eq_of_coeff; decide +kernel))
  have hfA0_rat := chowMovingF_const_eq_rat 0 (t2PwPS .P1 0) vA t2P1_e0 t2P1_b hM_det (fun i => (t2P1_pwQ i).coeff ⟨0, by omega⟩) (fun i => (t2P1_vaQ i).coeff ⟨0, by omega⟩) (![4, (-45 : ℚ), ((69 : ℚ) / 2)]) t2P1_fA0Q
    (fun i => by rw [← PowerSeries.coeff_zero_eq_constantCoeff]; exact congrArg (fun s : TruncSerQ7 1 => s.coeff ⟨0, by omega⟩) (hPwQ_full i))
    (fun i => by rw [← PowerSeries.coeff_zero_eq_constantCoeff]; exact congrArg (fun s : TruncSerQ7 1 => s.coeff ⟨0, by omega⟩) (hVAQ i))
    (by dsimp only; funext i; fin_cases i <;> decide +kernel) (by intro e; revert e; decide +kernel)
  exact ⟨vA, hM_det, m0, h0, h1, hfA5, hm4, hs5, hfA0_rat, (fun E0 hE0 => divHom_chowMovingF_at_zero (by omega) (by omega) 0 (t2PwPS .P1 0) (t2QvPS .P1 0) vA (hVA_all 0) [1] [(.P4, 1), (.P5, 1), (.P6, 1)] t2P1_B3 (by decide) (by decide) t2P1_e0 t2P1_b t2P1_he0_R t2P1_hb_R hM_det m0 t2P1_fA5 hfA5 ⟨⟨(3, 0, 0), by decide⟩, by decide⟩ h0 h1 (fun j m' => notMem_R_eff_pt [1] [(.P4, 1), (.P5, 1), (.P6, 1)] (t2P1_B3 j) m' (by fin_cases j <;> decide)) E0 _ _ hE0 (t2_chow_poly_spec .P1 0 0) (t2P1_disj 0 E0 hE0).1 (t2P1_disj 0 E0 hE0).2), (fun m hm E hE hfQ hfP0 => let h := hall m hm E _ _ hE (t2_chow_poly_spec .P1 0 m) (t2P1_disj m E hE).1 (t2P1_disj m E hE).2 hfQ hfP0; ⟨h.2.1, h.2.2.1, h.2.2.2⟩)⟩
/-! ### Moving Cubic `t3P1` (`T3` on `P1`, `r=0, M=5, lam=0, rlines=[1], fix=[('P4', 2)], B3=['P2', 'V0', 'V1']`) -/
def t3P1_e0 : Stage2.V 3 ℤ := mkV3 (-1) 2 2 0 (-6) 3 0 0 0 0
def t3P1_b : Fin 4 → Stage2.V 3 ℤ := ![
  mkV3 (-2) 10 10 (-24) (-21) 0 27 0 0 0,
  mkV3 (-1) 2 3 (-1) (-6) 0 0 3 0 0,
  mkV3 (-2) 3 6 0 (-10) 0 0 0 3 0,
  mkV3 (-10) 14 29 0 (-42) 0 0 0 0 9]
def t3P1_invD5 : ModSer5 := ⟨1976, 7765, 4889, 4258, 2205⟩
def t3P1_g5 : Fin 15 → ModSer5 := ![⟨1, 0, 0, 0, 0⟩, ⟨14384, 6003, 14559, 10424, 15291⟩, ⟨4284, 15262, 8856, 13442, 2766⟩, ⟨7764, 3515, 16109, 9512, 8151⟩, ⟨15632, 9215, 11601, 14974, 13761⟩, ⟨3779, 1892, 9590, 2243, 8480⟩, ⟨14131, 9543, 13550, 12418, 7635⟩, ⟨6024, 137, 14409, 5308, 12667⟩, ⟨9757, 14388, 5087, 2217, 15673⟩, ⟨14398, 9895, 13062, 8338, 1884⟩, ⟨1220, 13587, 4291, 4052, 11145⟩, ⟨357, 8297, 3840, 10763, 1382⟩, ⟨12940, 231, 6683, 771, 15797⟩, ⟨15989, 2698, 15278, 3222, 8994⟩, ⟨2469, 9214, 14793, 7623, 9807⟩]
def t3P1_pw5 : Fin 4 → ModSer5 := ![⟨2469, 9214, 14793, 7623, 9807⟩, ⟨3867, 16576, 10124, 16036, 1010⟩, ⟨14398, 9895, 13062, 8338, 1884⟩, ⟨13028, 14915, 7217, 14564, 8327⟩]
def t3P1_qv5 : Fin 4 → ModSer5 := ![⟨818, 14109, 1529, 13585, 7813⟩, ⟨1220, 13587, 4291, 4052, 11145⟩, ⟨2676, 7264, 3257, 4389, 9172⟩, ⟨14384, 6003, 14559, 10424, 15291⟩]
def t3P1_invDisc5 : ModSer5 := ⟨13960, 3131, 8140, 3937, 10722⟩
def t3P1_va5 : Fin 4 → ModSer5 := ![⟨15143, 1588, 13022, 11900, 10183⟩, ⟨13295, 5615, 2601, 14646, 5000⟩, ⟨13914, 695, 6650, 5412, 4625⟩, ⟨7895, 9267, 7231, 13014, 6070⟩]
def t3P1_M5 : Matrix (Fin 4) (Fin 4) ModSer5 := ![![⟨3392, 12209, 437, 2100, 657⟩, ⟨4212, 16006, 9577, 4734, 10714⟩, ⟨1706, 1108, 12141, 5444, 7637⟩, ⟨15348, 7351, 10491, 4465, 14684⟩], ![⟨6451, 16345, 16658, 1221, 3379⟩, ⟨8310, 6310, 5666, 2154, 2751⟩, ⟨3131, 14421, 14067, 12237, 15251⟩, ⟨11432, 8067, 8824, 10273, 15732⟩], ![⟨7543, 4744, 110, 4040, 14329⟩, ⟨8694, 4001, 7113, 12701, 8627⟩, ⟨4076, 10783, 8815, 3656, 1979⟩, ⟨2875, 4756, 13467, 10553, 12355⟩], ![⟨15952, 11712, 363, 2232, 2284⟩, ⟨3888, 6550, 6101, 32, 7320⟩, ⟨7633, 12154, 3699, 11308, 14532⟩, ⟨1688, 16502, 5106, 13245, 12627⟩]]
def t3P1_invM7 : Matrix (Fin 4) (Fin 4) (ZMod 7) := ![![1, 0, 0, 3], ![0, 2, 2, 2], ![5, 2, 3, 5], ![0, 2, 6, 4]]
def t3P1_rhs5 : Fin 4 → ModSer5 := ![⟨1684, 8573, 12783, 9805, 10928⟩, ⟨3332, 13755, 6797, 13107, 3751⟩, ⟨3452, 5513, 5879, 14413, 4379⟩, ⟨8306, 3993, 2886, 8378, 5366⟩]
def t3P1_beta5 : Fin 4 → ModSer5 := ![⟨13841, 14946, 12654, 4406, 6186⟩, ⟨14829, 12271, 14718, 12421, 7456⟩, ⟨13840, 1105, 9571, 15014, 4592⟩, ⟨8898, 2617, 13564, 13161, 8979⟩]
def t3P1_fA5 : Stage2.V 3 ModSer5 := mkV3 ⟨8898, 13492, 6876, 2006, 15654⟩ ⟨14829, 12271, 4831, 12479, 14570⟩ ⟨2964, 16691, 16424, 15252, 2417⟩ ⟨5934, 15586, 919, 16291, 12150⟩ ⟨15821, 12561, 5787, 4010, 7372⟩ ⟨3, 0, 0, 0, 0⟩ ⟨3953, 174, 5518, 1313, 15759⟩ ⟨10873, 3199, 10540, 3649, 5561⟩ ⟨7906, 3315, 11906, 11428, 13776⟩ ⟨12854, 6746, 4427, 800, 13583⟩
def t3P1_B3 : Fin 3 → Disk11 := ![.P2, .V0, .V1]
def t3P1_m4 : Fin 3 → ℕ := ![0, 0, 0]
def t3P1_s5 : Fin 3 → ModSer5 := ![⟨0, 1, 16806, 16802, 5⟩, ⟨0, 0, 3110, 12242, 14076⟩, ⟨0, 0, 13705, 4569, 2664⟩]
def t3P1_mon (m : Stage2.ReducedMon 3) : Fin 4 → ModSer5 :=
  match m.1.1, m.1.2.1, m.1.2.2 with
  | 3, 0, 0 => ![⟨7978, 12114, 5105, 12643, 4780⟩, ⟨16019, 214, 5157, 15266, 2022⟩, ⟨7395, 5170, 16655, 3809, 3294⟩, ⟨6489, 246, 1923, 11957, 282⟩]
  | 2, 1, 0 => ![⟨6721, 9906, 8326, 15467, 9366⟩, ⟨13463, 6489, 7640, 14321, 4232⟩, ⟨13391, 6031, 14116, 13277, 736⟩, ⟨60, 13040, 16512, 2481, 14222⟩]
  | 2, 0, 1 => ![⟨2941, 1972, 16332, 4560, 7339⟩, ⟨5885, 6497, 9216, 16292, 1733⟩, ⟨14278, 12689, 15247, 10555, 2712⟩, ⟨14714, 13749, 6481, 14786, 5378⟩]
  | 1, 2, 0 => ![⟨6722, 668, 12478, 1873, 4323⟩, ⟨13453, 4749, 401, 3042, 8834⟩, ⟨13423, 4557, 12651, 5547, 9729⟩, ⟨25, 181, 4496, 7469, 9735⟩]
  | 1, 1, 1 => ![⟨16806, 15963, 5778, 6092, 15333⟩, ⟨9, 15164, 13487, 2386, 6797⟩, ⟨16780, 14993, 8337, 11657, 1532⟩, ⟨28, 12769, 7211, 9646, 5275⟩]
  | 1, 0, 2 => ![⟨1257, 13983, 9365, 5381, 673⟩, ⟨2553, 350, 15190, 1890, 9041⟩, ⟨10826, 6187, 6293, 15096, 6006⟩, ⟨6408, 12032, 9977, 14576, 1391⟩]
  | 0, 3, 0 => ![⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0⟩]
  | 0, 2, 1 => ![⟨10085, 16139, 4329, 14934, 12484⟩, ⟨3354, 12058, 16406, 13765, 7973⟩, ⟨3385, 12250, 4156, 11260, 7078⟩, ⟨16781, 16626, 12311, 9338, 7072⟩]
  | 0, 1, 2 => ![⟨10088, 8589, 13732, 5963, 10389⟩, ⟨3327, 13604, 15807, 14521, 15788⟩, ⟨3468, 14404, 2824, 13830, 13007⟩, ⟨16692, 11843, 2680, 11841, 8842⟩]
  | 0, 0, 3 => ![⟨13043, 7249, 1839, 7955, 4798⟩, ⟨9085, 12859, 5660, 14223, 16077⟩, ⟨1331, 5430, 2760, 3273, 4166⟩, ⟨14179, 6446, 15931, 799, 13025⟩]
  | _, _, _ => 0
lemma t3P1_hmon_0 (m : Stage2.ReducedMon 3) :
    let xQ : Fin 4 → ModSer5 := quotOne - quotW + ((0 - 1 : ℤ) : ModSer5) • t3P1_va5
    let yQ : Fin 4 → ModSer5 := quotW - ((0 : ℤ) : ModSer5) • t3P1_va5
    quotMul t3P1_pw5 (quotMul t3P1_pw5 (quotPow t3P1_pw5 xQ m.1.1) (quotPow t3P1_pw5 yQ m.1.2.1))
      (quotPow t3P1_pw5 t3P1_va5 m.1.2.2) 0 = t3P1_mon m 0 := by
  dsimp only; revert m; decide +kernel
lemma t3P1_hmon_1 (m : Stage2.ReducedMon 3) :
    let xQ : Fin 4 → ModSer5 := quotOne - quotW + ((0 - 1 : ℤ) : ModSer5) • t3P1_va5
    let yQ : Fin 4 → ModSer5 := quotW - ((0 : ℤ) : ModSer5) • t3P1_va5
    quotMul t3P1_pw5 (quotMul t3P1_pw5 (quotPow t3P1_pw5 xQ m.1.1) (quotPow t3P1_pw5 yQ m.1.2.1))
      (quotPow t3P1_pw5 t3P1_va5 m.1.2.2) 1 = t3P1_mon m 1 := by
  dsimp only; revert m; decide +kernel
lemma t3P1_hmon_2 (m : Stage2.ReducedMon 3) :
    let xQ : Fin 4 → ModSer5 := quotOne - quotW + ((0 - 1 : ℤ) : ModSer5) • t3P1_va5
    let yQ : Fin 4 → ModSer5 := quotW - ((0 : ℤ) : ModSer5) • t3P1_va5
    quotMul t3P1_pw5 (quotMul t3P1_pw5 (quotPow t3P1_pw5 xQ m.1.1) (quotPow t3P1_pw5 yQ m.1.2.1))
      (quotPow t3P1_pw5 t3P1_va5 m.1.2.2) 2 = t3P1_mon m 2 := by
  dsimp only; revert m; decide +kernel
lemma t3P1_hmon_3 (m : Stage2.ReducedMon 3) :
    let xQ : Fin 4 → ModSer5 := quotOne - quotW + ((0 - 1 : ℤ) : ModSer5) • t3P1_va5
    let yQ : Fin 4 → ModSer5 := quotW - ((0 : ℤ) : ModSer5) • t3P1_va5
    quotMul t3P1_pw5 (quotMul t3P1_pw5 (quotPow t3P1_pw5 xQ m.1.1) (quotPow t3P1_pw5 yQ m.1.2.1))
      (quotPow t3P1_pw5 t3P1_va5 m.1.2.2) 3 = t3P1_mon m 3 := by
  dsimp only; revert m; decide +kernel
lemma t3P1_hmon (m : Stage2.ReducedMon 3) (i : Fin 4) :
    let xQ : Fin 4 → ModSer5 := quotOne - quotW + ((0 - 1 : ℤ) : ModSer5) • t3P1_va5
    let yQ : Fin 4 → ModSer5 := quotW - ((0 : ℤ) : ModSer5) • t3P1_va5
    quotMul t3P1_pw5 (quotMul t3P1_pw5 (quotPow t3P1_pw5 xQ m.1.1) (quotPow t3P1_pw5 yQ m.1.2.1))
      (quotPow t3P1_pw5 t3P1_va5 m.1.2.2) i = t3P1_mon m i := by
  fin_cases i
  · exact t3P1_hmon_0 m
  · exact t3P1_hmon_1 m
  · exact t3P1_hmon_2 m
  · exact t3P1_hmon_3 m
def t3P1_gQ : Fin 15 → TruncSerQ 1 := ![⟨![1]⟩, ⟨![((1551 : ℚ) / 1130)]⟩, ⟨![((252 : ℚ) / 565)]⟩, ⟨![((33 : ℚ) / 565)]⟩, ⟨![((3 : ℚ) / 1130)]⟩, ⟨![((646 : ℚ) / 565)]⟩, ⟨![((138 : ℚ) / 113)]⟩, ⟨![((57 : ℚ) / 226)]⟩, ⟨![((9 : ℚ) / 565)]⟩, ⟨![((282 : ℚ) / 565)]⟩, ⟨![((213 : ℚ) / 565)]⟩, ⟨![((21 : ℚ) / 565)]⟩, ⟨![((11 : ℚ) / 113)]⟩, ⟨![((9 : ℚ) / 226)]⟩, ⟨![((4 : ℚ) / 565)]⟩]
def t3P1_pwQ : Fin 4 → TruncSerQ 1 := ![⟨![((4 : ℚ) / 565)]⟩, ⟨![((-11 : ℚ) / 113)]⟩, ⟨![((282 : ℚ) / 565)]⟩, ⟨![((-646 : ℚ) / 565)]⟩]
def t3P1_qvQ : Fin 4 → TruncSerQ 1 := ![⟨![((-9 : ℚ) / 226)]⟩, ⟨![((213 : ℚ) / 565)]⟩, ⟨![((-138 : ℚ) / 113)]⟩, ⟨![((1551 : ℚ) / 1130)]⟩]
def t3P1_vaQ : Fin 4 → TruncSerQ 1 := ![⟨![((167 : ℚ) / 10)]⟩, ⟨![((-753 : ℚ) / 5)]⟩, ⟨![((2342 : ℚ) / 5)]⟩, ⟨![((-1017 : ℚ) / 2)]⟩]
def t3P1_fA0Q : Stage2.V 3 ℚ := mkV3 ((3 : ℚ) / 17) ((-12 : ℚ) / 17) ((-33 : ℚ) / 17) ((36 : ℚ) / 17) ((45 : ℚ) / 17) 3 ((-27 : ℚ) / 17) ((-36 : ℚ) / 17) ((-54 : ℚ) / 17) ((27 : ℚ) / 17)
lemma t3P1_he0_R : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t3P1_e0) ∈
    Stage2.homSpace 3 (([1].map (RLineF ℚ_[7])).sum + ([(.P4, 2)].map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum) :=
  mem_homSpace_occ [1] (by decide) [(.P4, 2)] (by decide) t3P1_e0 (fun l hl => by rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 1 t3P1_e0 1 (by decide) (mkV3 0 0 (-1) 0 2 (-1) 0 0 0 0) (by decide +kernel)) (fun bk hbk hfQ => by rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_P4_k2 t3P1_e0 hfQ (by decide +kernel))
lemma t3P1_hb_R (s : Fin 4) : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t3P1_b s)) ∈
    Stage2.homSpace 3 (([1].map (RLineF ℚ_[7])).sum + ([(.P4, 2)].map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum) := by
  fin_cases s
  · exact mem_homSpace_occ [1] (by decide) [(.P4, 2)] (by decide) (t3P1_b 0) (fun l hl => by rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 1 (t3P1_b 0) 1 (by decide) (mkV3 0 0 (-11) 9 10 4 (-9) 3 (-9) 3) (by decide +kernel)) (fun bk hbk hfQ => by rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_P4_k2 (t3P1_b 0) hfQ (by decide +kernel))
  · exact mem_homSpace_occ [1] (by decide) [(.P4, 2)] (by decide) (t3P1_b 1) (fun l hl => by rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 1 (t3P1_b 1) 1 (by decide) (mkV3 0 0 (-1) 0 2 0 0 (-1) 0 0) (by decide +kernel)) (fun bk hbk hfQ => by rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_P4_k2 (t3P1_b 1) hfQ (by decide +kernel))
  · exact mem_homSpace_occ [1] (by decide) [(.P4, 2)] (by decide) (t3P1_b 2) (fun l hl => by rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 1 (t3P1_b 2) 1 (by decide) (mkV3 0 0 (-2) 0 3 0 0 0 (-1) 0) (by decide +kernel)) (fun bk hbk hfQ => by rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_P4_k2 (t3P1_b 2) hfQ (by decide +kernel))
  · exact mem_homSpace_occ [1] (by decide) [(.P4, 2)] (by decide) (t3P1_b 3) (fun l hl => by rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 1 (t3P1_b 3) 1 (by decide) (mkV3 0 0 (-10) 0 14 (-1) 0 0 0 (-3)) (by decide +kernel)) (fun bk hbk hfQ => by rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_P4_k2 (t3P1_b 3) hfQ (by decide +kernel))
lemma t3P1_disj (m : ℤ_[7]) (E : Stage2.Div ℚ_[7])
    (hE : IsChowWDiv 4 E (qcT3DenW (diskParam .P1 m).1 (diskParam .P1 m).2.1 (diskParam .P1 m).2.2)
      (fun a b c => qcT3ChowW a b c (diskParam .P1 m).1 (diskParam .P1 m).2.1 (diskParam .P1 m).2.2)) :
    Disjoint (([1].map (RLineF ℚ_[7])).sum + (([(.P4, 2)] : List (Disk11 × ℤ)).map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum).support E.support ∧
    ∀ (j : Fin 3) (m' : ℤ_[7]), Stage2.ptPlace (diskParamPt (t3P1_B3 j) m') ∉ E.support := by
  have hpoly : ∃ chowP : Polynomial (Polynomial ℚ_[7]), ∀ t c : ℚ_[7],
      qcT3ChowW (-t) 1 c (diskParam .P1 m).1 (diskParam .P1 m).2.1 (diskParam .P1 m).2.2 = (chowP.eval (Polynomial.C c)).eval t :=
    let ⟨P, hP, _, _⟩ := t3_chow_poly_spec .P1 0 m; ⟨P, hP⟩
  constructor
  · refine disjoint_R_eff_E ([1] : List (Fin 4)) ([(.P4, 2)] : List (Disk11 × ℤ)) E ?_ ?_
    · intro l hl; rcases List.mem_singleton.mp hl with rfl
      exact (hE.disjoint_RLineF_of_chowW_ne_zero hpoly 1 1 4 (-1) (by norm_num) goldLine_Q7_eq_smul_1 (by simpa using t3ChowW_ne_zero_of_mod7 .P1 m (-1) 1 4 (by decide +kernel))).symm
    · intro bk hbk; rcases List.mem_singleton.mp hbk with rfl
      exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P4 0 (0 : ℚ_[7]) (by simpa using t3ChowW_pt_ne_zero_of_mod7 .P1 .P4 m 0 0 (by decide +kernel))
  · intro j m'; fin_cases j
    · exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P2 m' (0 : ℚ_[7]) (by simpa using t3ChowW_pt_ne_zero_of_mod7 .P1 .P2 m m' 0 (by decide +kernel))
    · exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .V0 m' (0 : ℚ_[7]) (by simpa using t3ChowW_pt_ne_zero_of_mod7 .P1 .V0 m m' 0 (by decide +kernel))
    · exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .V1 m' (0 : ℚ_[7]) (by simpa using t3ChowW_pt_ne_zero_of_mod7 .P1 .V1 m m' 0 (by decide +kernel))
theorem t3P1_cert :
    ∃ (vA : Fin 4 → PowerSeries ℤ_[7])
      (hM_det : PadicInt.toZMod (PowerSeries.constantCoeff (chowEvalMat 0 (t3PwPS .P1 0) vA (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t3P1_b s))).det) ≠ 0)
      (m0 : Fin 3 → ℤ_[7])
      (h0 : ∀ j, evalPS (7 * m0 j) (dvd_mul_right 7 (m0 j)) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff (chowMovingF 0 (t3PwPS .P1 0) vA (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t3P1_e0) (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t3P1_b s)) hM_det)) (t3P1_B3 j)) = 0)
      (h1 : ∀ j, PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS (m0 j) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff (chowMovingF 0 (t3PwPS .P1 0) vA (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t3P1_e0) (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t3P1_b s)) hM_det)) (t3P1_B3 j)))) ≠ 0),
      let fA := chowMovingF 0 (t3PwPS .P1 0) vA (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t3P1_e0) (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t3P1_b s)) hM_det
      (∀ e, toModSer5 (fA e) = t3P1_fA5 e) ∧
      (∀ j, PadicInt.toZModPow 4 (m0 j) = (t3P1_m4 j : ZMod (7 ^ 4))) ∧
      (∀ j, toModSer5 (henselRootPSFrom 3 fA (t3P1_B3 j) (m0 j) (h0 j) (h1 j)) = t3P1_s5 j) ∧
      (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 PowerSeries.constantCoeff fA) = Stage2.mapV 3 (Rat.castHom ℚ_[7]) t3P1_fA0Q) ∧
      (∀ (E0 : Stage2.Div ℚ_[7]), IsChowWDiv 4 E0 (qcT3DenW (diskParam .P1 0).1 (diskParam .P1 0).2.1 (diskParam .P1 0).2.2) (fun a b c => qcT3ChowW a b c (diskParam .P1 0).1 (diskParam .P1 0).2.1 (diskParam .P1 0).2.2) → let fA0Q := Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 PowerSeries.constantCoeff fA); ∃ hfA0Q : fA0Q ≠ 0, Stage2.divHom 3 fA0Q hfA0Q = ([1].map (RLineF ℚ_[7])).sum + ([(.P4, 2)].map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum + E0 + ∑ j : Fin 3, Finsupp.single (Stage2.ptPlace (diskParamPt (t3P1_B3 j) (m0 j))) 1) ∧
      (∀ (m : ℤ_[7]), m ≠ 0 → ∀ (E : Stage2.Div ℚ_[7]) (hE : IsChowWDiv 4 E (qcT3DenW (diskParam .P1 m).1 (diskParam .P1 m).2.1 (diskParam .P1 m).2.2) (fun a b c => qcT3ChowW a b c (diskParam .P1 m).1 (diskParam .P1 m).2.1 (diskParam .P1 m).2.2)), (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA (diskSpec .P1).xPS (diskSpec .P1).yPS (diskSpec .P1).zPS) : ℚ_[7]) ≠ 0 → (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA 1 0 0) : ℚ_[7]) ≠ 0 → let mB : Fin 3 → ℤ_[7] := fun j => m0 j + m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSFromTilde 3 fA (t3P1_B3 j) (m0 j) (h0 j) (h1 j)); (∀ j : Fin 3, mod5To4 (PadicInt.toZModPow 5 (mB j)) = mod5To4 (henselM5 (t3P1_m4 j) (t3P1_s5 j) (PadicInt.toZModPow 5 m))) ∧ Disjoint (ptDiv0Q7 .P1 m).1.support (subD0Q7 4 E hE.deg).1.support ∧ h7LocQ7 (ptDiv0Q7 .P1 m) (subD0Q7 4 E hE.deg) = log7 (((evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA (diskSpec .P1).xPS (diskSpec .P1).yPS (diskSpec .P1).zPS) : ℚ_[7]) / (((diskParam .P1 m).1 : ℚ_[7]) + (diskParam .P1 m).2.1 + (diskParam .P1 m).2.2) ^ 3) / (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA 1 0 0) : ℚ_[7])) + (([1].length : ℤ) - 3) * h7LocQ7 (ptDiv0Q7 .P1 m) baseOffsetQ7 + ([1].map (fun l => h7LocQ7 (ptDiv0Q7 .P1 m) (rlineWDiv l))).sum - ([(.P4, 2)].map (fun (bk : Disk11 × ℤ) => (bk.2 : ℤ_[7]) * h7LocQ7 (ptDiv0Q7 .P1 m) (baseAltQ7 bk.1))).sum - ∑ j : Fin 3, (h7LocQ7 (ptDiv0Q7 .P1 m) (baseAltQ7 (t3P1_B3 j)) + h7LocQ7 (ptDiv0Q7 .P1 m) ⟨tinyDiv [(t3P1_B3 j, mB j, 0)], degDiv_tinyDiv _⟩)) := by
  rcases toModSer5_t3PwQv .P1 0 t3P1_g5 t3P1_invD5 (by decide +kernel) (by intro k; fin_cases k <;> decide +kernel) t3P1_pw5 t3P1_qv5 (by intro i; fin_cases i <;> decide +kernel) (by intro i; fin_cases i <;> decide +kernel) with ⟨hPw5, hQv5⟩
  rcases certify_chowVA0 (t3PwPS .P1 0) (t3QvPS .P1 0) t3P1_pw5 t3P1_qv5 t3P1_invDisc5 t3P1_va5 hPw5 hQv5 (by decide +kernel) (by intro i; fin_cases i <;> decide +kernel) with ⟨hD_u, hVA5, hVA_all⟩
  let vA := chowVA 0 (t3PwPS .P1 0) (t3QvPS .P1 0) (fun _ h => by omega) hD_u (fun _ _ h => by omega)
  rcases moving_chow_cubic_cert_occ (by omega) (by omega) .P1 0 (t3PwPS .P1 0) vA t3P1_pw5 t3P1_va5 hPw5 hVA5
    (fun m _ => ⟨(hVA_all m).1, fun _ _ => trivial⟩) (t3QvPS .P1 0) (fun m _ => (hVA_all m).2) [1] [(.P4, 2)] t3P1_B3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    t3P1_e0 t3P1_b t3P1_he0_R t3P1_hb_R t3P1_M5 t3P1_rhs5 t3P1_beta5 t3P1_fA5
    (by dsimp only; intro i j; rw [evalV3_quot_eq_of_mon _ _ _ _ _ t3P1_mon t3P1_hmon]; fin_cases i <;> fin_cases j <;> decide +kernel) (by dsimp only; intro i; rw [evalV3_quot_eq_of_mon _ _ _ _ _ t3P1_mon t3P1_hmon]; fin_cases i <;> decide +kernel)
    (mod5To7_det_ne_zero_of_inv t3P1_M5 t3P1_invM7 (by intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by funext i; fin_cases i <;> decide +kernel) (by intro e; revert e; decide +kernel)
    ⟨⟨(3, 0, 0), by decide⟩, by decide⟩
    t3P1_m4 t3P1_s5 (by decide) (by intro j; fin_cases j <;> decide +kernel) (by intro j; fin_cases j <;> decide +kernel)
    (by intro j; fin_cases j <;> decide +kernel) (by intro j; fin_cases j <;> decide +kernel)
    (fun j m' => notMem_R_eff_pt [1] [(.P4, 2)] (t3P1_B3 j) m' (by fin_cases j <;> decide)) with
    ⟨hM_det, m0, h0, h1, hfA5, hm4, hs5, hall⟩
  rcases toTruncSerQ7_t3PwQv_mul .P1 0 (TruncSerQ.trunc (by decide : 1 ≤ 6) wQ6_P1) (TruncSerQ.trunc (by decide : 1 ≤ 6) 1) (TruncSerQ.trunc (by decide : 1 ≤ 6) (TruncSerQ.lin 6 0)) t3P1_gQ ⟨toTruncSerQ7_trunc (by decide : 1 ≤ 6) _ _ toTruncSerQ7_P1_6.1, toTruncSerQ7_trunc (by decide : 1 ≤ 6) _ _ toTruncSerQ7_P1_6.2.1, toTruncSerQ7_trunc (by decide : 1 ≤ 6) _ _ toTruncSerQ7_P1_6.2.2⟩ (by intro k; fin_cases k <;> (dsimp only [qcEvalDeg5]; simp only [truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel)) t3P1_pwQ t3P1_qvQ (fun i => match i with | 0 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 1 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 2 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 3 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel) (fun i => match i with | 0 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [truncSerQ_ofNat, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 1 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [truncSerQ_ofNat, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 2 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [truncSerQ_ofNat, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 3 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; apply truncSerQ_eq_of_coeff; decide +kernel) with ⟨hPwQ_full, hQvQ_full⟩
  have hVAQ : ∀ i, toTruncSerQ7Hom 1 (vA i) = truncSerQToQ7 1 (t3P1_vaQ i) :=
    toTruncSerQ7_chowVA (t3PwPS .P1 0) (t3QvPS .P1 0) _ hD_u _ t3P1_pwQ t3P1_qvQ hPwQ_full hQvQ_full t3P1_vaQ (by intro i; fin_cases i <;> (apply truncSerQ_eq_of_coeff; decide +kernel))
  have hfA0_rat := chowMovingF_const_eq_rat 0 (t3PwPS .P1 0) vA t3P1_e0 t3P1_b hM_det (fun i => (t3P1_pwQ i).coeff ⟨0, by omega⟩) (fun i => (t3P1_vaQ i).coeff ⟨0, by omega⟩) (![((-1 : ℚ) / 17), ((-12 : ℚ) / 17), ((-18 : ℚ) / 17), ((3 : ℚ) / 17)]) t3P1_fA0Q
    (fun i => by rw [← PowerSeries.coeff_zero_eq_constantCoeff]; exact congrArg (fun s : TruncSerQ7 1 => s.coeff ⟨0, by omega⟩) (hPwQ_full i))
    (fun i => by rw [← PowerSeries.coeff_zero_eq_constantCoeff]; exact congrArg (fun s : TruncSerQ7 1 => s.coeff ⟨0, by omega⟩) (hVAQ i))
    (by dsimp only; funext i; fin_cases i <;> decide +kernel) (by intro e; revert e; decide +kernel)
  exact ⟨vA, hM_det, m0, h0, h1, hfA5, hm4, hs5, hfA0_rat, (fun E0 hE0 => divHom_chowMovingF_at_zero (by omega) (by omega) 0 (t3PwPS .P1 0) (t3QvPS .P1 0) vA (hVA_all 0) [1] [(.P4, 2)] t3P1_B3 (by decide) (by decide) t3P1_e0 t3P1_b t3P1_he0_R t3P1_hb_R hM_det m0 t3P1_fA5 hfA5 ⟨⟨(3, 0, 0), by decide⟩, by decide⟩ h0 h1 (fun j m' => notMem_R_eff_pt [1] [(.P4, 2)] (t3P1_B3 j) m' (by fin_cases j <;> decide)) E0 _ _ hE0 (t3_chow_poly_spec .P1 0 0) (t3P1_disj 0 E0 hE0).1 (t3P1_disj 0 E0 hE0).2), (fun m hm E hE hfQ hfP0 => let h := hall m hm E _ _ hE (t3_chow_poly_spec .P1 0 m) (t3P1_disj m E hE).1 (t3P1_disj m E hE).2 hfQ hfP0; ⟨h.2.1, h.2.2.1, h.2.2.2⟩)⟩

end BdmtvSplitCartan13.Stage4

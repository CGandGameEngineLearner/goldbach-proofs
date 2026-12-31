import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DiskElimCertOccLift

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 4 Disk Elimination — Occupied Disk `P5` Moving Cubics
-/

namespace BdmtvSplitCartan13.Stage4

open Filter Topology Stage2
open scoped Matrix Polynomial

/-! ## Occupied Disk `P5` (`H₁` and `H₂` mod `343`, `g = 6 * H₂`, `g₁ = 1 mod 7`) -/
def p5_cw2_10m3_Q2 : TruncSerQ 2 := ⟨![0, (-2036 : ℚ)]⟩
def p5_cw2_10m3_M5 : ModSerN 5 := ⟨![0, 14771, 1687, 2070, 13601]⟩

lemma p5_t2ChowW_10m3_ne (m : ℤ_[7]) (hm : m ≠ 0) :
    qcT2ChowW (1 : ℚ_[7]) 0 (-3) (diskParam .P5 m).1 (diskParam .P5 m).2.1 (diskParam .P5 m).2.2 ≠ 0 := by
  let pPS : PowerSeries ℤ_[7] := qcT2ChowW 1 0 (-3) (diskSpec .P5).xPS (diskSpec .P5).yPS (diskSpec .P5).zPS
  have hQ : toTruncSerQ7Hom 2 pPS = truncSerQToQ7 2 p5_cw2_10m3_Q2 := by
    have hx := toTruncSerQ7_trunc (by decide : 2 ≤ 3) _ _ toTruncSerQ7_P5_3.1
    have hy := toTruncSerQ7_trunc (by decide : 2 ≤ 3) _ _ toTruncSerQ7_P5_3.2.1
    have hz := toTruncSerQ7_trunc (by decide : 2 ≤ 3) _ _ toTruncSerQ7_P5_3.2.2
    have h : toTruncSerQ7Hom 2 pPS = truncSerQToQ7 2 (qcT2ChowW 1 0 (-3)
        (TruncSerQ.trunc (by decide : 2 ≤ 3) 1) (TruncSerQ.trunc (by decide : 2 ≤ 3) (TruncSerQ.lin 3 (-1)))
        (TruncSerQ.trunc (by decide : 2 ≤ 3) wQ3_P5)) := by
      simp only [pPS, qcT2ChowW, t2DenW, t2E1yw, t2E1w, t2E2yw, t2E2w, qcT2M11w, t2E3yw, qcT2M12w, qcT2M21w, t2E3w,
        map_add, map_sub, map_neg, map_mul, map_pow, map_zero, map_one, map_ofNat, hx, hy, hz]
    rw [h]; congr 1
    simp only [qcT2ChowW, zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 2 ≠ 0), zero_mul, mul_zero, zero_add, add_zero, one_pow, one_mul, mul_one]
    have hC2_x2 : ((TruncSerQ.trunc (by decide : 2 ≤ 3) 1) : TruncSerQ 2) ^ 2 = ⟨![1, 0]⟩ := by apply truncSerQ_eq_of_coeff; decide +kernel
    have hC2_x3 : ((TruncSerQ.trunc (by decide : 2 ≤ 3) 1) : TruncSerQ 2) ^ 3 = ⟨![1, 0]⟩ := by rw [pow_succ, hC2_x2]; apply truncSerQ_eq_of_coeff; decide +kernel
    have hC2_x4 : ((TruncSerQ.trunc (by decide : 2 ≤ 3) 1) : TruncSerQ 2) ^ 4 = ⟨![1, 0]⟩ := by rw [pow_succ, hC2_x3]; apply truncSerQ_eq_of_coeff; decide +kernel
    have hC2_y2 : ((TruncSerQ.trunc (by decide : 2 ≤ 3) (TruncSerQ.lin 3 (-1))) : TruncSerQ 2) ^ 2 = ⟨![1, (-2 : ℚ)]⟩ := by apply truncSerQ_eq_of_coeff; decide +kernel
    have hC2_y3 : ((TruncSerQ.trunc (by decide : 2 ≤ 3) (TruncSerQ.lin 3 (-1))) : TruncSerQ 2) ^ 3 = ⟨![(-1 : ℚ), 3]⟩ := by rw [pow_succ, hC2_y2]; apply truncSerQ_eq_of_coeff; decide +kernel
    have hC2_y4 : ((TruncSerQ.trunc (by decide : 2 ≤ 3) (TruncSerQ.lin 3 (-1))) : TruncSerQ 2) ^ 4 = ⟨![1, (-4 : ℚ)]⟩ := by rw [pow_succ, hC2_y3]; apply truncSerQ_eq_of_coeff; decide +kernel
    have hC2_z2 : ((TruncSerQ.trunc (by decide : 2 ≤ 3) wQ3_P5) : TruncSerQ 2) ^ 2 = ⟨![1, ((-4 : ℚ) / 9)]⟩ := by apply truncSerQ_eq_of_coeff; decide +kernel
    have hC2_z3 : ((TruncSerQ.trunc (by decide : 2 ≤ 3) wQ3_P5) : TruncSerQ 2) ^ 3 = ⟨![1, ((-2 : ℚ) / 3)]⟩ := by rw [pow_succ, hC2_z2]; apply truncSerQ_eq_of_coeff; decide +kernel
    have hC2_z4 : ((TruncSerQ.trunc (by decide : 2 ≤ 3) wQ3_P5) : TruncSerQ 2) ^ 4 = ⟨![1, ((-8 : ℚ) / 9)]⟩ := by rw [pow_succ, hC2_z3]; apply truncSerQ_eq_of_coeff; decide +kernel
    dsimp only [t2DenW, t2E1w, t2E2w, t2E3w]
    rw [hC2_x2, hC2_x3, hC2_y2, hC2_y3, hC2_y4, hC2_z2, hC2_z3, hC2_z4]
    simp only [truncSerQ_ofNat]
    apply truncSerQ_eq_of_coeff; decide +kernel
  have hM : toModSerN 5 pPS = p5_cw2_10m3_M5 := by
    rcases toModSer5_coords .P5 with ⟨hx, hy, hz⟩
    have h5 : toModSer5 pPS = qcT2ChowW 1 0 (-3) (diskX5 .P5) (diskY5 .P5) (diskZ5 .P5) := by
      simp only [pPS, qcT2ChowW, t2DenW, t2E1yw, t2E1w, t2E2yw, t2E2w, qcT2M11w, t2E3yw, qcT2M12w, qcT2M21w, t2E3w,
        map_add, map_sub, map_neg, map_mul, map_pow, map_zero, map_one, map_ofNat, hx, hy, hz]
    rw [toModSerN5_of_toModSer5 h5]
    simp only [qcT2ChowW, zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 2 ≠ 0), zero_mul, mul_zero, zero_add, add_zero, one_pow, one_mul, mul_one]
    apply modSerN_eq_of_coeff; decide +kernel
  rcases certify_divXPowPS_N (k := 1) (M := 4) (by omega) (by omega) pPS p5_cw2_10m3_Q2 hQ (by decide) p5_cw2_10m3_M5 hM (by decide) with
    ⟨hlt, hu, _, _, hev⟩
  have hcoe : qcT2ChowW (1 : ℚ_[7]) 0 (-3) (diskParam .P5 m).1 (diskParam .P5 m).2.1 (diskParam .P5 m).2.2 =
      ((evalPS (7 * m) (dvd_mul_right 7 m) pPS : ℤ_[7]) : ℚ_[7]) := by
    have h : qcT2ChowW (1 : ℤ_[7]) 0 (-3) (diskParam .P5 m).1 (diskParam .P5 m).2.1 (diskParam .P5 m).2.2 =
        evalPS (7 * m) (dvd_mul_right 7 m) pPS := by
      simp only [pPS, qcT2ChowW, t2DenW, t2E1yw, t2E1w, t2E2yw, t2E2w, qcT2M11w, t2E3yw, qcT2M12w, qcT2M21w, t2E3w,
        map_add, map_sub, map_neg, map_mul, map_pow, map_zero, map_one, map_ofNat]; rfl
    rw [← h]
    have hcoe_fn : ∀ a : ℤ_[7], (a : ℚ_[7]) = algebraMap ℤ_[7] ℚ_[7] a := fun _ => rfl
    simp only [hcoe_fn, qcT2ChowW, t2DenW, t2E1yw, t2E1w, t2E2yw, t2E2w, qcT2M11w, t2E3yw, qcT2M12w, qcT2M21w, t2E3w,
      map_add, map_sub, map_neg, map_mul, map_pow, map_zero, map_one, map_ofNat]
  rw [hcoe, hev m, PadicInt.coe_mul, PadicInt.coe_pow]
  refine mul_ne_zero (pow_ne_zero 1 (PadicInt.coe_ne_zero.mpr (mul_ne_zero (by norm_num) hm))) fun h0 => ?_
  exact hu (by rw [← toZMod_evalPS (dvd_mul_right 7 m) _, PadicInt.coe_eq_zero.mp h0, map_zero])

/-! ### Moving Cubic `t2P5` (`T2` on `P5`, `r=1, M=5, lam=1, rlines=[2, 3], fix=[], B3=['P1', 'P2', 'P3']`) -/
def t2P5_e0 : Stage2.V 3 ℤ := mkV3 (-1) 0 1 1 (-3) 2 0 0 0 0
def t2P5_b : Fin 3 → Stage2.V 3 ℤ := ![
  mkV3 (-11) 3 21 (-1) (-32) 0 (-7) 15 0 0,
  mkV3 (-11) (-2) 21 (-1) (-27) 0 (-2) 0 10 0,
  mkV3 (-31) (-12) 51 (-11) (-67) 0 (-2) 0 0 30]
def t2P5_invDN : ModSerN 6 := ⟨![14846, 1036, 11497, 1783, 15330, 13747]⟩
def t2P5_pwN : Fin 3 → ModSerN 6 := ![⟨![0, 11620, 7391, 13492, 14032, 15394]⟩, ⟨![14940, 5048, 5317, 4193, 13690, 986]⟩, ⟨![5601, 8923, 9272, 14456, 1879, 13205]⟩]
def t2P5_qvN : Fin 3 → ModSerN 6 := ![⟨![14940, 9614, 11362, 333, 16000, 15715]⟩, ⟨![7468, 16322, 6663, 12596, 15079, 68]⟩, ⟨![5604, 16393, 9088, 3245, 7365, 10272]⟩]
def t2P5_invUM : ModSerN 5 := ⟨![2466, 12868, 7892, 16337, 7573]⟩
def t2P5_vaM : Fin 3 → ModSerN 5 := ![⟨![1, 5601, 7123, 14784, 14751]⟩, ⟨![16804, 3739, 2608, 9658, 12438]⟩, ⟨![3, 13069, 10534, 16253, 10047]⟩]
def t2P5_pw5 : Fin 3 → ModSer5 := ![⟨0, 11620, 7391, 13492, 14032⟩, ⟨14940, 5048, 5317, 4193, 13690⟩, ⟨5601, 8923, 9272, 14456, 1879⟩]
def t2P5_va5 : Fin 3 → ModSer5 := ![⟨1, 5601, 7123, 14784, 14751⟩, ⟨16804, 3739, 2608, 9658, 12438⟩, ⟨3, 13069, 10534, 16253, 10047⟩]
def t2P5_M5 : Matrix (Fin 3) (Fin 3) ModSer5 := ![![⟨60, 5900, 14585, 10031, 4144⟩, ⟨30, 16417, 3913, 10924, 8977⟩, ⟨120, 5486, 8061, 8369, 13054⟩], ![⟨7286, 5270, 2501, 7882, 11168⟩, ⟨1772, 275, 1167, 11977, 2379⟩, ⟨8954, 2924, 12522, 12556, 13124⟩], ![⟨5742, 11608, 8448, 15411, 2879⟩, ⟨5677, 4617, 845, 16568, 14410⟩, ⟨11506, 1849, 9188, 5035, 13103⟩]]
def t2P5_invM7 : Matrix (Fin 3) (Fin 3) (ZMod 7) := ![![3, 1, 2], ![0, 1, 4], ![3, 1, 5]]
def t2P5_rhs5 : Fin 3 → ModSer5 := ![⟨16801, 16178, 11323, 13863, 14615⟩, ⟨11223, 10601, 11563, 1231, 9313⟩, ⟨16793, 1231, 6744, 4056, 3186⟩]
def t2P5_beta5 : Fin 3 → ModSer5 := ![⟨12325, 996, 14689, 12872, 7738⟩, ⟨3362, 14940, 12054, 1846, 7560⟩, ⟨12325, 13321, 14426, 3070, 3481⟩]
def t2P5_fA5 : Stage2.V 3 ModSer5 := mkV3 ⟨16805, 16805, 14936, 11844, 9530⟩ ⟨0, 14940, 14917, 14891, 16743⟩ ⟨4, 5607, 3190, 11859, 11386⟩ ⟨2, 5603, 16255, 1933, 13639⟩ ⟨16801, 16801, 2687, 4844, 4124⟩ ⟨2, 0, 0, 0, 0⟩ ⟨0, 3734, 12287, 906, 7787⟩ ⟨16805, 14940, 1844, 8203, 15228⟩ ⟨6, 14944, 2891, 1653, 8372⟩ ⟨16803, 13069, 12605, 8065, 3588⟩
def t2P5_B3 : Fin 3 → Disk11 := ![.P1, .P2, .P3]
def t2P5_m4 : Fin 3 → ℕ := ![0, 0, 0]
def t2P5_s5 : Fin 3 → ModSer5 := ![⟨0, 1867, 7700, 13080, 1090⟩, ⟨0, 7470, 14202, 7923, 7626⟩, ⟨0, 9337, 1775, 3238, 12858⟩]
def t2P5_pwQ : Fin 3 → TruncSerQ 3 := ![⟨![0, ((28 : ℚ) / 81), ((4156 : ℚ) / 6561)]⟩, ⟨![((4 : ℚ) / 9), ((-247 : ℚ) / 243), ((-36292 : ℚ) / 19683)]⟩, ⟨![((-4 : ℚ) / 3), ((62 : ℚ) / 81), ((9059 : ℚ) / 6561)]⟩]
def t2P5_qvQ : Fin 3 → TruncSerQ 3 := ![⟨![((4 : ℚ) / 9), ((29 : ℚ) / 243), ((4304 : ℚ) / 19683)]⟩, ⟨![((-16 : ℚ) / 9), ((-206 : ℚ) / 243), ((-30806 : ℚ) / 19683)]⟩, ⟨![((5 : ℚ) / 3), ((80 : ℚ) / 81), ((11939 : ℚ) / 6561)]⟩]
def t2P5_vaQ : Fin 3 → TruncSerQ 2 := ![⟨![1, ((-4 : ℚ) / 3)]⟩, ⟨![(-3 : ℚ), ((37 : ℚ) / 9)]⟩, ⟨![3, ((-28 : ℚ) / 9)]⟩]
def t2P5_pwQK : Fin 3 → TruncSerQ 2 := ![⟨![0, ((28 : ℚ) / 81)]⟩, ⟨![((4 : ℚ) / 9), ((-247 : ℚ) / 243)]⟩, ⟨![((-4 : ℚ) / 3), ((62 : ℚ) / 81)]⟩]
def t2P5_MQ : Matrix (Fin 3) (Fin 3) (TruncSerQ 2) := ![![⟨![60, ((7304 : ℚ) / 81)]⟩, ⟨![30, ((2024 : ℚ) / 81)]⟩, ⟨![120, ((7384 : ℚ) / 81)]⟩], ![⟨![((-1654 : ℚ) / 9), ((-63950 : ℚ) / 243)]⟩, ⟨![((-859 : ℚ) / 9), ((-17210 : ℚ) / 243)]⟩, ⟨![((-3449 : ℚ) / 9), ((-62590 : ℚ) / 243)]⟩], ![⟨![((419 : ℚ) / 3), ((15863 : ℚ) / 81)]⟩, ⟨![((224 : ℚ) / 3), ((4223 : ℚ) / 81)]⟩, ⟨![((904 : ℚ) / 3), ((15313 : ℚ) / 81)]⟩]]
def t2P5_rhsQ : Fin 3 → TruncSerQ 2 := ![⟨![(-6 : ℚ), ((-176 : ℚ) / 27)]⟩, ⟨![((55 : ℚ) / 3), ((508 : ℚ) / 27)]⟩, ⟨![(-14 : ℚ), ((-377 : ℚ) / 27)]⟩]
def t2P5_betaQ : Fin 3 → TruncSerQ 2 := ![⟨![((-2 : ℚ) / 15), ((4 : ℚ) / 135)]⟩, ⟨![((3 : ℚ) / 5), ((4 : ℚ) / 9)]⟩, ⟨![((-2 : ℚ) / 15), ((-14 : ℚ) / 135)]⟩]
def t2P5_fAQ : Stage2.V 3 (TruncSerQ 2) := mkV3 ⟨![(-2 : ℚ), (-2 : ℚ)]⟩ ⟨![0, ((4 : ℚ) / 9)]⟩ ⟨![4, ((14 : ℚ) / 3)]⟩ ⟨![2, ((2 : ℚ) / 3)]⟩ ⟨![(-6 : ℚ), (-6 : ℚ)]⟩ ⟨![2, 0]⟩ ⟨![0, ((-8 : ℚ) / 9)]⟩ ⟨![(-2 : ℚ), ((4 : ℚ) / 9)]⟩ ⟨![6, ((40 : ℚ) / 9)]⟩ ⟨![(-4 : ℚ), ((-28 : ℚ) / 9)]⟩
def t2P5Q_mon (m : Stage2.ReducedMon 3) : Fin 3 → TruncSerQ 2 :=
  match m.1.1, m.1.2.1, m.1.2.2 with
  | 3, 0, 0 => ![⟨![1, ((28 : ℚ) / 81)]⟩, ⟨![((-23 : ℚ) / 9), ((-247 : ℚ) / 243)]⟩, ⟨![((5 : ℚ) / 3), ((62 : ℚ) / 81)]⟩]
  | 2, 1, 0 => ![⟨![(-1 : ℚ), ((-20 : ℚ) / 27)]⟩, ⟨![((10 : ℚ) / 3), ((169 : ℚ) / 81)]⟩, ⟨![((-8 : ℚ) / 3), ((-125 : ℚ) / 81)]⟩]
  | 2, 0, 1 => ![⟨![1, ((32 : ℚ) / 81)]⟩, ⟨![((-25 : ℚ) / 9), ((-260 : ℚ) / 243)]⟩, ⟨![2, ((7 : ℚ) / 9)]⟩]
  | 1, 2, 0 => ![⟨![1, ((176 : ℚ) / 81)]⟩, ⟨![((-25 : ℚ) / 9), ((-1556 : ℚ) / 243)]⟩, ⟨![2, ((43 : ℚ) / 9)]⟩]
  | 1, 1, 1 => ![⟨![(-1 : ℚ), ((-92 : ℚ) / 81)]⟩, ⟨![((28 : ℚ) / 9), ((803 : ℚ) / 243)]⟩, ⟨![((-7 : ℚ) / 3), ((-199 : ℚ) / 81)]⟩]
  | 1, 0, 2 => ![⟨![1, ((4 : ℚ) / 9)]⟩, ⟨![(-3 : ℚ), ((-11 : ℚ) / 9)]⟩, ⟨![((7 : ℚ) / 3), ((73 : ℚ) / 81)]⟩]
  | 0, 3, 0 => ![⟨![(-1 : ℚ), ((-236 : ℚ) / 81)]⟩, ⟨![((28 : ℚ) / 9), ((2099 : ℚ) / 243)]⟩, ⟨![((-7 : ℚ) / 3), ((-523 : ℚ) / 81)]⟩]
  | 0, 2, 1 => ![⟨![1, ((20 : ℚ) / 9)]⟩, ⟨![(-3 : ℚ), ((-59 : ℚ) / 9)]⟩, ⟨![((7 : ℚ) / 3), ((397 : ℚ) / 81)]⟩]
  | 0, 1, 2 => ![⟨![(-1 : ℚ), ((-124 : ℚ) / 81)]⟩, ⟨![((26 : ℚ) / 9), ((1087 : ℚ) / 243)]⟩, ⟨![(-2 : ℚ), ((-10 : ℚ) / 3)]⟩]
  | 0, 0, 3 => ![⟨![1, ((40 : ℚ) / 81)]⟩, ⟨![((-29 : ℚ) / 9), ((-334 : ℚ) / 243)]⟩, ⟨![((8 : ℚ) / 3), ((80 : ℚ) / 81)]⟩]
  | _, _, _ => 0
def t2P5Q_x1 : Fin 3 → TruncSerQ 2 := ![⟨![1, 0]⟩, ⟨![(-1 : ℚ), 0]⟩, ⟨![0, 0]⟩]
def t2P5Q_y1 : Fin 3 → TruncSerQ 2 := ![⟨![(-1 : ℚ), ((4 : ℚ) / 3)]⟩, ⟨![4, ((-37 : ℚ) / 9)]⟩, ⟨![(-3 : ℚ), ((28 : ℚ) / 9)]⟩]
def t2P5Q_x2 : Fin 3 → TruncSerQ 2 := ![⟨![1, 0]⟩, ⟨![(-2 : ℚ), 0]⟩, ⟨![1, 0]⟩]
def t2P5Q_x3 : Fin 3 → TruncSerQ 2 := ![⟨![1, ((28 : ℚ) / 81)]⟩, ⟨![((-23 : ℚ) / 9), ((-247 : ℚ) / 243)]⟩, ⟨![((5 : ℚ) / 3), ((62 : ℚ) / 81)]⟩]
def t2P5Q_y2 : Fin 3 → TruncSerQ 2 := ![⟨![1, ((40 : ℚ) / 27)]⟩, ⟨![((-8 : ℚ) / 3), ((-350 : ℚ) / 81)]⟩, ⟨![2, ((29 : ℚ) / 9)]⟩]
def t2P5Q_y3 : Fin 3 → TruncSerQ 2 := ![⟨![(-1 : ℚ), ((-236 : ℚ) / 81)]⟩, ⟨![((28 : ℚ) / 9), ((2099 : ℚ) / 243)]⟩, ⟨![((-7 : ℚ) / 3), ((-523 : ℚ) / 81)]⟩]
def t2P5Q_z2 : Fin 3 → TruncSerQ 2 := ![⟨![1, ((-16 : ℚ) / 27)]⟩, ⟨![((-10 : ℚ) / 3), ((152 : ℚ) / 81)]⟩, ⟨![3, ((-13 : ℚ) / 9)]⟩]
def t2P5Q_z3 : Fin 3 → TruncSerQ 2 := ![⟨![1, ((40 : ℚ) / 81)]⟩, ⟨![((-29 : ℚ) / 9), ((-334 : ℚ) / 243)]⟩, ⟨![((8 : ℚ) / 3), ((80 : ℚ) / 81)]⟩]
def t2P5Q_xy : Fin 3 → TruncSerQ 2 := ![⟨![(-1 : ℚ), ((8 : ℚ) / 27)]⟩, ⟨![((11 : ℚ) / 3), ((-82 : ℚ) / 81)]⟩, ⟨![(-3 : ℚ), ((7 : ℚ) / 9)]⟩]
lemma t2P5Q_pows :
    (quotOne - quotW + ((1 - 1 : ℤ) : TruncSerQ 2) • t2P5_vaQ) = t2P5Q_x1 ∧
    (quotW - ((1 : ℤ) : TruncSerQ 2) • t2P5_vaQ) = t2P5Q_y1 ∧
    quotPow t2P5_pwQK t2P5Q_x1 2 = t2P5Q_x2 ∧ quotPow t2P5_pwQK t2P5Q_x1 3 = t2P5Q_x3 ∧
    quotPow t2P5_pwQK t2P5Q_y1 2 = t2P5Q_y2 ∧ quotPow t2P5_pwQK t2P5Q_y1 3 = t2P5Q_y3 ∧
    quotPow t2P5_pwQK t2P5_vaQ 2 = t2P5Q_z2 ∧ quotPow t2P5_pwQK t2P5_vaQ 3 = t2P5Q_z3 ∧
    quotMul t2P5_pwQK t2P5Q_x1 t2P5Q_y1 = t2P5Q_xy := by
  have hx2 : quotPow t2P5_pwQK t2P5Q_x1 2 = t2P5Q_x2 := by rw [quotPow_two_occ]; funext k; fin_cases k <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
  have hy2 : quotPow t2P5_pwQK t2P5Q_y1 2 = t2P5Q_y2 := by rw [quotPow_two_occ]; funext k; fin_cases k <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
  have hz2 : quotPow t2P5_pwQK t2P5_vaQ 2 = t2P5Q_z2 := by rw [quotPow_two_occ]; funext k; fin_cases k <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
  refine ⟨by funext k; fin_cases k <;> (simp only [truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel),
    by funext k; fin_cases k <;> (simp only [truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel), hx2,
    by rw [quotPow_three_occ, hx2]; funext k; fin_cases k <;> (apply truncSerQ_eq_of_coeff; decide +kernel), hy2,
    by rw [quotPow_three_occ, hy2]; funext k; fin_cases k <;> (apply truncSerQ_eq_of_coeff; decide +kernel), hz2,
    by rw [quotPow_three_occ, hz2]; funext k; fin_cases k <;> (apply truncSerQ_eq_of_coeff; decide +kernel),
    by funext k; fin_cases k <;> (apply truncSerQ_eq_of_coeff; decide +kernel)⟩
lemma t2P5Q_hmon_a (i : Fin 3) :
    quotMul t2P5_pwQK t2P5Q_x2 t2P5Q_y1 i = t2P5Q_mon ⟨(2, 1, 0), by decide⟩ i ∧
    quotMul t2P5_pwQK t2P5Q_x2 t2P5_vaQ i = t2P5Q_mon ⟨(2, 0, 1), by decide⟩ i ∧
    quotMul t2P5_pwQK t2P5Q_x1 t2P5Q_y2 i = t2P5Q_mon ⟨(1, 2, 0), by decide⟩ i ∧
    quotMul t2P5_pwQK t2P5Q_xy t2P5_vaQ i = t2P5Q_mon ⟨(1, 1, 1), by decide⟩ i := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (fin_cases i <;> (apply truncSerQ_eq_of_coeff; decide +kernel))
lemma t2P5Q_hmon_b (i : Fin 3) :
    quotMul t2P5_pwQK t2P5Q_x1 t2P5Q_z2 i = t2P5Q_mon ⟨(1, 0, 2), by decide⟩ i ∧
    quotMul t2P5_pwQK t2P5Q_y2 t2P5_vaQ i = t2P5Q_mon ⟨(0, 2, 1), by decide⟩ i ∧
    quotMul t2P5_pwQK t2P5Q_y1 t2P5Q_z2 i = t2P5Q_mon ⟨(0, 1, 2), by decide⟩ i := by
  refine ⟨?_, ?_, ?_⟩ <;> (fin_cases i <;> (apply truncSerQ_eq_of_coeff; decide +kernel))
lemma t2P5Q_hmon (m : Stage2.ReducedMon 3) (i : Fin 3) :
    let xQ : Fin 3 → TruncSerQ 2 := quotOne - quotW + ((1 - 1 : ℤ) : TruncSerQ 2) • t2P5_vaQ
    let yQ : Fin 3 → TruncSerQ 2 := quotW - ((1 : ℤ) : TruncSerQ 2) • t2P5_vaQ
    quotMul t2P5_pwQK (quotMul t2P5_pwQK (quotPow t2P5_pwQK xQ m.1.1) (quotPow t2P5_pwQK yQ m.1.2.1))
      (quotPow t2P5_pwQK t2P5_vaQ m.1.2.2) i = t2P5Q_mon m i := by
  dsimp only
  rcases t2P5Q_pows with ⟨hxQ, hyQ, hx2, hx3, hy2, hy3, hz2, hz3, hxy⟩
  rw [hxQ, hyQ]
  rcases m with ⟨⟨a, b, c⟩, hm⟩
  rcases reducedMon3_cases ⟨(a, b, c), hm⟩ with h | h | h | h | h | h | h | h | h | h <;>
    (injection h with ha hb; injection hb with hb hc; subst ha; subst hb; subst hc)
  · simp only [hx3, quotPow_zero_occ, quotMul_quotOne]; rfl
  · simp only [hx2, quotPow_one_occ, quotPow_zero_occ, quotMul_quotOne]; exact (t2P5Q_hmon_a i).1
  · simp only [hx2, quotPow_zero_occ, quotMul_quotOne, quotPow_one_occ]; exact (t2P5Q_hmon_a i).2.1
  · simp only [quotPow_one_occ, hy2, quotPow_zero_occ, quotMul_quotOne]; exact (t2P5Q_hmon_a i).2.2.1
  · simp only [quotPow_one_occ, hxy]; exact (t2P5Q_hmon_a i).2.2.2
  · simp only [quotPow_one_occ, quotPow_zero_occ, quotMul_quotOne, hz2]; exact (t2P5Q_hmon_b i).1
  · simp only [quotPow_zero_occ, hy3, quotOne_quotMul (by omega : 0 < 3), quotMul_quotOne]; rfl
  · simp only [quotPow_zero_occ, hy2, quotOne_quotMul (by omega : 0 < 3), quotPow_one_occ]; exact (t2P5Q_hmon_b i).2.1
  · simp only [quotPow_zero_occ, quotPow_one_occ, quotOne_quotMul (by omega : 0 < 3), hz2]; exact (t2P5Q_hmon_b i).2.2
  · simp only [quotPow_zero_occ, quotOne_quotMul (by omega : 0 < 3), hz3]; rfl
def t2P5_fA0Q : Stage2.V 3 ℚ := mkV3 (-2 : ℚ) 0 4 2 (-6 : ℚ) 2 0 (-2 : ℚ) 6 (-4 : ℚ)
lemma t2P5_he0_R : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t2P5_e0) ∈
    Stage2.homSpace 3 (([2, 3].map (RLineF ℚ_[7])).sum + (([] : List (Disk11 × ℤ)).map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum) :=
  mem_homSpace_occ [2, 3] (by decide) [] (by decide) t2P5_e0 (fun l hl => by rcases List.mem_cons.mp hl with rfl | hl; exact RLine_mul_eq_of_int 2 t2P5_e0 1 (by decide) (mkV3 0 0 (-1) 0 (-1) 2 0 0 0 0) (by decide +kernel); rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 3 t2P5_e0 1 (by decide) (mkV3 (-1) 1 0 0 (-1) 1 0 0 0 0) (by decide +kernel)) (fun bk hbk _ => by simp at hbk)
lemma t2P5_hb_R (s : Fin 3) : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t2P5_b s)) ∈
    Stage2.homSpace 3 (([2, 3].map (RLineF ℚ_[7])).sum + (([] : List (Disk11 × ℤ)).map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum) := by
  fin_cases s
  · exact mem_homSpace_occ [2, 3] (by decide) [] (by decide) (t2P5_b 0) (fun l hl => by rcases List.mem_cons.mp hl with rfl | hl; exact RLine_mul_eq_of_int 2 (t2P5_b 0) 1 (by decide) (mkV3 0 0 (-3) (-8) 0 0 0 7 (-16) 8) (by decide +kernel); rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 3 (t2P5_b 0) 1 (by decide) (mkV3 (-11) 14 6 (-11) (-13) 3 0 7 (-5) 2) (by decide +kernel)) (fun bk hbk _ => by simp at hbk)
  · exact mem_homSpace_occ [2, 3] (by decide) [] (by decide) (t2P5_b 1) (fun l hl => by rcases List.mem_cons.mp hl with rfl | hl; exact RLine_mul_eq_of_int 2 (t2P5_b 1) 1 (by decide) (mkV3 0 0 (-3) (-8) (-5) 0 0 2 (-6) 8) (by decide +kernel); rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 3 (t2P5_b 1) 1 (by decide) (mkV3 (-11) 9 6 (-6) (-13) 3 0 2 0 2) (by decide +kernel)) (fun bk hbk _ => by simp at hbk)
  · exact mem_homSpace_occ [2, 3] (by decide) [] (by decide) (t2P5_b 2) (fun l hl => by rcases List.mem_cons.mp hl with rfl | hl; exact RLine_mul_eq_of_int 2 (t2P5_b 2) 1 (by decide) (mkV3 0 0 (-3) (-28) (-15) (-30) 0 2 (-26) 58) (by decide +kernel); rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 3 (t2P5_b 2) 1 (by decide) (mkV3 (-31) 19 6 (-16) (-23) 3 0 2 (-10) 22) (by decide +kernel)) (fun bk hbk _ => by simp at hbk)
lemma t2P5_disj (m : ℤ_[7]) (hm : m ≠ 0) (E : Stage2.Div ℚ_[7])
    (hE : IsChowWDiv 3 E (t2DenW (diskParam .P5 m).1 (diskParam .P5 m).2.1 (diskParam .P5 m).2.2)
      (fun a b c => qcT2ChowW a b c (diskParam .P5 m).1 (diskParam .P5 m).2.1 (diskParam .P5 m).2.2)) :
    Disjoint (([2, 3].map (RLineF ℚ_[7])).sum + ((([] : List (Disk11 × ℤ)) : List (Disk11 × ℤ)).map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum).support E.support ∧
    ∀ (j : Fin 3) (m' : ℤ_[7]), Stage2.ptPlace (diskParamPt (t2P5_B3 j) m') ∉ E.support := by
  have hpoly : ∃ chowP : Polynomial (Polynomial ℚ_[7]), ∀ t c : ℚ_[7],
      qcT2ChowW (-t) 1 c (diskParam .P5 m).1 (diskParam .P5 m).2.1 (diskParam .P5 m).2.2 = (chowP.eval (Polynomial.C c)).eval t :=
    let ⟨P, hP, _, _⟩ := t2_chow_poly_spec .P5 1 m; ⟨P, hP⟩
  constructor
  · refine disjoint_R_eff_E ([2, 3] : List (Fin 4)) (([] : List (Disk11 × ℤ)) : List (Disk11 × ℤ)) E ?_ ?_
    · intro l hl; rcases List.mem_cons.mp hl with rfl | hl
      · have h2ne : (2 : ℚ_[7]) ≠ 0 := by norm_num
        have hcw : qcT2ChowW (-((2 : ℚ_[7])⁻¹)) 1 0 (diskParam .P5 m).1 (diskParam .P5 m).2.1 (diskParam .P5 m).2.2 ≠ 0 := by
          intro h0; apply t2ChowW_ne_zero_of_mod7 .P5 m 1 (-2) 0 (by decide +kernel)
          have hs : qcT2ChowW (1 : ℚ_[7]) (-2) 0 (diskParam .P5 m).1 (diskParam .P5 m).2.1 (diskParam .P5 m).2.2 =
              (-2 : ℚ_[7]) ^ 3 * qcT2ChowW (-((2 : ℚ_[7])⁻¹)) 1 0 (diskParam .P5 m).1 (diskParam .P5 m).2.1 (diskParam .P5 m).2.2 := by
            unfold qcT2ChowW; field_simp [h2ne]; ring
          rw [show ((1 : ℤ) : ℚ_[7]) = 1 by norm_num, show ((-2 : ℤ) : ℚ_[7]) = -2 by norm_num, show ((0 : ℤ) : ℚ_[7]) = 0 by norm_num, hs, h0, mul_zero]
        exact (hE.disjoint_RLineF_of_chowW_ne_zero hpoly 2 (2 : ℚ_[7])⁻¹ 0 (-2) (by norm_num) goldLine_Q7_eq_smul_2 hcw).symm
      · rcases List.mem_singleton.mp hl with rfl
        exact (hE.disjoint_RLineF3_of_chowW_ne_zero hpoly (qcT2ChowW_poly_b_occ _ _ _) (qcT2ChowW_homog_occ _ _ _) (p5_t2ChowW_10m3_ne m hm)).symm
    · intro bk hbk; simp at hbk
  · intro j m'; fin_cases j
    · exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P1 m' (0 : ℚ_[7]) (by simpa using t2ChowW_pt_ne_zero_of_mod7 .P5 .P1 m m' 0 (by decide +kernel))
    · exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P2 m' (0 : ℚ_[7]) (by simpa using t2ChowW_pt_ne_zero_of_mod7 .P5 .P2 m m' 0 (by decide +kernel))
    · exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P3 m' (0 : ℚ_[7]) (by simpa using t2ChowW_pt_ne_zero_of_mod7 .P5 .P3 m m' 0 (by decide +kernel))
lemma t2P5_pwqv_mod :
    (∀ i, toModSerN 6 (t2PwPS .P5 1 i) = t2P5_pwN i) ∧ (∀ i, toModSerN 6 (t2QvPS .P5 1 i) = t2P5_qvN i) := by
  let xL : ModSerN 6 := ⟨![1, 0, 0, 0, 0, 0]⟩
  let yL : ModSerN 6 := ⟨![16806, 1, 0, 0, 0, 0]⟩
  let zL : ModSerN 6 := ⟨![1, 9337, 10490, 9148, 5694, 5205]⟩
  have hcL : toModSerN 6 (diskSpec .P5).xPS = xL ∧ toModSerN 6 (diskSpec .P5).yPS = yL ∧ toModSerN 6 (diskSpec .P5).zPS = zL := by
    have hc0 : toModSerN 6 (diskSpec .P5).xPS = (1 : ModSerN 6) ∧ toModSerN 6 (diskSpec .P5).yPS = (ModSerN.lin 6 16806) ∧ toModSerN 6 (diskSpec .P5).zPS = w6_P5_occ := toModSerN6_coords_P5
    exact ⟨hc0.1.trans (by apply modSerN_eq_of_coeff; decide +kernel), hc0.2.1.trans (by apply modSerN_eq_of_coeff; decide +kernel), hc0.2.2.trans (by apply modSerN_eq_of_coeff; decide +kernel)⟩
  have hM_x2 : (xL : ModSerN 6) ^ 2 = ⟨![1, 0, 0, 0, 0, 0]⟩ := by apply modSerN_eq_of_coeff; decide +kernel
  have hM_x3 : (xL : ModSerN 6) ^ 3 = ⟨![1, 0, 0, 0, 0, 0]⟩ := by rw [pow_succ, hM_x2]; apply modSerN_eq_of_coeff; decide +kernel
  have hM_x4 : (xL : ModSerN 6) ^ 4 = ⟨![1, 0, 0, 0, 0, 0]⟩ := by rw [pow_succ, hM_x3]; apply modSerN_eq_of_coeff; decide +kernel
  have hM_y2 : (yL : ModSerN 6) ^ 2 = ⟨![1, 16805, 1, 0, 0, 0]⟩ := by apply modSerN_eq_of_coeff; decide +kernel
  have hM_y3 : (yL : ModSerN 6) ^ 3 = ⟨![16806, 3, 16804, 1, 0, 0]⟩ := by rw [pow_succ, hM_y2]; apply modSerN_eq_of_coeff; decide +kernel
  have hM_y4 : (yL : ModSerN 6) ^ 4 = ⟨![1, 16803, 6, 16803, 1, 0]⟩ := by rw [pow_succ, hM_y3]; apply modSerN_eq_of_coeff; decide +kernel
  have hM_z2 : (zL : ModSerN 6) ^ 2 = ⟨![1, 1867, 5833, 6164, 2656, 8184]⟩ := by apply modSerN_eq_of_coeff; decide +kernel
  have hM_z3 : (zL : ModSerN 6) ^ 3 = ⟨![1, 11204, 2836, 11221, 11737, 15893]⟩ := by rw [pow_succ, hM_z2]; apply modSerN_eq_of_coeff; decide +kernel
  have hM_z4 : (zL : ModSerN 6) ^ 4 = ⟨![1, 3734, 1499, 10878, 2619, 9813]⟩ := by rw [pow_succ, hM_z3]; apply modSerN_eq_of_coeff; decide +kernel
  have hM_den : t2DenW (xL : ModSerN 6) yL zL = ⟨![9162, 9597, 16335, 10523, 7257, 14237]⟩ := by
    dsimp only [t2DenW]; rw [hM_x2, hM_x3, hM_x4, hM_y2, hM_y3, hM_y4, hM_z2, hM_z3, hM_z4]; simp only [modSerN_ofNat]; apply modSerN_eq_of_coeff; decide +kernel
  have hM_e1 : t2E1w (xL : ModSerN 6) yL zL = ⟨![15270, 4502, 6090, 10780, 1754, 5699]⟩ := by
    dsimp only [t2E1w]; rw [hM_x2, hM_x3, hM_y2, hM_y3, hM_y4, hM_z2, hM_z3, hM_z4]; simp only [modSerN_ofNat]; apply modSerN_eq_of_coeff; decide +kernel
  have hM_e2 : t2E2w (xL : ModSerN 6) yL zL = ⟨![7126, 1085, 3609, 2796, 10205, 10282]⟩ := by
    dsimp only [t2E2w]; rw [hM_x2, hM_y2, hM_y3, hM_y4, hM_z2, hM_z3, hM_z4]; simp only [modSerN_ofNat]; apply modSerN_eq_of_coeff; decide +kernel
  have hM_e3 : t2E3w (xL : ModSerN 6) yL zL = ⟨![1018, 10252, 12896, 10007, 13554, 2385]⟩ := by
    dsimp only [t2E3w]; rw [hM_x2, hM_y2, hM_y3, hM_y4, hM_z2, hM_z3, hM_z4]; simp only [modSerN_ofNat]; apply modSerN_eq_of_coeff; decide +kernel
  have hM_e1y : t2E1yw (xL : ModSerN 6) yL zL = ⟨![13753, 5016, 5838, 4921, 4182, 10739]⟩ := by
    dsimp only [t2E1yw]; rw [hM_x2, hM_x3, hM_y2, hM_y3, hM_y4, hM_z2, hM_z3, hM_z4]; simp only [modSerN_ofNat]; apply modSerN_eq_of_coeff; decide +kernel
  have hM_e2y : t2E2yw (xL : ModSerN 6) yL zL = ⟨![11717, 12293, 1755, 12864, 1499, 11361]⟩ := by
    dsimp only [t2E2yw]; rw [hM_x2, hM_x3, hM_y2, hM_y3, hM_y4, hM_z2, hM_z3, hM_z4]; simp only [modSerN_ofNat]; apply modSerN_eq_of_coeff; decide +kernel
  have hM_e3y : t2E3yw (xL : ModSerN 6) yL zL = ⟨![15789, 13233, 11406, 11046, 5147, 15081]⟩ := by
    dsimp only [t2E3yw]; rw [hM_x2, hM_y2, hM_y3, hM_y4, hM_z2, hM_z3, hM_z4]; simp only [modSerN_ofNat]; apply modSerN_eq_of_coeff; decide +kernel
  have hM_m11 : qcT2M11w (xL : ModSerN 6) yL zL = ⟨![2036, 15811, 639, 2688, 8731, 12837]⟩ := by
    dsimp only [qcT2M11w]; rw [hM_x2, hM_y2, hM_y3, hM_y4, hM_z2, hM_z3, hM_z4]; simp only [modSerN_ofNat]; apply modSerN_eq_of_coeff; decide +kernel
  have hM_m12 : qcT2M12w (xL : ModSerN 6) yL zL = ⟨![15789, 6952, 1149, 425, 7531, 15882]⟩ := by
    dsimp only [qcT2M12w]; rw [hM_x2, hM_y2, hM_y3, hM_y4, hM_z2, hM_z3, hM_z4]; simp only [modSerN_ofNat]; apply modSerN_eq_of_coeff; decide +kernel
  have hM_m21 : qcT2M21w (xL : ModSerN 6) yL zL = ⟨![1018, 13082, 4529, 13588, 4513, 14222]⟩ := by
    dsimp only [qcT2M21w]; rw [hM_x2, hM_y2, hM_y3, hM_y4, hM_z2, hM_z3, hM_z4]; simp only [modSerN_ofNat]; apply modSerN_eq_of_coeff; decide +kernel
  exact toModSerN_t2PwQv (by omega : 0 < 6) .P5 1 xL yL zL t2P5_invDN hcL (by rw [hM_den]; apply modSerN_eq_of_coeff; decide +kernel) t2P5_pwN t2P5_qvN (fun i => match i with | 0 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; rw [hM_e3y, hM_m12, hM_m21, hM_e3]; simp only [modSerN_intCast]; apply modSerN_eq_of_coeff; decide +kernel | 1 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; rw [hM_e2y, hM_m11, hM_e2]; simp only [modSerN_intCast]; apply modSerN_eq_of_coeff; decide +kernel | 2 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; rw [hM_e1y, hM_e1]; simp only [modSerN_intCast]; apply modSerN_eq_of_coeff; decide +kernel) (fun i => match i with | 0 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; rw [hM_m12, hM_m21, hM_e3]; simp only [modSerN_ofNat, modSerN_intCast]; apply modSerN_eq_of_coeff; decide +kernel | 1 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; rw [hM_m11, hM_e2]; simp only [modSerN_ofNat, modSerN_intCast]; apply modSerN_eq_of_coeff; decide +kernel | 2 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; rw [hM_e1]; apply modSerN_eq_of_coeff; decide +kernel)
lemma t2P5_pwqv_q :
    (∀ i, toTruncSerQ7Hom 3 (t2PwPS .P5 1 i) = truncSerQToQ7 3 (t2P5_pwQ i)) ∧ (∀ i, toTruncSerQ7Hom 3 (t2QvPS .P5 1 i) = truncSerQToQ7 3 (t2P5_qvQ i)) := by
  let xL : TruncSerQ 3 := ⟨![1, 0, 0]⟩
  let yL : TruncSerQ 3 := ⟨![(-1 : ℚ), 1, 0]⟩
  let zL : TruncSerQ 3 := ⟨![1, ((-2 : ℚ) / 9), ((25 : ℚ) / 729)]⟩
  have hcL : toTruncSerQ7Hom 3 (diskSpec .P5).xPS = truncSerQToQ7 3 xL ∧ toTruncSerQ7Hom 3 (diskSpec .P5).yPS = truncSerQToQ7 3 yL ∧ toTruncSerQ7Hom 3 (diskSpec .P5).zPS = truncSerQToQ7 3 zL := by
    have hc0 : toTruncSerQ7Hom 3 (diskSpec .P5).xPS = truncSerQToQ7 3 1 ∧ toTruncSerQ7Hom 3 (diskSpec .P5).yPS = truncSerQToQ7 3 (TruncSerQ.lin 3 (-1)) ∧ toTruncSerQ7Hom 3 (diskSpec .P5).zPS = truncSerQToQ7 3 wQ3_P5 := toTruncSerQ7_P5_3
    exact ⟨hc0.1.trans (congrArg (truncSerQToQ7 3) (by apply truncSerQ_eq_of_coeff; decide +kernel)), hc0.2.1.trans (congrArg (truncSerQToQ7 3) (by apply truncSerQ_eq_of_coeff; decide +kernel)), hc0.2.2.trans (congrArg (truncSerQToQ7 3) (by apply truncSerQ_eq_of_coeff; decide +kernel))⟩
  have hQ_x2 : (xL : TruncSerQ 3) ^ 2 = ⟨![1, 0, 0]⟩ := by apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_x3 : (xL : TruncSerQ 3) ^ 3 = ⟨![1, 0, 0]⟩ := by rw [pow_succ, hQ_x2]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_x4 : (xL : TruncSerQ 3) ^ 4 = ⟨![1, 0, 0]⟩ := by rw [pow_succ, hQ_x3]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_y2 : (yL : TruncSerQ 3) ^ 2 = ⟨![1, (-2 : ℚ), 1]⟩ := by apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_y3 : (yL : TruncSerQ 3) ^ 3 = ⟨![(-1 : ℚ), 3, (-3 : ℚ)]⟩ := by rw [pow_succ, hQ_y2]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_y4 : (yL : TruncSerQ 3) ^ 4 = ⟨![1, (-4 : ℚ), 6]⟩ := by rw [pow_succ, hQ_y3]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_z2 : (zL : TruncSerQ 3) ^ 2 = ⟨![1, ((-4 : ℚ) / 9), ((86 : ℚ) / 729)]⟩ := by apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_z3 : (zL : TruncSerQ 3) ^ 3 = ⟨![1, ((-2 : ℚ) / 3), ((61 : ℚ) / 243)]⟩ := by rw [pow_succ, hQ_z2]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_z4 : (zL : TruncSerQ 3) ^ 4 = ⟨![1, ((-8 : ℚ) / 9), ((316 : ℚ) / 729)]⟩ := by rw [pow_succ, hQ_z3]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_den : t2DenW (xL : TruncSerQ 3) yL zL = ⟨![9162, ((-105665 : ℚ) / 3), ((11297257 : ℚ) / 243)]⟩ := by
    dsimp only [t2DenW]; rw [hQ_x2, hQ_x3, hQ_x4, hQ_y2, hQ_y3, hQ_y4, hQ_z2, hQ_z3, hQ_z4]; simp only [truncSerQ_ofNat]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_e1 : t2E1w (xL : TruncSerQ 3) yL zL = ⟨![15270, ((-446885 : ℚ) / 9), ((43280587 : ℚ) / 729)]⟩ := by
    dsimp only [t2E1w]; rw [hQ_x2, hQ_x3, hQ_y2, hQ_y3, hQ_y4, hQ_z2, hQ_z3, hQ_z4]; simp only [truncSerQ_ofNat]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_e2 : t2E2w (xL : TruncSerQ 3) yL zL = ⟨![7126, ((-63973 : ℚ) / 3), ((5801438 : ℚ) / 243)]⟩ := by
    dsimp only [t2E2w]; rw [hQ_x2, hQ_y2, hQ_y3, hQ_y4, hQ_z2, hQ_z3, hQ_z4]; simp only [truncSerQ_ofNat]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_e3 : t2E3w (xL : TruncSerQ 3) yL zL = ⟨![1018, ((-25381 : ℚ) / 9), ((2174174 : ℚ) / 729)]⟩ := by
    dsimp only [t2E3w]; rw [hQ_x2, hQ_y2, hQ_y3, hQ_y4, hQ_z2, hQ_z3, hQ_z4]; simp only [truncSerQ_ofNat]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_e1y : t2E1yw (xL : TruncSerQ 3) yL zL = ⟨![(-3054 : ℚ), ((-38891 : ℚ) / 9), ((12340069 : ℚ) / 729)]⟩ := by
    dsimp only [t2E1yw]; rw [hQ_x2, hQ_x3, hQ_y2, hQ_y3, hQ_y4, hQ_z2, hQ_z3, hQ_z4]; simp only [truncSerQ_ofNat]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_e2y : t2E2yw (xL : TruncSerQ 3) yL zL = ⟨![(-5090 : ℚ), ((77023 : ℚ) / 9), ((-2687057 : ℚ) / 729)]⟩ := by
    dsimp only [t2E2yw]; rw [hQ_x2, hQ_x3, hQ_y2, hQ_y3, hQ_y4, hQ_z2, hQ_z3, hQ_z4]; simp only [truncSerQ_ofNat]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_e3y : t2E3yw (xL : TruncSerQ 3) yL zL = ⟨![(-1018 : ℚ), ((6085 : ℚ) / 3), ((-337637 : ℚ) / 243)]⟩ := by
    dsimp only [t2E3yw]; rw [hQ_x2, hQ_y2, hQ_y3, hQ_y4, hQ_z2, hQ_z3, hQ_z4]; simp only [truncSerQ_ofNat]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_m11 : qcT2M11w (xL : TruncSerQ 3) yL zL = ⟨![2036, ((-36602 : ℚ) / 3), ((4709974 : ℚ) / 243)]⟩ := by
    dsimp only [qcT2M11w]; rw [hQ_x2, hQ_y2, hQ_y3, hQ_y4, hQ_z2, hQ_z3, hQ_z4]; simp only [truncSerQ_ofNat]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_m12 : qcT2M12w (xL : TruncSerQ 3) yL zL = ⟨![(-1018 : ℚ), ((4049 : ℚ) / 3), ((10295 : ℚ) / 243)]⟩ := by
    dsimp only [qcT2M12w]; rw [hQ_x2, hQ_y2, hQ_y3, hQ_y4, hQ_z2, hQ_z3, hQ_z4]; simp only [truncSerQ_ofNat]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_m21 : qcT2M21w (xL : TruncSerQ 3) yL zL = ⟨![1018, (-3725 : ℚ), ((383656 : ℚ) / 81)]⟩ := by
    dsimp only [qcT2M21w]; rw [hQ_x2, hQ_y2, hQ_y3, hQ_y4, hQ_z2, hQ_z3, hQ_z4]; simp only [truncSerQ_ofNat]; apply truncSerQ_eq_of_coeff; decide +kernel
  exact toTruncSerQ7_t2PwQv_mul .P5 1 xL yL zL hcL t2P5_pwQ t2P5_qvQ (fun i => match i with | 0 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; rw [hQ_den, hQ_e3y, hQ_m12, hQ_m21, hQ_e3]; simp only [truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 1 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; rw [hQ_den, hQ_e2y, hQ_m11, hQ_e2]; simp only [truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 2 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; rw [hQ_den, hQ_e1y, hQ_e1]; simp only [truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel) (fun i => match i with | 0 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; rw [hQ_den, hQ_m12, hQ_m21, hQ_e3]; simp only [truncSerQ_ofNat, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 1 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; rw [hQ_den, hQ_m11, hQ_e2]; simp only [truncSerQ_ofNat, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 2 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; rw [hQ_den, hQ_e1]; apply truncSerQ_eq_of_coeff; decide +kernel)
def t2P5_pwQr : Fin 3 → TruncSerQ 1 := ![⟨![0]⟩, ⟨![((4 : ℚ) / 9)]⟩, ⟨![((-4 : ℚ) / 3)]⟩]
def t2P5_qvQr : Fin 3 → TruncSerQ 1 := ![⟨![((4 : ℚ) / 9)]⟩, ⟨![((-16 : ℚ) / 9)]⟩, ⟨![((5 : ℚ) / 3)]⟩]
def t2P5_qm_Qr : Matrix (Fin 3) (Fin 3) (TruncSerQ 1) := ![![⟨![((4 : ℚ) / 9)]⟩, ⟨![0]⟩, ⟨![0]⟩], ![⟨![((-8 : ℚ) / 3)]⟩, ⟨![((-8 : ℚ) / 9)]⟩, ⟨![((-16 : ℚ) / 27)]⟩], ![⟨![3]⟩, ⟨![((4 : ℚ) / 3)]⟩, ⟨![((8 : ℚ) / 9)]⟩]]
def t2P5_adj_Qr : Matrix (Fin 3) (Fin 3) (TruncSerQ 1) := ![![⟨![0]⟩, ⟨![0]⟩, ⟨![0]⟩], ![⟨![((16 : ℚ) / 27)]⟩, ⟨![((32 : ℚ) / 81)]⟩, ⟨![((64 : ℚ) / 243)]⟩], ![⟨![((-8 : ℚ) / 9)]⟩, ⟨![((-16 : ℚ) / 27)]⟩, ⟨![((-32 : ℚ) / 81)]⟩]]
lemma t2P5_chow_Qr :
    (quotMulMat t2P5_pwQr (quotDeriv t2P5_pwQr)).det = 0 ∧ ∀ i, quotAdj t2P5_pwQr (quotDeriv t2P5_pwQr) t2P5_qvQr i = 0 := by
  have hQM_Qr : quotMulMat t2P5_pwQr (quotDeriv t2P5_pwQr) = t2P5_qm_Qr := by
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
  have hAdj_Qr : t2P5_qm_Qr.adjugate = t2P5_adj_Qr := by
    rw [Matrix.adjugate_fin_three]; apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
  have hDet_Qr : t2P5_qm_Qr.det = (t2P5_qm_Qr * t2P5_adj_Qr) 0 0 := by
    rw [← hAdj_Qr, Matrix.mul_adjugate]; simp
  exact ⟨by rw [hQM_Qr, hDet_Qr]; apply truncSerQ_eq_of_coeff; decide +kernel, fun i => by unfold quotAdj; rw [hQM_Qr, hAdj_Qr]; fin_cases i <;> (apply truncSerQ_eq_of_coeff; decide +kernel)⟩
def t2P5_qm_M : Matrix (Fin 3) (Fin 3) (ModSerN 6) := ![![⟨![14940, 5048, 5317, 4193, 13690, 986]⟩, ⟨![0, 15561, 11441, 9945, 8325, 4239]⟩, ⟨![0, 6916, 4227, 11415, 4243, 4477]⟩], ![⟨![11202, 1039, 1737, 12105, 3758, 9603]⟩, ⟨![3734, 6711, 6173, 8421, 6234, 14835]⟩, ⟨![13694, 16531, 10884, 13240, 4188, 15140]⟩], ![⟨![3, 0, 0, 0, 0, 0]⟩, ⟨![11206, 7884, 7535, 2351, 14928, 3602]⟩, ⟨![13073, 10928, 9027, 12285, 8933, 5114]⟩]]
def t2P5_adj_M : Matrix (Fin 3) (Fin 3) (ModSerN 6) := ![![⟨![0, 3159, 14124, 9030, 13660, 9181]⟩, ⟨![0, 6594, 9390, 1104, 4307, 16377]⟩, ⟨![0, 4396, 11769, 2567, 14104, 2276]⟩], ![⟨![3113, 3113, 12099, 3719, 10390, 12583]⟩, ⟨![13280, 5403, 7497, 2380, 4984, 14929]⟩, ⟨![3251, 15173, 10628, 15981, 9229, 5563]⟩], ![⟨![3734, 5047, 9387, 623, 9514, 8551]⟩, ⟨![13694, 14039, 152, 16323, 4031, 6811]⟩, ⟨![3527, 8245, 11993, 5397, 14970, 9504]⟩]]
lemma t2P5_chow_M :
    ModSerN.divXPow 1 (quotMulMat t2P5_pwN (quotDeriv t2P5_pwN)).det * t2P5_invUM = 1 ∧ ∀ i, t2P5_invUM * ModSerN.divXPow 1 (quotAdj t2P5_pwN (quotDeriv t2P5_pwN) t2P5_qvN i) = t2P5_vaM i := by
  have hQM_M : quotMulMat t2P5_pwN (quotDeriv t2P5_pwN) = t2P5_qm_M := by
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> (apply modSerN_eq_of_coeff; decide +kernel)
  have hAdj_M : t2P5_qm_M.adjugate = t2P5_adj_M := by
    rw [Matrix.adjugate_fin_three]; apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> (apply modSerN_eq_of_coeff; decide +kernel)
  have hDet_M : t2P5_qm_M.det = (t2P5_qm_M * t2P5_adj_M) 0 0 := by
    rw [← hAdj_M, Matrix.mul_adjugate]; simp
  have hdivD_M : ModSerN.divXPow 1 t2P5_qm_M.det = (⟨![13815, 1641, 11590, 3013, 16527]⟩ : ModSerN 5) := by
    rw [hDet_M]; apply modSerN_eq_of_coeff; decide +kernel
  have hdivR_M : ∀ i : Fin 3, ModSerN.divXPow 1 (t2P5_adj_M.mulVec t2P5_qvN i) = (![⟨![13815, 28, 8662, 3436, 9124]⟩, ⟨![8976, 1451, 12107, 2772, 9470]⟩, ⟨![7831, 12364, 13857, 16438, 5831]⟩] : Fin 3 → ModSerN 5) i := fun i => by
    fin_cases i <;> (apply modSerN_eq_of_coeff; decide +kernel)
  exact ⟨by rw [hQM_M, hdivD_M]; apply modSerN_eq_of_coeff; decide +kernel, fun i => by unfold quotAdj; rw [hQM_M, hAdj_M, hdivR_M i]; fin_cases i <;> (apply modSerN_eq_of_coeff; decide +kernel)⟩
def t2P5_qm_Qfull : Matrix (Fin 3) (Fin 3) (TruncSerQ 3) := ![![⟨![((4 : ℚ) / 9), ((-247 : ℚ) / 243), ((-36292 : ℚ) / 19683)]⟩, ⟨![0, ((-28 : ℚ) / 27), ((-4156 : ℚ) / 2187)]⟩, ⟨![0, ((-112 : ℚ) / 243), ((-11416 : ℚ) / 19683)]⟩], ![⟨![((-8 : ℚ) / 3), ((124 : ℚ) / 81), ((18118 : ℚ) / 6561)]⟩, ⟨![((-8 : ℚ) / 9), ((494 : ℚ) / 243), ((72584 : ℚ) / 19683)]⟩, ⟨![((-16 : ℚ) / 27), ((160 : ℚ) / 243), ((7750 : ℚ) / 19683)]⟩], ![⟨![3, 0, 0]⟩, ⟨![((4 : ℚ) / 3), ((-62 : ℚ) / 81), ((-9059 : ℚ) / 6561)]⟩, ⟨![((8 : ℚ) / 9), ((-2 : ℚ) / 243), ((11644 : ℚ) / 19683)]⟩]]
def t2P5_adj_Qfull : Matrix (Fin 3) (Fin 3) (TruncSerQ 3) := ![![⟨![0, ((352 : ℚ) / 729), ((111964 : ℚ) / 59049)]⟩, ⟨![0, ((224 : ℚ) / 729), ((74408 : ℚ) / 59049)]⟩, ⟨![0, ((448 : ℚ) / 2187), ((153184 : ℚ) / 177147)]⟩], ![⟨![((16 : ℚ) / 27), ((16 : ℚ) / 27), ((2078 : ℚ) / 6561)]⟩, ⟨![((32 : ℚ) / 81), ((1040 : ℚ) / 2187), ((65954 : ℚ) / 177147)]⟩, ⟨![((64 : ℚ) / 243), ((2192 : ℚ) / 6561), ((128984 : ℚ) / 531441)]⟩], ![⟨![((-8 : ℚ) / 9), ((-490 : ℚ) / 243), ((-95872 : ℚ) / 19683)]⟩, ⟨![((-16 : ℚ) / 27), ((-344 : ℚ) / 243), ((-67058 : ℚ) / 19683)]⟩, ⟨![((-32 : ℚ) / 81), ((-2096 : ℚ) / 2187), ((-401846 : ℚ) / 177147)]⟩]]
lemma t2P5_chow_Qfull :
    ∀ i, TruncSerQ.divXPow 1 (quotMulMat t2P5_pwQ (quotDeriv t2P5_pwQ)).det * t2P5_vaQ i = TruncSerQ.divXPow 1 (quotAdj t2P5_pwQ (quotDeriv t2P5_pwQ) t2P5_qvQ i) := by
  have hQM_Qfull : quotMulMat t2P5_pwQ (quotDeriv t2P5_pwQ) = t2P5_qm_Qfull := by
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
  have hAdj_Qfull : t2P5_qm_Qfull.adjugate = t2P5_adj_Qfull := by
    rw [Matrix.adjugate_fin_three]; apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
  have hDet_Qfull : t2P5_qm_Qfull.det = (t2P5_qm_Qfull * t2P5_adj_Qfull) 0 0 := by
    rw [← hAdj_Qfull, Matrix.mul_adjugate]; simp
  have hdivD_Qfull : TruncSerQ.divXPow 1 t2P5_qm_Qfull.det = (⟨![((64 : ℚ) / 6561), ((29872 : ℚ) / 531441)]⟩ : TruncSerQ 2) := by
    rw [hDet_Qfull]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hdivR_Qfull : ∀ i : Fin 3, TruncSerQ.divXPow 1 (t2P5_adj_Qfull.mulVec t2P5_qvQ i) = (![⟨![((64 : ℚ) / 6561), ((22960 : ℚ) / 531441)]⟩, ⟨![((-64 : ℚ) / 2187), ((-22768 : ℚ) / 177147)]⟩, ⟨![((64 : ℚ) / 2187), ((24496 : ℚ) / 177147)]⟩] : Fin 3 → TruncSerQ 2) i := fun i => by
    fin_cases i <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
  intro i; unfold quotAdj; rw [hQM_Qfull, hAdj_Qfull, hdivD_Qfull, hdivR_Qfull i]; fin_cases i <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
theorem t2P5_cert :
    ∃ (vA : Fin 3 → PowerSeries ℤ_[7])
      (hM_det : PadicInt.toZMod (PowerSeries.constantCoeff (chowEvalMat 1 (t2PwPS .P5 1) vA (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t2P5_b s))).det) ≠ 0)
      (m0 : Fin 3 → ℤ_[7])
      (h0 : ∀ j, evalPS (7 * m0 j) (dvd_mul_right 7 (m0 j)) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff (chowMovingF 1 (t2PwPS .P5 1) vA (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t2P5_e0) (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t2P5_b s)) hM_det)) (t2P5_B3 j)) = 0)
      (h1 : ∀ j, PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS (m0 j) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff (chowMovingF 1 (t2PwPS .P5 1) vA (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t2P5_e0) (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t2P5_b s)) hM_det)) (t2P5_B3 j)))) ≠ 0),
      let fA := chowMovingF 1 (t2PwPS .P5 1) vA (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t2P5_e0) (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t2P5_b s)) hM_det
      (∀ e, toModSer5 (fA e) = t2P5_fA5 e) ∧
      (∀ j, PadicInt.toZModPow 4 (m0 j) = (t2P5_m4 j : ZMod (7 ^ 4))) ∧
      (∀ j, toModSer5 (henselRootPSFrom 3 fA (t2P5_B3 j) (m0 j) (h0 j) (h1 j)) = t2P5_s5 j) ∧
      (∀ e, toTruncSerQ7Hom 2 (fA e) = truncSerQToQ7 2 (t2P5_fAQ e)) ∧
      (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 PowerSeries.constantCoeff fA) = Stage2.mapV 3 (Rat.castHom ℚ_[7]) t2P5_fA0Q) ∧
      (∀ (m : ℤ_[7]), m ≠ 0 → ∀ (E : Stage2.Div ℚ_[7]) (hE : IsChowWDiv 3 E (t2DenW (diskParam .P5 m).1 (diskParam .P5 m).2.1 (diskParam .P5 m).2.2) (fun a b c => qcT2ChowW a b c (diskParam .P5 m).1 (diskParam .P5 m).2.1 (diskParam .P5 m).2.2)), (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA (diskSpec .P5).xPS (diskSpec .P5).yPS (diskSpec .P5).zPS) : ℚ_[7]) ≠ 0 → (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA 1 0 0) : ℚ_[7]) ≠ 0 → let mB : Fin 3 → ℤ_[7] := fun j => m0 j + m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSFromTilde 3 fA (t2P5_B3 j) (m0 j) (h0 j) (h1 j)); (∀ j : Fin 3, mod5To4 (PadicInt.toZModPow 5 (mB j)) = mod5To4 (henselM5 (t2P5_m4 j) (t2P5_s5 j) (PadicInt.toZModPow 5 m))) ∧ Disjoint (ptDiv0Q7 .P5 m).1.support (subD0Q7 3 E hE.deg).1.support ∧ h7LocQ7 (ptDiv0Q7 .P5 m) (subD0Q7 3 E hE.deg) = log7 (((evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA (diskSpec .P5).xPS (diskSpec .P5).yPS (diskSpec .P5).zPS) : ℚ_[7]) / (((diskParam .P5 m).1 : ℚ_[7]) + (diskParam .P5 m).2.1 + (diskParam .P5 m).2.2) ^ 3) / (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA 1 0 0) : ℚ_[7])) + (([2, 3].length : ℤ) - 3) * h7LocQ7 (ptDiv0Q7 .P5 m) baseOffsetQ7 + ([2, 3].map (fun l => h7LocQ7 (ptDiv0Q7 .P5 m) (rlineWDiv l))).sum - (([] : List (Disk11 × ℤ)).map (fun (bk : Disk11 × ℤ) => (bk.2 : ℤ_[7]) * h7LocQ7 (ptDiv0Q7 .P5 m) (baseAltQ7 bk.1))).sum - ∑ j : Fin 3, (h7LocQ7 (ptDiv0Q7 .P5 m) (baseAltQ7 (t2P5_B3 j)) + h7LocQ7 (ptDiv0Q7 .P5 m) ⟨tinyDiv [(t2P5_B3 j, mB j, 0)], degDiv_tinyDiv _⟩)) := by
  rcases t2P5_pwqv_mod with ⟨hPwN, hQvN⟩
  rcases t2P5_pwqv_q with ⟨hPwQ_full, hQvQ_full⟩
  have hPwQ_r : ∀ i, toTruncSerQ7Hom 1 (t2PwPS .P5 1 i) = truncSerQToQ7 1 (t2P5_pwQr i) := fun i => by
    rw [toTruncSerQ7_trunc (by decide : 1 ≤ 3) _ _ (hPwQ_full i)]; congr 1; fin_cases i <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
  have hQvQ_r : ∀ i, toTruncSerQ7Hom 1 (t2QvPS .P5 1 i) = truncSerQToQ7 1 (t2P5_qvQr i) := fun i => by
    rw [toTruncSerQ7_trunc (by decide : 1 ≤ 3) _ _ (hQvQ_full i)]; congr 1; fin_cases i <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
  rcases certify_chowVA_pos (by omega : 0 < 5) (t2PwPS .P5 1) (t2QvPS .P5 1) t2P5_pwQr t2P5_qvQr hPwQ_r hQvQ_r t2P5_chow_Qr.1 t2P5_chow_Qr.2 t2P5_pwN t2P5_qvN hPwN hQvN t2P5_invUM t2P5_vaM t2P5_chow_M.1 t2P5_chow_M.2 with ⟨hD_lt, hD_u, hR_lt, hVAM, hVA_pos⟩
  let vA := chowVA 1 (t2PwPS .P5 1) (t2QvPS .P5 1) hD_lt hD_u hR_lt
  have hPw5 : ∀ i, toModSer5 (t2PwPS .P5 1 i) = t2P5_pw5 i := fun i => (toModSer5_of_toModSerN (by omega) (hPwN i)).trans (by fin_cases i <;> decide +kernel)
  have hVA5 : ∀ i, toModSer5 (vA i) = t2P5_va5 i := fun i => (toModSer5_of_toModSerN (by omega) (hVAM i)).trans (by fin_cases i <;> decide +kernel)
  rcases moving_chow_cubic_cert_occ (by omega) (by omega) .P5 1 (t2PwPS .P5 1) vA t2P5_pw5 t2P5_va5 hPw5 hVA5
    (fun m hm => ⟨(hVA_pos m hm).1, fun _ _ => trivial⟩) (t2QvPS .P5 1) (fun m hm => (hVA_pos m hm).2) [2, 3] ([] : List (Disk11 × ℤ)) t2P5_B3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    t2P5_e0 t2P5_b t2P5_he0_R t2P5_hb_R t2P5_M5 t2P5_rhs5 t2P5_beta5 t2P5_fA5
    (by dsimp only; intro i j; fin_cases i <;> fin_cases j <;> decide +kernel) (by dsimp only; intro i; fin_cases i <;> decide +kernel)
    (mod5To7_det_ne_zero_of_inv t2P5_M5 t2P5_invM7 (by intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by funext i; fin_cases i <;> decide +kernel) (by intro e; revert e; decide +kernel)
    ⟨⟨(3, 0, 0), by decide⟩, by decide⟩
    t2P5_m4 t2P5_s5 (by decide) (by intro j; fin_cases j <;> decide +kernel) (by intro j; fin_cases j <;> decide +kernel)
    (by intro j; fin_cases j <;> decide +kernel) (by intro j; fin_cases j <;> decide +kernel)
    (fun j m' => notMem_R_eff_pt [2, 3] ([] : List (Disk11 × ℤ)) (t2P5_B3 j) m' (by fin_cases j <;> decide)) with
    ⟨hM_det, m0, h0, h1, hfA5, hm4, hs5, hall⟩
  have hVAQ : ∀ i, toTruncSerQ7Hom 2 (vA i) = truncSerQToQ7 2 (t2P5_vaQ i) :=
    toTruncSerQ7_chowVA (t2PwPS .P5 1) (t2QvPS .P5 1) _ hD_u _ t2P5_pwQ t2P5_qvQ hPwQ_full hQvQ_full t2P5_vaQ t2P5_chow_Qfull
  have hPwQK : ∀ i, toTruncSerQ7Hom 2 (t2PwPS .P5 1 i) = truncSerQToQ7 2 (t2P5_pwQK i) := fun i => by
    rw [toTruncSerQ7_trunc (by decide : 2 ≤ 3) _ _ (hPwQ_full i)]; exact congrArg (truncSerQToQ7 2) (by fin_cases i <;> (apply truncSerQ_eq_of_coeff; decide +kernel))
  have hfAQ := toTruncSerQ7_chowMovingF 1 (t2PwPS .P5 1) vA t2P5_e0 t2P5_b hM_det t2P5_pwQK t2P5_vaQ hPwQK hVAQ t2P5_MQ t2P5_rhsQ t2P5_betaQ t2P5_fAQ
    (by dsimp only; intro i j; rw [evalV3_quot_eq_of_mon_R _ _ _ _ _ t2P5Q_mon t2P5Q_hmon]; fin_cases i <;> fin_cases j <;> (simp only [Stage2.mapV, eq_intCast, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel)) (by dsimp only; intro i; rw [evalV3_quot_eq_of_mon_R _ _ _ _ _ t2P5Q_mon t2P5Q_hmon]; fin_cases i <;> (simp only [Stage2.mapV, eq_intCast, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel)) (by funext i; fin_cases i <;> (apply truncSerQ_eq_of_coeff; decide +kernel)) (by intro e; apply truncSerQ_eq_of_coeff; intro j; simp only [truncSerQ_intCast]; clear * - e j; revert e j; decide +kernel)
  have hfA0_rat : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 PowerSeries.constantCoeff (chowMovingF 1 (t2PwPS .P5 1) vA (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t2P5_e0) (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t2P5_b s)) hM_det)) = Stage2.mapV 3 (Rat.castHom ℚ_[7]) t2P5_fA0Q := by
    funext e; have h := congrArg (fun s : TruncSerQ7 2 => s.coeff ⟨0, by decide⟩) (hfAQ e)
    change ((PowerSeries.coeff 0 _ : ℤ_[7]) : ℚ_[7]) = ((t2P5_fAQ e).coeff ⟨0, by decide⟩ : ℚ_[7]) at h
    change ((PowerSeries.constantCoeff _ : ℤ_[7]) : ℚ_[7]) = (t2P5_fA0Q e : ℚ_[7])
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, h]; congr 1; clear * - e; revert e; decide +kernel
  exact ⟨vA, hM_det, m0, h0, h1, hfA5, hm4, hs5, hfAQ, hfA0_rat, (fun m hm E hE hfQ hfP0 => let h := hall m hm E _ _ hE (t2_chow_poly_spec .P5 1 m) (t2P5_disj m hm E hE).1 (t2P5_disj m hm E hE).2 hfQ hfP0; ⟨h.2.1, h.2.2.1, h.2.2.2⟩)⟩
/-! ### Moving Cubic `t3P5` (`T3` on `P5`, `r=2, M=5, lam=0, rlines=[1], fix=[('P2', 1), ('P3', 1)], B3=['V0', 'V1', 'V3']`) -/
def t3P5_e0 : Stage2.V 3 ℤ := mkV3 1 (-1) (-4) 0 3 3 0 0 0 0
def t3P5_b : Fin 4 → Stage2.V 3 ℤ := ![
  mkV3 2 (-5) (-2) (-24) 24 0 27 0 0 0,
  mkV3 0 1 0 (-1) (-3) 0 0 3 0 0,
  mkV3 0 0 0 0 (-1) 0 0 0 3 0,
  mkV3 4 (-4) (-13) 0 12 0 0 0 0 9]
def t3P5_invDN : ModSerN 7 := ⟨![9507, 15641, 3903, 3787, 2773, 7899, 712]⟩
def t3P5_gN : Fin 15 → ModSerN 7 := ![⟨![1, 0, 0, 0, 0, 0, 0]⟩, ⟨![16787, 3124, 1551, 8565, 1034, 12686, 11684]⟩, ⟨![96, 5218, 11299, 12639, 2779, 7084, 4301]⟩, ⟨![40, 5872, 12331, 987, 10643, 2528, 4640]⟩, ⟨![4, 3948, 7208, 2017, 14549, 4296, 10174]⟩, ⟨![8, 8485, 782, 6003, 8999, 9709, 8276]⟩, ⟨![16723, 1677, 14379, 14580, 3444, 3257, 1705]⟩, ⟨![24, 12584, 3559, 12731, 8866, 4564, 15715]⟩, ⟨![8, 13503, 13801, 239, 7446, 13290, 14367]⟩, ⟨![18, 15257, 1430, 2458, 2340, 9486, 5064]⟩, ⟨![16771, 3885, 6371, 6822, 8250, 14440, 107]⟩, ⟨![0, 20, 29, 7742, 8275, 6083, 11870]⟩, ⟨![8, 487, 13049, 1927, 12696, 7777, 1113]⟩, ⟨![16803, 16617, 3820, 12382, 2593, 11346, 4754]⟩, ⟨![1, 12663, 9952, 4173, 15596, 14770, 14583]⟩]
def t3P5_pwN : Fin 4 → ModSerN 7 := ![⟨![1, 12663, 9952, 4173, 15596, 14770, 14583]⟩, ⟨![16799, 16320, 3758, 14880, 4111, 9030, 15694]⟩, ⟨![18, 15257, 1430, 2458, 2340, 9486, 5064]⟩, ⟨![16799, 8322, 16025, 10804, 7808, 7098, 8531]⟩]
def t3P5_qvN : Fin 4 → ModSerN 7 := ![⟨![4, 190, 12987, 4425, 14214, 5461, 12053]⟩, ⟨![16771, 3885, 6371, 6822, 8250, 14440, 107]⟩, ⟨![84, 15130, 2428, 2227, 13363, 13550, 15102]⟩, ⟨![16787, 3124, 1551, 8565, 1034, 12686, 11684]⟩]
def t3P5_invUM : ModSerN 5 := ⟨![16174, 13925, 3287, 15667, 13378]⟩
def t3P5_vaM : Fin 4 → ModSerN 5 := ![⟨![14660, 14572, 13440, 1482, 7171]⟩, ⟨![2592, 7374, 3947, 7139, 13743]⟩, ⟨![5033, 11137, 12409, 81, 2854]⟩, ⟨![10810, 16035, 6870, 4277, 5870]⟩]
def t3P5_pw5 : Fin 4 → ModSer5 := ![⟨1, 12663, 9952, 4173, 15596⟩, ⟨16799, 16320, 3758, 14880, 4111⟩, ⟨18, 15257, 1430, 2458, 2340⟩, ⟨16799, 8322, 16025, 10804, 7808⟩]
def t3P5_va5 : Fin 4 → ModSer5 := ![⟨14660, 14572, 13440, 1482, 7171⟩, ⟨2592, 7374, 3947, 7139, 13743⟩, ⟨5033, 11137, 12409, 81, 2854⟩, ⟨10810, 16035, 6870, 4277, 5870⟩]
def t3P5_M5 : Matrix (Fin 4) (Fin 4) ModSer5 := ![![⟨4002, 5581, 14343, 13663, 404⟩, ⟨12512, 9548, 10734, 8723, 8577⟩, ⟨12289, 7617, 10771, 4954, 12771⟩, ⟨16597, 6252, 8343, 6218, 6163⟩], ![⟨11362, 13006, 9657, 8605, 7656⟩, ⟨5189, 12581, 2806, 11607, 2359⟩, ⟨829, 4222, 6751, 7808, 6689⟩, ⟨12337, 3715, 9901, 4137, 4765⟩], ![⟨12211, 13063, 7969, 344, 1543⟩, ⟨10052, 9307, 4366, 15217, 12766⟩, ⟨14025, 4304, 10722, 10291, 1089⟩, ⟨4249, 10363, 10347, 2212, 11759⟩], ![⟨10418, 8380, 11710, 2933, 1333⟩, ⟨4827, 5587, 10898, 11564, 3266⟩, ⟨16401, 12484, 10763, 5007, 5080⟩, ⟨11399, 15591, 15290, 7097, 4993⟩]]
def t3P5_invM7 : Matrix (Fin 4) (Fin 4) (ZMod 7) := ![![3, 1, 5, 6], ![3, 4, 1, 3], ![3, 1, 0, 6], ![1, 1, 0, 4]]
def t3P5_rhs5 : Fin 4 → ModSer5 := ![⟨14815, 6515, 5786, 7478, 10384⟩, ⟨11045, 4656, 14611, 6032, 5379⟩, ⟨2529, 16554, 4456, 11644, 9200⟩, ⟨2995, 7702, 8801, 15680, 8905⟩]
def t3P5_beta5 : Fin 4 → ModSer5 := ![⟨7628, 6211, 4017, 16320, 12914⟩, ⟨11785, 5240, 8141, 15840, 13012⟩, ⟨10369, 10068, 5372, 6186, 4467⟩, ⟨11562, 16585, 15610, 2277, 3226⟩]
def t3P5_fA5 : Stage2.V 3 ModSer5 := mkV3 ⟨11084, 11534, 3246, 8134, 5118⟩ ⟨11431, 8687, 9651, 9167, 2766⟩ ⟨2504, 7271, 7527, 4987, 16269⟩ ⟨6827, 13766, 13100, 12655, 13192⟩ ⟨7183, 2963, 1828, 12351, 2619⟩ ⟨3, 0, 0, 0, 0⟩ ⟨4272, 16434, 7617, 3658, 12538⟩ ⟨1741, 15720, 7616, 13906, 5422⟩ ⟨14300, 13397, 16116, 1751, 13401⟩ ⟨3216, 14809, 6034, 3686, 12227⟩
def t3P5_B3 : Fin 3 → Disk11 := ![.V0, .V1, .V3]
def t3P5_m4 : Fin 3 → ℕ := ![2014, 2125, 185]
def t3P5_s5 : Fin 3 → ModSer5 := ![⟨0, 15094, 3374, 10084, 11702⟩, ⟨0, 2259, 16495, 3145, 12752⟩, ⟨0, 5765, 4746, 12681, 13575⟩]
def t3P5_mon (m : Stage2.ReducedMon 3) : Fin 4 → ModSer5 :=
  match m.1.1, m.1.2.1, m.1.2.2 with
  | 3, 0, 0 => ![⟨5701, 2844, 12586, 6568, 9945⟩, ⟨77, 12213, 7111, 9012, 8651⟩, ⟨15019, 4840, 15585, 5850, 16066⟩, ⟨6082, 14426, 12223, 5186, 11051⟩]
  | 2, 1, 0 => ![⟨13105, 5343, 1298, 9285, 3898⟩, ⟨5628, 3173, 734, 2134, 8597⟩, ⟨16211, 10239, 14969, 4496, 6308⟩, ⟨7631, 8434, 3991, 1544, 8389⟩]
  | 2, 0, 1 => ![⟨7627, 12408, 11693, 10867, 7868⟩, ⟨9914, 9989, 5015, 10374, 10036⟩, ⟨14013, 16115, 10780, 5685, 877⟩, ⟨6796, 1708, 7728, 9406, 951⟩]
  | 1, 2, 0 => ![⟨7478, 15288, 8216, 16261, 14657⟩, ⟨1407, 3322, 14247, 8158, 1438⟩, ⟨16658, 8187, 1408, 10672, 10734⟩, ⟨14514, 13764, 109, 1529, 3321⟩]
  | 1, 1, 1 => ![⟨7034, 6226, 2707, 12120, 1307⟩, ⟨9475, 14844, 8325, 2772, 162⟩, ⟨7855, 11804, 1657, 15811, 11547⟩, ⟨3991, 16211, 8757, 5826, 2882⟩]
  | 1, 0, 2 => ![⟨665, 3377, 1590, 11987, 9309⟩, ⟨13117, 5114, 13775, 12359, 5806⟩, ⟨4781, 362, 16628, 15448, 110⟩, ⟨15793, 3911, 7074, 5877, 5735⟩]
  | 0, 3, 0 => ![⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0⟩]
  | 0, 2, 1 => ![⟨9329, 1519, 8591, 546, 2150⟩, ⟨15400, 13485, 2560, 8649, 15369⟩, ⟨150, 8620, 15399, 6135, 6073⟩, ⟨2292, 3043, 16698, 15278, 13486⟩]
  | 0, 1, 2 => ![⟨6441, 15819, 10095, 89, 10295⟩, ⟨9037, 753, 16230, 9129, 7886⟩, ⟨1691, 16574, 15331, 14303, 4212⟩, ⟨1195, 9565, 12109, 3611, 2654⟩]
  | 0, 0, 3 => ![⟨3038, 222, 14793, 8905, 5752⟩, ⟨14862, 9706, 3747, 6824, 11051⟩, ⟨12637, 12957, 3033, 14786, 14587⟩, ⟨10185, 2331, 10599, 16193, 2505⟩]
  | _, _, _ => 0
lemma t3P5_hmon_0 (m : Stage2.ReducedMon 3) :
    let xQ : Fin 4 → ModSer5 := quotOne - quotW + ((0 - 1 : ℤ) : ModSer5) • t3P5_va5
    let yQ : Fin 4 → ModSer5 := quotW - ((0 : ℤ) : ModSer5) • t3P5_va5
    quotMul t3P5_pw5 (quotMul t3P5_pw5 (quotPow t3P5_pw5 xQ m.1.1) (quotPow t3P5_pw5 yQ m.1.2.1))
      (quotPow t3P5_pw5 t3P5_va5 m.1.2.2) 0 = t3P5_mon m 0 := by
  dsimp only; revert m; decide +kernel
lemma t3P5_hmon_1 (m : Stage2.ReducedMon 3) :
    let xQ : Fin 4 → ModSer5 := quotOne - quotW + ((0 - 1 : ℤ) : ModSer5) • t3P5_va5
    let yQ : Fin 4 → ModSer5 := quotW - ((0 : ℤ) : ModSer5) • t3P5_va5
    quotMul t3P5_pw5 (quotMul t3P5_pw5 (quotPow t3P5_pw5 xQ m.1.1) (quotPow t3P5_pw5 yQ m.1.2.1))
      (quotPow t3P5_pw5 t3P5_va5 m.1.2.2) 1 = t3P5_mon m 1 := by
  dsimp only; revert m; decide +kernel
lemma t3P5_hmon_2 (m : Stage2.ReducedMon 3) :
    let xQ : Fin 4 → ModSer5 := quotOne - quotW + ((0 - 1 : ℤ) : ModSer5) • t3P5_va5
    let yQ : Fin 4 → ModSer5 := quotW - ((0 : ℤ) : ModSer5) • t3P5_va5
    quotMul t3P5_pw5 (quotMul t3P5_pw5 (quotPow t3P5_pw5 xQ m.1.1) (quotPow t3P5_pw5 yQ m.1.2.1))
      (quotPow t3P5_pw5 t3P5_va5 m.1.2.2) 2 = t3P5_mon m 2 := by
  dsimp only; revert m; decide +kernel
lemma t3P5_hmon_3 (m : Stage2.ReducedMon 3) :
    let xQ : Fin 4 → ModSer5 := quotOne - quotW + ((0 - 1 : ℤ) : ModSer5) • t3P5_va5
    let yQ : Fin 4 → ModSer5 := quotW - ((0 : ℤ) : ModSer5) • t3P5_va5
    quotMul t3P5_pw5 (quotMul t3P5_pw5 (quotPow t3P5_pw5 xQ m.1.1) (quotPow t3P5_pw5 yQ m.1.2.1))
      (quotPow t3P5_pw5 t3P5_va5 m.1.2.2) 3 = t3P5_mon m 3 := by
  dsimp only; revert m; decide +kernel
lemma t3P5_hmon (m : Stage2.ReducedMon 3) (i : Fin 4) :
    let xQ : Fin 4 → ModSer5 := quotOne - quotW + ((0 - 1 : ℤ) : ModSer5) • t3P5_va5
    let yQ : Fin 4 → ModSer5 := quotW - ((0 : ℤ) : ModSer5) • t3P5_va5
    quotMul t3P5_pw5 (quotMul t3P5_pw5 (quotPow t3P5_pw5 xQ m.1.1) (quotPow t3P5_pw5 yQ m.1.2.1))
      (quotPow t3P5_pw5 t3P5_va5 m.1.2.2) i = t3P5_mon m i := by
  fin_cases i
  · exact t3P5_hmon_0 m
  · exact t3P5_hmon_1 m
  · exact t3P5_hmon_2 m
  · exact t3P5_hmon_3 m
def t3P5_gQ : Fin 15 → TruncSerQ 3 := ![⟨![1, 0, 0]⟩, ⟨![(-20 : ℚ), ((26179 : ℚ) / 3), ((-876730016 : ℚ) / 243)]⟩, ⟨![96, ((-118802 : ℚ) / 3), ((3978609577 : ℚ) / 243)]⟩, ⟨![40, ((-49612 : ℚ) / 3), ((1661477579 : ℚ) / 243)]⟩, ⟨![4, ((-4963 : ℚ) / 3), ((166208039 : ℚ) / 243)]⟩, ⟨![8, ((-8159 : ℚ) / 3), ((273236548 : ℚ) / 243)]⟩, ⟨![(-84 : ℚ), 35291, ((-1181880031 : ℚ) / 81)]⟩, ⟨![24, ((-29476 : ℚ) / 3), ((987133211 : ℚ) / 243)]⟩, ⟨![8, (-3304 : ℚ), ((110649100 : ℚ) / 81)]⟩, ⟨![18, ((-21457 : ℚ) / 3), ((718577828 : ℚ) / 243)]⟩, ⟨![(-36 : ℚ), ((45269 : ℚ) / 3), ((-1516039912 : ℚ) / 243)]⟩, ⟨![0, 20, ((-669931 : ℚ) / 81)]⟩, ⟨![8, ((-29231 : ℚ) / 9), ((978923674 : ℚ) / 729)]⟩, ⟨![(-4 : ℚ), ((15097 : ℚ) / 9), ((-505593356 : ℚ) / 729)]⟩, ⟨![1, ((-3682 : ℚ) / 9), ((123307343 : ℚ) / 729)]⟩]
def t3P5_pwQ : Fin 4 → TruncSerQ 3 := ![⟨![1, ((-3682 : ℚ) / 9), ((123307343 : ℚ) / 729)]⟩, ⟨![(-8 : ℚ), ((29231 : ℚ) / 9), ((-978923674 : ℚ) / 729)]⟩, ⟨![18, ((-21457 : ℚ) / 3), ((718577828 : ℚ) / 243)]⟩, ⟨![(-8 : ℚ), ((8159 : ℚ) / 3), ((-273236548 : ℚ) / 243)]⟩]
def t3P5_qvQ : Fin 4 → TruncSerQ 3 := ![⟨![4, ((-15097 : ℚ) / 9), ((505593356 : ℚ) / 729)]⟩, ⟨![(-36 : ℚ), ((45269 : ℚ) / 3), ((-1516039912 : ℚ) / 243)]⟩, ⟨![84, (-35291 : ℚ), ((1181880031 : ℚ) / 81)]⟩, ⟨![(-20 : ℚ), ((26179 : ℚ) / 3), ((-876730016 : ℚ) / 243)]⟩]
def t3P5_vaQ : Fin 4 → TruncSerQ 1 := ![⟨![((34 : ℚ) / 227)]⟩, ⟨![((139 : ℚ) / 227)]⟩, ⟨![((-385 : ℚ) / 227)]⟩, ⟨![((48 : ℚ) / 227)]⟩]
def t3P5_pwQK : Fin 4 → TruncSerQ 1 := ![⟨![1]⟩, ⟨![(-8 : ℚ)]⟩, ⟨![18]⟩, ⟨![(-8 : ℚ)]⟩]
def t3P5_MQ : Matrix (Fin 4) (Fin 4) (TruncSerQ 1) := ![![⟨![((876 : ℚ) / 227)]⟩, ⟨![((-159 : ℚ) / 227)]⟩, ⟨![((-359 : ℚ) / 227)]⟩, ⟨![((2751 : ℚ) / 227)]⟩], ![⟨![((-9104 : ℚ) / 227)]⟩, ⟨![((1413 : ℚ) / 227)]⟩, ⟨![((3306 : ℚ) / 227)]⟩, ⟨![((-23077 : ℚ) / 227)]⟩], ![⟨![((32356 : ℚ) / 227)]⟩, ⟨![((-3948 : ℚ) / 227)]⟩, ⟨![((-9655 : ℚ) / 227)]⟩, ⟨![((56945 : ℚ) / 227)]⟩], ![⟨![((-38515 : ℚ) / 227)]⟩, ⟨![((3274 : ℚ) / 227)]⟩, ⟨![((8680 : ℚ) / 227)]⟩, ⟨![((-34319 : ℚ) / 227)]⟩]]
def t3P5_rhsQ : Fin 4 → TruncSerQ 1 := ![⟨![((1605 : ℚ) / 227)]⟩, ⟨![((-13835 : ℚ) / 227)]⟩, ⟨![((36259 : ℚ) / 227)]⟩, ⟨![((-26029 : ℚ) / 227)]⟩]
def t3P5_betaQ : Fin 4 → TruncSerQ 1 := ![⟨![((-100 : ℚ) / 141)]⟩, ⟨![((-736 : ℚ) / 47)]⟩, ⟨![((-60 : ℚ) / 47)]⟩, ⟨![((-37 : ℚ) / 141)]⟩]
def t3P5_fAQ : Stage2.V 3 (TruncSerQ 1) := mkV3 ⟨![((-69 : ℚ) / 47)]⟩ ⟨![((-567 : ℚ) / 47)]⟩ ⟨![((39 : ℚ) / 47)]⟩ ⟨![((1536 : ℚ) / 47)]⟩ ⟨![((1461 : ℚ) / 47)]⟩ ⟨![3]⟩ ⟨![((-900 : ℚ) / 47)]⟩ ⟨![((-2208 : ℚ) / 47)]⟩ ⟨![((-180 : ℚ) / 47)]⟩ ⟨![((-111 : ℚ) / 47)]⟩
def t3P5Q_mon (m : Stage2.ReducedMon 3) : Fin 4 → TruncSerQ 1 :=
  match m.1.1, m.1.2.1, m.1.2.2 with
  | 3, 0, 0 => ![⟨![((-12 : ℚ) / 227)]⟩, ⟨![((672 : ℚ) / 227)]⟩, ⟨![((-2508 : ℚ) / 227)]⟩, ⟨![((2440 : ℚ) / 227)]⟩]
  | 2, 1, 0 => ![⟨![((-4 : ℚ) / 227)]⟩, ⟨![((224 : ℚ) / 227)]⟩, ⟨![((-836 : ℚ) / 227)]⟩, ⟨![((1116 : ℚ) / 227)]⟩]
  | 2, 0, 1 => ![⟨![((208 : ℚ) / 227)]⟩, ⟨![((-1660 : ℚ) / 227)]⟩, ⟨![((4428 : ℚ) / 227)]⟩, ⟨![((-3552 : ℚ) / 227)]⟩]
  | 1, 2, 0 => ![⟨![((-1 : ℚ) / 227)]⟩, ⟨![((56 : ℚ) / 227)]⟩, ⟨![((-209 : ℚ) / 227)]⟩, ⟨![((506 : ℚ) / 227)]⟩]
  | 1, 1, 1 => ![⟨![((53 : ℚ) / 227)]⟩, ⟨![((-471 : ℚ) / 227)]⟩, ⟨![((1543 : ℚ) / 227)]⟩, ⟨![((-1621 : ℚ) / 227)]⟩]
  | 1, 0, 2 => ![⟨![((-308 : ℚ) / 227)]⟩, ⟨![((2720 : ℚ) / 227)]⟩, ⟨![((-7168 : ℚ) / 227)]⟩, ⟨![((5120 : ℚ) / 227)]⟩]
  | 0, 3, 0 => ![⟨![0]⟩, ⟨![0]⟩, ⟨![0]⟩, ⟨![1]⟩]
  | 0, 2, 1 => ![⟨![((1 : ℚ) / 227)]⟩, ⟨![((-56 : ℚ) / 227)]⟩, ⟨![((436 : ℚ) / 227)]⟩, ⟨![((-733 : ℚ) / 227)]⟩]
  | 0, 1, 2 => ![⟨![((-102 : ℚ) / 227)]⟩, ⟨![((945 : ℚ) / 227)]⟩, ⟨![((-2704 : ℚ) / 227)]⟩, ⟨![((2353 : ℚ) / 227)]⟩]
  | 0, 0, 3 => ![⟨![((539 : ℚ) / 227)]⟩, ⟨![((-4533 : ℚ) / 227)]⟩, ⟨![((11409 : ℚ) / 227)]⟩, ⟨![((-7371 : ℚ) / 227)]⟩]
  | _, _, _ => 0
def t3P5Q_x1 : Fin 4 → TruncSerQ 1 := ![⟨![((193 : ℚ) / 227)]⟩, ⟨![((-366 : ℚ) / 227)]⟩, ⟨![((385 : ℚ) / 227)]⟩, ⟨![((-48 : ℚ) / 227)]⟩]
def t3P5Q_y1 : Fin 4 → TruncSerQ 1 := ![⟨![0]⟩, ⟨![1]⟩, ⟨![0]⟩, ⟨![0]⟩]
def t3P5Q_x2 : Fin 4 → TruncSerQ 1 := ![⟨![((192 : ℚ) / 227)]⟩, ⟨![((-764 : ℚ) / 227)]⟩, ⟨![((1084 : ℚ) / 227)]⟩, ⟨![((4 : ℚ) / 227)]⟩]
def t3P5Q_x3 : Fin 4 → TruncSerQ 1 := ![⟨![((-12 : ℚ) / 227)]⟩, ⟨![((672 : ℚ) / 227)]⟩, ⟨![((-2508 : ℚ) / 227)]⟩, ⟨![((2440 : ℚ) / 227)]⟩]
def t3P5Q_y2 : Fin 4 → TruncSerQ 1 := ![⟨![0]⟩, ⟨![0]⟩, ⟨![1]⟩, ⟨![0]⟩]
def t3P5Q_y3 : Fin 4 → TruncSerQ 1 := ![⟨![0]⟩, ⟨![0]⟩, ⟨![0]⟩, ⟨![1]⟩]
def t3P5Q_z2 : Fin 4 → TruncSerQ 1 := ![⟨![((129 : ℚ) / 227)]⟩, ⟨![((-868 : ℚ) / 227)]⟩, ⟨![((1537 : ℚ) / 227)]⟩, ⟨![((102 : ℚ) / 227)]⟩]
def t3P5Q_z3 : Fin 4 → TruncSerQ 1 := ![⟨![((539 : ℚ) / 227)]⟩, ⟨![((-4533 : ℚ) / 227)]⟩, ⟨![((11409 : ℚ) / 227)]⟩, ⟨![((-7371 : ℚ) / 227)]⟩]
def t3P5Q_xy : Fin 4 → TruncSerQ 1 := ![⟨![((48 : ℚ) / 227)]⟩, ⟨![((-191 : ℚ) / 227)]⟩, ⟨![((498 : ℚ) / 227)]⟩, ⟨![((1 : ℚ) / 227)]⟩]
lemma t3P5Q_pows :
    (quotOne - quotW + ((0 - 1 : ℤ) : TruncSerQ 1) • t3P5_vaQ) = t3P5Q_x1 ∧
    (quotW - ((0 : ℤ) : TruncSerQ 1) • t3P5_vaQ) = t3P5Q_y1 ∧
    quotPow t3P5_pwQK t3P5Q_x1 2 = t3P5Q_x2 ∧ quotPow t3P5_pwQK t3P5Q_x1 3 = t3P5Q_x3 ∧
    quotPow t3P5_pwQK t3P5Q_y1 2 = t3P5Q_y2 ∧ quotPow t3P5_pwQK t3P5Q_y1 3 = t3P5Q_y3 ∧
    quotPow t3P5_pwQK t3P5_vaQ 2 = t3P5Q_z2 ∧ quotPow t3P5_pwQK t3P5_vaQ 3 = t3P5Q_z3 ∧
    quotMul t3P5_pwQK t3P5Q_x1 t3P5Q_y1 = t3P5Q_xy := by
  have hx2 : quotPow t3P5_pwQK t3P5Q_x1 2 = t3P5Q_x2 := by rw [quotPow_two_occ]; funext k; fin_cases k <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
  have hy2 : quotPow t3P5_pwQK t3P5Q_y1 2 = t3P5Q_y2 := by rw [quotPow_two_occ]; funext k; fin_cases k <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
  have hz2 : quotPow t3P5_pwQK t3P5_vaQ 2 = t3P5Q_z2 := by rw [quotPow_two_occ]; funext k; fin_cases k <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
  refine ⟨by funext k; fin_cases k <;> (simp only [truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel),
    by funext k; fin_cases k <;> (simp only [truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel), hx2,
    by rw [quotPow_three_occ, hx2]; funext k; fin_cases k <;> (apply truncSerQ_eq_of_coeff; decide +kernel), hy2,
    by rw [quotPow_three_occ, hy2]; funext k; fin_cases k <;> (apply truncSerQ_eq_of_coeff; decide +kernel), hz2,
    by rw [quotPow_three_occ, hz2]; funext k; fin_cases k <;> (apply truncSerQ_eq_of_coeff; decide +kernel),
    by funext k; fin_cases k <;> (apply truncSerQ_eq_of_coeff; decide +kernel)⟩
lemma t3P5Q_hmon_a (i : Fin 4) :
    quotMul t3P5_pwQK t3P5Q_x2 t3P5Q_y1 i = t3P5Q_mon ⟨(2, 1, 0), by decide⟩ i ∧
    quotMul t3P5_pwQK t3P5Q_x2 t3P5_vaQ i = t3P5Q_mon ⟨(2, 0, 1), by decide⟩ i ∧
    quotMul t3P5_pwQK t3P5Q_x1 t3P5Q_y2 i = t3P5Q_mon ⟨(1, 2, 0), by decide⟩ i ∧
    quotMul t3P5_pwQK t3P5Q_xy t3P5_vaQ i = t3P5Q_mon ⟨(1, 1, 1), by decide⟩ i := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (fin_cases i <;> (apply truncSerQ_eq_of_coeff; decide +kernel))
lemma t3P5Q_hmon_b (i : Fin 4) :
    quotMul t3P5_pwQK t3P5Q_x1 t3P5Q_z2 i = t3P5Q_mon ⟨(1, 0, 2), by decide⟩ i ∧
    quotMul t3P5_pwQK t3P5Q_y2 t3P5_vaQ i = t3P5Q_mon ⟨(0, 2, 1), by decide⟩ i ∧
    quotMul t3P5_pwQK t3P5Q_y1 t3P5Q_z2 i = t3P5Q_mon ⟨(0, 1, 2), by decide⟩ i := by
  refine ⟨?_, ?_, ?_⟩ <;> (fin_cases i <;> (apply truncSerQ_eq_of_coeff; decide +kernel))
lemma t3P5Q_hmon (m : Stage2.ReducedMon 3) (i : Fin 4) :
    let xQ : Fin 4 → TruncSerQ 1 := quotOne - quotW + ((0 - 1 : ℤ) : TruncSerQ 1) • t3P5_vaQ
    let yQ : Fin 4 → TruncSerQ 1 := quotW - ((0 : ℤ) : TruncSerQ 1) • t3P5_vaQ
    quotMul t3P5_pwQK (quotMul t3P5_pwQK (quotPow t3P5_pwQK xQ m.1.1) (quotPow t3P5_pwQK yQ m.1.2.1))
      (quotPow t3P5_pwQK t3P5_vaQ m.1.2.2) i = t3P5Q_mon m i := by
  dsimp only
  rcases t3P5Q_pows with ⟨hxQ, hyQ, hx2, hx3, hy2, hy3, hz2, hz3, hxy⟩
  rw [hxQ, hyQ]
  rcases m with ⟨⟨a, b, c⟩, hm⟩
  rcases reducedMon3_cases ⟨(a, b, c), hm⟩ with h | h | h | h | h | h | h | h | h | h <;>
    (injection h with ha hb; injection hb with hb hc; subst ha; subst hb; subst hc)
  · simp only [hx3, quotPow_zero_occ, quotMul_quotOne]; rfl
  · simp only [hx2, quotPow_one_occ, quotPow_zero_occ, quotMul_quotOne]; exact (t3P5Q_hmon_a i).1
  · simp only [hx2, quotPow_zero_occ, quotMul_quotOne, quotPow_one_occ]; exact (t3P5Q_hmon_a i).2.1
  · simp only [quotPow_one_occ, hy2, quotPow_zero_occ, quotMul_quotOne]; exact (t3P5Q_hmon_a i).2.2.1
  · simp only [quotPow_one_occ, hxy]; exact (t3P5Q_hmon_a i).2.2.2
  · simp only [quotPow_one_occ, quotPow_zero_occ, quotMul_quotOne, hz2]; exact (t3P5Q_hmon_b i).1
  · simp only [quotPow_zero_occ, hy3, quotOne_quotMul (by omega : 0 < 4), quotMul_quotOne]; rfl
  · simp only [quotPow_zero_occ, hy2, quotOne_quotMul (by omega : 0 < 4), quotPow_one_occ]; exact (t3P5Q_hmon_b i).2.1
  · simp only [quotPow_zero_occ, quotPow_one_occ, quotOne_quotMul (by omega : 0 < 4), hz2]; exact (t3P5Q_hmon_b i).2.2
  · simp only [quotPow_zero_occ, quotOne_quotMul (by omega : 0 < 4), hz3]; rfl
def t3P5_fA0Q : Stage2.V 3 ℚ := mkV3 ((-69 : ℚ) / 47) ((-567 : ℚ) / 47) ((39 : ℚ) / 47) ((1536 : ℚ) / 47) ((1461 : ℚ) / 47) 3 ((-900 : ℚ) / 47) ((-2208 : ℚ) / 47) ((-180 : ℚ) / 47) ((-111 : ℚ) / 47)
lemma t3P5_he0_R : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t3P5_e0) ∈
    Stage2.homSpace 3 (([1].map (RLineF ℚ_[7])).sum + ([(.P2, 1), (.P3, 1)].map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum) :=
  mem_homSpace_occ [1] (by decide) [(.P2, 1), (.P3, 1)] (by decide) t3P5_e0 (fun l hl => by rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 1 t3P5_e0 1 (by decide) (mkV3 0 0 1 0 (-1) (-1) 0 0 0 0) (by decide +kernel)) (fun bk hbk hfQ => by rcases List.mem_cons.mp hbk with rfl | hbk; exact pt_le_divHom_k1_int .P2 1 1 0 1 (by simp [diskSpec]) t3P5_e0 hfQ (by decide); rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_k1_int .P3 1 0 1 1 (by simp [diskSpec]) t3P5_e0 hfQ (by decide))
lemma t3P5_hb_R (s : Fin 4) : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t3P5_b s)) ∈
    Stage2.homSpace 3 (([1].map (RLineF ℚ_[7])).sum + ([(.P2, 1), (.P3, 1)].map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum) := by
  fin_cases s
  · exact mem_homSpace_occ [1] (by decide) [(.P2, 1), (.P3, 1)] (by decide) (t3P5_b 0) (fun l hl => by rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 1 (t3P5_b 0) 1 (by decide) (mkV3 0 0 (-7) 9 (-5) 4 (-9) 3 (-9) 3) (by decide +kernel)) (fun bk hbk hfQ => by rcases List.mem_cons.mp hbk with rfl | hbk; exact pt_le_divHom_k1_int .P2 1 1 0 1 (by simp [diskSpec]) (t3P5_b 0) hfQ (by decide); rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_k1_int .P3 1 0 1 1 (by simp [diskSpec]) (t3P5_b 0) hfQ (by decide))
  · exact mem_homSpace_occ [1] (by decide) [(.P2, 1), (.P3, 1)] (by decide) (t3P5_b 1) (fun l hl => by rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 1 (t3P5_b 1) 1 (by decide) (mkV3 0 0 0 0 1 0 0 (-1) 0 0) (by decide +kernel)) (fun bk hbk hfQ => by rcases List.mem_cons.mp hbk with rfl | hbk; exact pt_le_divHom_k1_int .P2 1 1 0 1 (by simp [diskSpec]) (t3P5_b 1) hfQ (by decide); rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_k1_int .P3 1 0 1 1 (by simp [diskSpec]) (t3P5_b 1) hfQ (by decide))
  · exact mem_homSpace_occ [1] (by decide) [(.P2, 1), (.P3, 1)] (by decide) (t3P5_b 2) (fun l hl => by rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 1 (t3P5_b 2) 1 (by decide) (mkV3 0 0 0 0 0 0 0 0 (-1) 0) (by decide +kernel)) (fun bk hbk hfQ => by rcases List.mem_cons.mp hbk with rfl | hbk; exact pt_le_divHom_k1_int .P2 1 1 0 1 (by simp [diskSpec]) (t3P5_b 2) hfQ (by decide); rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_k1_int .P3 1 0 1 1 (by simp [diskSpec]) (t3P5_b 2) hfQ (by decide))
  · exact mem_homSpace_occ [1] (by decide) [(.P2, 1), (.P3, 1)] (by decide) (t3P5_b 3) (fun l hl => by rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 1 (t3P5_b 3) 1 (by decide) (mkV3 0 0 4 0 (-4) (-1) 0 0 0 (-3)) (by decide +kernel)) (fun bk hbk hfQ => by rcases List.mem_cons.mp hbk with rfl | hbk; exact pt_le_divHom_k1_int .P2 1 1 0 1 (by simp [diskSpec]) (t3P5_b 3) hfQ (by decide); rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_k1_int .P3 1 0 1 1 (by simp [diskSpec]) (t3P5_b 3) hfQ (by decide))
lemma t3P5_disj (m : ℤ_[7]) (E : Stage2.Div ℚ_[7])
    (hE : IsChowWDiv 4 E (qcT3DenW (diskParam .P5 m).1 (diskParam .P5 m).2.1 (diskParam .P5 m).2.2)
      (fun a b c => qcT3ChowW a b c (diskParam .P5 m).1 (diskParam .P5 m).2.1 (diskParam .P5 m).2.2)) :
    Disjoint (([1].map (RLineF ℚ_[7])).sum + (([(.P2, 1), (.P3, 1)] : List (Disk11 × ℤ)).map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum).support E.support ∧
    ∀ (j : Fin 3) (m' : ℤ_[7]), Stage2.ptPlace (diskParamPt (t3P5_B3 j) m') ∉ E.support := by
  have hpoly : ∃ chowP : Polynomial (Polynomial ℚ_[7]), ∀ t c : ℚ_[7],
      qcT3ChowW (-t) 1 c (diskParam .P5 m).1 (diskParam .P5 m).2.1 (diskParam .P5 m).2.2 = (chowP.eval (Polynomial.C c)).eval t :=
    let ⟨P, hP, _, _⟩ := t3_chow_poly_spec .P5 0 m; ⟨P, hP⟩
  constructor
  · refine disjoint_R_eff_E ([1] : List (Fin 4)) ([(.P2, 1), (.P3, 1)] : List (Disk11 × ℤ)) E ?_ ?_
    · intro l hl; rcases List.mem_singleton.mp hl with rfl
      exact (hE.disjoint_RLineF_of_chowW_ne_zero hpoly 1 1 4 (-1) (by norm_num) goldLine_Q7_eq_smul_1 (by simpa using t3ChowW_ne_zero_of_mod7 .P5 m (-1) 1 4 (by decide +kernel))).symm
    · intro bk hbk; rcases List.mem_cons.mp hbk with rfl | hbk
      · exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P2 0 (0 : ℚ_[7]) (by simpa using t3ChowW_pt_ne_zero_of_mod7 .P5 .P2 m 0 0 (by decide +kernel))
      · rcases List.mem_singleton.mp hbk with rfl
        exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P3 0 (0 : ℚ_[7]) (by simpa using t3ChowW_pt_ne_zero_of_mod7 .P5 .P3 m 0 0 (by decide +kernel))
  · intro j m'; fin_cases j
    · exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .V0 m' (0 : ℚ_[7]) (by simpa using t3ChowW_pt_ne_zero_of_mod7 .P5 .V0 m m' 0 (by decide +kernel))
    · exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .V1 m' (0 : ℚ_[7]) (by simpa using t3ChowW_pt_ne_zero_of_mod7 .P5 .V1 m m' 0 (by decide +kernel))
    · exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .V3 m' (0 : ℚ_[7]) (by simpa using t3ChowW_pt_ne_zero_of_mod7 .P5 .V3 m m' 0 (by decide +kernel))
lemma t3P5_pwqv_mod :
    (∀ i, toModSerN 7 (t3PwPS .P5 0 i) = t3P5_pwN i) ∧ (∀ i, toModSerN 7 (t3QvPS .P5 0 i) = t3P5_qvN i) := by
  let xL : ModSerN 7 := ⟨![1, 0, 0, 0, 0, 0, 0]⟩
  let yL : ModSerN 7 := ⟨![16806, 1, 0, 0, 0, 0, 0]⟩
  let zL : ModSerN 7 := ⟨![1, 9337, 10490, 9148, 5694, 5205, 5865]⟩
  have hcL : toModSerN 7 (diskSpec .P5).xPS = xL ∧ toModSerN 7 (diskSpec .P5).yPS = yL ∧ toModSerN 7 (diskSpec .P5).zPS = zL := by
    have hc0 : toModSerN 7 (diskSpec .P5).xPS = (1 : ModSerN 7) ∧ toModSerN 7 (diskSpec .P5).yPS = (ModSerN.lin 7 16806) ∧ toModSerN 7 (diskSpec .P5).zPS = w7_P5_occ := toModSerN7_coords_P5
    exact ⟨hc0.1.trans (by apply modSerN_eq_of_coeff; decide +kernel), hc0.2.1.trans (by apply modSerN_eq_of_coeff; decide +kernel), hc0.2.2.trans (by apply modSerN_eq_of_coeff; decide +kernel)⟩
  have hM_x2 : (xL : ModSerN 7) ^ 2 = ⟨![1, 0, 0, 0, 0, 0, 0]⟩ := by apply modSerN_eq_of_coeff; decide +kernel
  have hM_x3 : (xL : ModSerN 7) ^ 3 = ⟨![1, 0, 0, 0, 0, 0, 0]⟩ := by rw [pow_succ, hM_x2]; apply modSerN_eq_of_coeff; decide +kernel
  have hM_x4 : (xL : ModSerN 7) ^ 4 = ⟨![1, 0, 0, 0, 0, 0, 0]⟩ := by rw [pow_succ, hM_x3]; apply modSerN_eq_of_coeff; decide +kernel
  have hM_x5 : (xL : ModSerN 7) ^ 5 = ⟨![1, 0, 0, 0, 0, 0, 0]⟩ := by rw [pow_succ, hM_x4]; apply modSerN_eq_of_coeff; decide +kernel
  have hM_y2 : (yL : ModSerN 7) ^ 2 = ⟨![1, 16805, 1, 0, 0, 0, 0]⟩ := by apply modSerN_eq_of_coeff; decide +kernel
  have hM_y3 : (yL : ModSerN 7) ^ 3 = ⟨![16806, 3, 16804, 1, 0, 0, 0]⟩ := by rw [pow_succ, hM_y2]; apply modSerN_eq_of_coeff; decide +kernel
  have hM_y4 : (yL : ModSerN 7) ^ 4 = ⟨![1, 16803, 6, 16803, 1, 0, 0]⟩ := by rw [pow_succ, hM_y3]; apply modSerN_eq_of_coeff; decide +kernel
  have hM_y5 : (yL : ModSerN 7) ^ 5 = ⟨![16806, 5, 16797, 10, 16802, 1, 0]⟩ := by rw [pow_succ, hM_y4]; apply modSerN_eq_of_coeff; decide +kernel
  have hM_z2 : (zL : ModSerN 7) ^ 2 = ⟨![1, 1867, 5833, 6164, 2656, 8184, 14834]⟩ := by apply modSerN_eq_of_coeff; decide +kernel
  have hM_z3 : (zL : ModSerN 7) ^ 3 = ⟨![1, 11204, 2836, 11221, 11737, 15893, 15258]⟩ := by rw [pow_succ, hM_z2]; apply modSerN_eq_of_coeff; decide +kernel
  have hM_z4 : (zL : ModSerN 7) ^ 4 = ⟨![1, 3734, 1499, 10878, 2619, 9813, 3848]⟩ := by rw [pow_succ, hM_z3]; apply modSerN_eq_of_coeff; decide +kernel
  have hM_z5 : (zL : ModSerN 7) ^ 5 = ⟨![1, 13071, 1822, 8501, 11464, 4007, 14227]⟩ := by rw [pow_succ, hM_z4]; apply modSerN_eq_of_coeff; decide +kernel
  have hM_mon5 : ∀ k : Fin 18, qcMon5Val (xL : ModSerN 7) yL zL k = (![⟨![1, 0, 0, 0, 0, 0, 0]⟩, ⟨![16806, 1, 0, 0, 0, 0, 0]⟩, ⟨![1, 16805, 1, 0, 0, 0, 0]⟩, ⟨![16806, 3, 16804, 1, 0, 0, 0]⟩, ⟨![1, 9335, 8624, 14312, 14695, 2965, 1149]⟩, ⟨![16806, 14941, 12841, 16476, 3508, 11279, 10157]⟩, ⟨![1, 11204, 2836, 11221, 11737, 15893, 15258]⟩, ⟨![1, 16803, 6, 16803, 1, 0, 0]⟩, ⟨![16806, 7473, 711, 11119, 16424, 11730, 1816]⟩, ⟨![1, 1865, 2100, 13172, 12968, 9036, 1122]⟩, ⟨![16806, 5604, 8368, 8422, 16291, 12651, 635]⟩, ⟨![1, 3734, 1499, 10878, 2619, 9813, 3848]⟩, ⟨![16806, 5, 16797, 10, 16802, 1, 0]⟩, ⟨![1, 9333, 6762, 6399, 11502, 4694, 9914]⟩, ⟨![16806, 14943, 16572, 5735, 204, 3932, 7914]⟩, ⟨![1, 11202, 14043, 16753, 8938, 3640, 12016]⟩, ⟨![16806, 13074, 2235, 7428, 8259, 9613, 5965]⟩, ⟨![1, 13071, 1822, 8501, 11464, 4007, 14227]⟩] : Fin 18 → ModSerN 7) k := fun k => by
    fin_cases k
    · dsimp only [qcMon5Val]; rw [hM_x5]; apply modSerN_eq_of_coeff; decide +kernel
    · dsimp only [qcMon5Val]; rw [hM_x4]; apply modSerN_eq_of_coeff; decide +kernel
    · dsimp only [qcMon5Val]; rw [hM_x3, hM_y2]; apply modSerN_eq_of_coeff; decide +kernel
    · dsimp only [qcMon5Val]; rw [hM_x2, hM_y3]; apply modSerN_eq_of_coeff; decide +kernel
    · dsimp only [qcMon5Val]; rw [hM_x2, hM_y2]; apply modSerN_eq_of_coeff; decide +kernel
    · dsimp only [qcMon5Val]; rw [hM_x2, hM_z2]; apply modSerN_eq_of_coeff; decide +kernel
    · dsimp only [qcMon5Val]; rw [hM_x2, hM_z3]; apply modSerN_eq_of_coeff; decide +kernel
    · dsimp only [qcMon5Val]; rw [hM_y4]; apply modSerN_eq_of_coeff; decide +kernel
    · dsimp only [qcMon5Val]; rw [hM_y3]; apply modSerN_eq_of_coeff; decide +kernel
    · dsimp only [qcMon5Val]; rw [hM_y2, hM_z2]; apply modSerN_eq_of_coeff; decide +kernel
    · dsimp only [qcMon5Val]; rw [hM_z3]; apply modSerN_eq_of_coeff; decide +kernel
    · dsimp only [qcMon5Val]; rw [hM_z4]; apply modSerN_eq_of_coeff; decide +kernel
    · dsimp only [qcMon5Val]; rw [hM_y5]; apply modSerN_eq_of_coeff; decide +kernel
    · dsimp only [qcMon5Val]; rw [hM_y4]; apply modSerN_eq_of_coeff; decide +kernel
    · dsimp only [qcMon5Val]; rw [hM_y3, hM_z2]; apply modSerN_eq_of_coeff; decide +kernel
    · dsimp only [qcMon5Val]; rw [hM_y2, hM_z3]; apply modSerN_eq_of_coeff; decide +kernel
    · dsimp only [qcMon5Val]; rw [hM_z4]; apply modSerN_eq_of_coeff; decide +kernel
    · dsimp only [qcMon5Val]; rw [hM_z5]; apply modSerN_eq_of_coeff; decide +kernel
  have hM_den : qcEvalDeg5 (qcT3CwVec 0) (xL : ModSerN 7) yL zL = ⟨![99, 16013, 10211, 2566, 1871, 1700, 7806]⟩ := by
    dsimp only [qcEvalDeg5]; simp only [hM_mon5, modSerN_intCast]; apply modSerN_eq_of_coeff; decide +kernel
  exact toModSerN_t3PwQv (by omega : 0 < 7) .P5 0 xL yL zL t3P5_invDN t3P5_gN hcL (by rw [hM_den]; apply modSerN_eq_of_coeff; decide +kernel) (by intro k; dsimp only [qcEvalDeg5]; simp only [hM_mon5, modSerN_intCast]; fin_cases k <;> (apply modSerN_eq_of_coeff; decide +kernel)) t3P5_pwN t3P5_qvN (fun i => match i with | 0 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [modSerN_intCast]; apply modSerN_eq_of_coeff; decide +kernel | 1 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [modSerN_intCast]; apply modSerN_eq_of_coeff; decide +kernel | 2 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [modSerN_intCast]; apply modSerN_eq_of_coeff; decide +kernel | 3 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [modSerN_intCast]; apply modSerN_eq_of_coeff; decide +kernel) (fun i => match i with | 0 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [modSerN_ofNat, modSerN_intCast]; apply modSerN_eq_of_coeff; decide +kernel | 1 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [modSerN_ofNat, modSerN_intCast]; apply modSerN_eq_of_coeff; decide +kernel | 2 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [modSerN_ofNat, modSerN_intCast]; apply modSerN_eq_of_coeff; decide +kernel | 3 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; apply modSerN_eq_of_coeff; decide +kernel)
lemma t3P5_pwqv_q :
    (∀ i, toTruncSerQ7Hom 3 (t3PwPS .P5 0 i) = truncSerQToQ7 3 (t3P5_pwQ i)) ∧ (∀ i, toTruncSerQ7Hom 3 (t3QvPS .P5 0 i) = truncSerQToQ7 3 (t3P5_qvQ i)) := by
  let xL : TruncSerQ 3 := ⟨![1, 0, 0]⟩
  let yL : TruncSerQ 3 := ⟨![(-1 : ℚ), 1, 0]⟩
  let zL : TruncSerQ 3 := ⟨![1, ((-2 : ℚ) / 9), ((25 : ℚ) / 729)]⟩
  have hcL : toTruncSerQ7Hom 3 (diskSpec .P5).xPS = truncSerQToQ7 3 xL ∧ toTruncSerQ7Hom 3 (diskSpec .P5).yPS = truncSerQToQ7 3 yL ∧ toTruncSerQ7Hom 3 (diskSpec .P5).zPS = truncSerQToQ7 3 zL := by
    have hc0 : toTruncSerQ7Hom 3 (diskSpec .P5).xPS = truncSerQToQ7 3 1 ∧ toTruncSerQ7Hom 3 (diskSpec .P5).yPS = truncSerQToQ7 3 (TruncSerQ.lin 3 (-1)) ∧ toTruncSerQ7Hom 3 (diskSpec .P5).zPS = truncSerQToQ7 3 wQ3_P5 := toTruncSerQ7_P5_3
    exact ⟨hc0.1.trans (congrArg (truncSerQToQ7 3) (by apply truncSerQ_eq_of_coeff; decide +kernel)), hc0.2.1.trans (congrArg (truncSerQToQ7 3) (by apply truncSerQ_eq_of_coeff; decide +kernel)), hc0.2.2.trans (congrArg (truncSerQToQ7 3) (by apply truncSerQ_eq_of_coeff; decide +kernel))⟩
  have hQ_x2 : (xL : TruncSerQ 3) ^ 2 = ⟨![1, 0, 0]⟩ := by apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_x3 : (xL : TruncSerQ 3) ^ 3 = ⟨![1, 0, 0]⟩ := by rw [pow_succ, hQ_x2]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_x4 : (xL : TruncSerQ 3) ^ 4 = ⟨![1, 0, 0]⟩ := by rw [pow_succ, hQ_x3]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_x5 : (xL : TruncSerQ 3) ^ 5 = ⟨![1, 0, 0]⟩ := by rw [pow_succ, hQ_x4]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_y2 : (yL : TruncSerQ 3) ^ 2 = ⟨![1, (-2 : ℚ), 1]⟩ := by apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_y3 : (yL : TruncSerQ 3) ^ 3 = ⟨![(-1 : ℚ), 3, (-3 : ℚ)]⟩ := by rw [pow_succ, hQ_y2]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_y4 : (yL : TruncSerQ 3) ^ 4 = ⟨![1, (-4 : ℚ), 6]⟩ := by rw [pow_succ, hQ_y3]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_y5 : (yL : TruncSerQ 3) ^ 5 = ⟨![(-1 : ℚ), 5, (-10 : ℚ)]⟩ := by rw [pow_succ, hQ_y4]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_z2 : (zL : TruncSerQ 3) ^ 2 = ⟨![1, ((-4 : ℚ) / 9), ((86 : ℚ) / 729)]⟩ := by apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_z3 : (zL : TruncSerQ 3) ^ 3 = ⟨![1, ((-2 : ℚ) / 3), ((61 : ℚ) / 243)]⟩ := by rw [pow_succ, hQ_z2]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_z4 : (zL : TruncSerQ 3) ^ 4 = ⟨![1, ((-8 : ℚ) / 9), ((316 : ℚ) / 729)]⟩ := by rw [pow_succ, hQ_z3]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_z5 : (zL : TruncSerQ 3) ^ 5 = ⟨![1, ((-10 : ℚ) / 9), ((485 : ℚ) / 729)]⟩ := by rw [pow_succ, hQ_z4]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_mon5 : ∀ k : Fin 18, qcMon5Val (xL : TruncSerQ 3) yL zL k = (![⟨![1, 0, 0]⟩, ⟨![(-1 : ℚ), 1, 0]⟩, ⟨![1, (-2 : ℚ), 1]⟩, ⟨![(-1 : ℚ), 3, (-3 : ℚ)]⟩, ⟨![1, ((-20 : ℚ) / 9), ((1078 : ℚ) / 729)]⟩, ⟨![(-1 : ℚ), ((13 : ℚ) / 9), ((-410 : ℚ) / 729)]⟩, ⟨![1, ((-2 : ℚ) / 3), ((61 : ℚ) / 243)]⟩, ⟨![1, (-4 : ℚ), 6]⟩, ⟨![(-1 : ℚ), ((29 : ℚ) / 9), ((-2698 : ℚ) / 729)]⟩, ⟨![1, ((-22 : ℚ) / 9), ((1463 : ℚ) / 729)]⟩, ⟨![(-1 : ℚ), ((5 : ℚ) / 3), ((-223 : ℚ) / 243)]⟩, ⟨![1, ((-8 : ℚ) / 9), ((316 : ℚ) / 729)]⟩, ⟨![(-1 : ℚ), 5, (-10 : ℚ)]⟩, ⟨![1, ((-38 : ℚ) / 9), ((5047 : ℚ) / 729)]⟩, ⟨![(-1 : ℚ), ((31 : ℚ) / 9), ((-3245 : ℚ) / 729)]⟩, ⟨![1, ((-8 : ℚ) / 3), ((628 : ℚ) / 243)]⟩, ⟨![(-1 : ℚ), ((17 : ℚ) / 9), ((-964 : ℚ) / 729)]⟩, ⟨![1, ((-10 : ℚ) / 9), ((485 : ℚ) / 729)]⟩] : Fin 18 → TruncSerQ 3) k := fun k => by
    fin_cases k
    · dsimp only [qcMon5Val]; rw [hQ_x5]; apply truncSerQ_eq_of_coeff; decide +kernel
    · dsimp only [qcMon5Val]; rw [hQ_x4]; apply truncSerQ_eq_of_coeff; decide +kernel
    · dsimp only [qcMon5Val]; rw [hQ_x3, hQ_y2]; apply truncSerQ_eq_of_coeff; decide +kernel
    · dsimp only [qcMon5Val]; rw [hQ_x2, hQ_y3]; apply truncSerQ_eq_of_coeff; decide +kernel
    · dsimp only [qcMon5Val]; rw [hQ_x2, hQ_y2]; apply truncSerQ_eq_of_coeff; decide +kernel
    · dsimp only [qcMon5Val]; rw [hQ_x2, hQ_z2]; apply truncSerQ_eq_of_coeff; decide +kernel
    · dsimp only [qcMon5Val]; rw [hQ_x2, hQ_z3]; apply truncSerQ_eq_of_coeff; decide +kernel
    · dsimp only [qcMon5Val]; rw [hQ_y4]; apply truncSerQ_eq_of_coeff; decide +kernel
    · dsimp only [qcMon5Val]; rw [hQ_y3]; apply truncSerQ_eq_of_coeff; decide +kernel
    · dsimp only [qcMon5Val]; rw [hQ_y2, hQ_z2]; apply truncSerQ_eq_of_coeff; decide +kernel
    · dsimp only [qcMon5Val]; rw [hQ_z3]; apply truncSerQ_eq_of_coeff; decide +kernel
    · dsimp only [qcMon5Val]; rw [hQ_z4]; apply truncSerQ_eq_of_coeff; decide +kernel
    · dsimp only [qcMon5Val]; rw [hQ_y5]; apply truncSerQ_eq_of_coeff; decide +kernel
    · dsimp only [qcMon5Val]; rw [hQ_y4]; apply truncSerQ_eq_of_coeff; decide +kernel
    · dsimp only [qcMon5Val]; rw [hQ_y3, hQ_z2]; apply truncSerQ_eq_of_coeff; decide +kernel
    · dsimp only [qcMon5Val]; rw [hQ_y2, hQ_z3]; apply truncSerQ_eq_of_coeff; decide +kernel
    · dsimp only [qcMon5Val]; rw [hQ_z4]; apply truncSerQ_eq_of_coeff; decide +kernel
    · dsimp only [qcMon5Val]; rw [hQ_z5]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_den : qcEvalDeg5 (qcT3CwVec 0) (xL : TruncSerQ 3) yL zL = ⟨![99, ((362608 : ℚ) / 9), ((-192912428 : ℚ) / 729)]⟩ := by
    dsimp only [qcEvalDeg5]; simp only [hQ_mon5, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel
  exact toTruncSerQ7_t3PwQv_mul .P5 0 xL yL zL t3P5_gQ hcL (by intro k; rw [hQ_den]; dsimp only [qcEvalDeg5]; simp only [hQ_mon5, truncSerQ_intCast]; fin_cases k <;> (apply truncSerQ_eq_of_coeff; decide +kernel)) t3P5_pwQ t3P5_qvQ (fun i => match i with | 0 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 1 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 2 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 3 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel) (fun i => match i with | 0 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [truncSerQ_ofNat, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 1 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [truncSerQ_ofNat, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 2 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [truncSerQ_ofNat, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 3 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; apply truncSerQ_eq_of_coeff; decide +kernel)
def t3P5_pwQr : Fin 4 → TruncSerQ 2 := ![⟨![1, ((-3682 : ℚ) / 9)]⟩, ⟨![(-8 : ℚ), ((29231 : ℚ) / 9)]⟩, ⟨![18, ((-21457 : ℚ) / 3)]⟩, ⟨![(-8 : ℚ), ((8159 : ℚ) / 3)]⟩]
def t3P5_qvQr : Fin 4 → TruncSerQ 2 := ![⟨![4, ((-15097 : ℚ) / 9)]⟩, ⟨![(-36 : ℚ), ((45269 : ℚ) / 3)]⟩, ⟨![84, (-35291 : ℚ)]⟩, ⟨![(-20 : ℚ), ((26179 : ℚ) / 3)]⟩]
def t3P5_qm_Qr : Matrix (Fin 4) (Fin 4) (TruncSerQ 2) := ![![⟨![(-8 : ℚ), ((29231 : ℚ) / 9)]⟩, ⟨![(-4 : ℚ), ((14728 : ℚ) / 9)]⟩, ⟨![(-8 : ℚ), ((53933 : ℚ) / 9)]⟩, ⟨![(-28 : ℚ), ((365986 : ℚ) / 9)]⟩], ![⟨![36, ((-42914 : ℚ) / 3)]⟩, ⟨![24, ((-29231 : ℚ) / 3)]⟩, ⟨![60, (-46104 : ℚ)]⟩, ⟨![216, ((-955885 : ℚ) / 3)]⟩], ![⟨![(-24 : ℚ), 8159]⟩, ⟨![(-36 : ℚ), ((42914 : ℚ) / 3)]⟩, ⟨![(-120 : ℚ), 96429]⟩, ⟨![(-444 : ℚ), ((2039824 : ℚ) / 3)]⟩], ![⟨![4, 0]⟩, ⟨![8, ((-8159 : ℚ) / 3)]⟩, ⟨![28, (-29210 : ℚ)]⟩, ⟨![104, ((-640205 : ℚ) / 3)]⟩]]
def t3P5_adj_Qr : Matrix (Fin 4) (Fin 4) (TruncSerQ 2) := ![![⟨![0, 19154688]⟩, ⟨![0, 5132480]⟩, ⟨![0, 1375232]⟩, ⟨![0, 368448]⟩], ![⟨![0, (-81751232 : ℚ)]⟩, ⟨![0, (-21905152 : ℚ)]⟩, ⟨![0, (-5869376 : ℚ)]⟩, ⟨![0, (-1572352 : ℚ)]⟩], ![⟨![0, 39684608]⟩, ⟨![0, 10633408]⟩, ⟨![0, 2849024]⟩, ⟨![0, 762688]⟩], ![⟨![0, (-5132480 : ℚ)]⟩, ⟨![0, (-1375232 : ℚ)]⟩, ⟨![0, (-368448 : ℚ)]⟩, ⟨![0, (-98560 : ℚ)]⟩]]
lemma t3P5_chow_Qr :
    (quotMulMat t3P5_pwQr (quotDeriv t3P5_pwQr)).det = 0 ∧ ∀ i, quotAdj t3P5_pwQr (quotDeriv t3P5_pwQr) t3P5_qvQr i = 0 := by
  have hQM_Qr : quotMulMat t3P5_pwQr (quotDeriv t3P5_pwQr) = t3P5_qm_Qr := by
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
  have hAdj_Qr : t3P5_qm_Qr.adjugate = t3P5_adj_Qr := by
    apply Matrix.ext; intro i j; rw [adj4_fast]; fin_cases i <;> fin_cases j <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
  have hDet_Qr : t3P5_qm_Qr.det = (t3P5_qm_Qr * t3P5_adj_Qr) 0 0 := by
    rw [← hAdj_Qr, Matrix.mul_adjugate]; simp
  exact ⟨by rw [hQM_Qr, hDet_Qr]; apply truncSerQ_eq_of_coeff; decide +kernel, fun i => by unfold quotAdj; rw [hQM_Qr, hAdj_Qr]; fin_cases i <;> (apply truncSerQ_eq_of_coeff; decide +kernel)⟩
def t3P5_qm_M : Matrix (Fin 4) (Fin 4) (ModSerN 7) := ![![⟨![16799, 16320, 3758, 14880, 4111, 9030, 15694]⟩, ⟨![16803, 16576, 10613, 115, 4844, 8148, 8896]⟩, ⟨![16799, 7860, 5233, 3539, 6382, 14269, 1372]⟩, ⟨![16779, 10786, 1148, 14399, 11050, 10248, 4764]⟩], ![⟨![36, 13707, 2860, 4916, 4680, 2165, 10128]⟩, ⟨![24, 1461, 5533, 5781, 4474, 6524, 3339]⟩, ⟨![60, 4317, 1285, 3656, 9230, 8967, 6394]⟩, ⟨![216, 6307, 7008, 10787, 14472, 6833, 5347]⟩], ![⟨![16783, 8159, 14461, 15605, 6617, 4487, 8786]⟩, ⟨![16771, 3100, 13947, 11891, 12127, 14642, 6679]⟩, ⟨![16687, 12394, 5500, 15619, 11387, 15522, 14281]⟩, ⟨![16363, 2059, 15050, 8609, 8380, 7621, 10026]⟩], ![⟨![4, 0, 0, 0, 0, 0, 0]⟩, ⟨![8, 8485, 782, 6003, 8999, 9709, 8276]⟩, ⟨![28, 4404, 3689, 107, 15003, 123, 16126]⟩, ⟨![104, 16294, 12466, 4706, 7741, 646, 16513]⟩]]
def t3P5_adj_M : Matrix (Fin 4) (Fin 4) (ModSerN 7) := ![![⟨![0, 11515, 6766, 3407, 15729, 5919, 7393]⟩, ⟨![0, 6345, 1459, 15614, 9284, 13453, 15040]⟩, ⟨![0, 13865, 5954, 9166, 943, 10465, 15206]⟩, ⟨![0, 15501, 14628, 8811, 5542, 12633, 17]⟩], ![⟨![0, 14823, 1849, 8268, 1422, 8004, 14577]⟩, ⟨![0, 11176, 4539, 14372, 4314, 2149, 10750]⟩, ⟨![0, 13074, 10570, 3232, 8279, 6906, 3784]⟩, ⟨![0, 7506, 5615, 4512, 12237, 16694, 13748]⟩], ![⟨![0, 3281, 9823, 14932, 12494, 45, 5853]⟩, ⟨![0, 11384, 9769, 10951, 13944, 8187, 2471]⟩, ⟨![0, 8641, 15607, 4825, 16752, 9190, 13182]⟩, ⟨![0, 6373, 8642, 16483, 1510, 8629, 10872]⟩], ![⟨![0, 10462, 7816, 5149, 4713, 9210, 15900]⟩, ⟨![0, 2942, 619, 316, 14447, 11122, 8850]⟩, ⟨![0, 1306, 2389, 3188, 14142, 6215, 5157]⟩, ⟨![0, 2282, 6702, 11010, 13626, 16356, 2289]⟩]]
lemma t3P5_qm_M_r0 (j : Fin 4) : quotMulMat t3P5_pwN (quotDeriv t3P5_pwN) 0 j = t3P5_qm_M 0 j := by
  fin_cases j <;> (apply modSerN_eq_of_coeff; decide +kernel)
lemma t3P5_qm_M_r1 (j : Fin 4) : quotMulMat t3P5_pwN (quotDeriv t3P5_pwN) 1 j = t3P5_qm_M 1 j := by
  fin_cases j <;> (apply modSerN_eq_of_coeff; decide +kernel)
lemma t3P5_qm_M_r2 (j : Fin 4) : quotMulMat t3P5_pwN (quotDeriv t3P5_pwN) 2 j = t3P5_qm_M 2 j := by
  fin_cases j <;> (apply modSerN_eq_of_coeff; decide +kernel)
lemma t3P5_qm_M_r3 (j : Fin 4) : quotMulMat t3P5_pwN (quotDeriv t3P5_pwN) 3 j = t3P5_qm_M 3 j := by
  fin_cases j <;> (apply modSerN_eq_of_coeff; decide +kernel)
lemma t3P5_adj_M_r0 (j : Fin 4) : t3P5_qm_M.adjugate 0 j = t3P5_adj_M 0 j := by
  rw [adj4_fast]; fin_cases j <;> (apply modSerN_eq_of_coeff; decide +kernel)
lemma t3P5_adj_M_r1 (j : Fin 4) : t3P5_qm_M.adjugate 1 j = t3P5_adj_M 1 j := by
  rw [adj4_fast]; fin_cases j <;> (apply modSerN_eq_of_coeff; decide +kernel)
lemma t3P5_adj_M_r2 (j : Fin 4) : t3P5_qm_M.adjugate 2 j = t3P5_adj_M 2 j := by
  rw [adj4_fast]; fin_cases j <;> (apply modSerN_eq_of_coeff; decide +kernel)
lemma t3P5_adj_M_r3 (j : Fin 4) : t3P5_qm_M.adjugate 3 j = t3P5_adj_M 3 j := by
  rw [adj4_fast]; fin_cases j <;> (apply modSerN_eq_of_coeff; decide +kernel)
lemma t3P5_chow_M :
    ModSerN.divXPow 2 (quotMulMat t3P5_pwN (quotDeriv t3P5_pwN)).det * t3P5_invUM = 1 ∧ ∀ i, t3P5_invUM * ModSerN.divXPow 2 (quotAdj t3P5_pwN (quotDeriv t3P5_pwN) t3P5_qvN i) = t3P5_vaM i := by
  have hQM_M : quotMulMat t3P5_pwN (quotDeriv t3P5_pwN) = t3P5_qm_M := by
    apply Matrix.ext; intro i j; fin_cases i; exact t3P5_qm_M_r0 j; exact t3P5_qm_M_r1 j; exact t3P5_qm_M_r2 j; exact t3P5_qm_M_r3 j
  have hAdj_M : t3P5_qm_M.adjugate = t3P5_adj_M := by
    apply Matrix.ext; intro i j; fin_cases i; exact t3P5_adj_M_r0 j; exact t3P5_adj_M_r1 j; exact t3P5_adj_M_r2 j; exact t3P5_adj_M_r3 j
  have hDet_M : t3P5_qm_M.det = (t3P5_qm_M * t3P5_adj_M) 0 0 := by
    rw [← hAdj_M, Matrix.mul_adjugate]; simp
  have hdivD_M : ModSerN.divXPow 2 t3P5_qm_M.det = (⟨![11895, 2477, 7583, 5106, 7026]⟩ : ModSerN 5) := by
    rw [hDet_M]; apply modSerN_eq_of_coeff; decide +kernel
  have hdivR_M : ∀ i : Fin 4, ModSerN.divXPow 2 (t3P5_adj_M.mulVec t3P5_qvN i) = (![⟨![8075, 13049, 16113, 16707, 16287]⟩, ⟨![7802, 14914, 11556, 12282, 3844]⟩, ⟨![1001, 14595, 8585, 16684, 16375]⟩, ⟨![11400, 13308, 11261, 4864, 14641]⟩] : Fin 4 → ModSerN 5) i := fun i => by
    fin_cases i <;> (apply modSerN_eq_of_coeff; decide +kernel)
  exact ⟨by rw [hQM_M, hdivD_M]; apply modSerN_eq_of_coeff; decide +kernel, fun i => by unfold quotAdj; rw [hQM_M, hAdj_M, hdivR_M i]; fin_cases i <;> (apply modSerN_eq_of_coeff; decide +kernel)⟩
def t3P5_qm_Qfull : Matrix (Fin 4) (Fin 4) (TruncSerQ 3) := ![![⟨![(-8 : ℚ), ((29231 : ℚ) / 9), ((-978923674 : ℚ) / 729)]⟩, ⟨![(-4 : ℚ), ((14728 : ℚ) / 9), ((-493229372 : ℚ) / 729)]⟩, ⟨![(-8 : ℚ), ((53933 : ℚ) / 9), ((-2617287214 : ℚ) / 729)]⟩, ⟨![(-28 : ℚ), ((365986 : ℚ) / 9), ((-26360253521 : ℚ) / 729)]⟩], ![⟨![36, ((-42914 : ℚ) / 3), ((1437155656 : ℚ) / 243)]⟩, ⟨![24, ((-29231 : ℚ) / 3), ((978923674 : ℚ) / 243)]⟩, ⟨![60, (-46104 : ℚ), ((753156365 : ℚ) / 27)]⟩, ⟨![216, ((-955885 : ℚ) / 3), ((69173802248 : ℚ) / 243)]⟩], ![⟨![(-24 : ℚ), 8159, ((-273236548 : ℚ) / 81)]⟩, ⟨![(-36 : ℚ), ((42914 : ℚ) / 3), ((-1437155656 : ℚ) / 243)]⟩, ⟨![(-120 : ℚ), 96429, ((-1601642635 : ℚ) / 27)]⟩, ⟨![(-444 : ℚ), ((2039824 : ℚ) / 3), ((-149285243051 : ℚ) / 243)]⟩], ![⟨![4, 0, 0]⟩, ⟨![8, ((-8159 : ℚ) / 3), ((273236548 : ℚ) / 243)]⟩, ⟨![28, (-29210 : ℚ), ((1577333233 : ℚ) / 81)]⟩, ⟨![104, ((-640205 : ℚ) / 3), ((50396112811 : ℚ) / 243)]⟩]]
def t3P5_adj_Qfull : Matrix (Fin 4) (Fin 4) (TruncSerQ 3) := ![![⟨![0, 19154688, ((-1067987153104 : ℚ) / 27)]⟩, ⟨![0, 5132480, ((-858557190640 : ℚ) / 81)]⟩, ⟨![0, 1375232, ((-230058002704 : ℚ) / 81)]⟩, ⟨![0, 368448, ((-20545624720 : ℚ) / 27)]⟩], ![⟨![0, (-81751232 : ℚ), ((13636621805776 : ℚ) / 81)]⟩, ⟨![0, (-21905152 : ℚ), ((3654102793808 : ℚ) / 81)]⟩, ⟨![0, (-5869376 : ℚ), ((979121986192 : ℚ) / 81)]⟩, ⟨![0, (-1572352 : ℚ), ((262290883376 : ℚ) / 81)]⟩], ![⟨![0, 39684608, ((-6453980399152 : ℚ) / 81)]⟩, ⟨![0, 10633408, ((-1729411256144 : ℚ) / 81)]⟩, ⟨![0, 2849024, ((-463362902224 : ℚ) / 81)]⟩, ⟨![0, 762688, ((-124024707728 : ℚ) / 81)]⟩], ![⟨![0, (-5132480 : ℚ), ((688477068400 : ℚ) / 81)]⟩, ⟨![0, (-1375232 : ℚ), ((184485564688 : ℚ) / 81)]⟩, ⟨![0, (-368448 : ℚ), ((16475748112 : ℚ) / 27)]⟩, ⟨![0, (-98560 : ℚ), ((13221567728 : ℚ) / 81)]⟩]]
lemma t3P5_chow_Qfull :
    ∀ i, TruncSerQ.divXPow 2 (quotMulMat t3P5_pwQ (quotDeriv t3P5_pwQ)).det * t3P5_vaQ i = TruncSerQ.divXPow 2 (quotAdj t3P5_pwQ (quotDeriv t3P5_pwQ) t3P5_qvQ i) := by
  have hQM_Qfull : quotMulMat t3P5_pwQ (quotDeriv t3P5_pwQ) = t3P5_qm_Qfull := by
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
  have hAdj_Qfull : t3P5_qm_Qfull.adjugate = t3P5_adj_Qfull := by
    apply Matrix.ext; intro i j; rw [adj4_fast]; fin_cases i <;> fin_cases j <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
  have hDet_Qfull : t3P5_qm_Qfull.det = (t3P5_qm_Qfull * t3P5_adj_Qfull) 0 0 := by
    rw [← hAdj_Qfull, Matrix.mul_adjugate]; simp
  have hdivD_Qfull : TruncSerQ.divXPow 2 t3P5_qm_Qfull.det = (⟨![((-13191424 : ℚ) / 3)]⟩ : TruncSerQ 1) := by
    rw [hDet_Qfull]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hdivR_Qfull : ∀ i : Fin 4, TruncSerQ.divXPow 2 (t3P5_adj_Qfull.mulVec t3P5_qvQ i) = (![⟨![((-1975808 : ℚ) / 3)]⟩, ⟨![((-8077568 : ℚ) / 3)]⟩, ⟨![((22373120 : ℚ) / 3)]⟩, ⟨![(-929792 : ℚ)]⟩] : Fin 4 → TruncSerQ 1) i := fun i => by
    fin_cases i <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
  intro i; unfold quotAdj; rw [hQM_Qfull, hAdj_Qfull, hdivD_Qfull, hdivR_Qfull i]; fin_cases i <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
theorem t3P5_cert :
    ∃ (vA : Fin 4 → PowerSeries ℤ_[7])
      (hM_det : PadicInt.toZMod (PowerSeries.constantCoeff (chowEvalMat 0 (t3PwPS .P5 0) vA (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t3P5_b s))).det) ≠ 0)
      (m0 : Fin 3 → ℤ_[7])
      (h0 : ∀ j, evalPS (7 * m0 j) (dvd_mul_right 7 (m0 j)) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff (chowMovingF 0 (t3PwPS .P5 0) vA (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t3P5_e0) (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t3P5_b s)) hM_det)) (t3P5_B3 j)) = 0)
      (h1 : ∀ j, PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS (m0 j) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff (chowMovingF 0 (t3PwPS .P5 0) vA (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t3P5_e0) (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t3P5_b s)) hM_det)) (t3P5_B3 j)))) ≠ 0),
      let fA := chowMovingF 0 (t3PwPS .P5 0) vA (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t3P5_e0) (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t3P5_b s)) hM_det
      (∀ e, toModSer5 (fA e) = t3P5_fA5 e) ∧
      (∀ j, PadicInt.toZModPow 4 (m0 j) = (t3P5_m4 j : ZMod (7 ^ 4))) ∧
      (∀ j, toModSer5 (henselRootPSFrom 3 fA (t3P5_B3 j) (m0 j) (h0 j) (h1 j)) = t3P5_s5 j) ∧
      (∀ e, toTruncSerQ7Hom 1 (fA e) = truncSerQToQ7 1 (t3P5_fAQ e)) ∧
      (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 PowerSeries.constantCoeff fA) = Stage2.mapV 3 (Rat.castHom ℚ_[7]) t3P5_fA0Q) ∧
      (∀ (m : ℤ_[7]), m ≠ 0 → ∀ (E : Stage2.Div ℚ_[7]) (hE : IsChowWDiv 4 E (qcT3DenW (diskParam .P5 m).1 (diskParam .P5 m).2.1 (diskParam .P5 m).2.2) (fun a b c => qcT3ChowW a b c (diskParam .P5 m).1 (diskParam .P5 m).2.1 (diskParam .P5 m).2.2)), (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA (diskSpec .P5).xPS (diskSpec .P5).yPS (diskSpec .P5).zPS) : ℚ_[7]) ≠ 0 → (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA 1 0 0) : ℚ_[7]) ≠ 0 → let mB : Fin 3 → ℤ_[7] := fun j => m0 j + m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSFromTilde 3 fA (t3P5_B3 j) (m0 j) (h0 j) (h1 j)); (∀ j : Fin 3, mod5To4 (PadicInt.toZModPow 5 (mB j)) = mod5To4 (henselM5 (t3P5_m4 j) (t3P5_s5 j) (PadicInt.toZModPow 5 m))) ∧ Disjoint (ptDiv0Q7 .P5 m).1.support (subD0Q7 4 E hE.deg).1.support ∧ h7LocQ7 (ptDiv0Q7 .P5 m) (subD0Q7 4 E hE.deg) = log7 (((evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA (diskSpec .P5).xPS (diskSpec .P5).yPS (diskSpec .P5).zPS) : ℚ_[7]) / (((diskParam .P5 m).1 : ℚ_[7]) + (diskParam .P5 m).2.1 + (diskParam .P5 m).2.2) ^ 3) / (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA 1 0 0) : ℚ_[7])) + (([1].length : ℤ) - 3) * h7LocQ7 (ptDiv0Q7 .P5 m) baseOffsetQ7 + ([1].map (fun l => h7LocQ7 (ptDiv0Q7 .P5 m) (rlineWDiv l))).sum - ([(.P2, (1 : ℤ)), (.P3, (1 : ℤ))].map (fun (bk : Disk11 × ℤ) => (bk.2 : ℤ_[7]) * h7LocQ7 (ptDiv0Q7 .P5 m) (baseAltQ7 bk.1))).sum - ∑ j : Fin 3, (h7LocQ7 (ptDiv0Q7 .P5 m) (baseAltQ7 (t3P5_B3 j)) + h7LocQ7 (ptDiv0Q7 .P5 m) ⟨tinyDiv [(t3P5_B3 j, mB j, 0)], degDiv_tinyDiv _⟩)) := by
  rcases t3P5_pwqv_mod with ⟨hPwN, hQvN⟩
  rcases t3P5_pwqv_q with ⟨hPwQ_full, hQvQ_full⟩
  have hPwQ_r : ∀ i, toTruncSerQ7Hom 2 (t3PwPS .P5 0 i) = truncSerQToQ7 2 (t3P5_pwQr i) := fun i => by
    rw [toTruncSerQ7_trunc (by decide : 2 ≤ 3) _ _ (hPwQ_full i)]; congr 1; fin_cases i <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
  have hQvQ_r : ∀ i, toTruncSerQ7Hom 2 (t3QvPS .P5 0 i) = truncSerQToQ7 2 (t3P5_qvQr i) := fun i => by
    rw [toTruncSerQ7_trunc (by decide : 2 ≤ 3) _ _ (hQvQ_full i)]; congr 1; fin_cases i <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
  rcases certify_chowVA_pos (by omega : 0 < 5) (t3PwPS .P5 0) (t3QvPS .P5 0) t3P5_pwQr t3P5_qvQr hPwQ_r hQvQ_r t3P5_chow_Qr.1 t3P5_chow_Qr.2 t3P5_pwN t3P5_qvN hPwN hQvN t3P5_invUM t3P5_vaM t3P5_chow_M.1 t3P5_chow_M.2 with ⟨hD_lt, hD_u, hR_lt, hVAM, hVA_pos⟩
  let vA := chowVA 2 (t3PwPS .P5 0) (t3QvPS .P5 0) hD_lt hD_u hR_lt
  have hPw5 : ∀ i, toModSer5 (t3PwPS .P5 0 i) = t3P5_pw5 i := fun i => (toModSer5_of_toModSerN (by omega) (hPwN i)).trans (by fin_cases i <;> decide +kernel)
  have hVA5 : ∀ i, toModSer5 (vA i) = t3P5_va5 i := fun i => (toModSer5_of_toModSerN (by omega) (hVAM i)).trans (by fin_cases i <;> decide +kernel)
  rcases moving_chow_cubic_cert_occ (by omega) (by omega) .P5 0 (t3PwPS .P5 0) vA t3P5_pw5 t3P5_va5 hPw5 hVA5
    (fun m hm => ⟨(hVA_pos m hm).1, fun _ _ => trivial⟩) (t3QvPS .P5 0) (fun m hm => (hVA_pos m hm).2) [1] [(.P2, 1), (.P3, 1)] t3P5_B3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    t3P5_e0 t3P5_b t3P5_he0_R t3P5_hb_R t3P5_M5 t3P5_rhs5 t3P5_beta5 t3P5_fA5
    (by dsimp only; intro i j; rw [evalV3_quot_eq_of_mon _ _ _ _ _ t3P5_mon t3P5_hmon]; fin_cases i <;> fin_cases j <;> decide +kernel) (by dsimp only; intro i; rw [evalV3_quot_eq_of_mon _ _ _ _ _ t3P5_mon t3P5_hmon]; fin_cases i <;> decide +kernel)
    (mod5To7_det_ne_zero_of_inv t3P5_M5 t3P5_invM7 (by intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by funext i; fin_cases i <;> decide +kernel) (by intro e; revert e; decide +kernel)
    ⟨⟨(3, 0, 0), by decide⟩, by decide⟩
    t3P5_m4 t3P5_s5 (by decide) (by intro j; fin_cases j <;> decide +kernel) (by intro j; fin_cases j <;> decide +kernel)
    (by intro j; fin_cases j <;> decide +kernel) (by intro j; fin_cases j <;> decide +kernel)
    (fun j m' => notMem_R_eff_pt [1] [(.P2, 1), (.P3, 1)] (t3P5_B3 j) m' (by fin_cases j <;> decide)) with
    ⟨hM_det, m0, h0, h1, hfA5, hm4, hs5, hall⟩
  have hVAQ : ∀ i, toTruncSerQ7Hom 1 (vA i) = truncSerQToQ7 1 (t3P5_vaQ i) :=
    toTruncSerQ7_chowVA (t3PwPS .P5 0) (t3QvPS .P5 0) _ hD_u _ t3P5_pwQ t3P5_qvQ hPwQ_full hQvQ_full t3P5_vaQ t3P5_chow_Qfull
  have hPwQK : ∀ i, toTruncSerQ7Hom 1 (t3PwPS .P5 0 i) = truncSerQToQ7 1 (t3P5_pwQK i) := fun i => by
    rw [toTruncSerQ7_trunc (by decide : 1 ≤ 3) _ _ (hPwQ_full i)]; exact congrArg (truncSerQToQ7 1) (by fin_cases i <;> (apply truncSerQ_eq_of_coeff; decide +kernel))
  have hfAQ := toTruncSerQ7_chowMovingF 0 (t3PwPS .P5 0) vA t3P5_e0 t3P5_b hM_det t3P5_pwQK t3P5_vaQ hPwQK hVAQ t3P5_MQ t3P5_rhsQ t3P5_betaQ t3P5_fAQ
    (by dsimp only; intro i j; rw [evalV3_quot_eq_of_mon_R _ _ _ _ _ t3P5Q_mon t3P5Q_hmon]; fin_cases i <;> fin_cases j <;> (simp only [Stage2.mapV, eq_intCast, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel)) (by dsimp only; intro i; rw [evalV3_quot_eq_of_mon_R _ _ _ _ _ t3P5Q_mon t3P5Q_hmon]; fin_cases i <;> (simp only [Stage2.mapV, eq_intCast, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel)) (by funext i; fin_cases i <;> (apply truncSerQ_eq_of_coeff; decide +kernel)) (by intro e; apply truncSerQ_eq_of_coeff; intro j; simp only [truncSerQ_intCast]; clear * - e j; revert e j; decide +kernel)
  have hfA0_rat : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 PowerSeries.constantCoeff (chowMovingF 0 (t3PwPS .P5 0) vA (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t3P5_e0) (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t3P5_b s)) hM_det)) = Stage2.mapV 3 (Rat.castHom ℚ_[7]) t3P5_fA0Q := by
    funext e; have h := congrArg (fun s : TruncSerQ7 1 => s.coeff ⟨0, by decide⟩) (hfAQ e)
    change ((PowerSeries.coeff 0 _ : ℤ_[7]) : ℚ_[7]) = ((t3P5_fAQ e).coeff ⟨0, by decide⟩ : ℚ_[7]) at h
    change ((PowerSeries.constantCoeff _ : ℤ_[7]) : ℚ_[7]) = (t3P5_fA0Q e : ℚ_[7])
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, h]; congr 1; clear * - e; revert e; decide +kernel
  exact ⟨vA, hM_det, m0, h0, h1, hfA5, hm4, hs5, hfAQ, hfA0_rat, (fun m hm E hE hfQ hfP0 => let h := hall m hm E _ _ hE (t3_chow_poly_spec .P5 0 m) (t3P5_disj m E hE).1 (t3P5_disj m E hE).2 hfQ hfP0; ⟨h.2.1, h.2.2.1, h.2.2.2⟩)⟩

end BdmtvSplitCartan13.Stage4

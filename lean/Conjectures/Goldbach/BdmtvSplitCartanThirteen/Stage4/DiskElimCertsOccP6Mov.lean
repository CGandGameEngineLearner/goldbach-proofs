import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DiskElimCertOccLift

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 4 Disk Elimination — Occupied Disk `P6` Moving Cubics
-/

namespace BdmtvSplitCartan13.Stage4

open Filter Topology Stage2
open scoped Matrix Polynomial

/-! ## Occupied Disk `P6` (`H₁` and `H₂` mod `343`, `g = H₂`, `g₁ = 5 mod 7`) -/
/-! ### Moving Cubic `t2P6` (`T2` on `P6`, `r=2, M=5, lam=0, rlines=[0], fix=[('P1', 2), ('P5', 1)], B3=['P4', 'V0', 'V2']`) -/
def t2P6_e0 : Stage2.V 3 ℤ := mkV3 0 1 3 1 3 0 0 0 0 0
def t2P6_b : Fin 3 → Stage2.V 3 ℤ := ![
  mkV3 0 (-4) (-12) (-1) 0 9 0 0 0 0,
  mkV3 (-9) (-37) (-3) 32 0 0 0 0 57 0,
  mkV3 9 (-20) (-168) (-32) 0 0 0 0 0 171]
def t2P6_invDN : ModSerN 7 := ⟨![7708, 3516, 5495, 9158, 16655, 16026, 12148]⟩
def t2P6_pwN : Fin 3 → ModSerN 7 := ![⟨![14706, 16806, 242, 4482, 5385, 12851, 16181]⟩, ⟨![12606, 12609, 10131, 11260, 10386, 1116, 14862]⟩, ⟨![8402, 8401, 1626, 14811, 15631, 1240, 11037]⟩]
def t2P6_qvN : Fin 3 → ModSerN 7 := ![⟨![0, 8404, 5110, 3599, 7270, 16250, 9758]⟩, ⟨![0, 16804, 7165, 1942, 13453, 8767, 15685]⟩, ⟨![0, 7, 156, 2310, 8711, 13788, 6451]⟩]
def t2P6_invUM : ModSerN 5 := ⟨![3113, 6633, 7720, 9318, 9011]⟩
def t2P6_vaM : Fin 3 → ModSerN 5 := ![⟨![0, 12607, 10585, 791, 5904]⟩, ⟨![1, 8389, 588, 12968, 179]⟩, ⟨![16805, 28, 9534, 3748, 8028]⟩]
def t2P6_pw5 : Fin 3 → ModSer5 := ![⟨14706, 16806, 242, 4482, 5385⟩, ⟨12606, 12609, 10131, 11260, 10386⟩, ⟨8402, 8401, 1626, 14811, 15631⟩]
def t2P6_va5 : Fin 3 → ModSer5 := ![⟨0, 12607, 10585, 791, 5904⟩, ⟨1, 8389, 588, 12968, 179⟩, ⟨16805, 28, 9534, 3748, 8028⟩]
def t2P6_M5 : Matrix (Fin 3) (Fin 3) ModSer5 := ![![⟨0, 994, 3175, 1258, 8907⟩, ⟨6300, 6240, 2030, 7073, 9414⟩, ⟨8399, 5069, 768, 12534, 6519⟩], ![⟨16803, 14988, 2095, 11641, 6726⟩, ⟨16803, 8727, 12644, 7212, 9518⟩, ⟨8379, 11556, 7170, 7106, 568⟩], ![⟨8409, 8029, 3472, 5903, 13227⟩, ⟨8415, 7939, 11203, 14628, 7523⟩, ⟨8449, 15191, 11257, 13447, 8550⟩]]
def t2P6_invM7 : Matrix (Fin 3) (Fin 3) (ZMod 7) := ![![0, 2, 1], ![0, 3, 6], ![6, 0, 0]]
def t2P6_rhs5 : Fin 3 → ModSer5 := ![⟨0, 15741, 9167, 14872, 3653⟩, ⟨4200, 14787, 13445, 6936, 16659⟩, ⟨8406, 16695, 8331, 15530, 11382⟩]
def t2P6_beta5 : Fin 3 → ModSer5 := ![⟨14006, 9797, 13803, 2185, 10179⟩, ⟨12384, 7075, 9132, 14418, 5476⟩, ⟨9583, 75, 16301, 11714, 4949⟩]
def t2P6_fA5 : Stage2.V 3 ModSer5 := mkV3 ⟨8405, 4228, 14100, 9278, 12064⟩ ⟨3, 63, 3585, 13443, 10639⟩ ⟨16798, 16681, 9625, 13028, 4798⟩ ⟨8399, 12519, 8894, 308, 6685⟩ ⟨3, 0, 0, 0, 0⟩ ⟨8405, 4138, 6578, 2858, 7576⟩ ⟨0, 0, 0, 0, 0⟩ ⟨0, 0, 0, 0, 0⟩ ⟨16801, 16714, 16314, 15090, 9606⟩ ⟨8414, 12825, 14316, 3061, 5929⟩
def t2P6_B3 : Fin 3 → Disk11 := ![.P4, .V0, .V2]
def t2P6_m4 : Fin 3 → ℕ := ![0, 1958, 444]
def t2P6_s5 : Fin 3 → ModSer5 := ![⟨0, 8406, 6694, 4665, 13245⟩, ⟨0, 3781, 7182, 815, 2711⟩, ⟨0, 4701, 5925, 1395, 13003⟩]
def t2P6_pwQ : Fin 3 → TruncSerQ 3 := ![⟨![((-1 : ℚ) / 8), (-1 : ℚ), ((-2021 : ℚ) / 200)]⟩, ⟨![((3 : ℚ) / 4), ((15 : ℚ) / 4), ((234 : ℚ) / 5)]⟩, ⟨![((-3 : ℚ) / 2), ((-5 : ℚ) / 2), ((-547 : ℚ) / 10)]⟩]
def t2P6_qvQ : Fin 3 → TruncSerQ 3 := ![⟨![0, ((1 : ℚ) / 2), ((-3227 : ℚ) / 200)]⟩, ⟨![0, (-3 : ℚ), ((5303 : ℚ) / 50)]⟩, ⟨![0, 7, ((-9007 : ℚ) / 50)]⟩]
def t2P6_vaQ : Fin 3 → TruncSerQ 1 := ![⟨![0]⟩, ⟨![1]⟩, ⟨![(-2 : ℚ)]⟩]
def t2P6_pwQK : Fin 3 → TruncSerQ 1 := ![⟨![((-1 : ℚ) / 8)]⟩, ⟨![((3 : ℚ) / 4)]⟩, ⟨![((-3 : ℚ) / 2)]⟩]
def t2P6_MQ : Matrix (Fin 3) (Fin 3) (TruncSerQ 1) := ![![⟨![0]⟩, ⟨![((-21 : ℚ) / 8)]⟩, ⟨![((-9 : ℚ) / 2)]⟩], ![⟨![(-4 : ℚ)]⟩, ⟨![(-4 : ℚ)]⟩, ⟨![((-49 : ℚ) / 2)]⟩], ![⟨![((11 : ℚ) / 2)]⟩, ⟨![((23 : ℚ) / 2)]⟩, ⟨![((91 : ℚ) / 2)]⟩]]
def t2P6_rhsQ : Fin 3 → TruncSerQ 1 := ![⟨![0]⟩, ⟨![((-7 : ℚ) / 4)]⟩, ⟨![((5 : ℚ) / 2)]⟩]
def t2P6_betaQ : Fin 3 → TruncSerQ 1 := ![⟨![((1 : ℚ) / 6)]⟩, ⟨![((-2 : ℚ) / 19)]⟩, ⟨![((7 : ℚ) / 114)]⟩]
def t2P6_fAQ : Stage2.V 3 (TruncSerQ 1) := mkV3 ⟨![((3 : ℚ) / 2)]⟩ ⟨![3]⟩ ⟨![(-9 : ℚ)]⟩ ⟨![((-9 : ℚ) / 2)]⟩ ⟨![3]⟩ ⟨![((3 : ℚ) / 2)]⟩ ⟨![0]⟩ ⟨![0]⟩ ⟨![(-6 : ℚ)]⟩ ⟨![((21 : ℚ) / 2)]⟩
def t2P6Q_mon (m : Stage2.ReducedMon 3) : Fin 3 → TruncSerQ 1 :=
  match m.1.1, m.1.2.1, m.1.2.2 with
  | 3, 0, 0 => ![⟨![((1 : ℚ) / 2)]⟩, ⟨![((-3 : ℚ) / 2)]⟩, ⟨![((3 : ℚ) / 2)]⟩]
  | 2, 1, 0 => ![⟨![((1 : ℚ) / 4)]⟩, ⟨![((-3 : ℚ) / 4)]⟩, ⟨![1]⟩]
  | 2, 0, 1 => ![⟨![0]⟩, ⟨![((1 : ℚ) / 4)]⟩, ⟨![((-1 : ℚ) / 2)]⟩]
  | 1, 2, 0 => ![⟨![((1 : ℚ) / 8)]⟩, ⟨![((-1 : ℚ) / 2)]⟩, ⟨![1]⟩]
  | 1, 1, 1 => ![⟨![((-1 : ℚ) / 8)]⟩, ⟨![((3 : ℚ) / 4)]⟩, ⟨![(-1 : ℚ)]⟩]
  | 1, 0, 2 => ![⟨![((1 : ℚ) / 8)]⟩, ⟨![((-1 : ℚ) / 2)]⟩, ⟨![((1 : ℚ) / 2)]⟩]
  | 0, 3, 0 => ![⟨![((1 : ℚ) / 8)]⟩, ⟨![((-3 : ℚ) / 4)]⟩, ⟨![((3 : ℚ) / 2)]⟩]
  | 0, 2, 1 => ![⟨![((-1 : ℚ) / 4)]⟩, ⟨![((5 : ℚ) / 4)]⟩, ⟨![((-3 : ℚ) / 2)]⟩]
  | 0, 1, 2 => ![⟨![((1 : ℚ) / 8)]⟩, ⟨![((-1 : ℚ) / 2)]⟩, ⟨![((1 : ℚ) / 2)]⟩]
  | 0, 0, 3 => ![⟨![0]⟩, ⟨![0]⟩, ⟨![0]⟩]
  | _, _, _ => 0
def t2P6Q_x1 : Fin 3 → TruncSerQ 1 := ![⟨![1]⟩, ⟨![(-2 : ℚ)]⟩, ⟨![2]⟩]
def t2P6Q_y1 : Fin 3 → TruncSerQ 1 := ![⟨![0]⟩, ⟨![1]⟩, ⟨![0]⟩]
def t2P6Q_x2 : Fin 3 → TruncSerQ 1 := ![⟨![((3 : ℚ) / 4)]⟩, ⟨![(-2 : ℚ)]⟩, ⟨![2]⟩]
def t2P6Q_x3 : Fin 3 → TruncSerQ 1 := ![⟨![((1 : ℚ) / 2)]⟩, ⟨![((-3 : ℚ) / 2)]⟩, ⟨![((3 : ℚ) / 2)]⟩]
def t2P6Q_y2 : Fin 3 → TruncSerQ 1 := ![⟨![0]⟩, ⟨![0]⟩, ⟨![1]⟩]
def t2P6Q_y3 : Fin 3 → TruncSerQ 1 := ![⟨![((1 : ℚ) / 8)]⟩, ⟨![((-3 : ℚ) / 4)]⟩, ⟨![((3 : ℚ) / 2)]⟩]
def t2P6Q_z2 : Fin 3 → TruncSerQ 1 := ![⟨![((1 : ℚ) / 4)]⟩, ⟨![(-1 : ℚ)]⟩, ⟨![1]⟩]
def t2P6Q_z3 : Fin 3 → TruncSerQ 1 := ![⟨![0]⟩, ⟨![0]⟩, ⟨![0]⟩]
def t2P6Q_xy : Fin 3 → TruncSerQ 1 := ![⟨![((1 : ℚ) / 4)]⟩, ⟨![((-1 : ℚ) / 2)]⟩, ⟨![1]⟩]
lemma t2P6Q_pows :
    (quotOne - quotW + ((0 - 1 : ℤ) : TruncSerQ 1) • t2P6_vaQ) = t2P6Q_x1 ∧
    (quotW - ((0 : ℤ) : TruncSerQ 1) • t2P6_vaQ) = t2P6Q_y1 ∧
    quotPow t2P6_pwQK t2P6Q_x1 2 = t2P6Q_x2 ∧ quotPow t2P6_pwQK t2P6Q_x1 3 = t2P6Q_x3 ∧
    quotPow t2P6_pwQK t2P6Q_y1 2 = t2P6Q_y2 ∧ quotPow t2P6_pwQK t2P6Q_y1 3 = t2P6Q_y3 ∧
    quotPow t2P6_pwQK t2P6_vaQ 2 = t2P6Q_z2 ∧ quotPow t2P6_pwQK t2P6_vaQ 3 = t2P6Q_z3 ∧
    quotMul t2P6_pwQK t2P6Q_x1 t2P6Q_y1 = t2P6Q_xy := by
  have hx2 : quotPow t2P6_pwQK t2P6Q_x1 2 = t2P6Q_x2 := by rw [quotPow_two_occ]; funext k; fin_cases k <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
  have hy2 : quotPow t2P6_pwQK t2P6Q_y1 2 = t2P6Q_y2 := by rw [quotPow_two_occ]; funext k; fin_cases k <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
  have hz2 : quotPow t2P6_pwQK t2P6_vaQ 2 = t2P6Q_z2 := by rw [quotPow_two_occ]; funext k; fin_cases k <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
  refine ⟨by funext k; fin_cases k <;> (simp only [truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel),
    by funext k; fin_cases k <;> (simp only [truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel), hx2,
    by rw [quotPow_three_occ, hx2]; funext k; fin_cases k <;> (apply truncSerQ_eq_of_coeff; decide +kernel), hy2,
    by rw [quotPow_three_occ, hy2]; funext k; fin_cases k <;> (apply truncSerQ_eq_of_coeff; decide +kernel), hz2,
    by rw [quotPow_three_occ, hz2]; funext k; fin_cases k <;> (apply truncSerQ_eq_of_coeff; decide +kernel),
    by funext k; fin_cases k <;> (apply truncSerQ_eq_of_coeff; decide +kernel)⟩
lemma t2P6Q_hmon_a (i : Fin 3) :
    quotMul t2P6_pwQK t2P6Q_x2 t2P6Q_y1 i = t2P6Q_mon ⟨(2, 1, 0), by decide⟩ i ∧
    quotMul t2P6_pwQK t2P6Q_x2 t2P6_vaQ i = t2P6Q_mon ⟨(2, 0, 1), by decide⟩ i ∧
    quotMul t2P6_pwQK t2P6Q_x1 t2P6Q_y2 i = t2P6Q_mon ⟨(1, 2, 0), by decide⟩ i ∧
    quotMul t2P6_pwQK t2P6Q_xy t2P6_vaQ i = t2P6Q_mon ⟨(1, 1, 1), by decide⟩ i := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (fin_cases i <;> (apply truncSerQ_eq_of_coeff; decide +kernel))
lemma t2P6Q_hmon_b (i : Fin 3) :
    quotMul t2P6_pwQK t2P6Q_x1 t2P6Q_z2 i = t2P6Q_mon ⟨(1, 0, 2), by decide⟩ i ∧
    quotMul t2P6_pwQK t2P6Q_y2 t2P6_vaQ i = t2P6Q_mon ⟨(0, 2, 1), by decide⟩ i ∧
    quotMul t2P6_pwQK t2P6Q_y1 t2P6Q_z2 i = t2P6Q_mon ⟨(0, 1, 2), by decide⟩ i := by
  refine ⟨?_, ?_, ?_⟩ <;> (fin_cases i <;> (apply truncSerQ_eq_of_coeff; decide +kernel))
lemma t2P6Q_hmon (m : Stage2.ReducedMon 3) (i : Fin 3) :
    let xQ : Fin 3 → TruncSerQ 1 := quotOne - quotW + ((0 - 1 : ℤ) : TruncSerQ 1) • t2P6_vaQ
    let yQ : Fin 3 → TruncSerQ 1 := quotW - ((0 : ℤ) : TruncSerQ 1) • t2P6_vaQ
    quotMul t2P6_pwQK (quotMul t2P6_pwQK (quotPow t2P6_pwQK xQ m.1.1) (quotPow t2P6_pwQK yQ m.1.2.1))
      (quotPow t2P6_pwQK t2P6_vaQ m.1.2.2) i = t2P6Q_mon m i := by
  dsimp only
  rcases t2P6Q_pows with ⟨hxQ, hyQ, hx2, hx3, hy2, hy3, hz2, hz3, hxy⟩
  rw [hxQ, hyQ]
  rcases m with ⟨⟨a, b, c⟩, hm⟩
  rcases reducedMon3_cases ⟨(a, b, c), hm⟩ with h | h | h | h | h | h | h | h | h | h <;>
    (injection h with ha hb; injection hb with hb hc; subst ha; subst hb; subst hc)
  · simp only [hx3, quotPow_zero_occ, quotMul_quotOne]; rfl
  · simp only [hx2, quotPow_one_occ, quotPow_zero_occ, quotMul_quotOne]; exact (t2P6Q_hmon_a i).1
  · simp only [hx2, quotPow_zero_occ, quotMul_quotOne, quotPow_one_occ]; exact (t2P6Q_hmon_a i).2.1
  · simp only [quotPow_one_occ, hy2, quotPow_zero_occ, quotMul_quotOne]; exact (t2P6Q_hmon_a i).2.2.1
  · simp only [quotPow_one_occ, hxy]; exact (t2P6Q_hmon_a i).2.2.2
  · simp only [quotPow_one_occ, quotPow_zero_occ, quotMul_quotOne, hz2]; exact (t2P6Q_hmon_b i).1
  · simp only [quotPow_zero_occ, hy3, quotOne_quotMul (by omega : 0 < 3), quotMul_quotOne]; rfl
  · simp only [quotPow_zero_occ, hy2, quotOne_quotMul (by omega : 0 < 3), quotPow_one_occ]; exact (t2P6Q_hmon_b i).2.1
  · simp only [quotPow_zero_occ, quotPow_one_occ, quotOne_quotMul (by omega : 0 < 3), hz2]; exact (t2P6Q_hmon_b i).2.2
  · simp only [quotPow_zero_occ, quotOne_quotMul (by omega : 0 < 3), hz3]; rfl
def t2P6_fA0Q : Stage2.V 3 ℚ := mkV3 ((3 : ℚ) / 2) 3 (-9 : ℚ) ((-9 : ℚ) / 2) 3 ((3 : ℚ) / 2) 0 0 (-6 : ℚ) ((21 : ℚ) / 2)
lemma t2P6_he0_R : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t2P6_e0) ∈
    Stage2.homSpace 3 (([0].map (RLineF ℚ_[7])).sum + ([(.P1, 2), (.P5, 1)].map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum) :=
  mem_homSpace_occ [0] (by decide) [(.P1, 2), (.P5, 1)] (by decide) t2P6_e0 (fun l hl => by rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 0 t2P6_e0 1 (by decide) (mkV3 0 0 1 0 1 0 0 0 0 0) (by decide +kernel)) (fun bk hbk hfQ => by rcases List.mem_cons.mp hbk with rfl | hbk; exact pt_le_divHom_truncN_d .P1 2 (by omega) wQ5_P1 1 (TruncSerQ.lin 5 0) toTruncSerQ7_P1_5 t2P6_e0 hfQ (by decide +kernel); rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_k1_int .P5 1 (-1) 1 1 (by simpa using rat_coords_P5) t2P6_e0 hfQ (by decide))
lemma t2P6_hb_R (s : Fin 3) : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t2P6_b s)) ∈
    Stage2.homSpace 3 (([0].map (RLineF ℚ_[7])).sum + ([(.P1, 2), (.P5, 1)].map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum) := by
  fin_cases s
  · exact mem_homSpace_occ [0] (by decide) [(.P1, 2), (.P5, 1)] (by decide) (t2P6_b 0) (fun l hl => by rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 0 (t2P6_b 0) 1 (by decide) (mkV3 0 0 (-4) 0 (-1) 3 0 0 0 0) (by decide +kernel)) (fun bk hbk hfQ => by rcases List.mem_cons.mp hbk with rfl | hbk; exact pt_le_divHom_truncN_d .P1 2 (by omega) wQ5_P1 1 (TruncSerQ.lin 5 0) toTruncSerQ7_P1_5 (t2P6_b 0) hfQ (by decide +kernel); rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_k1_int .P5 1 (-1) 1 1 (by simpa using rat_coords_P5) (t2P6_b 0) hfQ (by decide))
  · exact mem_homSpace_occ [0] (by decide) [(.P1, 2), (.P5, 1)] (by decide) (t2P6_b 1) (fun l hl => by rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 0 (t2P6_b 1) 1 (by decide) (mkV3 0 (-9) (-10) 9 5 3 0 0 9 3) (by decide +kernel)) (fun bk hbk hfQ => by rcases List.mem_cons.mp hbk with rfl | hbk; exact pt_le_divHom_truncN_d .P1 2 (by omega) wQ5_P1 1 (TruncSerQ.lin 5 0) toTruncSerQ7_P1_5 (t2P6_b 1) hfQ (by decide +kernel); rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_k1_int .P5 1 (-1) 1 1 (by simpa using rat_coords_P5) (t2P6_b 1) hfQ (by decide))
  · exact mem_homSpace_occ [0] (by decide) [(.P1, 2), (.P5, 1)] (by decide) (t2P6_b 2) (fun l hl => by rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 0 (t2P6_b 2) 1 (by decide) (mkV3 0 9 (-47) (-9) (-5) (-3) 0 0 (-9) 54) (by decide +kernel)) (fun bk hbk hfQ => by rcases List.mem_cons.mp hbk with rfl | hbk; exact pt_le_divHom_truncN_d .P1 2 (by omega) wQ5_P1 1 (TruncSerQ.lin 5 0) toTruncSerQ7_P1_5 (t2P6_b 2) hfQ (by decide +kernel); rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_k1_int .P5 1 (-1) 1 1 (by simpa using rat_coords_P5) (t2P6_b 2) hfQ (by decide))
lemma t2P6_disj (m : ℤ_[7]) (E : Stage2.Div ℚ_[7])
    (hE : IsChowWDiv 3 E (t2DenW (diskParam .P6 m).1 (diskParam .P6 m).2.1 (diskParam .P6 m).2.2)
      (fun a b c => qcT2ChowW a b c (diskParam .P6 m).1 (diskParam .P6 m).2.1 (diskParam .P6 m).2.2)) :
    Disjoint (([0].map (RLineF ℚ_[7])).sum + (([(.P1, 2), (.P5, 1)] : List (Disk11 × ℤ)).map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum).support E.support ∧
    ∀ (j : Fin 3) (m' : ℤ_[7]), Stage2.ptPlace (diskParamPt (t2P6_B3 j) m') ∉ E.support := by
  have hpoly : ∃ chowP : Polynomial (Polynomial ℚ_[7]), ∀ t c : ℚ_[7],
      qcT2ChowW (-t) 1 c (diskParam .P6 m).1 (diskParam .P6 m).2.1 (diskParam .P6 m).2.2 = (chowP.eval (Polynomial.C c)).eval t :=
    let ⟨P, hP, _, _⟩ := t2_chow_poly_spec .P6 0 m; ⟨P, hP⟩
  constructor
  · refine disjoint_R_eff_E ([0] : List (Fin 4)) ([(.P1, 2), (.P5, 1)] : List (Disk11 × ℤ)) E ?_ ?_
    · intro l hl; rcases List.mem_singleton.mp hl with rfl
      exact (hE.disjoint_RLineF_of_chowW_ne_zero hpoly 0 0 3 1 one_ne_zero goldLine_Q7_eq_smul_0 (by simpa using t2ChowW_ne_zero_of_mod7 .P6 m 0 1 3 (by decide +kernel))).symm
    · intro bk hbk; rcases List.mem_cons.mp hbk with rfl | hbk
      · exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P1 0 (0 : ℚ_[7]) (by simpa using t2ChowW_pt_ne_zero_of_mod7 .P6 .P1 m 0 0 (by decide +kernel))
      · rcases List.mem_singleton.mp hbk with rfl
        exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P5 0 (0 : ℚ_[7]) (by simpa using t2ChowW_pt_ne_zero_of_mod7 .P6 .P5 m 0 0 (by decide +kernel))
  · intro j m'; fin_cases j
    · exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P4 m' (0 : ℚ_[7]) (by simpa using t2ChowW_pt_ne_zero_of_mod7 .P6 .P4 m m' 0 (by decide +kernel))
    · exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .V0 m' (0 : ℚ_[7]) (by simpa using t2ChowW_pt_ne_zero_of_mod7 .P6 .V0 m m' 0 (by decide +kernel))
    · exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .V2 m' (0 : ℚ_[7]) (by simpa using t2ChowW_pt_ne_zero_of_mod7 .P6 .V2 m m' 0 (by decide +kernel))
lemma t2P6_pwqv_mod :
    (∀ i, toModSerN 7 (t2PwPS .P6 0 i) = t2P6_pwN i) ∧ (∀ i, toModSerN 7 (t2QvPS .P6 0 i) = t2P6_qvN i) := by
  let xL : ModSerN 7 := ⟨![1, 0, 0, 0, 0, 0, 0]⟩
  let yL : ModSerN 7 := ⟨![3362, 13447, 4427, 1739, 5926, 8435, 14155]⟩
  let zL : ModSerN 7 := ⟨![13446, 1, 0, 0, 0, 0, 0]⟩
  have hcL : toModSerN 7 (diskSpec .P6).xPS = xL ∧ toModSerN 7 (diskSpec .P6).yPS = yL ∧ toModSerN 7 (diskSpec .P6).zPS = zL := by
    have hc0 : toModSerN 7 (diskSpec .P6).xPS = (1 : ModSerN 7) ∧ toModSerN 7 (diskSpec .P6).yPS = w7_P6_occ ∧ toModSerN 7 (diskSpec .P6).zPS = (ModSerN.lin 7 13446) := toModSerN7_coords_P6
    exact ⟨hc0.1.trans (by apply modSerN_eq_of_coeff; decide +kernel), hc0.2.1.trans (by apply modSerN_eq_of_coeff; decide +kernel), hc0.2.2.trans (by apply modSerN_eq_of_coeff; decide +kernel)⟩
  have hM_x2 : (xL : ModSerN 7) ^ 2 = ⟨![1, 0, 0, 0, 0, 0, 0]⟩ := by apply modSerN_eq_of_coeff; decide +kernel
  have hM_x3 : (xL : ModSerN 7) ^ 3 = ⟨![1, 0, 0, 0, 0, 0, 0]⟩ := by rw [pow_succ, hM_x2]; apply modSerN_eq_of_coeff; decide +kernel
  have hM_x4 : (xL : ModSerN 7) ^ 4 = ⟨![1, 0, 0, 0, 0, 0, 0]⟩ := by rw [pow_succ, hM_x3]; apply modSerN_eq_of_coeff; decide +kernel
  have hM_y2 : (yL : ModSerN 7) ^ 2 = ⟨![8740, 12775, 14054, 11121, 9986, 5079, 3201]⟩ := by apply modSerN_eq_of_coeff; decide +kernel
  have hM_y3 : (yL : ModSerN 7) ^ 3 = ⟨![5244, 3094, 8415, 4159, 10042, 13310, 10261]⟩ := by rw [pow_succ, hM_y2]; apply modSerN_eq_of_coeff; decide +kernel
  have hM_y4 : (yL : ModSerN 7) ^ 4 = ⟨![16592, 9198, 656, 3463, 16045, 14061, 8096]⟩ := by rw [pow_succ, hM_y3]; apply modSerN_eq_of_coeff; decide +kernel
  have hM_z2 : (zL : ModSerN 7) ^ 2 = ⟨![2017, 10085, 1, 0, 0, 0, 0]⟩ := by apply modSerN_eq_of_coeff; decide +kernel
  have hM_z3 : (zL : ModSerN 7) ^ 3 = ⟨![10891, 6051, 6724, 1, 0, 0, 0]⟩ := by rw [pow_succ, hM_z2]; apply modSerN_eq_of_coeff; decide +kernel
  have hM_z4 : (zL : ModSerN 7) ^ 4 = ⟨![995, 9950, 12102, 3363, 1, 0, 0]⟩ := by rw [pow_succ, hM_z3]; apply modSerN_eq_of_coeff; decide +kernel
  have hM_den : t2DenW (xL : ModSerN 7) yL zL = ⟨![10669, 8251, 2762, 16720, 610, 9455, 8412]⟩ := by
    dsimp only [t2DenW]; rw [hM_x2, hM_x3, hM_x4, hM_y2, hM_y3, hM_y4, hM_z2, hM_z3, hM_z4]; simp only [modSerN_ofNat]; apply modSerN_eq_of_coeff; decide +kernel
  have hM_e1 : t2E1w (xL : ModSerN 7) yL zL = ⟨![0, 7455, 7807, 1872, 5709, 1295, 2213]⟩ := by
    dsimp only [t2E1w]; rw [hM_x2, hM_x3, hM_y2, hM_y3, hM_y4, hM_z2, hM_z3, hM_z4]; simp only [modSerN_ofNat]; apply modSerN_eq_of_coeff; decide +kernel
  have hM_e2 : t2E2w (xL : ModSerN 7) yL zL = ⟨![0, 8331, 8285, 2817, 3908, 6357, 3898]⟩ := by
    dsimp only [t2E2w]; rw [hM_x2, hM_y2, hM_y3, hM_y4, hM_z2, hM_z3, hM_z4]; simp only [modSerN_ofNat]; apply modSerN_eq_of_coeff; decide +kernel
  have hM_e3 : t2E3w (xL : ModSerN 7) yL zL = ⟨![0, 6869, 9283, 12017, 11611, 6978, 12216]⟩ := by
    dsimp only [t2E3w]; rw [hM_x2, hM_y2, hM_y3, hM_y4, hM_z2, hM_z3, hM_z4]; simp only [modSerN_ofNat]; apply modSerN_eq_of_coeff; decide +kernel
  have hM_e1y : t2E1yw (xL : ModSerN 7) yL zL = ⟨![7600, 5435, 13397, 11893, 12416, 845, 9889]⟩ := by
    dsimp only [t2E1yw]; rw [hM_x2, hM_x3, hM_y2, hM_y3, hM_y4, hM_z2, hM_z3, hM_z4]; simp only [modSerN_ofNat]; apply modSerN_eq_of_coeff; decide +kernel
  have hM_e2y : t2E2yw (xL : ModSerN 7) yL zL = ⟨![3800, 12583, 13826, 3861, 16154, 8155, 2376]⟩ := by
    dsimp only [t2E2yw]; rw [hM_x2, hM_x3, hM_y2, hM_y3, hM_y4, hM_z2, hM_z3, hM_z4]; simp only [modSerN_ofNat]; apply modSerN_eq_of_coeff; decide +kernel
  have hM_e3y : t2E3yw (xL : ModSerN 7) yL zL = ⟨![11838, 1196, 2371, 5600, 13053, 4866, 1314]⟩ := by
    dsimp only [t2E3yw]; rw [hM_x2, hM_y2, hM_y3, hM_y4, hM_z2, hM_z3, hM_z4]; simp only [modSerN_ofNat]; apply modSerN_eq_of_coeff; decide +kernel
  have hM_m11 : qcT2M11w (xL : ModSerN 7) yL zL = ⟨![0, 15200, 2797, 3923, 4007, 6319, 2741]⟩ := by
    dsimp only [qcT2M11w]; rw [hM_x2, hM_y2, hM_y3, hM_y4, hM_z2, hM_z3, hM_z4]; simp only [modSerN_ofNat]; apply modSerN_eq_of_coeff; decide +kernel
  have hM_m12 : qcT2M12w (xL : ModSerN 7) yL zL = ⟨![0, 13738, 9211, 5771, 1005, 7850, 3772]⟩ := by
    dsimp only [qcT2M12w]; rw [hM_x2, hM_y2, hM_y3, hM_y4, hM_z2, hM_z3, hM_z4]; simp only [modSerN_ofNat]; apply modSerN_eq_of_coeff; decide +kernel
  have hM_m21 : qcT2M21w (xL : ModSerN 7) yL zL = ⟨![0, 8769, 10711, 933, 2256, 8184, 13343]⟩ := by
    dsimp only [qcT2M21w]; rw [hM_x2, hM_y2, hM_y3, hM_y4, hM_z2, hM_z3, hM_z4]; simp only [modSerN_ofNat]; apply modSerN_eq_of_coeff; decide +kernel
  exact toModSerN_t2PwQv (by omega : 0 < 7) .P6 0 xL yL zL t2P6_invDN hcL (by rw [hM_den]; apply modSerN_eq_of_coeff; decide +kernel) t2P6_pwN t2P6_qvN (fun i => match i with | 0 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; rw [hM_e3y, hM_m12, hM_m21, hM_e3]; simp only [modSerN_intCast]; apply modSerN_eq_of_coeff; decide +kernel | 1 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; rw [hM_e2y, hM_m11, hM_e2]; simp only [modSerN_intCast]; apply modSerN_eq_of_coeff; decide +kernel | 2 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; rw [hM_e1y, hM_e1]; simp only [modSerN_intCast]; apply modSerN_eq_of_coeff; decide +kernel) (fun i => match i with | 0 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; rw [hM_m12, hM_m21, hM_e3]; simp only [modSerN_ofNat, modSerN_intCast]; apply modSerN_eq_of_coeff; decide +kernel | 1 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; rw [hM_m11, hM_e2]; simp only [modSerN_ofNat, modSerN_intCast]; apply modSerN_eq_of_coeff; decide +kernel | 2 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; rw [hM_e1]; apply modSerN_eq_of_coeff; decide +kernel)
lemma t2P6_pwqv_q :
    (∀ i, toTruncSerQ7Hom 3 (t2PwPS .P6 0 i) = truncSerQToQ7 3 (t2P6_pwQ i)) ∧ (∀ i, toTruncSerQ7Hom 3 (t2QvPS .P6 0 i) = truncSerQToQ7 3 (t2P6_qvQ i)) := by
  let xL : TruncSerQ 3 := ⟨![1, 0, 0]⟩
  let yL : TruncSerQ 3 := ⟨![((3 : ℚ) / 5), ((7 : ℚ) / 5), ((-1256 : ℚ) / 125)]⟩
  let zL : TruncSerQ 3 := ⟨![((2 : ℚ) / 5), 1, 0]⟩
  have hcL : toTruncSerQ7Hom 3 (diskSpec .P6).xPS = truncSerQToQ7 3 xL ∧ toTruncSerQ7Hom 3 (diskSpec .P6).yPS = truncSerQToQ7 3 yL ∧ toTruncSerQ7Hom 3 (diskSpec .P6).zPS = truncSerQToQ7 3 zL := by
    have hc0 : toTruncSerQ7Hom 3 (diskSpec .P6).xPS = truncSerQToQ7 3 1 ∧ toTruncSerQ7Hom 3 (diskSpec .P6).yPS = truncSerQToQ7 3 wQ3_P6 ∧ toTruncSerQ7Hom 3 (diskSpec .P6).zPS = truncSerQToQ7 3 (TruncSerQ.lin 3 ((2 : ℚ) / 5)) := toTruncSerQ7_P6_3
    exact ⟨hc0.1.trans (congrArg (truncSerQToQ7 3) (by apply truncSerQ_eq_of_coeff; decide +kernel)), hc0.2.1.trans (congrArg (truncSerQToQ7 3) (by apply truncSerQ_eq_of_coeff; decide +kernel)), hc0.2.2.trans (congrArg (truncSerQToQ7 3) (by apply truncSerQ_eq_of_coeff; decide +kernel))⟩
  have hQ_x2 : (xL : TruncSerQ 3) ^ 2 = ⟨![1, 0, 0]⟩ := by apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_x3 : (xL : TruncSerQ 3) ^ 3 = ⟨![1, 0, 0]⟩ := by rw [pow_succ, hQ_x2]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_x4 : (xL : TruncSerQ 3) ^ 4 = ⟨![1, 0, 0]⟩ := by rw [pow_succ, hQ_x3]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_y2 : (yL : TruncSerQ 3) ^ 2 = ⟨![((9 : ℚ) / 25), ((42 : ℚ) / 25), ((-6311 : ℚ) / 625)]⟩ := by apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_y3 : (yL : TruncSerQ 3) ^ 3 = ⟨![((27 : ℚ) / 125), ((189 : ℚ) / 125), ((-22887 : ℚ) / 3125)]⟩ := by rw [pow_succ, hQ_y2]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_y4 : (yL : TruncSerQ 3) ^ 4 = ⟨![((81 : ℚ) / 625), ((756 : ℚ) / 625), ((-69498 : ℚ) / 15625)]⟩ := by rw [pow_succ, hQ_y3]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_z2 : (zL : TruncSerQ 3) ^ 2 = ⟨![((4 : ℚ) / 25), ((4 : ℚ) / 5), 1]⟩ := by apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_z3 : (zL : TruncSerQ 3) ^ 3 = ⟨![((8 : ℚ) / 125), ((12 : ℚ) / 25), ((6 : ℚ) / 5)]⟩ := by rw [pow_succ, hQ_z2]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_z4 : (zL : TruncSerQ 3) ^ 4 = ⟨![((16 : ℚ) / 625), ((32 : ℚ) / 125), ((24 : ℚ) / 25)]⟩ := by rw [pow_succ, hQ_z3]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_den : t2DenW (xL : TruncSerQ 3) yL zL = ⟨![((5872 : ℚ) / 125), ((232424 : ℚ) / 625), ((-131065112 : ℚ) / 15625)]⟩ := by
    dsimp only [t2DenW]; rw [hQ_x2, hQ_x3, hQ_x4, hQ_y2, hQ_y3, hQ_y4, hQ_z2, hQ_z3, hQ_z4]; simp only [truncSerQ_ofNat]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_e1 : t2E1w (xL : TruncSerQ 3) yL zL = ⟨![0, ((41104 : ℚ) / 125), ((-18309712 : ℚ) / 3125)]⟩ := by
    dsimp only [t2E1w]; rw [hQ_x2, hQ_x3, hQ_y2, hQ_y3, hQ_y4, hQ_z2, hQ_z3, hQ_z4]; simp only [truncSerQ_ofNat]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_e2 : t2E2w (xL : TruncSerQ 3) yL zL = ⟨![0, ((16148 : ℚ) / 125), ((-4647694 : ℚ) / 3125)]⟩ := by
    dsimp only [t2E2w]; rw [hQ_x2, hQ_y2, hQ_y3, hQ_y4, hQ_z2, hQ_z3, hQ_z4]; simp only [truncSerQ_ofNat]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_e3 : t2E3w (xL : TruncSerQ 3) yL zL = ⟨![0, ((1468 : ℚ) / 125), ((-352454 : ℚ) / 3125)]⟩ := by
    dsimp only [t2E3w]; rw [hQ_x2, hQ_y2, hQ_y3, hQ_y4, hQ_z2, hQ_z3, hQ_z4]; simp only [truncSerQ_ofNat]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_e1y : t2E1yw (xL : TruncSerQ 3) yL zL = ⟨![((8808 : ℚ) / 125), ((422036 : ℚ) / 625), ((-141921368 : ℚ) / 15625)]⟩ := by
    dsimp only [t2E1yw]; rw [hQ_x2, hQ_x3, hQ_y2, hQ_y3, hQ_y4, hQ_z2, hQ_z3, hQ_z4]; simp only [truncSerQ_ofNat]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_e2y : t2E2yw (xL : TruncSerQ 3) yL zL = ⟨![((4404 : ℚ) / 125), ((284418 : ℚ) / 625), ((-42157884 : ℚ) / 15625)]⟩ := by
    dsimp only [t2E2yw]; rw [hQ_x2, hQ_x3, hQ_y2, hQ_y3, hQ_y4, hQ_z2, hQ_z3, hQ_z4]; simp only [truncSerQ_ofNat]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_e3y : t2E3yw (xL : TruncSerQ 3) yL zL = ⟨![((734 : ℚ) / 125), ((58413 : ℚ) / 625), ((-3155469 : ℚ) / 15625)]⟩ := by
    dsimp only [t2E3yw]; rw [hQ_x2, hQ_y2, hQ_y3, hQ_y4, hQ_z2, hQ_z3, hQ_z4]; simp only [truncSerQ_ofNat]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_m11 : qcT2M11w (xL : TruncSerQ 3) yL zL = ⟨![0, ((17616 : ℚ) / 125), ((-12083248 : ℚ) / 3125)]⟩ := by
    dsimp only [qcT2M11w]; rw [hQ_x2, hQ_y2, hQ_y3, hQ_y4, hQ_z2, hQ_z3, hQ_z4]; simp only [truncSerQ_ofNat]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_m12 : qcT2M12w (xL : TruncSerQ 3) yL zL = ⟨![0, ((2936 : ℚ) / 125), ((-1787558 : ℚ) / 3125)]⟩ := by
    dsimp only [qcT2M12w]; rw [hQ_x2, hQ_y2, hQ_y3, hQ_y4, hQ_z2, hQ_z3, hQ_z4]; simp only [truncSerQ_ofNat]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_m21 : qcT2M21w (xL : TruncSerQ 3) yL zL = ⟨![0, ((734 : ℚ) / 25), ((-297337 : ℚ) / 625)]⟩ := by
    dsimp only [qcT2M21w]; rw [hQ_x2, hQ_y2, hQ_y3, hQ_y4, hQ_z2, hQ_z3, hQ_z4]; simp only [truncSerQ_ofNat]; apply truncSerQ_eq_of_coeff; decide +kernel
  exact toTruncSerQ7_t2PwQv_mul .P6 0 xL yL zL hcL t2P6_pwQ t2P6_qvQ (fun i => match i with | 0 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; rw [hQ_den, hQ_e3y, hQ_m12, hQ_m21, hQ_e3]; simp only [truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 1 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; rw [hQ_den, hQ_e2y, hQ_m11, hQ_e2]; simp only [truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 2 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; rw [hQ_den, hQ_e1y, hQ_e1]; simp only [truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel) (fun i => match i with | 0 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; rw [hQ_den, hQ_m12, hQ_m21, hQ_e3]; simp only [truncSerQ_ofNat, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 1 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; rw [hQ_den, hQ_m11, hQ_e2]; simp only [truncSerQ_ofNat, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 2 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; rw [hQ_den, hQ_e1]; apply truncSerQ_eq_of_coeff; decide +kernel)
def t2P6_pwQr : Fin 3 → TruncSerQ 2 := ![⟨![((-1 : ℚ) / 8), (-1 : ℚ)]⟩, ⟨![((3 : ℚ) / 4), ((15 : ℚ) / 4)]⟩, ⟨![((-3 : ℚ) / 2), ((-5 : ℚ) / 2)]⟩]
def t2P6_qvQr : Fin 3 → TruncSerQ 2 := ![⟨![0, ((1 : ℚ) / 2)]⟩, ⟨![0, (-3 : ℚ)]⟩, ⟨![0, 7]⟩]
def t2P6_qm_Qr : Matrix (Fin 3) (Fin 3) (TruncSerQ 2) := ![![⟨![((3 : ℚ) / 4), ((15 : ℚ) / 4)]⟩, ⟨![((3 : ℚ) / 8), 3]⟩, ⟨![((3 : ℚ) / 16), ((29 : ℚ) / 16)]⟩], ![⟨![(-3 : ℚ), (-5 : ℚ)]⟩, ⟨![((-3 : ℚ) / 2), ((-15 : ℚ) / 2)]⟩, ⟨![((-3 : ℚ) / 4), ((-9 : ℚ) / 2)]⟩], ![⟨![3, 0]⟩, ⟨![((3 : ℚ) / 2), ((5 : ℚ) / 2)]⟩, ⟨![((3 : ℚ) / 4), 0]⟩]]
def t2P6_adj_Qr : Matrix (Fin 3) (Fin 3) (TruncSerQ 2) := ![![⟨![0, 3]⟩, ⟨![0, ((15 : ℚ) / 16)]⟩, ⟨![0, ((3 : ℚ) / 16)]⟩], ![⟨![0, ((-39 : ℚ) / 4)]⟩, ⟨![0, ((-21 : ℚ) / 8)]⟩, ⟨![0, ((-3 : ℚ) / 16)]⟩], ![⟨![0, ((15 : ℚ) / 2)]⟩, ⟨![0, ((3 : ℚ) / 2)]⟩, ⟨![0, ((-3 : ℚ) / 8)]⟩]]
lemma t2P6_chow_Qr :
    (quotMulMat t2P6_pwQr (quotDeriv t2P6_pwQr)).det = 0 ∧ ∀ i, quotAdj t2P6_pwQr (quotDeriv t2P6_pwQr) t2P6_qvQr i = 0 := by
  have hQM_Qr : quotMulMat t2P6_pwQr (quotDeriv t2P6_pwQr) = t2P6_qm_Qr := by
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
  have hAdj_Qr : t2P6_qm_Qr.adjugate = t2P6_adj_Qr := by
    rw [Matrix.adjugate_fin_three]; apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
  have hDet_Qr : t2P6_qm_Qr.det = (t2P6_qm_Qr * t2P6_adj_Qr) 0 0 := by
    rw [← hAdj_Qr, Matrix.mul_adjugate]; simp
  exact ⟨by rw [hQM_Qr, hDet_Qr]; apply truncSerQ_eq_of_coeff; decide +kernel, fun i => by unfold quotAdj; rw [hQM_Qr, hAdj_Qr]; fin_cases i <;> (apply truncSerQ_eq_of_coeff; decide +kernel)⟩
def t2P6_qm_M : Matrix (Fin 3) (Fin 3) (ModSerN 7) := ![![⟨![12606, 12609, 10131, 11260, 10386, 1116, 14862]⟩, ⟨![6303, 3, 16081, 3361, 652, 11868, 1878]⟩, ⟨![11555, 5254, 3638, 16506, 15002, 16568, 10454]⟩], ![⟨![16804, 16802, 3252, 12815, 14455, 2480, 5267]⟩, ⟨![8402, 8396, 13352, 11094, 12842, 14575, 3890]⟩, ⟨![4201, 8399, 12599, 16165, 1123, 838, 13842]⟩], ![⟨![3, 0, 0, 0, 0, 0, 0]⟩, ⟨![8405, 8406, 15181, 1996, 1176, 15567, 5770]⟩, ⟨![12606, 0, 12682, 8952, 14720, 13245, 6594]⟩]]
def t2P6_adj_M : Matrix (Fin 3) (Fin 3) (ModSerN 7) := ![![⟨![0, 3, 8700, 14686, 12011, 11860, 4837]⟩, ⟨![0, 7354, 11975, 10467, 2901, 4369, 16397]⟩, ⟨![0, 11555, 16101, 11544, 14316, 15636, 14206]⟩], ![⟨![0, 4192, 6176, 7299, 12532, 14827, 15776]⟩, ⟨![0, 6300, 1994, 4795, 7624, 4446, 3126]⟩, ⟨![0, 5252, 5710, 3532, 3586, 16512, 15710]⟩], ![⟨![0, 8411, 11705, 4616, 8139, 9356, 16536]⟩, ⟨![0, 8405, 11147, 6080, 2427, 7767, 791]⟩, ⟨![0, 10504, 6113, 14133, 13979, 501, 8844]⟩]]
lemma t2P6_chow_M :
    ModSerN.divXPow 2 (quotMulMat t2P6_pwN (quotDeriv t2P6_pwN)).det * t2P6_invUM = 1 ∧ ∀ i, t2P6_invUM * ModSerN.divXPow 2 (quotAdj t2P6_pwN (quotDeriv t2P6_pwN) t2P6_qvN i) = t2P6_vaM i := by
  have hQM_M : quotMulMat t2P6_pwN (quotDeriv t2P6_pwN) = t2P6_qm_M := by
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> (apply modSerN_eq_of_coeff; decide +kernel)
  have hAdj_M : t2P6_qm_M.adjugate = t2P6_adj_M := by
    rw [Matrix.adjugate_fin_three]; apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> (apply modSerN_eq_of_coeff; decide +kernel)
  have hDet_M : t2P6_qm_M.det = (t2P6_qm_M * t2P6_adj_M) 0 0 := by
    rw [← hAdj_M, Matrix.mul_adjugate]; simp
  have hdivD_M : ModSerN.divXPow 2 t2P6_qm_M.det = (⟨![3153, 7832, 868, 7261, 15760]⟩ : ModSerN 5) := by
    rw [hDet_M]; apply modSerN_eq_of_coeff; decide +kernel
  have hdivR_M : ∀ i : Fin 3, ModSerN.divXPow 2 (t2P6_adj_M.mulVec t2P6_qvN i) = (![⟨![0, 1316, 9509, 895, 6148]⟩, ⟨![3153, 4131, 10147, 8253, 2712]⟩, ⟨![10501, 5392, 8855, 8692, 3635]⟩] : Fin 3 → ModSerN 5) i := fun i => by
    fin_cases i <;> (apply modSerN_eq_of_coeff; decide +kernel)
  exact ⟨by rw [hQM_M, hdivD_M]; apply modSerN_eq_of_coeff; decide +kernel, fun i => by unfold quotAdj; rw [hQM_M, hAdj_M, hdivR_M i]; fin_cases i <;> (apply modSerN_eq_of_coeff; decide +kernel)⟩
def t2P6_qm_Qfull : Matrix (Fin 3) (Fin 3) (TruncSerQ 3) := ![![⟨![((3 : ℚ) / 4), ((15 : ℚ) / 4), ((234 : ℚ) / 5)]⟩, ⟨![((3 : ℚ) / 8), 3, ((6063 : ℚ) / 200)]⟩, ⟨![((3 : ℚ) / 16), ((29 : ℚ) / 16), ((4899 : ℚ) / 200)]⟩], ![⟨![(-3 : ℚ), (-5 : ℚ), ((-547 : ℚ) / 5)]⟩, ⟨![((-3 : ℚ) / 2), ((-15 : ℚ) / 2), ((-468 : ℚ) / 5)]⟩, ⟨![((-3 : ℚ) / 4), ((-9 : ℚ) / 2), ((-18057 : ℚ) / 200)]⟩], ![⟨![3, 0, 0]⟩, ⟨![((3 : ℚ) / 2), ((5 : ℚ) / 2), ((547 : ℚ) / 10)]⟩, ⟨![((3 : ℚ) / 4), 0, ((307 : ℚ) / 4)]⟩]]
def t2P6_adj_Qfull : Matrix (Fin 3) (Fin 3) (TruncSerQ 3) := ![![⟨![0, 3, ((951 : ℚ) / 400)]⟩, ⟨![0, ((15 : ℚ) / 16), ((1 : ℚ) / 80)]⟩, ⟨![0, ((3 : ℚ) / 16), ((-3531 : ℚ) / 1600)]⟩], ![⟨![0, ((-39 : ℚ) / 4), ((8289 : ℚ) / 200)]⟩, ⟨![0, ((-21 : ℚ) / 8), ((7671 : ℚ) / 400)]⟩, ⟨![0, ((-3 : ℚ) / 16), ((13303 : ℚ) / 800)]⟩], ![⟨![0, ((15 : ℚ) / 2), ((-599 : ℚ) / 10)]⟩, ⟨![0, ((3 : ℚ) / 2), ((-5931 : ℚ) / 200)]⟩, ⟨![0, ((-3 : ℚ) / 8), ((-4311 : ℚ) / 200)]⟩]]
lemma t2P6_chow_Qfull :
    ∀ i, TruncSerQ.divXPow 2 (quotMulMat t2P6_pwQ (quotDeriv t2P6_pwQ)).det * t2P6_vaQ i = TruncSerQ.divXPow 2 (quotAdj t2P6_pwQ (quotDeriv t2P6_pwQ) t2P6_qvQ i) := by
  have hQM_Qfull : quotMulMat t2P6_pwQ (quotDeriv t2P6_pwQ) = t2P6_qm_Qfull := by
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
  have hAdj_Qfull : t2P6_qm_Qfull.adjugate = t2P6_adj_Qfull := by
    rw [Matrix.adjugate_fin_three]; apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
  have hDet_Qfull : t2P6_qm_Qfull.det = (t2P6_qm_Qfull * t2P6_adj_Qfull) 0 0 := by
    rw [← hAdj_Qfull, Matrix.mul_adjugate]; simp
  have hdivD_Qfull : TruncSerQ.divXPow 2 t2P6_qm_Qfull.det = (⟨![((27 : ℚ) / 16)]⟩ : TruncSerQ 1) := by
    rw [hDet_Qfull]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hdivR_Qfull : ∀ i : Fin 3, TruncSerQ.divXPow 2 (t2P6_adj_Qfull.mulVec t2P6_qvQ i) = (![⟨![0]⟩, ⟨![((27 : ℚ) / 16)]⟩, ⟨![((-27 : ℚ) / 8)]⟩] : Fin 3 → TruncSerQ 1) i := fun i => by
    fin_cases i <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
  intro i; unfold quotAdj; rw [hQM_Qfull, hAdj_Qfull, hdivD_Qfull, hdivR_Qfull i]; fin_cases i <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
theorem t2P6_cert :
    ∃ (vA : Fin 3 → PowerSeries ℤ_[7])
      (hM_det : PadicInt.toZMod (PowerSeries.constantCoeff (chowEvalMat 0 (t2PwPS .P6 0) vA (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t2P6_b s))).det) ≠ 0)
      (m0 : Fin 3 → ℤ_[7])
      (h0 : ∀ j, evalPS (7 * m0 j) (dvd_mul_right 7 (m0 j)) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff (chowMovingF 0 (t2PwPS .P6 0) vA (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t2P6_e0) (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t2P6_b s)) hM_det)) (t2P6_B3 j)) = 0)
      (h1 : ∀ j, PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS (m0 j) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff (chowMovingF 0 (t2PwPS .P6 0) vA (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t2P6_e0) (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t2P6_b s)) hM_det)) (t2P6_B3 j)))) ≠ 0),
      let fA := chowMovingF 0 (t2PwPS .P6 0) vA (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t2P6_e0) (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t2P6_b s)) hM_det
      (∀ e, toModSer5 (fA e) = t2P6_fA5 e) ∧
      (∀ j, PadicInt.toZModPow 4 (m0 j) = (t2P6_m4 j : ZMod (7 ^ 4))) ∧
      (∀ j, toModSer5 (henselRootPSFrom 3 fA (t2P6_B3 j) (m0 j) (h0 j) (h1 j)) = t2P6_s5 j) ∧
      (∀ e, toTruncSerQ7Hom 1 (fA e) = truncSerQToQ7 1 (t2P6_fAQ e)) ∧
      (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 PowerSeries.constantCoeff fA) = Stage2.mapV 3 (Rat.castHom ℚ_[7]) t2P6_fA0Q) ∧
      (∀ (m : ℤ_[7]), m ≠ 0 → ∀ (E : Stage2.Div ℚ_[7]) (hE : IsChowWDiv 3 E (t2DenW (diskParam .P6 m).1 (diskParam .P6 m).2.1 (diskParam .P6 m).2.2) (fun a b c => qcT2ChowW a b c (diskParam .P6 m).1 (diskParam .P6 m).2.1 (diskParam .P6 m).2.2)), (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA (diskSpec .P6).xPS (diskSpec .P6).yPS (diskSpec .P6).zPS) : ℚ_[7]) ≠ 0 → (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA 1 0 0) : ℚ_[7]) ≠ 0 → let mB : Fin 3 → ℤ_[7] := fun j => m0 j + m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSFromTilde 3 fA (t2P6_B3 j) (m0 j) (h0 j) (h1 j)); (∀ j : Fin 3, mod5To4 (PadicInt.toZModPow 5 (mB j)) = mod5To4 (henselM5 (t2P6_m4 j) (t2P6_s5 j) (PadicInt.toZModPow 5 m))) ∧ Disjoint (ptDiv0Q7 .P6 m).1.support (subD0Q7 3 E hE.deg).1.support ∧ h7LocQ7 (ptDiv0Q7 .P6 m) (subD0Q7 3 E hE.deg) = log7 (((evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA (diskSpec .P6).xPS (diskSpec .P6).yPS (diskSpec .P6).zPS) : ℚ_[7]) / (((diskParam .P6 m).1 : ℚ_[7]) + (diskParam .P6 m).2.1 + (diskParam .P6 m).2.2) ^ 3) / (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA 1 0 0) : ℚ_[7])) + (([0].length : ℤ) - 3) * h7LocQ7 (ptDiv0Q7 .P6 m) baseOffsetQ7 + ([0].map (fun l => h7LocQ7 (ptDiv0Q7 .P6 m) (rlineWDiv l))).sum - ([(.P1, (2 : ℤ)), (.P5, (1 : ℤ))].map (fun (bk : Disk11 × ℤ) => (bk.2 : ℤ_[7]) * h7LocQ7 (ptDiv0Q7 .P6 m) (baseAltQ7 bk.1))).sum - ∑ j : Fin 3, (h7LocQ7 (ptDiv0Q7 .P6 m) (baseAltQ7 (t2P6_B3 j)) + h7LocQ7 (ptDiv0Q7 .P6 m) ⟨tinyDiv [(t2P6_B3 j, mB j, 0)], degDiv_tinyDiv _⟩)) := by
  rcases t2P6_pwqv_mod with ⟨hPwN, hQvN⟩
  rcases t2P6_pwqv_q with ⟨hPwQ_full, hQvQ_full⟩
  have hPwQ_r : ∀ i, toTruncSerQ7Hom 2 (t2PwPS .P6 0 i) = truncSerQToQ7 2 (t2P6_pwQr i) := fun i => by
    rw [toTruncSerQ7_trunc (by decide : 2 ≤ 3) _ _ (hPwQ_full i)]; congr 1; fin_cases i <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
  have hQvQ_r : ∀ i, toTruncSerQ7Hom 2 (t2QvPS .P6 0 i) = truncSerQToQ7 2 (t2P6_qvQr i) := fun i => by
    rw [toTruncSerQ7_trunc (by decide : 2 ≤ 3) _ _ (hQvQ_full i)]; congr 1; fin_cases i <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
  rcases certify_chowVA_pos (by omega : 0 < 5) (t2PwPS .P6 0) (t2QvPS .P6 0) t2P6_pwQr t2P6_qvQr hPwQ_r hQvQ_r t2P6_chow_Qr.1 t2P6_chow_Qr.2 t2P6_pwN t2P6_qvN hPwN hQvN t2P6_invUM t2P6_vaM t2P6_chow_M.1 t2P6_chow_M.2 with ⟨hD_lt, hD_u, hR_lt, hVAM, hVA_pos⟩
  let vA := chowVA 2 (t2PwPS .P6 0) (t2QvPS .P6 0) hD_lt hD_u hR_lt
  have hPw5 : ∀ i, toModSer5 (t2PwPS .P6 0 i) = t2P6_pw5 i := fun i => (toModSer5_of_toModSerN (by omega) (hPwN i)).trans (by fin_cases i <;> decide +kernel)
  have hVA5 : ∀ i, toModSer5 (vA i) = t2P6_va5 i := fun i => (toModSer5_of_toModSerN (by omega) (hVAM i)).trans (by fin_cases i <;> decide +kernel)
  rcases moving_chow_cubic_cert_occ (by omega) (by omega) .P6 0 (t2PwPS .P6 0) vA t2P6_pw5 t2P6_va5 hPw5 hVA5
    (fun m hm => ⟨(hVA_pos m hm).1, fun _ _ => trivial⟩) (t2QvPS .P6 0) (fun m hm => (hVA_pos m hm).2) [0] [(.P1, 2), (.P5, 1)] t2P6_B3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    t2P6_e0 t2P6_b t2P6_he0_R t2P6_hb_R t2P6_M5 t2P6_rhs5 t2P6_beta5 t2P6_fA5
    (by dsimp only; intro i j; fin_cases i <;> fin_cases j <;> decide +kernel) (by dsimp only; intro i; fin_cases i <;> decide +kernel)
    (mod5To7_det_ne_zero_of_inv t2P6_M5 t2P6_invM7 (by intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by funext i; fin_cases i <;> decide +kernel) (by intro e; revert e; decide +kernel)
    ⟨⟨(3, 0, 0), by decide⟩, by decide⟩
    t2P6_m4 t2P6_s5 (by decide) (by intro j; fin_cases j <;> decide +kernel) (by intro j; fin_cases j <;> decide +kernel)
    (by intro j; fin_cases j <;> decide +kernel) (by intro j; fin_cases j <;> decide +kernel)
    (fun j m' => notMem_R_eff_pt [0] [(.P1, 2), (.P5, 1)] (t2P6_B3 j) m' (by fin_cases j <;> decide)) with
    ⟨hM_det, m0, h0, h1, hfA5, hm4, hs5, hall⟩
  have hVAQ : ∀ i, toTruncSerQ7Hom 1 (vA i) = truncSerQToQ7 1 (t2P6_vaQ i) :=
    toTruncSerQ7_chowVA (t2PwPS .P6 0) (t2QvPS .P6 0) _ hD_u _ t2P6_pwQ t2P6_qvQ hPwQ_full hQvQ_full t2P6_vaQ t2P6_chow_Qfull
  have hPwQK : ∀ i, toTruncSerQ7Hom 1 (t2PwPS .P6 0 i) = truncSerQToQ7 1 (t2P6_pwQK i) := fun i => by
    rw [toTruncSerQ7_trunc (by decide : 1 ≤ 3) _ _ (hPwQ_full i)]; exact congrArg (truncSerQToQ7 1) (by fin_cases i <;> (apply truncSerQ_eq_of_coeff; decide +kernel))
  have hfAQ := toTruncSerQ7_chowMovingF 0 (t2PwPS .P6 0) vA t2P6_e0 t2P6_b hM_det t2P6_pwQK t2P6_vaQ hPwQK hVAQ t2P6_MQ t2P6_rhsQ t2P6_betaQ t2P6_fAQ
    (by dsimp only; intro i j; rw [evalV3_quot_eq_of_mon_R _ _ _ _ _ t2P6Q_mon t2P6Q_hmon]; fin_cases i <;> fin_cases j <;> (simp only [Stage2.mapV, eq_intCast, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel)) (by dsimp only; intro i; rw [evalV3_quot_eq_of_mon_R _ _ _ _ _ t2P6Q_mon t2P6Q_hmon]; fin_cases i <;> (simp only [Stage2.mapV, eq_intCast, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel)) (by funext i; fin_cases i <;> (apply truncSerQ_eq_of_coeff; decide +kernel)) (by intro e; apply truncSerQ_eq_of_coeff; intro j; simp only [truncSerQ_intCast]; clear * - e j; revert e j; decide +kernel)
  have hfA0_rat : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 PowerSeries.constantCoeff (chowMovingF 0 (t2PwPS .P6 0) vA (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t2P6_e0) (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t2P6_b s)) hM_det)) = Stage2.mapV 3 (Rat.castHom ℚ_[7]) t2P6_fA0Q := by
    funext e; have h := congrArg (fun s : TruncSerQ7 1 => s.coeff ⟨0, by decide⟩) (hfAQ e)
    change ((PowerSeries.coeff 0 _ : ℤ_[7]) : ℚ_[7]) = ((t2P6_fAQ e).coeff ⟨0, by decide⟩ : ℚ_[7]) at h
    change ((PowerSeries.constantCoeff _ : ℤ_[7]) : ℚ_[7]) = (t2P6_fA0Q e : ℚ_[7])
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, h]; congr 1; clear * - e; revert e; decide +kernel
  exact ⟨vA, hM_det, m0, h0, h1, hfA5, hm4, hs5, hfAQ, hfA0_rat, (fun m hm E hE hfQ hfP0 => let h := hall m hm E _ _ hE (t2_chow_poly_spec .P6 0 m) (t2P6_disj m E hE).1 (t2P6_disj m E hE).2 hfQ hfP0; ⟨h.2.1, h.2.2.1, h.2.2.2⟩)⟩
/-! ### Moving Cubic `t3P6` (`T3` on `P6`, `r=2, M=5, lam=0, rlines=[0], fix=[('P4', 1), ('P5', 1)], B3=['P2', 'V0', 'V1']`) -/
def t3P6_e0 : Stage2.V 3 ℤ := mkV3 0 (-1) (-3) 0 1 3 0 0 0 0
def t3P6_b : Fin 4 → Stage2.V 3 ℤ := ![
  mkV3 (-27) (-145) (-111) 138 126 0 19 0 0 0,
  mkV3 9 42 18 (-46) (-42) 0 0 19 0 0,
  mkV3 (-3) (-14) (-6) 9 (-5) 0 0 0 19 0,
  mkV3 3 (-5) (-51) (-9) 5 0 0 0 0 57]
def t3P6_invDN : ModSerN 7 := ⟨![1868, 13330, 313, 924, 10576, 1134, 6735]⟩
def t3P6_gN : Fin 15 → ModSerN 7 := ![⟨![1, 0, 0, 0, 0, 0, 0]⟩, ⟨![15128, 12471, 14269, 2963, 16103, 1345, 6133]⟩, ⟨![14287, 12617, 12775, 13288, 10631, 5976, 9392]⟩, ⟨![11345, 13978, 10206, 3855, 5414, 5543, 85]⟩, ⟨![7143, 14086, 6927, 5598, 12887, 13106, 8518]⟩, ⟨![1681, 14628, 11479, 16249, 5490, 13855, 15176]⟩, ⟨![10925, 7543, 15969, 10822, 4276, 5119, 551]⟩, ⟨![13866, 1353, 7747, 1987, 8818, 8069, 6479]⟩, ⟨![2311, 11570, 10272, 1725, 10027, 613, 14917]⟩, ⟨![0, 6309, 10418, 14476, 14560, 15383, 14640]⟩, ⟨![0, 9247, 12120, 4733, 12083, 12629, 11287]⟩, ⟨![0, 16177, 1065, 16255, 6819, 10134, 5974]⟩, ⟨![0, 15969, 426, 12132, 1628, 6860, 5321]⟩, ⟨![0, 841, 15741, 8257, 11642, 14953, 14670]⟩, ⟨![0, 1681, 13696, 12969, 12555, 4337, 796]⟩]
def t3P6_pwN : Fin 4 → ModSerN 7 := ![⟨![0, 1681, 13696, 12969, 12555, 4337, 796]⟩, ⟨![0, 838, 16381, 4675, 15179, 9947, 11486]⟩, ⟨![0, 6309, 10418, 14476, 14560, 15383, 14640]⟩, ⟨![15126, 2179, 5328, 558, 11317, 2952, 1631]⟩]
def t3P6_qvN : Fin 4 → ModSerN 7 := ![⟨![0, 15966, 1066, 8550, 5165, 1854, 2137]⟩, ⟨![0, 9247, 12120, 4733, 12083, 12629, 11287]⟩, ⟨![5882, 9264, 838, 5985, 12531, 11688, 16256]⟩, ⟨![15128, 12471, 14269, 2963, 16103, 1345, 6133]⟩]
def t3P6_invUM : ModSerN 5 := ⟨![14449, 9932, 6870, 314, 2509]⟩
def t3P6_vaM : Fin 4 → ModSerN 5 := ![⟨![8404, 6312, 7698, 9502, 4635]⟩, ⟨![12605, 9409, 3726, 1107, 15124]⟩, ⟨![8404, 3226, 11895, 6936, 13783]⟩, ⟨![16797, 1961, 10486, 8217, 13616]⟩]
def t3P6_pw5 : Fin 4 → ModSer5 := ![⟨0, 1681, 13696, 12969, 12555⟩, ⟨0, 838, 16381, 4675, 15179⟩, ⟨0, 6309, 10418, 14476, 14560⟩, ⟨15126, 2179, 5328, 558, 11317⟩]
def t3P6_va5 : Fin 4 → ModSer5 := ![⟨8404, 6312, 7698, 9502, 4635⟩, ⟨12605, 9409, 3726, 1107, 15124⟩, ⟨8404, 3226, 11895, 6936, 13783⟩, ⟨16797, 1961, 10486, 8217, 13616⟩]
def t3P6_M5 : Matrix (Fin 4) (Fin 4) ModSer5 := ![![⟨12588, 7810, 8022, 1677, 1337⟩, ⟨6306, 2256, 11510, 145, 12426⟩, ⟨14705, 1394, 3431, 6007, 6374⟩, ⟨2102, 3107, 3773, 14693, 14817⟩], ![⟨59, 15966, 6967, 8304, 9293⟩, ⟨9441, 5716, 8654, 13945, 11290⟩, ⟨13660, 7340, 6208, 8029, 9570⟩, ⟨7363, 7985, 12583, 13100, 9518⟩], ![⟨7417, 9640, 2253, 3449, 6771⟩, ⟨11016, 9598, 8131, 12924, 13262⟩, ⟨8938, 9137, 14975, 3279, 11016⟩, ⟨1583, 1409, 11860, 15007, 8575⟩], ![⟨14132, 2011, 16711, 16062, 13501⟩, ⟨9599, 1221, 12983, 3276, 13172⟩, ⟨5169, 8047, 16589, 4278, 1041⟩, ⟨15493, 7248, 12675, 2340, 13857⟩]]
def t3P6_invM7 : Matrix (Fin 4) (Fin 4) (ZMod 7) := ![![2, 4, 6, 4], ![2, 1, 2, 1], ![4, 6, 1, 2], ![0, 6, 3, 2]]
def t3P6_rhs5 : Fin 4 → ModSer5 := ![⟨0, 4719, 6358, 14108, 11027⟩, ⟨10504, 7130, 9599, 1865, 13167⟩, ⟨12605, 15811, 12040, 501, 14715⟩, ⟨10, 9870, 1281, 14607, 14791⟩]
def t3P6_beta5 : Fin 4 → ModSer5 := ![⟨15038, 895, 9674, 10039, 1973⟩, ⟨7962, 12437, 5416, 14872, 7098⟩, ⟨0, 1778, 2657, 4631, 2892⟩, ⟨10615, 6196, 2883, 13097, 5246⟩]
def t3P6_fA5 : Stage2.V 3 ModSer5 := mkV3 ⟨3, 180, 6715, 5842, 866⟩ ⟨9, 567, 40, 13456, 12541⟩ ⟨16798, 16348, 3575, 3878, 10424⟩ ⟨16792, 15856, 8194, 3217, 8615⟩ ⟨16795, 15874, 969, 10340, 12673⟩ ⟨3, 0, 0, 0, 0⟩ ⟨3, 198, 15736, 5864, 3873⟩ ⟨15, 1005, 2062, 13656, 406⟩ ⟨0, 168, 62, 3954, 4527⟩ ⟨3, 225, 13068, 7021, 13303⟩
def t3P6_B3 : Fin 3 → Disk11 := ![.P2, .V0, .V1]
def t3P6_m4 : Fin 3 → ℕ := ![0, 0, 0]
def t3P6_s5 : Fin 3 → ModSer5 := ![⟨0, 16806, 10774, 8055, 14048⟩, ⟨0, 1653, 6362, 14547, 8712⟩, ⟨0, 15170, 6042, 11863, 8178⟩]
def t3P6_mon (m : Stage2.ReducedMon 3) : Fin 4 → ModSer5 :=
  match m.1.1, m.1.2.1, m.1.2.2 with
  | 3, 0, 0 => ![⟨2101, 14440, 16052, 13161, 14066⟩, ⟨15756, 13803, 11115, 1951, 13147⟩, ⟨3677, 8043, 12204, 15543, 9912⟩, ⟨3156, 1008, 4469, 13476, 9985⟩]
  | 2, 1, 0 => ![⟨0, 1048, 1708, 1300, 15755⟩, ⟨4202, 1588, 8535, 7240, 6480⟩, ⟨4201, 4445, 16201, 12999, 1628⟩, ⟨8406, 6855, 15449, 10627, 11978⟩]
  | 2, 0, 1 => ![⟨2101, 5514, 16630, 14596, 16021⟩, ⟨1050, 398, 3770, 7501, 14776⟩, ⟨1576, 13713, 908, 8342, 13154⟩, ⟨7354, 13276, 1792, 4696, 1045⟩]
  | 1, 2, 0 => ![⟨0, 4201, 15963, 13535, 9305⟩, ⟨0, 14709, 8140, 1885, 11203⟩, ⟨8404, 11553, 4134, 3981, 5537⟩, ⟨0, 14710, 10658, 4871, 2878⟩]
  | 1, 1, 1 => ![⟨0, 11555, 15708, 3431, 1735⟩, ⟨4202, 2625, 9733, 4022, 424⟩, ⟨8403, 12345, 8212, 1431, 6507⟩, ⟨0, 1571, 371, 10712, 5396⟩]
  | 1, 0, 2 => ![⟨2101, 6041, 9844, 9183, 5814⟩, ⟨3151, 3278, 171, 7952, 1201⟩, ⟨1576, 207, 5160, 12031, 12225⟩, ⟨15755, 6145, 6391, 5401, 3911⟩]
  | 0, 3, 0 => ![⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0⟩]
  | 0, 2, 1 => ![⟨0, 12606, 844, 3272, 7502⟩, ⟨0, 2098, 8667, 14922, 5604⟩, ⟨8404, 5254, 12673, 12826, 11270⟩, ⟨16806, 2097, 6149, 11936, 13929⟩]
  | 0, 1, 2 => ![⟨0, 9456, 490, 8645, 14389⟩, ⟨4202, 9969, 5613, 1523, 9479⟩, ⟨12605, 4479, 989, 946, 2165⟩, ⟨8402, 6810, 616, 1563, 10844⟩]
  | 0, 0, 3 => ![⟨2101, 1316, 5368, 16344, 4464⟩, ⟨5252, 8783, 10676, 2111, 6150⟩, ⟨3677, 618, 3206, 7373, 14793⟩, ⟨11551, 7957, 4596, 6654, 8761⟩]
  | _, _, _ => 0
lemma t3P6_hmon_0 (m : Stage2.ReducedMon 3) :
    let xQ : Fin 4 → ModSer5 := quotOne - quotW + ((0 - 1 : ℤ) : ModSer5) • t3P6_va5
    let yQ : Fin 4 → ModSer5 := quotW - ((0 : ℤ) : ModSer5) • t3P6_va5
    quotMul t3P6_pw5 (quotMul t3P6_pw5 (quotPow t3P6_pw5 xQ m.1.1) (quotPow t3P6_pw5 yQ m.1.2.1))
      (quotPow t3P6_pw5 t3P6_va5 m.1.2.2) 0 = t3P6_mon m 0 := by
  dsimp only; revert m; decide +kernel
lemma t3P6_hmon_1 (m : Stage2.ReducedMon 3) :
    let xQ : Fin 4 → ModSer5 := quotOne - quotW + ((0 - 1 : ℤ) : ModSer5) • t3P6_va5
    let yQ : Fin 4 → ModSer5 := quotW - ((0 : ℤ) : ModSer5) • t3P6_va5
    quotMul t3P6_pw5 (quotMul t3P6_pw5 (quotPow t3P6_pw5 xQ m.1.1) (quotPow t3P6_pw5 yQ m.1.2.1))
      (quotPow t3P6_pw5 t3P6_va5 m.1.2.2) 1 = t3P6_mon m 1 := by
  dsimp only; revert m; decide +kernel
lemma t3P6_hmon_2 (m : Stage2.ReducedMon 3) :
    let xQ : Fin 4 → ModSer5 := quotOne - quotW + ((0 - 1 : ℤ) : ModSer5) • t3P6_va5
    let yQ : Fin 4 → ModSer5 := quotW - ((0 : ℤ) : ModSer5) • t3P6_va5
    quotMul t3P6_pw5 (quotMul t3P6_pw5 (quotPow t3P6_pw5 xQ m.1.1) (quotPow t3P6_pw5 yQ m.1.2.1))
      (quotPow t3P6_pw5 t3P6_va5 m.1.2.2) 2 = t3P6_mon m 2 := by
  dsimp only; revert m; decide +kernel
lemma t3P6_hmon_3 (m : Stage2.ReducedMon 3) :
    let xQ : Fin 4 → ModSer5 := quotOne - quotW + ((0 - 1 : ℤ) : ModSer5) • t3P6_va5
    let yQ : Fin 4 → ModSer5 := quotW - ((0 : ℤ) : ModSer5) • t3P6_va5
    quotMul t3P6_pw5 (quotMul t3P6_pw5 (quotPow t3P6_pw5 xQ m.1.1) (quotPow t3P6_pw5 yQ m.1.2.1))
      (quotPow t3P6_pw5 t3P6_va5 m.1.2.2) 3 = t3P6_mon m 3 := by
  dsimp only; revert m; decide +kernel
lemma t3P6_hmon (m : Stage2.ReducedMon 3) (i : Fin 4) :
    let xQ : Fin 4 → ModSer5 := quotOne - quotW + ((0 - 1 : ℤ) : ModSer5) • t3P6_va5
    let yQ : Fin 4 → ModSer5 := quotW - ((0 : ℤ) : ModSer5) • t3P6_va5
    quotMul t3P6_pw5 (quotMul t3P6_pw5 (quotPow t3P6_pw5 xQ m.1.1) (quotPow t3P6_pw5 yQ m.1.2.1))
      (quotPow t3P6_pw5 t3P6_va5 m.1.2.2) i = t3P6_mon m i := by
  fin_cases i
  · exact t3P6_hmon_0 m
  · exact t3P6_hmon_1 m
  · exact t3P6_hmon_2 m
  · exact t3P6_hmon_3 m
def t3P6_gQ : Fin 15 → TruncSerQ 4 := ![⟨![1, 0, 0, 0]⟩, ⟨![((17 : ℚ) / 10), ((-3279 : ℚ) / 400), ((6761781 : ℚ) / 80000), ((-14376027823 : ℚ) / 16000000)]⟩, ⟨![((21 : ℚ) / 20), ((-7407 : ℚ) / 800), ((16050573 : ℚ) / 160000), ((-32356877559 : ℚ) / 32000000)]⟩, ⟨![((11 : ℚ) / 40), ((-5317 : ℚ) / 1600), ((12236063 : ℚ) / 320000), ((-24409633229 : ℚ) / 64000000)]⟩, ⟨![((1 : ℚ) / 40), ((-587 : ℚ) / 1600), ((1460593 : ℚ) / 320000), ((-3087189219 : ℚ) / 64000000)]⟩, ⟨![((3 : ℚ) / 10), ((591 : ℚ) / 100), ((-1633899 : ℚ) / 20000), ((4353503617 : ℚ) / 4000000)]⟩, ⟨![((9 : ℚ) / 20), ((687 : ℚ) / 800), ((2073507 : ℚ) / 160000), ((-21977421081 : ℚ) / 32000000)]⟩, ⟨![((9 : ℚ) / 40), ((-3303 : ℚ) / 1600), ((13974117 : ℚ) / 320000), ((-54792531711 : ℚ) / 64000000)]⟩, ⟨![((3 : ℚ) / 80), ((-1821 : ℚ) / 3200), ((6190119 : ℚ) / 640000), ((-19960459877 : ℚ) / 128000000)]⟩, ⟨![0, ((51 : ℚ) / 8), ((-255849 : ℚ) / 1600), ((954629067 : ℚ) / 320000)]⟩, ⟨![0, ((63 : ℚ) / 20), ((-277107 : ℚ) / 4000), ((908755881 : ℚ) / 800000)]⟩, ⟨![0, ((21 : ℚ) / 80), ((-52719 : ℚ) / 16000), ((55663677 : ℚ) / 3200000)]⟩, ⟨![0, ((47 : ℚ) / 20), ((-296033 : ℚ) / 4000), ((1199190739 : ℚ) / 800000)]⟩, ⟨![0, ((13 : ℚ) / 20), ((-79057 : ℚ) / 4000), ((308571731 : ℚ) / 800000)]⟩, ⟨![0, ((3 : ℚ) / 10), ((-20217 : ℚ) / 2000), ((84541011 : ℚ) / 400000)]⟩]
def t3P6_pwQ : Fin 4 → TruncSerQ 4 := ![⟨![0, ((3 : ℚ) / 10), ((-20217 : ℚ) / 2000), ((84541011 : ℚ) / 400000)]⟩, ⟨![0, ((-47 : ℚ) / 20), ((296033 : ℚ) / 4000), ((-1199190739 : ℚ) / 800000)]⟩, ⟨![0, ((51 : ℚ) / 8), ((-255849 : ℚ) / 1600), ((954629067 : ℚ) / 320000)]⟩, ⟨![((-3 : ℚ) / 10), ((-591 : ℚ) / 100), ((1633899 : ℚ) / 20000), ((-4353503617 : ℚ) / 4000000)]⟩]
def t3P6_qvQ : Fin 4 → TruncSerQ 4 := ![⟨![0, ((-13 : ℚ) / 20), ((79057 : ℚ) / 4000), ((-308571731 : ℚ) / 800000)]⟩, ⟨![0, ((63 : ℚ) / 20), ((-277107 : ℚ) / 4000), ((908755881 : ℚ) / 800000)]⟩, ⟨![((-9 : ℚ) / 20), ((-687 : ℚ) / 800), ((-2073507 : ℚ) / 160000), ((21977421081 : ℚ) / 32000000)]⟩, ⟨![((17 : ℚ) / 10), ((-3279 : ℚ) / 400), ((6761781 : ℚ) / 80000), ((-14376027823 : ℚ) / 16000000)]⟩]
def t3P6_vaQ : Fin 4 → TruncSerQ 2 := ![⟨![((1 : ℚ) / 2), ((75 : ℚ) / 8)]⟩, ⟨![((-1 : ℚ) / 4), ((-719 : ℚ) / 16)]⟩, ⟨![((1 : ℚ) / 2), ((1195 : ℚ) / 16)]⟩, ⟨![(-10 : ℚ), ((-1119 : ℚ) / 8)]⟩]
def t3P6_pwQK : Fin 4 → TruncSerQ 2 := ![⟨![0, ((3 : ℚ) / 10)]⟩, ⟨![0, ((-47 : ℚ) / 20)]⟩, ⟨![0, ((51 : ℚ) / 8)]⟩, ⟨![((-3 : ℚ) / 10), ((-591 : ℚ) / 100)]⟩]
def t3P6_MQ : Matrix (Fin 4) (Fin 4) (TruncSerQ 2) := ![![⟨![((-69 : ℚ) / 4), ((7311 : ℚ) / 16)]⟩, ⟨![((27 : ℚ) / 8), ((-6879 : ℚ) / 64)]⟩, ⟨![((-9 : ℚ) / 8), ((5181 : ℚ) / 64)]⟩, ⟨![((9 : ℚ) / 8), ((13971 : ℚ) / 64)]⟩], ![⟨![59, ((-77333 : ℚ) / 32)]⟩, ⟨![((-207 : ℚ) / 16), ((76175 : ℚ) / 128)]⟩, ⟨![((69 : ℚ) / 16), ((-52093 : ℚ) / 128)]⟩, ⟨![((159 : ℚ) / 16), ((-137603 : ℚ) / 128)]⟩], ![⟨![((1023 : ℚ) / 16), ((297627 : ℚ) / 64)]⟩, ⟨![((-435 : ℚ) / 32), ((-316067 : ℚ) / 256)]⟩, ⟨![((297 : ℚ) / 32), ((170969 : ℚ) / 256)]⟩, ⟨![((235 : ℚ) / 32), ((511967 : ℚ) / 256)]⟩], ![⟨![((-4593 : ℚ) / 8), ((-254981 : ℚ) / 32)]⟩, ⟨![((2321 : ℚ) / 16), ((273937 : ℚ) / 128)]⟩, ⟨![((-1331 : ℚ) / 16), ((-129667 : ℚ) / 128)]⟩, ⟨![((-4217 : ℚ) / 16), ((-467237 : ℚ) / 128)]⟩]]
def t3P6_rhsQ : Fin 4 → TruncSerQ 2 := ![⟨![0, ((-255 : ℚ) / 32)]⟩, ⟨![((-3 : ℚ) / 8), ((2531 : ℚ) / 64)]⟩, ⟨![((-1 : ℚ) / 4), ((-9839 : ℚ) / 128)]⟩, ⟨![10, ((9821 : ℚ) / 64)]⟩]
def t3P6_betaQ : Fin 4 → TruncSerQ 2 := ![⟨![((3 : ℚ) / 19), ((198 : ℚ) / 19)]⟩, ⟨![((15 : ℚ) / 19), ((1005 : ℚ) / 19)]⟩, ⟨![0, ((168 : ℚ) / 19)]⟩, ⟨![((1 : ℚ) / 19), ((75 : ℚ) / 19)]⟩]
def t3P6_fAQ : Stage2.V 3 (TruncSerQ 2) := mkV3 ⟨![3, 180]⟩ ⟨![9, 567]⟩ ⟨![(-9 : ℚ), (-459 : ℚ)]⟩ ⟨![(-15 : ℚ), (-951 : ℚ)]⟩ ⟨![(-12 : ℚ), (-933 : ℚ)]⟩ ⟨![3, 0]⟩ ⟨![3, 198]⟩ ⟨![15, 1005]⟩ ⟨![0, 168]⟩ ⟨![3, 225]⟩
def t3P6Q_mon (m : Stage2.ReducedMon 3) : Fin 4 → TruncSerQ 2 :=
  match m.1.1, m.1.2.1, m.1.2.2 with
  | 3, 0, 0 => ![⟨![((1 : ℚ) / 8), ((-225 : ℚ) / 64)]⟩, ⟨![((-9 : ℚ) / 16), ((2049 : ℚ) / 128)]⟩, ⟨![((15 : ℚ) / 32), ((-8253 : ℚ) / 256)]⟩, ⟨![((75 : ℚ) / 16), ((11375 : ℚ) / 128)]⟩]
  | 2, 1, 0 => ![⟨![0, ((-39 : ℚ) / 16)]⟩, ⟨![((1 : ℚ) / 4), ((395 : ℚ) / 32)]⟩, ⟨![((-3 : ℚ) / 4), ((-1239 : ℚ) / 64)]⟩, ⟨![((5 : ℚ) / 2), ((869 : ℚ) / 32)]⟩]
  | 2, 0, 1 => ![⟨![((1 : ℚ) / 8), ((-51 : ℚ) / 64)]⟩, ⟨![((-7 : ℚ) / 16), ((523 : ℚ) / 128)]⟩, ⟨![((11 : ℚ) / 32), ((-2135 : ℚ) / 256)]⟩, ⟨![((15 : ℚ) / 16), ((1821 : ℚ) / 128)]⟩]
  | 1, 2, 0 => ![⟨![0, ((-3 : ℚ) / 4)]⟩, ⟨![0, ((23 : ℚ) / 8)]⟩, ⟨![((1 : ℚ) / 2), ((-29 : ℚ) / 16)]⟩, ⟨![0, ((31 : ℚ) / 8)]⟩]
  | 1, 1, 1 => ![⟨![0, ((3 : ℚ) / 16)]⟩, ⟨![((1 : ℚ) / 4), ((-35 : ℚ) / 32)]⟩, ⟨![((-1 : ℚ) / 2), ((151 : ℚ) / 64)]⟩, ⟨![0, ((-149 : ℚ) / 32)]⟩]
  | 1, 0, 2 => ![⟨![((1 : ℚ) / 8), ((63 : ℚ) / 64)]⟩, ⟨![((-5 : ℚ) / 16), ((-591 : ℚ) / 128)]⟩, ⟨![((11 : ℚ) / 32), ((2571 : ℚ) / 256)]⟩, ⟨![((-25 : ℚ) / 16), ((-3369 : ℚ) / 128)]⟩]
  | 0, 3, 0 => ![⟨![0, 0]⟩, ⟨![0, 0]⟩, ⟨![0, 0]⟩, ⟨![1, 0]⟩]
  | 0, 2, 1 => ![⟨![0, ((3 : ℚ) / 4)]⟩, ⟨![0, ((-23 : ℚ) / 8)]⟩, ⟨![((1 : ℚ) / 2), ((29 : ℚ) / 16)]⟩, ⟨![(-1 : ℚ), ((-31 : ℚ) / 8)]⟩]
  | 0, 1, 2 => ![⟨![0, ((33 : ℚ) / 16)]⟩, ⟨![((1 : ℚ) / 4), ((-325 : ℚ) / 32)]⟩, ⟨![((-1 : ℚ) / 4), ((937 : ℚ) / 64)]⟩, ⟨![((-3 : ℚ) / 2), ((-571 : ℚ) / 32)]⟩]
  | 0, 0, 3 => ![⟨![((1 : ℚ) / 8), ((189 : ℚ) / 64)]⟩, ⟨![((-3 : ℚ) / 16), ((-1845 : ℚ) / 128)]⟩, ⟨![((15 : ℚ) / 32), ((6945 : ℚ) / 256)]⟩, ⟨![((-61 : ℚ) / 16), ((-6731 : ℚ) / 128)]⟩]
  | _, _, _ => 0
def t3P6Q_x1 : Fin 4 → TruncSerQ 2 := ![⟨![((1 : ℚ) / 2), ((-75 : ℚ) / 8)]⟩, ⟨![((-3 : ℚ) / 4), ((719 : ℚ) / 16)]⟩, ⟨![((-1 : ℚ) / 2), ((-1195 : ℚ) / 16)]⟩, ⟨![10, ((1119 : ℚ) / 8)]⟩]
def t3P6Q_y1 : Fin 4 → TruncSerQ 2 := ![⟨![0, 0]⟩, ⟨![1, 0]⟩, ⟨![0, 0]⟩, ⟨![0, 0]⟩]
def t3P6Q_x2 : Fin 4 → TruncSerQ 2 := ![⟨![((1 : ℚ) / 4), ((-27 : ℚ) / 4)]⟩, ⟨![((-3 : ℚ) / 4), ((519 : ℚ) / 16)]⟩, ⟨![((1 : ℚ) / 16), ((-959 : ℚ) / 16)]⟩, ⟨![((65 : ℚ) / 8), ((521 : ℚ) / 4)]⟩]
def t3P6Q_x3 : Fin 4 → TruncSerQ 2 := ![⟨![((1 : ℚ) / 8), ((-225 : ℚ) / 64)]⟩, ⟨![((-9 : ℚ) / 16), ((2049 : ℚ) / 128)]⟩, ⟨![((15 : ℚ) / 32), ((-8253 : ℚ) / 256)]⟩, ⟨![((75 : ℚ) / 16), ((11375 : ℚ) / 128)]⟩]
def t3P6Q_y2 : Fin 4 → TruncSerQ 2 := ![⟨![0, 0]⟩, ⟨![0, 0]⟩, ⟨![1, 0]⟩, ⟨![0, 0]⟩]
def t3P6Q_y3 : Fin 4 → TruncSerQ 2 := ![⟨![0, 0]⟩, ⟨![0, 0]⟩, ⟨![0, 0]⟩, ⟨![1, 0]⟩]
def t3P6Q_z2 : Fin 4 → TruncSerQ 2 := ![⟨![((1 : ℚ) / 4), 6]⟩, ⟨![((-1 : ℚ) / 4), ((-467 : ℚ) / 16)]⟩, ⟨![((9 : ℚ) / 16), ((829 : ℚ) / 16)]⟩, ⟨![((-55 : ℚ) / 8), ((-387 : ℚ) / 4)]⟩]
def t3P6Q_z3 : Fin 4 → TruncSerQ 2 := ![⟨![((1 : ℚ) / 8), ((189 : ℚ) / 64)]⟩, ⟨![((-3 : ℚ) / 16), ((-1845 : ℚ) / 128)]⟩, ⟨![((15 : ℚ) / 32), ((6945 : ℚ) / 256)]⟩, ⟨![((-61 : ℚ) / 16), ((-6731 : ℚ) / 128)]⟩]
def t3P6Q_xy : Fin 4 → TruncSerQ 2 := ![⟨![0, (-3 : ℚ)]⟩, ⟨![((1 : ℚ) / 2), ((113 : ℚ) / 8)]⟩, ⟨![((-3 : ℚ) / 4), ((-301 : ℚ) / 16)]⟩, ⟨![((5 : ℚ) / 2), ((211 : ℚ) / 8)]⟩]
lemma t3P6Q_pows :
    (quotOne - quotW + ((0 - 1 : ℤ) : TruncSerQ 2) • t3P6_vaQ) = t3P6Q_x1 ∧
    (quotW - ((0 : ℤ) : TruncSerQ 2) • t3P6_vaQ) = t3P6Q_y1 ∧
    quotPow t3P6_pwQK t3P6Q_x1 2 = t3P6Q_x2 ∧ quotPow t3P6_pwQK t3P6Q_x1 3 = t3P6Q_x3 ∧
    quotPow t3P6_pwQK t3P6Q_y1 2 = t3P6Q_y2 ∧ quotPow t3P6_pwQK t3P6Q_y1 3 = t3P6Q_y3 ∧
    quotPow t3P6_pwQK t3P6_vaQ 2 = t3P6Q_z2 ∧ quotPow t3P6_pwQK t3P6_vaQ 3 = t3P6Q_z3 ∧
    quotMul t3P6_pwQK t3P6Q_x1 t3P6Q_y1 = t3P6Q_xy := by
  have hx2 : quotPow t3P6_pwQK t3P6Q_x1 2 = t3P6Q_x2 := by rw [quotPow_two_occ]; funext k; fin_cases k <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
  have hy2 : quotPow t3P6_pwQK t3P6Q_y1 2 = t3P6Q_y2 := by rw [quotPow_two_occ]; funext k; fin_cases k <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
  have hz2 : quotPow t3P6_pwQK t3P6_vaQ 2 = t3P6Q_z2 := by rw [quotPow_two_occ]; funext k; fin_cases k <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
  refine ⟨by funext k; fin_cases k <;> (simp only [truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel),
    by funext k; fin_cases k <;> (simp only [truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel), hx2,
    by rw [quotPow_three_occ, hx2]; funext k; fin_cases k <;> (apply truncSerQ_eq_of_coeff; decide +kernel), hy2,
    by rw [quotPow_three_occ, hy2]; funext k; fin_cases k <;> (apply truncSerQ_eq_of_coeff; decide +kernel), hz2,
    by rw [quotPow_three_occ, hz2]; funext k; fin_cases k <;> (apply truncSerQ_eq_of_coeff; decide +kernel),
    by funext k; fin_cases k <;> (apply truncSerQ_eq_of_coeff; decide +kernel)⟩
lemma t3P6Q_hmon_a (i : Fin 4) :
    quotMul t3P6_pwQK t3P6Q_x2 t3P6Q_y1 i = t3P6Q_mon ⟨(2, 1, 0), by decide⟩ i ∧
    quotMul t3P6_pwQK t3P6Q_x2 t3P6_vaQ i = t3P6Q_mon ⟨(2, 0, 1), by decide⟩ i ∧
    quotMul t3P6_pwQK t3P6Q_x1 t3P6Q_y2 i = t3P6Q_mon ⟨(1, 2, 0), by decide⟩ i ∧
    quotMul t3P6_pwQK t3P6Q_xy t3P6_vaQ i = t3P6Q_mon ⟨(1, 1, 1), by decide⟩ i := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (fin_cases i <;> (apply truncSerQ_eq_of_coeff; decide +kernel))
lemma t3P6Q_hmon_b (i : Fin 4) :
    quotMul t3P6_pwQK t3P6Q_x1 t3P6Q_z2 i = t3P6Q_mon ⟨(1, 0, 2), by decide⟩ i ∧
    quotMul t3P6_pwQK t3P6Q_y2 t3P6_vaQ i = t3P6Q_mon ⟨(0, 2, 1), by decide⟩ i ∧
    quotMul t3P6_pwQK t3P6Q_y1 t3P6Q_z2 i = t3P6Q_mon ⟨(0, 1, 2), by decide⟩ i := by
  refine ⟨?_, ?_, ?_⟩ <;> (fin_cases i <;> (apply truncSerQ_eq_of_coeff; decide +kernel))
lemma t3P6Q_hmon (m : Stage2.ReducedMon 3) (i : Fin 4) :
    let xQ : Fin 4 → TruncSerQ 2 := quotOne - quotW + ((0 - 1 : ℤ) : TruncSerQ 2) • t3P6_vaQ
    let yQ : Fin 4 → TruncSerQ 2 := quotW - ((0 : ℤ) : TruncSerQ 2) • t3P6_vaQ
    quotMul t3P6_pwQK (quotMul t3P6_pwQK (quotPow t3P6_pwQK xQ m.1.1) (quotPow t3P6_pwQK yQ m.1.2.1))
      (quotPow t3P6_pwQK t3P6_vaQ m.1.2.2) i = t3P6Q_mon m i := by
  dsimp only
  rcases t3P6Q_pows with ⟨hxQ, hyQ, hx2, hx3, hy2, hy3, hz2, hz3, hxy⟩
  rw [hxQ, hyQ]
  rcases m with ⟨⟨a, b, c⟩, hm⟩
  rcases reducedMon3_cases ⟨(a, b, c), hm⟩ with h | h | h | h | h | h | h | h | h | h <;>
    (injection h with ha hb; injection hb with hb hc; subst ha; subst hb; subst hc)
  · simp only [hx3, quotPow_zero_occ, quotMul_quotOne]; rfl
  · simp only [hx2, quotPow_one_occ, quotPow_zero_occ, quotMul_quotOne]; exact (t3P6Q_hmon_a i).1
  · simp only [hx2, quotPow_zero_occ, quotMul_quotOne, quotPow_one_occ]; exact (t3P6Q_hmon_a i).2.1
  · simp only [quotPow_one_occ, hy2, quotPow_zero_occ, quotMul_quotOne]; exact (t3P6Q_hmon_a i).2.2.1
  · simp only [quotPow_one_occ, hxy]; exact (t3P6Q_hmon_a i).2.2.2
  · simp only [quotPow_one_occ, quotPow_zero_occ, quotMul_quotOne, hz2]; exact (t3P6Q_hmon_b i).1
  · simp only [quotPow_zero_occ, hy3, quotOne_quotMul (by omega : 0 < 4), quotMul_quotOne]; rfl
  · simp only [quotPow_zero_occ, hy2, quotOne_quotMul (by omega : 0 < 4), quotPow_one_occ]; exact (t3P6Q_hmon_b i).2.1
  · simp only [quotPow_zero_occ, quotPow_one_occ, quotOne_quotMul (by omega : 0 < 4), hz2]; exact (t3P6Q_hmon_b i).2.2
  · simp only [quotPow_zero_occ, quotOne_quotMul (by omega : 0 < 4), hz3]; rfl
def t3P6_fA0Q : Stage2.V 3 ℚ := mkV3 3 9 (-9 : ℚ) (-15 : ℚ) (-12 : ℚ) 3 3 15 0 3
lemma t3P6_he0_R : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t3P6_e0) ∈
    Stage2.homSpace 3 (([0].map (RLineF ℚ_[7])).sum + ([(.P4, 1), (.P5, 1)].map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum) :=
  mem_homSpace_occ [0] (by decide) [(.P4, 1), (.P5, 1)] (by decide) t3P6_e0 (fun l hl => by rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 0 t3P6_e0 1 (by decide) (mkV3 0 0 (-1) 0 0 1 0 0 0 0) (by decide +kernel)) (fun bk hbk hfQ => by rcases List.mem_cons.mp hbk with rfl | hbk; exact pt_le_divHom_k1_int .P4 1 1 1 1 (by simpa using rat_coords_P4) t3P6_e0 hfQ (by decide); rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_k1_int .P5 1 (-1) 1 1 (by simpa using rat_coords_P5) t3P6_e0 hfQ (by decide))
lemma t3P6_hb_R (s : Fin 4) : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t3P6_b s)) ∈
    Stage2.homSpace 3 (([0].map (RLineF ℚ_[7])).sum + ([(.P4, 1), (.P5, 1)].map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum) := by
  fin_cases s
  · exact mem_homSpace_occ [0] (by decide) [(.P4, 1), (.P5, 1)] (by decide) (t3P6_b 0) (fun l hl => by rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 0 (t3P6_b 0) 1 (by decide) (mkV3 0 (-27) (-64) 27 57 9 0 19 (-30) 9) (by decide +kernel)) (fun bk hbk hfQ => by rcases List.mem_cons.mp hbk with rfl | hbk; exact pt_le_divHom_k1_int .P4 1 1 1 1 (by simpa using rat_coords_P4) (t3P6_b 0) hfQ (by decide); rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_k1_int .P5 1 (-1) 1 1 (by simpa using rat_coords_P5) (t3P6_b 0) hfQ (by decide))
  · exact mem_homSpace_occ [0] (by decide) [(.P4, 1), (.P5, 1)] (by decide) (t3P6_b 1) (fun l hl => by rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 0 (t3P6_b 1) 1 (by decide) (mkV3 0 9 15 (-9) (-19) (-3) 0 0 10 (-3)) (by decide +kernel)) (fun bk hbk hfQ => by rcases List.mem_cons.mp hbk with rfl | hbk; exact pt_le_divHom_k1_int .P4 1 1 1 1 (by simpa using rat_coords_P4) (t3P6_b 1) hfQ (by decide); rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_k1_int .P5 1 (-1) 1 1 (by simpa using rat_coords_P5) (t3P6_b 1) hfQ (by decide))
  · exact mem_homSpace_occ [0] (by decide) [(.P4, 1), (.P5, 1)] (by decide) (t3P6_b 2) (fun l hl => by rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 0 (t3P6_b 2) 1 (by decide) (mkV3 0 (-3) (-5) 3 0 1 0 0 3 1) (by decide +kernel)) (fun bk hbk hfQ => by rcases List.mem_cons.mp hbk with rfl | hbk; exact pt_le_divHom_k1_int .P4 1 1 1 1 (by simpa using rat_coords_P4) (t3P6_b 2) hfQ (by decide); rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_k1_int .P5 1 (-1) 1 1 (by simpa using rat_coords_P5) (t3P6_b 2) hfQ (by decide))
  · exact mem_homSpace_occ [0] (by decide) [(.P4, 1), (.P5, 1)] (by decide) (t3P6_b 3) (fun l hl => by rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 0 (t3P6_b 3) 1 (by decide) (mkV3 0 3 (-14) (-3) 0 (-1) 0 0 (-3) 18) (by decide +kernel)) (fun bk hbk hfQ => by rcases List.mem_cons.mp hbk with rfl | hbk; exact pt_le_divHom_k1_int .P4 1 1 1 1 (by simpa using rat_coords_P4) (t3P6_b 3) hfQ (by decide); rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_k1_int .P5 1 (-1) 1 1 (by simpa using rat_coords_P5) (t3P6_b 3) hfQ (by decide))
lemma t3P6_disj (m : ℤ_[7]) (E : Stage2.Div ℚ_[7])
    (hE : IsChowWDiv 4 E (qcT3DenW (diskParam .P6 m).1 (diskParam .P6 m).2.1 (diskParam .P6 m).2.2)
      (fun a b c => qcT3ChowW a b c (diskParam .P6 m).1 (diskParam .P6 m).2.1 (diskParam .P6 m).2.2)) :
    Disjoint (([0].map (RLineF ℚ_[7])).sum + (([(.P4, 1), (.P5, 1)] : List (Disk11 × ℤ)).map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum).support E.support ∧
    ∀ (j : Fin 3) (m' : ℤ_[7]), Stage2.ptPlace (diskParamPt (t3P6_B3 j) m') ∉ E.support := by
  have hpoly : ∃ chowP : Polynomial (Polynomial ℚ_[7]), ∀ t c : ℚ_[7],
      qcT3ChowW (-t) 1 c (diskParam .P6 m).1 (diskParam .P6 m).2.1 (diskParam .P6 m).2.2 = (chowP.eval (Polynomial.C c)).eval t :=
    let ⟨P, hP, _, _⟩ := t3_chow_poly_spec .P6 0 m; ⟨P, hP⟩
  constructor
  · refine disjoint_R_eff_E ([0] : List (Fin 4)) ([(.P4, 1), (.P5, 1)] : List (Disk11 × ℤ)) E ?_ ?_
    · intro l hl; rcases List.mem_singleton.mp hl with rfl
      exact (hE.disjoint_RLineF_of_chowW_ne_zero hpoly 0 0 3 1 one_ne_zero goldLine_Q7_eq_smul_0 (by simpa using t3ChowW_ne_zero_of_mod7 .P6 m 0 1 3 (by decide +kernel))).symm
    · intro bk hbk; rcases List.mem_cons.mp hbk with rfl | hbk
      · exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P4 0 (0 : ℚ_[7]) (by simpa using t3ChowW_pt_ne_zero_of_mod7 .P6 .P4 m 0 0 (by decide +kernel))
      · rcases List.mem_singleton.mp hbk with rfl
        exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P5 0 (0 : ℚ_[7]) (by simpa using t3ChowW_pt_ne_zero_of_mod7 .P6 .P5 m 0 0 (by decide +kernel))
  · intro j m'; fin_cases j
    · exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P2 m' (0 : ℚ_[7]) (by simpa using t3ChowW_pt_ne_zero_of_mod7 .P6 .P2 m m' 0 (by decide +kernel))
    · exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .V0 m' (1 : ℚ_[7]) (by simpa using t3ChowW_pt_ne_zero_of_mod7 .P6 .V0 m m' 1 (by decide +kernel))
    · exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .V1 m' (1 : ℚ_[7]) (by simpa using t3ChowW_pt_ne_zero_of_mod7 .P6 .V1 m m' 1 (by decide +kernel))
lemma t3P6_pwqv_mod :
    (∀ i, toModSerN 7 (t3PwPS .P6 0 i) = t3P6_pwN i) ∧ (∀ i, toModSerN 7 (t3QvPS .P6 0 i) = t3P6_qvN i) := by
  let xL : ModSerN 7 := ⟨![1, 0, 0, 0, 0, 0, 0]⟩
  let yL : ModSerN 7 := ⟨![3362, 13447, 4427, 1739, 5926, 8435, 14155]⟩
  let zL : ModSerN 7 := ⟨![13446, 1, 0, 0, 0, 0, 0]⟩
  have hcL : toModSerN 7 (diskSpec .P6).xPS = xL ∧ toModSerN 7 (diskSpec .P6).yPS = yL ∧ toModSerN 7 (diskSpec .P6).zPS = zL := by
    have hc0 : toModSerN 7 (diskSpec .P6).xPS = (1 : ModSerN 7) ∧ toModSerN 7 (diskSpec .P6).yPS = w7_P6_occ ∧ toModSerN 7 (diskSpec .P6).zPS = (ModSerN.lin 7 13446) := toModSerN7_coords_P6
    exact ⟨hc0.1.trans (by apply modSerN_eq_of_coeff; decide +kernel), hc0.2.1.trans (by apply modSerN_eq_of_coeff; decide +kernel), hc0.2.2.trans (by apply modSerN_eq_of_coeff; decide +kernel)⟩
  have hM_x2 : (xL : ModSerN 7) ^ 2 = ⟨![1, 0, 0, 0, 0, 0, 0]⟩ := by apply modSerN_eq_of_coeff; decide +kernel
  have hM_x3 : (xL : ModSerN 7) ^ 3 = ⟨![1, 0, 0, 0, 0, 0, 0]⟩ := by rw [pow_succ, hM_x2]; apply modSerN_eq_of_coeff; decide +kernel
  have hM_x4 : (xL : ModSerN 7) ^ 4 = ⟨![1, 0, 0, 0, 0, 0, 0]⟩ := by rw [pow_succ, hM_x3]; apply modSerN_eq_of_coeff; decide +kernel
  have hM_x5 : (xL : ModSerN 7) ^ 5 = ⟨![1, 0, 0, 0, 0, 0, 0]⟩ := by rw [pow_succ, hM_x4]; apply modSerN_eq_of_coeff; decide +kernel
  have hM_y2 : (yL : ModSerN 7) ^ 2 = ⟨![8740, 12775, 14054, 11121, 9986, 5079, 3201]⟩ := by apply modSerN_eq_of_coeff; decide +kernel
  have hM_y3 : (yL : ModSerN 7) ^ 3 = ⟨![5244, 3094, 8415, 4159, 10042, 13310, 10261]⟩ := by rw [pow_succ, hM_y2]; apply modSerN_eq_of_coeff; decide +kernel
  have hM_y4 : (yL : ModSerN 7) ^ 4 = ⟨![16592, 9198, 656, 3463, 16045, 14061, 8096]⟩ := by rw [pow_succ, hM_y3]; apply modSerN_eq_of_coeff; decide +kernel
  have hM_y5 : (yL : ModSerN 7) ^ 5 = ⟨![16678, 15302, 12742, 1773, 15999, 5150, 8812]⟩ := by rw [pow_succ, hM_y4]; apply modSerN_eq_of_coeff; decide +kernel
  have hM_z2 : (zL : ModSerN 7) ^ 2 = ⟨![2017, 10085, 1, 0, 0, 0, 0]⟩ := by apply modSerN_eq_of_coeff; decide +kernel
  have hM_z3 : (zL : ModSerN 7) ^ 3 = ⟨![10891, 6051, 6724, 1, 0, 0, 0]⟩ := by rw [pow_succ, hM_z2]; apply modSerN_eq_of_coeff; decide +kernel
  have hM_z4 : (zL : ModSerN 7) ^ 4 = ⟨![995, 9950, 12102, 3363, 1, 0, 0]⟩ := by rw [pow_succ, hM_z3]; apply modSerN_eq_of_coeff; decide +kernel
  have hM_z5 : (zL : ModSerN 7) ^ 5 = ⟨![398, 4975, 8068, 3363, 2, 1, 0]⟩ := by rw [pow_succ, hM_z4]; apply modSerN_eq_of_coeff; decide +kernel
  have hM_mon5 : ∀ k : Fin 18, qcMon5Val (xL : ModSerN 7) yL zL k = (![⟨![1, 0, 0, 0, 0, 0, 0]⟩, ⟨![3362, 13447, 4427, 1739, 5926, 8435, 14155]⟩, ⟨![8740, 12775, 14054, 11121, 9986, 5079, 3201]⟩, ⟨![5244, 3094, 8415, 4159, 10042, 13310, 10261]⟩, ⟨![3496, 13850, 4951, 15141, 11754, 15379, 2998]⟩, ⟨![7933, 2152, 5416, 15250, 15506, 4468, 8216]⟩, ⟨![10891, 6051, 6724, 1, 0, 0, 0]⟩, ⟨![16592, 9198, 656, 3463, 16045, 14061, 8096]⟩, ⟨![5459, 9843, 6460, 13440, 1453, 15366, 14053]⟩, ⟨![14844, 9036, 12469, 7646, 6397, 4460, 6494]⟩, ⟨![9896, 2071, 957, 11516, 1284, 7209, 4393]⟩, ⟨![995, 9950, 12102, 3363, 1, 0, 0]⟩, ⟨![16678, 15302, 12742, 1773, 15999, 5150, 8812]⟩, ⟨![16721, 10187, 6099, 8764, 9881, 1501, 13938]⟩, ⟨![5545, 16119, 12427, 11836, 3937, 4238, 10903]⟩, ⟨![9299, 15097, 578, 12166, 3482, 8181, 10419]⟩, ⟨![597, 7363, 12538, 2202, 15391, 7529, 15689]⟩, ⟨![398, 4975, 8068, 3363, 2, 1, 0]⟩] : Fin 18 → ModSerN 7) k := fun k => by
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
  have hM_den : qcEvalDeg5 (qcT3CwVec 0) (xL : ModSerN 7) yL zL = ⟨![10086, 509, 7418, 2660, 13095, 10274, 16325]⟩ := by
    dsimp only [qcEvalDeg5]; simp only [hM_mon5, modSerN_intCast]; apply modSerN_eq_of_coeff; decide +kernel
  exact toModSerN_t3PwQv (by omega : 0 < 7) .P6 0 xL yL zL t3P6_invDN t3P6_gN hcL (by rw [hM_den]; apply modSerN_eq_of_coeff; decide +kernel) (by intro k; dsimp only [qcEvalDeg5]; simp only [hM_mon5, modSerN_intCast]; fin_cases k <;> (apply modSerN_eq_of_coeff; decide +kernel)) t3P6_pwN t3P6_qvN (fun i => match i with | 0 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [modSerN_intCast]; apply modSerN_eq_of_coeff; decide +kernel | 1 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [modSerN_intCast]; apply modSerN_eq_of_coeff; decide +kernel | 2 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [modSerN_intCast]; apply modSerN_eq_of_coeff; decide +kernel | 3 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [modSerN_intCast]; apply modSerN_eq_of_coeff; decide +kernel) (fun i => match i with | 0 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [modSerN_ofNat, modSerN_intCast]; apply modSerN_eq_of_coeff; decide +kernel | 1 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [modSerN_ofNat, modSerN_intCast]; apply modSerN_eq_of_coeff; decide +kernel | 2 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [modSerN_ofNat, modSerN_intCast]; apply modSerN_eq_of_coeff; decide +kernel | 3 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; apply modSerN_eq_of_coeff; decide +kernel)
lemma t3P6_pwqv_q :
    (∀ i, toTruncSerQ7Hom 4 (t3PwPS .P6 0 i) = truncSerQToQ7 4 (t3P6_pwQ i)) ∧ (∀ i, toTruncSerQ7Hom 4 (t3QvPS .P6 0 i) = truncSerQToQ7 4 (t3P6_qvQ i)) := by
  let xL : TruncSerQ 4 := ⟨![1, 0, 0, 0]⟩
  let yL : TruncSerQ 4 := ⟨![((3 : ℚ) / 5), ((7 : ℚ) / 5), ((-1256 : ℚ) / 125), ((526731 : ℚ) / 3125)]⟩
  let zL : TruncSerQ 4 := ⟨![((2 : ℚ) / 5), 1, 0, 0]⟩
  have hcL : toTruncSerQ7Hom 4 (diskSpec .P6).xPS = truncSerQToQ7 4 xL ∧ toTruncSerQ7Hom 4 (diskSpec .P6).yPS = truncSerQToQ7 4 yL ∧ toTruncSerQ7Hom 4 (diskSpec .P6).zPS = truncSerQToQ7 4 zL := by
    have hc0 : toTruncSerQ7Hom 4 (diskSpec .P6).xPS = truncSerQToQ7 4 1 ∧ toTruncSerQ7Hom 4 (diskSpec .P6).yPS = truncSerQToQ7 4 wQ4_P6 ∧ toTruncSerQ7Hom 4 (diskSpec .P6).zPS = truncSerQToQ7 4 (TruncSerQ.lin 4 ((2 : ℚ) / 5)) := toTruncSerQ7_P6_4
    exact ⟨hc0.1.trans (congrArg (truncSerQToQ7 4) (by apply truncSerQ_eq_of_coeff; decide +kernel)), hc0.2.1.trans (congrArg (truncSerQToQ7 4) (by apply truncSerQ_eq_of_coeff; decide +kernel)), hc0.2.2.trans (congrArg (truncSerQToQ7 4) (by apply truncSerQ_eq_of_coeff; decide +kernel))⟩
  have hQ_x2 : (xL : TruncSerQ 4) ^ 2 = ⟨![1, 0, 0, 0]⟩ := by apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_x3 : (xL : TruncSerQ 4) ^ 3 = ⟨![1, 0, 0, 0]⟩ := by rw [pow_succ, hQ_x2]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_x4 : (xL : TruncSerQ 4) ^ 4 = ⟨![1, 0, 0, 0]⟩ := by rw [pow_succ, hQ_x3]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_x5 : (xL : TruncSerQ 4) ^ 5 = ⟨![1, 0, 0, 0]⟩ := by rw [pow_succ, hQ_x4]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_y2 : (yL : TruncSerQ 4) ^ 2 = ⟨![((9 : ℚ) / 25), ((42 : ℚ) / 25), ((-6311 : ℚ) / 625), ((2720786 : ℚ) / 15625)]⟩ := by apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_y3 : (yL : TruncSerQ 4) ^ 3 = ⟨![((27 : ℚ) / 125), ((189 : ℚ) / 125), ((-22887 : ℚ) / 3125), ((10479712 : ℚ) / 78125)]⟩ := by rw [pow_succ, hQ_y2]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_y4 : (yL : TruncSerQ 4) ^ 4 = ⟨![((81 : ℚ) / 625), ((756 : ℚ) / 625), ((-69498 : ℚ) / 15625), ((35721048 : ℚ) / 390625)]⟩ := by rw [pow_succ, hQ_y3]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_y5 : (yL : TruncSerQ 4) ^ 5 = ⟨![((243 : ℚ) / 3125), ((567 : ℚ) / 625), ((-35586 : ℚ) / 15625), ((22785561 : ℚ) / 390625)]⟩ := by rw [pow_succ, hQ_y4]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_z2 : (zL : TruncSerQ 4) ^ 2 = ⟨![((4 : ℚ) / 25), ((4 : ℚ) / 5), 1, 0]⟩ := by apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_z3 : (zL : TruncSerQ 4) ^ 3 = ⟨![((8 : ℚ) / 125), ((12 : ℚ) / 25), ((6 : ℚ) / 5), 1]⟩ := by rw [pow_succ, hQ_z2]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_z4 : (zL : TruncSerQ 4) ^ 4 = ⟨![((16 : ℚ) / 625), ((32 : ℚ) / 125), ((24 : ℚ) / 25), ((8 : ℚ) / 5)]⟩ := by rw [pow_succ, hQ_z3]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_z5 : (zL : TruncSerQ 4) ^ 5 = ⟨![((32 : ℚ) / 3125), ((16 : ℚ) / 125), ((16 : ℚ) / 25), ((8 : ℚ) / 5)]⟩ := by rw [pow_succ, hQ_z4]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_mon5 : ∀ k : Fin 18, qcMon5Val (xL : TruncSerQ 4) yL zL k = (![⟨![1, 0, 0, 0]⟩, ⟨![((3 : ℚ) / 5), ((7 : ℚ) / 5), ((-1256 : ℚ) / 125), ((526731 : ℚ) / 3125)]⟩, ⟨![((9 : ℚ) / 25), ((42 : ℚ) / 25), ((-6311 : ℚ) / 625), ((2720786 : ℚ) / 15625)]⟩, ⟨![((27 : ℚ) / 125), ((189 : ℚ) / 125), ((-22887 : ℚ) / 3125), ((10479712 : ℚ) / 78125)]⟩, ⟨![((18 : ℚ) / 125), ((129 : ℚ) / 125), ((-7372 : ℚ) / 3125), ((4652697 : ℚ) / 78125)]⟩, ⟨![((12 : ℚ) / 125), ((88 : ℚ) / 125), ((351 : ℚ) / 3125), ((1588299 : ℚ) / 78125)]⟩, ⟨![((8 : ℚ) / 125), ((12 : ℚ) / 25), ((6 : ℚ) / 5), 1]⟩, ⟨![((81 : ℚ) / 625), ((756 : ℚ) / 625), ((-69498 : ℚ) / 15625), ((35721048 : ℚ) / 390625)]⟩, ⟨![((54 : ℚ) / 625), ((513 : ℚ) / 625), ((-22149 : ℚ) / 15625), ((18098549 : ℚ) / 390625)]⟩, ⟨![((36 : ℚ) / 625), ((348 : ℚ) / 625), ((1381 : ℚ) / 15625), ((8383894 : ℚ) / 390625)]⟩, ⟨![((24 : ℚ) / 625), ((236 : ℚ) / 625), ((11702 : ℚ) / 15625), ((3220473 : ℚ) / 390625)]⟩, ⟨![((16 : ℚ) / 625), ((32 : ℚ) / 125), ((24 : ℚ) / 25), ((8 : ℚ) / 5)]⟩, ⟨![((243 : ℚ) / 3125), ((567 : ℚ) / 625), ((-35586 : ℚ) / 15625), ((22785561 : ℚ) / 390625)]⟩, ⟨![((162 : ℚ) / 3125), ((1917 : ℚ) / 3125), ((-44496 : ℚ) / 78125), ((62754846 : ℚ) / 1953125)]⟩, ⟨![((108 : ℚ) / 3125), ((1296 : ℚ) / 3125), ((19827 : ℚ) / 78125), ((33428473 : ℚ) / 1953125)]⟩, ⟨![((72 : ℚ) / 3125), ((876 : ℚ) / 3125), ((46262 : ℚ) / 78125), ((16940413 : ℚ) / 1953125)]⟩, ⟨![((48 : ℚ) / 3125), ((592 : ℚ) / 3125), ((52904 : ℚ) / 78125), ((7903696 : ℚ) / 1953125)]⟩, ⟨![((32 : ℚ) / 3125), ((16 : ℚ) / 125), ((16 : ℚ) / 25), ((8 : ℚ) / 5)]⟩] : Fin 18 → TruncSerQ 4) k := fun k => by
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
  have hQ_den : qcEvalDeg5 (qcT3CwVec 0) (xL : TruncSerQ 4) yL zL = ⟨![((-49296 : ℚ) / 625), ((-4745614 : ℚ) / 3125), ((-975519618 : ℚ) / 78125), ((-14209646332 : ℚ) / 1953125)]⟩ := by
    dsimp only [qcEvalDeg5]; simp only [hQ_mon5, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel
  exact toTruncSerQ7_t3PwQv_mul .P6 0 xL yL zL t3P6_gQ hcL (by intro k; rw [hQ_den]; dsimp only [qcEvalDeg5]; simp only [hQ_mon5, truncSerQ_intCast]; fin_cases k <;> (apply truncSerQ_eq_of_coeff; decide +kernel)) t3P6_pwQ t3P6_qvQ (fun i => match i with | 0 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 1 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 2 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 3 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel) (fun i => match i with | 0 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [truncSerQ_ofNat, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 1 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [truncSerQ_ofNat, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 2 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [truncSerQ_ofNat, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 3 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; apply truncSerQ_eq_of_coeff; decide +kernel)
def t3P6_pwQr : Fin 4 → TruncSerQ 2 := ![⟨![0, ((3 : ℚ) / 10)]⟩, ⟨![0, ((-47 : ℚ) / 20)]⟩, ⟨![0, ((51 : ℚ) / 8)]⟩, ⟨![((-3 : ℚ) / 10), ((-591 : ℚ) / 100)]⟩]
def t3P6_qvQr : Fin 4 → TruncSerQ 2 := ![⟨![0, ((-13 : ℚ) / 20)]⟩, ⟨![0, ((63 : ℚ) / 20)]⟩, ⟨![((-9 : ℚ) / 20), ((-687 : ℚ) / 800)]⟩, ⟨![((17 : ℚ) / 10), ((-3279 : ℚ) / 400)]⟩]
def t3P6_qm_Qr : Matrix (Fin 4) (Fin 4) (TruncSerQ 2) := ![![⟨![0, ((-47 : ℚ) / 20)]⟩, ⟨![0, ((-6 : ℚ) / 5)]⟩, ⟨![0, ((-9 : ℚ) / 100)]⟩, ⟨![0, ((-27 : ℚ) / 1000)]⟩], ![⟨![0, ((51 : ℚ) / 4)]⟩, ⟨![0, ((141 : ℚ) / 20)]⟩, ⟨![0, ((-99 : ℚ) / 200)]⟩, ⟨![0, ((243 : ℚ) / 2000)]⟩], ![⟨![((-9 : ℚ) / 10), ((-1773 : ℚ) / 100)]⟩, ⟨![0, ((-51 : ℚ) / 4)]⟩, ⟨![0, ((411 : ℚ) / 80)]⟩, ⟨![0, ((-171 : ℚ) / 160)]⟩], ![⟨![4, 0]⟩, ⟨![((3 : ℚ) / 10), ((591 : ℚ) / 100)]⟩, ⟨![((9 : ℚ) / 100), ((-2301 : ℚ) / 250)]⟩, ⟨![((27 : ℚ) / 1000), ((14541 : ℚ) / 5000)]⟩]]
def t3P6_adj_Qr : Matrix (Fin 4) (Fin 4) (TruncSerQ 2) := ![![⟨![0, 0]⟩, ⟨![0, 0]⟩, ⟨![0, 0]⟩, ⟨![0, 0]⟩], ![⟨![0, ((2187 : ℚ) / 100000)]⟩, ⟨![0, 0]⟩, ⟨![0, 0]⟩, ⟨![0, 0]⟩], ![⟨![0, ((13851 : ℚ) / 100000)]⟩, ⟨![0, ((2187 : ℚ) / 100000)]⟩, ⟨![0, 0]⟩, ⟨![0, 0]⟩], ![⟨![0, ((-7047 : ℚ) / 10000)]⟩, ⟨![0, ((-729 : ℚ) / 10000)]⟩, ⟨![0, 0]⟩, ⟨![0, 0]⟩]]
lemma t3P6_chow_Qr :
    (quotMulMat t3P6_pwQr (quotDeriv t3P6_pwQr)).det = 0 ∧ ∀ i, quotAdj t3P6_pwQr (quotDeriv t3P6_pwQr) t3P6_qvQr i = 0 := by
  have hQM_Qr : quotMulMat t3P6_pwQr (quotDeriv t3P6_pwQr) = t3P6_qm_Qr := by
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
  have hAdj_Qr : t3P6_qm_Qr.adjugate = t3P6_adj_Qr := by
    apply Matrix.ext; intro i j; rw [adj4_fast]; fin_cases i <;> fin_cases j <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
  have hDet_Qr : t3P6_qm_Qr.det = (t3P6_qm_Qr * t3P6_adj_Qr) 0 0 := by
    rw [← hAdj_Qr, Matrix.mul_adjugate]; simp
  exact ⟨by rw [hQM_Qr, hDet_Qr]; apply truncSerQ_eq_of_coeff; decide +kernel, fun i => by unfold quotAdj; rw [hQM_Qr, hAdj_Qr]; fin_cases i <;> (apply truncSerQ_eq_of_coeff; decide +kernel)⟩
def t3P6_qm_M : Matrix (Fin 4) (Fin 4) (ModSerN 7) := ![![⟨![0, 838, 16381, 4675, 15179, 9947, 11486]⟩, ⟨![0, 10083, 12444, 15352, 201, 16266, 13623]⟩, ⟨![0, 14622, 1587, 7186, 4621, 14888, 13063]⟩, ⟨![0, 7748, 592, 113, 8534, 11573, 5924]⟩], ![⟨![0, 12618, 4029, 12145, 12313, 13959, 12473]⟩, ⟨![0, 14293, 1278, 2782, 4884, 3773, 15963]⟩, ⟨![0, 13193, 16695, 12686, 12143, 2896, 1283]⟩, ⟨![0, 15555, 3355, 13526, 11621, 14112, 12300]⟩], ![⟨![11764, 6537, 15984, 1674, 337, 8856, 4893]⟩, ⟨![0, 4189, 12778, 4662, 4494, 2848, 4334]⟩, ⟨![0, 14081, 699, 79, 15130, 7191, 7392]⟩, ⟨![0, 9768, 1757, 8163, 15379, 313, 9302]⟩], ![⟨![4, 0, 0, 0, 0, 0, 0]⟩, ⟨![1681, 14628, 11479, 16249, 5490, 13855, 15176]⟩, ⟨![2185, 6243, 7964, 3200, 3098, 15279, 3213]⟩, ⟨![9059, 16262, 8748, 15144, 11193, 10165, 7234]⟩]]
def t3P6_adj_M : Matrix (Fin 4) (Fin 4) (ModSerN 7) := ![![⟨![0, 0, 10288, 5195, 15126, 9536, 16494]⟩, ⟨![0, 0, 8578, 15609, 11283, 9424, 2336]⟩, ⟨![0, 0, 7842, 6222, 10547, 5610, 16282]⟩, ⟨![0, 0, 0, 4784, 9188, 4599, 858]⟩], ![⟨![0, 7842, 4808, 8678, 6426, 13445, 598]⟩, ⟨![0, 0, 15924, 3866, 14996, 1778, 5332]⟩, ⟨![0, 0, 14377, 8069, 3545, 11248, 7460]⟩, ⟨![0, 0, 7842, 13566, 1711, 12845, 12272]⟩], ![⟨![0, 16052, 1859, 3815, 3820, 722, 14410]⟩, ⟨![0, 7842, 10617, 15154, 3840, 6402, 8168]⟩, ⟨![0, 0, 6093, 16522, 368, 5032, 10840]⟩, ⟨![0, 0, 14377, 8887, 15421, 472, 6372]⟩], ![⟨![0, 10623, 5823, 11948, 3722, 13709, 5096]⟩, ⟨![0, 7474, 4370, 11638, 13664, 11166, 14305]⟩, ⟨![0, 0, 12065, 127, 9202, 9864, 4755]⟩, ⟨![0, 0, 1309, 8031, 3124, 461, 948]⟩]]
lemma t3P6_qm_M_r0 (j : Fin 4) : quotMulMat t3P6_pwN (quotDeriv t3P6_pwN) 0 j = t3P6_qm_M 0 j := by
  fin_cases j <;> (apply modSerN_eq_of_coeff; decide +kernel)
lemma t3P6_qm_M_r1 (j : Fin 4) : quotMulMat t3P6_pwN (quotDeriv t3P6_pwN) 1 j = t3P6_qm_M 1 j := by
  fin_cases j <;> (apply modSerN_eq_of_coeff; decide +kernel)
lemma t3P6_qm_M_r2 (j : Fin 4) : quotMulMat t3P6_pwN (quotDeriv t3P6_pwN) 2 j = t3P6_qm_M 2 j := by
  fin_cases j <;> (apply modSerN_eq_of_coeff; decide +kernel)
lemma t3P6_qm_M_r3 (j : Fin 4) : quotMulMat t3P6_pwN (quotDeriv t3P6_pwN) 3 j = t3P6_qm_M 3 j := by
  fin_cases j <;> (apply modSerN_eq_of_coeff; decide +kernel)
lemma t3P6_adj_M_r0 (j : Fin 4) : t3P6_qm_M.adjugate 0 j = t3P6_adj_M 0 j := by
  rw [adj4_fast]; fin_cases j <;> (apply modSerN_eq_of_coeff; decide +kernel)
lemma t3P6_adj_M_r1 (j : Fin 4) : t3P6_qm_M.adjugate 1 j = t3P6_adj_M 1 j := by
  rw [adj4_fast]; fin_cases j <;> (apply modSerN_eq_of_coeff; decide +kernel)
lemma t3P6_adj_M_r2 (j : Fin 4) : t3P6_qm_M.adjugate 2 j = t3P6_adj_M 2 j := by
  rw [adj4_fast]; fin_cases j <;> (apply modSerN_eq_of_coeff; decide +kernel)
lemma t3P6_adj_M_r3 (j : Fin 4) : t3P6_qm_M.adjugate 3 j = t3P6_adj_M 3 j := by
  rw [adj4_fast]; fin_cases j <;> (apply modSerN_eq_of_coeff; decide +kernel)
lemma t3P6_chow_M :
    ModSerN.divXPow 2 (quotMulMat t3P6_pwN (quotDeriv t3P6_pwN)).det * t3P6_invUM = 1 ∧ ∀ i, t3P6_invUM * ModSerN.divXPow 2 (quotAdj t3P6_pwN (quotDeriv t3P6_pwN) t3P6_qvN i) = t3P6_vaM i := by
  have hQM_M : quotMulMat t3P6_pwN (quotDeriv t3P6_pwN) = t3P6_qm_M := by
    apply Matrix.ext; intro i j; fin_cases i; exact t3P6_qm_M_r0 j; exact t3P6_qm_M_r1 j; exact t3P6_qm_M_r2 j; exact t3P6_qm_M_r3 j
  have hAdj_M : t3P6_qm_M.adjugate = t3P6_adj_M := by
    apply Matrix.ext; intro i j; fin_cases i; exact t3P6_adj_M_r0 j; exact t3P6_adj_M_r1 j; exact t3P6_adj_M_r2 j; exact t3P6_adj_M_r3 j
  have hDet_M : t3P6_qm_M.det = (t3P6_qm_M * t3P6_adj_M) 0 0 := by
    rw [← hAdj_M, Matrix.mul_adjugate]; simp
  have hdivD_M : ModSerN.divXPow 2 t3P6_qm_M.det = (⟨![16472, 4733, 12003, 13653, 5901]⟩ : ModSerN 5) := by
    rw [hDet_M]; apply modSerN_eq_of_coeff; decide +kernel
  have hdivR_M : ∀ i : Fin 4, ModSerN.divXPow 2 (t3P6_adj_M.mulVec t3P6_qvN i) = (![⟨![8236, 13932, 15703, 2621, 4762]⟩, ⟨![12689, 2316, 7763, 5903, 4071]⟩, ⟨![8236, 5708, 3934, 4971, 13642]⟩, ⟨![3350, 1629, 1421, 8829, 13842]⟩] : Fin 4 → ModSerN 5) i := fun i => by
    fin_cases i <;> (apply modSerN_eq_of_coeff; decide +kernel)
  exact ⟨by rw [hQM_M, hdivD_M]; apply modSerN_eq_of_coeff; decide +kernel, fun i => by unfold quotAdj; rw [hQM_M, hAdj_M, hdivR_M i]; fin_cases i <;> (apply modSerN_eq_of_coeff; decide +kernel)⟩
def t3P6_qm_Qfull : Matrix (Fin 4) (Fin 4) (TruncSerQ 4) := ![![⟨![0, ((-47 : ℚ) / 20), ((296033 : ℚ) / 4000), ((-1199190739 : ℚ) / 800000)]⟩, ⟨![0, ((-6 : ℚ) / 5), ((20217 : ℚ) / 500), ((-84541011 : ℚ) / 100000)]⟩, ⟨![0, ((-9 : ℚ) / 100), ((25191 : ℚ) / 20000), ((83375847 : ℚ) / 4000000)]⟩, ⟨![0, ((-27 : ℚ) / 1000), ((734193 : ℚ) / 200000), ((-8151083019 : ℚ) / 40000000)]⟩], ![⟨![0, ((51 : ℚ) / 4), ((-255849 : ℚ) / 800), ((954629067 : ℚ) / 160000)]⟩, ⟨![0, ((141 : ℚ) / 20), ((-888099 : ℚ) / 4000), ((3597572217 : ℚ) / 800000)]⟩, ⟨![0, ((-99 : ℚ) / 200), ((1284801 : ℚ) / 40000), ((-8200683783 : ℚ) / 8000000)]⟩, ⟨![0, ((243 : ℚ) / 2000), ((-10812237 : ℚ) / 400000), ((124429795671 : ℚ) / 80000000)]⟩], ![⟨![((-9 : ℚ) / 10), ((-1773 : ℚ) / 100), ((4901697 : ℚ) / 20000), ((-13060510851 : ℚ) / 4000000)]⟩, ⟨![0, ((-51 : ℚ) / 4), ((255849 : ℚ) / 800), ((-954629067 : ℚ) / 160000)]⟩, ⟨![0, ((411 : ℚ) / 80), ((-3387669 : ℚ) / 16000), ((16217113827 : ℚ) / 3200000)]⟩, ⟨![0, ((-171 : ℚ) / 160), ((673197 : ℚ) / 6400), ((-6034337847 : ℚ) / 1280000)]⟩], ![⟨![4, 0, 0, 0]⟩, ⟨![((3 : ℚ) / 10), ((591 : ℚ) / 100), ((-1633899 : ℚ) / 20000), ((4353503617 : ℚ) / 4000000)]⟩, ⟨![((9 : ℚ) / 100), ((-2301 : ℚ) / 250), ((15286119 : ℚ) / 50000), ((-490550034 : ℚ) / 78125)]⟩, ⟨![((27 : ℚ) / 1000), ((14541 : ℚ) / 5000), ((-11360049 : ℚ) / 62500), ((73010366967 : ℚ) / 12500000)]⟩]]
def t3P6_adj_Qfull : Matrix (Fin 4) (Fin 4) (TruncSerQ 4) := ![![⟨![0, 0, ((527067 : ℚ) / 400000), ((-4365299061 : ℚ) / 80000000)]⟩, ⟨![0, 0, ((21141 : ℚ) / 100000), ((-41605353 : ℚ) / 20000000)]⟩, ⟨![0, 0, ((2187 : ℚ) / 100000), ((51342579 : ℚ) / 20000000)]⟩, ⟨![0, 0, 0, ((123201 : ℚ) / 100000)]⟩], ![⟨![0, ((2187 : ℚ) / 100000), ((-48642849 : ℚ) / 10000000), ((301054699359 : ℚ) / 4000000000)]⟩, ⟨![0, 0, ((-135351 : ℚ) / 400000), ((-3353410467 : ℚ) / 80000000)]⟩, ⟨![0, 0, ((8019 : ℚ) / 200000), ((-902668077 : ℚ) / 40000000)]⟩, ⟨![0, 0, ((2187 : ℚ) / 100000), ((-141672321 : ℚ) / 20000000)]⟩], ![⟨![0, ((13851 : ℚ) / 100000), ((-18054927 : ℚ) / 10000000), ((650860650657 : ℚ) / 4000000000)]⟩, ⟨![0, ((2187 : ℚ) / 100000), ((-232389 : ℚ) / 625000), ((278984069109 : ℚ) / 4000000000)]⟩, ⟨![0, 0, ((3159 : ℚ) / 25000), ((332721387 : ℚ) / 20000000)]⟩, ⟨![0, 0, ((8019 : ℚ) / 200000), ((144540423 : ℚ) / 40000000)]⟩], ![⟨![0, ((-7047 : ℚ) / 10000), ((-16810641 : ℚ) / 1000000), ((1087623678231 : ℚ) / 400000000)]⟩, ⟨![0, ((-729 : ℚ) / 10000), ((-5506731 : ℚ) / 500000), ((374660985717 : ℚ) / 400000000)]⟩, ⟨![0, 0, ((-41067 : ℚ) / 10000), ((145803879 : ℚ) / 500000)]⟩, ⟨![0, 0, ((-22113 : ℚ) / 20000), ((319391199 : ℚ) / 4000000)]⟩]]
lemma t3P6_chow_Qfull :
    ∀ i, TruncSerQ.divXPow 2 (quotMulMat t3P6_pwQ (quotDeriv t3P6_pwQ)).det * t3P6_vaQ i = TruncSerQ.divXPow 2 (quotAdj t3P6_pwQ (quotDeriv t3P6_pwQ) t3P6_qvQ i) := by
  have hQM_Qfull : quotMulMat t3P6_pwQ (quotDeriv t3P6_pwQ) = t3P6_qm_Qfull := by
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
  have hAdj_Qfull : t3P6_qm_Qfull.adjugate = t3P6_adj_Qfull := by
    apply Matrix.ext; intro i j; rw [adj4_fast]; fin_cases i <;> fin_cases j <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
  have hDet_Qfull : t3P6_qm_Qfull.det = (t3P6_qm_Qfull * t3P6_adj_Qfull) 0 0 := by
    rw [← hAdj_Qfull, Matrix.mul_adjugate]; simp
  have hdivD_Qfull : TruncSerQ.divXPow 2 t3P6_qm_Qfull.det = (⟨![((-19683 : ℚ) / 1000000), ((45720693 : ℚ) / 25000000)]⟩ : TruncSerQ 2) := by
    rw [hDet_Qfull]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hdivR_Qfull : ∀ i : Fin 4, TruncSerQ.divXPow 2 (t3P6_adj_Qfull.mulVec t3P6_qvQ i) = (![⟨![((-19683 : ℚ) / 2000000), ((145977147 : ℚ) / 200000000)]⟩, ⟨![((19683 : ℚ) / 4000000), ((170919153 : ℚ) / 400000000)]⟩, ⟨![((-19683 : ℚ) / 2000000), ((-222264081 : ℚ) / 400000000)]⟩, ⟨![((19683 : ℚ) / 100000), ((-621404703 : ℚ) / 40000000)]⟩] : Fin 4 → TruncSerQ 2) i := fun i => by
    fin_cases i <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
  intro i; unfold quotAdj; rw [hQM_Qfull, hAdj_Qfull, hdivD_Qfull, hdivR_Qfull i]; fin_cases i <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
theorem t3P6_cert :
    ∃ (vA : Fin 4 → PowerSeries ℤ_[7])
      (hM_det : PadicInt.toZMod (PowerSeries.constantCoeff (chowEvalMat 0 (t3PwPS .P6 0) vA (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t3P6_b s))).det) ≠ 0)
      (m0 : Fin 3 → ℤ_[7])
      (h0 : ∀ j, evalPS (7 * m0 j) (dvd_mul_right 7 (m0 j)) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff (chowMovingF 0 (t3PwPS .P6 0) vA (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t3P6_e0) (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t3P6_b s)) hM_det)) (t3P6_B3 j)) = 0)
      (h1 : ∀ j, PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS (m0 j) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff (chowMovingF 0 (t3PwPS .P6 0) vA (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t3P6_e0) (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t3P6_b s)) hM_det)) (t3P6_B3 j)))) ≠ 0),
      let fA := chowMovingF 0 (t3PwPS .P6 0) vA (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t3P6_e0) (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t3P6_b s)) hM_det
      (∀ e, toModSer5 (fA e) = t3P6_fA5 e) ∧
      (∀ j, PadicInt.toZModPow 4 (m0 j) = (t3P6_m4 j : ZMod (7 ^ 4))) ∧
      (∀ j, toModSer5 (henselRootPSFrom 3 fA (t3P6_B3 j) (m0 j) (h0 j) (h1 j)) = t3P6_s5 j) ∧
      (∀ e, toTruncSerQ7Hom 2 (fA e) = truncSerQToQ7 2 (t3P6_fAQ e)) ∧
      (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 PowerSeries.constantCoeff fA) = Stage2.mapV 3 (Rat.castHom ℚ_[7]) t3P6_fA0Q) ∧
      (∀ (m : ℤ_[7]), m ≠ 0 → ∀ (E : Stage2.Div ℚ_[7]) (hE : IsChowWDiv 4 E (qcT3DenW (diskParam .P6 m).1 (diskParam .P6 m).2.1 (diskParam .P6 m).2.2) (fun a b c => qcT3ChowW a b c (diskParam .P6 m).1 (diskParam .P6 m).2.1 (diskParam .P6 m).2.2)), (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA (diskSpec .P6).xPS (diskSpec .P6).yPS (diskSpec .P6).zPS) : ℚ_[7]) ≠ 0 → (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA 1 0 0) : ℚ_[7]) ≠ 0 → let mB : Fin 3 → ℤ_[7] := fun j => m0 j + m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSFromTilde 3 fA (t3P6_B3 j) (m0 j) (h0 j) (h1 j)); (∀ j : Fin 3, mod5To4 (PadicInt.toZModPow 5 (mB j)) = mod5To4 (henselM5 (t3P6_m4 j) (t3P6_s5 j) (PadicInt.toZModPow 5 m))) ∧ Disjoint (ptDiv0Q7 .P6 m).1.support (subD0Q7 4 E hE.deg).1.support ∧ h7LocQ7 (ptDiv0Q7 .P6 m) (subD0Q7 4 E hE.deg) = log7 (((evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA (diskSpec .P6).xPS (diskSpec .P6).yPS (diskSpec .P6).zPS) : ℚ_[7]) / (((diskParam .P6 m).1 : ℚ_[7]) + (diskParam .P6 m).2.1 + (diskParam .P6 m).2.2) ^ 3) / (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA 1 0 0) : ℚ_[7])) + (([0].length : ℤ) - 3) * h7LocQ7 (ptDiv0Q7 .P6 m) baseOffsetQ7 + ([0].map (fun l => h7LocQ7 (ptDiv0Q7 .P6 m) (rlineWDiv l))).sum - ([(.P4, (1 : ℤ)), (.P5, (1 : ℤ))].map (fun (bk : Disk11 × ℤ) => (bk.2 : ℤ_[7]) * h7LocQ7 (ptDiv0Q7 .P6 m) (baseAltQ7 bk.1))).sum - ∑ j : Fin 3, (h7LocQ7 (ptDiv0Q7 .P6 m) (baseAltQ7 (t3P6_B3 j)) + h7LocQ7 (ptDiv0Q7 .P6 m) ⟨tinyDiv [(t3P6_B3 j, mB j, 0)], degDiv_tinyDiv _⟩)) := by
  rcases t3P6_pwqv_mod with ⟨hPwN, hQvN⟩
  rcases t3P6_pwqv_q with ⟨hPwQ_full, hQvQ_full⟩
  have hPwQ_r : ∀ i, toTruncSerQ7Hom 2 (t3PwPS .P6 0 i) = truncSerQToQ7 2 (t3P6_pwQr i) := fun i => by
    rw [toTruncSerQ7_trunc (by decide : 2 ≤ 4) _ _ (hPwQ_full i)]; congr 1; fin_cases i <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
  have hQvQ_r : ∀ i, toTruncSerQ7Hom 2 (t3QvPS .P6 0 i) = truncSerQToQ7 2 (t3P6_qvQr i) := fun i => by
    rw [toTruncSerQ7_trunc (by decide : 2 ≤ 4) _ _ (hQvQ_full i)]; congr 1; fin_cases i <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
  rcases certify_chowVA_pos (by omega : 0 < 5) (t3PwPS .P6 0) (t3QvPS .P6 0) t3P6_pwQr t3P6_qvQr hPwQ_r hQvQ_r t3P6_chow_Qr.1 t3P6_chow_Qr.2 t3P6_pwN t3P6_qvN hPwN hQvN t3P6_invUM t3P6_vaM t3P6_chow_M.1 t3P6_chow_M.2 with ⟨hD_lt, hD_u, hR_lt, hVAM, hVA_pos⟩
  let vA := chowVA 2 (t3PwPS .P6 0) (t3QvPS .P6 0) hD_lt hD_u hR_lt
  have hPw5 : ∀ i, toModSer5 (t3PwPS .P6 0 i) = t3P6_pw5 i := fun i => (toModSer5_of_toModSerN (by omega) (hPwN i)).trans (by fin_cases i <;> decide +kernel)
  have hVA5 : ∀ i, toModSer5 (vA i) = t3P6_va5 i := fun i => (toModSer5_of_toModSerN (by omega) (hVAM i)).trans (by fin_cases i <;> decide +kernel)
  rcases moving_chow_cubic_cert_occ (by omega) (by omega) .P6 0 (t3PwPS .P6 0) vA t3P6_pw5 t3P6_va5 hPw5 hVA5
    (fun m hm => ⟨(hVA_pos m hm).1, fun _ _ => trivial⟩) (t3QvPS .P6 0) (fun m hm => (hVA_pos m hm).2) [0] [(.P4, 1), (.P5, 1)] t3P6_B3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    t3P6_e0 t3P6_b t3P6_he0_R t3P6_hb_R t3P6_M5 t3P6_rhs5 t3P6_beta5 t3P6_fA5
    (by dsimp only; intro i j; rw [evalV3_quot_eq_of_mon _ _ _ _ _ t3P6_mon t3P6_hmon]; fin_cases i <;> fin_cases j <;> decide +kernel) (by dsimp only; intro i; rw [evalV3_quot_eq_of_mon _ _ _ _ _ t3P6_mon t3P6_hmon]; fin_cases i <;> decide +kernel)
    (mod5To7_det_ne_zero_of_inv t3P6_M5 t3P6_invM7 (by intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by funext i; fin_cases i <;> decide +kernel) (by intro e; revert e; decide +kernel)
    ⟨⟨(3, 0, 0), by decide⟩, by decide⟩
    t3P6_m4 t3P6_s5 (by decide) (by intro j; fin_cases j <;> decide +kernel) (by intro j; fin_cases j <;> decide +kernel)
    (by intro j; fin_cases j <;> decide +kernel) (by intro j; fin_cases j <;> decide +kernel)
    (fun j m' => notMem_R_eff_pt [0] [(.P4, 1), (.P5, 1)] (t3P6_B3 j) m' (by fin_cases j <;> decide)) with
    ⟨hM_det, m0, h0, h1, hfA5, hm4, hs5, hall⟩
  have hVAQ : ∀ i, toTruncSerQ7Hom 2 (vA i) = truncSerQToQ7 2 (t3P6_vaQ i) :=
    toTruncSerQ7_chowVA (t3PwPS .P6 0) (t3QvPS .P6 0) _ hD_u _ t3P6_pwQ t3P6_qvQ hPwQ_full hQvQ_full t3P6_vaQ t3P6_chow_Qfull
  have hPwQK : ∀ i, toTruncSerQ7Hom 2 (t3PwPS .P6 0 i) = truncSerQToQ7 2 (t3P6_pwQK i) := fun i => by
    rw [toTruncSerQ7_trunc (by decide : 2 ≤ 4) _ _ (hPwQ_full i)]; exact congrArg (truncSerQToQ7 2) (by fin_cases i <;> (apply truncSerQ_eq_of_coeff; decide +kernel))
  have hfAQ := toTruncSerQ7_chowMovingF 0 (t3PwPS .P6 0) vA t3P6_e0 t3P6_b hM_det t3P6_pwQK t3P6_vaQ hPwQK hVAQ t3P6_MQ t3P6_rhsQ t3P6_betaQ t3P6_fAQ
    (by dsimp only; intro i j; rw [evalV3_quot_eq_of_mon_R _ _ _ _ _ t3P6Q_mon t3P6Q_hmon]; fin_cases i <;> fin_cases j <;> (simp only [Stage2.mapV, eq_intCast, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel)) (by dsimp only; intro i; rw [evalV3_quot_eq_of_mon_R _ _ _ _ _ t3P6Q_mon t3P6Q_hmon]; fin_cases i <;> (simp only [Stage2.mapV, eq_intCast, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel)) (by funext i; fin_cases i <;> (apply truncSerQ_eq_of_coeff; decide +kernel)) (by intro e; apply truncSerQ_eq_of_coeff; intro j; simp only [truncSerQ_intCast]; clear * - e j; revert e j; decide +kernel)
  have hfA0_rat : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 PowerSeries.constantCoeff (chowMovingF 0 (t3PwPS .P6 0) vA (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t3P6_e0) (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t3P6_b s)) hM_det)) = Stage2.mapV 3 (Rat.castHom ℚ_[7]) t3P6_fA0Q := by
    funext e; have h := congrArg (fun s : TruncSerQ7 2 => s.coeff ⟨0, by decide⟩) (hfAQ e)
    change ((PowerSeries.coeff 0 _ : ℤ_[7]) : ℚ_[7]) = ((t3P6_fAQ e).coeff ⟨0, by decide⟩ : ℚ_[7]) at h
    change ((PowerSeries.constantCoeff _ : ℤ_[7]) : ℚ_[7]) = (t3P6_fA0Q e : ℚ_[7])
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, h]; congr 1; clear * - e; revert e; decide +kernel
  exact ⟨vA, hM_det, m0, h0, h1, hfA5, hm4, hs5, hfAQ, hfA0_rat, (fun m hm E hE hfQ hfP0 => let h := hall m hm E _ _ hE (t3_chow_poly_spec .P6 0 m) (t3P6_disj m E hE).1 (t3P6_disj m E hE).2 hfQ hfP0; ⟨h.2.1, h.2.2.1, h.2.2.2⟩)⟩

end BdmtvSplitCartan13.Stage4

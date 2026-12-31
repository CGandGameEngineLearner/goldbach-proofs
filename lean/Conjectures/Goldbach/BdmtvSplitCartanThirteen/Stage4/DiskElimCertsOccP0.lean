import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DiskElimCertsOccP01Mov

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 4 Disk Elimination — Occupied Residue Disk `P0`
-/

namespace BdmtvSplitCartan13.Stage4

open Filter Topology Stage2
open scoped Matrix Polynomial

/-! ### Moving Cubic `t3P0` (`T3` on `P0`, `r=4, M=6, lam=0, rlines=[0], fix=[('P2', 1), ('P3', 1)], B3=['P1', 'V0', 'V1']`) -/
private def t3P0_e0 : Stage2.V 3 ℤ := mkV3 9 33 (-9) (-42) (-30) 0 0 19 0 0
private def t3P0_b : Fin 4 → Stage2.V 3 ℤ := ![
  mkV3 0 (-1) (-3) 1 4 3 0 0 0 0,
  mkV3 (-27) (-99) 27 107 33 0 19 0 0 0,
  mkV3 (-3) (-11) 3 14 10 0 0 0 19 0,
  mkV3 3 (-8) (-60) 5 47 0 0 0 0 57]
private def t3P0_invDN : ModSerN 10 := ⟨![405, 5492, 1491, 10813, 12554, 529, 6637, 1409, 14668, 13466]⟩
private def t3P0_gN : Fin 15 → ModSerN 10 := ![⟨![1, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨![0, 16801, 16762, 16432, 13795, 9848, 1704, 14648, 11320, 6689]⟩, ⟨![0, 0, 12, 162, 1794, 1043, 15630, 13247, 4771, 7097]⟩, ⟨![0, 0, 1, 13, 142, 1401, 13028, 15169, 7645, 582]⟩, ⟨![0, 0, 0, 0, 0, 0, 0, 0, 1, 13]⟩, ⟨![0, 16801, 16771, 16625, 16204, 1959, 622, 11246, 11165, 492]⟩, ⟨![0, 16804, 16786, 16660, 15832, 10753, 16560, 16108, 868, 2037]⟩, ⟨![0, 0, 3, 42, 471, 4734, 10909, 13381, 6358, 106]⟩, ⟨![0, 0, 0, 0, 0, 1, 13, 148, 1475, 13876]⟩, ⟨![0, 3, 63, 792, 8433, 15059, 2466, 10467, 382, 9652]⟩, ⟨![0, 0, 3, 48, 561, 5784, 4857, 15112, 12435, 16105]⟩, ⟨![0, 0, 0, 0, 0, 3, 42, 489, 4956, 13462]⟩, ⟨![0, 1, 17, 201, 2081, 3155, 13838, 15762, 10384, 10224]⟩, ⟨![0, 0, 0, 0, 0, 3, 48, 583, 6089, 8418]⟩, ⟨![0, 0, 0, 0, 1, 17, 207, 2173, 4224, 7942]⟩]
private def t3P0_pwN : Fin 4 → ModSerN 10 := ![⟨![0, 0, 0, 0, 1, 17, 207, 2173, 4224, 7942]⟩, ⟨![0, 16806, 16790, 16606, 14726, 13652, 2969, 1045, 6423, 6583]⟩, ⟨![0, 3, 63, 792, 8433, 15059, 2466, 10467, 382, 9652]⟩, ⟨![0, 6, 36, 182, 603, 14848, 16185, 5561, 5642, 16315]⟩]
private def t3P0_qvN : Fin 4 → ModSerN 10 := ![⟨![0, 0, 0, 0, 0, 16804, 16759, 16224, 10718, 8389]⟩, ⟨![0, 0, 3, 48, 561, 5784, 4857, 15112, 12435, 16105]⟩, ⟨![0, 3, 21, 147, 975, 6054, 247, 699, 15939, 14770]⟩, ⟨![0, 16801, 16762, 16432, 13795, 9848, 1704, 14648, 11320, 6689]⟩]
private def t3P0_invUM : ModSerN 6 := ⟨![15562, 3738, 2370, 5304, 8505, 13840]⟩
private def t3P0_vaM : Fin 4 → ModSerN 6 := ![⟨![0, 0, 0, 0, 16804, 7]⟩, ⟨![0, 3, 16800, 11, 16793, 246]⟩, ⟨![1, 16797, 24, 16773, 89, 15670]⟩, ⟨![0, 1, 16801, 16796, 16714, 538]⟩]
private def t3P0_pw5 : Fin 4 → ModSer5 := ![⟨0, 0, 0, 0, 1⟩, ⟨0, 16806, 16790, 16606, 14726⟩, ⟨0, 3, 63, 792, 8433⟩, ⟨0, 6, 36, 182, 603⟩]
private def t3P0_va5 : Fin 4 → ModSer5 := ![⟨0, 0, 0, 0, 16804⟩, ⟨0, 3, 16800, 11, 16793⟩, ⟨1, 16797, 24, 16773, 89⟩, ⟨0, 1, 16801, 16796, 16714⟩]
private def t3P0_M5 : Matrix (Fin 4) (Fin 4) ModSer5 := ![![⟨0, 0, 0, 0, 10⟩, ⟨16780, 0, 0, 0, 41⟩, ⟨16804, 0, 0, 0, 13⟩, ⟨3, 0, 0, 0, 215⟩], ![⟨16806, 16797, 16761, 16459, 14523⟩, ⟨16789, 16766, 14699, 5849, 786⟩, ⟨16805, 16794, 16520, 15296, 5579⟩, ⟨16790, 16592, 16163, 11269, 15745⟩], ![⟨0, 55, 170, 1546, 9446⟩, ⟨332, 63, 9361, 12135, 5350⟩, ⟨39, 64, 1209, 6485, 14162⟩, ⟨16768, 1133, 2230, 8362, 6191⟩], ![⟨10, 16750, 42, 16209, 15114⟩, ⟨16662, 693, 12477, 10300, 14533⟩, ⟨16793, 1, 16423, 15286, 4482⟩, ⟨185, 15685, 1182, 5237, 15444⟩]]
private def t3P0_invM7 : Matrix (Fin 4) (Fin 4) (ZMod 7) := ![![2, 2, 6, 1], ![3, 0, 4, 0], ![6, 5, 2, 4], ![3, 5, 3, 4]]
private def t3P0_rhs5 : Fin 4 → ModSer5 := ![⟨16798, 0, 0, 0, 58⟩, ⟨16801, 16749, 15813, 11115, 8510⟩, ⟨117, 192, 4406, 7056, 11377⟩, ⟨16765, 231, 14933, 12814, 1191⟩]
private def t3P0_beta5 : Fin 4 → ModSer5 := ![⟨0, 57, 76, 589, 11629⟩, ⟨0, 0, 16805, 1, 16788⟩, ⟨3, 16805, 15, 16776, 145⟩, ⟨0, 16805, 16804, 16785, 11185⟩]
private def t3P0_fA5 : Stage2.V 3 ModSer5 := mkV3 ⟨0, 0, 0, 0, 19⟩ ⟨0, 16788, 16788, 16636, 19⟩ ⟨0, 16750, 16750, 16294, 16636⟩ ⟨0, 19, 57, 152, 323⟩ ⟨0, 114, 247, 1045, 1596⟩ ⟨0, 171, 228, 1767, 1273⟩ ⟨0, 0, 16769, 19, 16446⟩ ⟨19, 0, 0, 0, 0⟩ ⟨57, 16769, 285, 16218, 2755⟩ ⟨0, 16693, 16636, 15553, 15686⟩
private def t3P0_B3 : Fin 3 → Disk11 := ![.P1, .V0, .V1]
private def t3P0_m4 : Fin 3 → ℕ := ![0, 0, 0]
private def t3P0_s5 : Fin 3 → ModSer5 := ![⟨0, 0, 2, 16806, 7⟩, ⟨0, 13697, 15729, 9477, 3560⟩, ⟨0, 3102, 1027, 6962, 10655⟩]
private def t3P0_mon (m : Stage2.ReducedMon 3) : Fin 4 → ModSer5 :=
  match m.1.1, m.1.2.1, m.1.2.2 with
  | 3, 0, 0 => ![⟨1, 0, 0, 0, 9⟩, ⟨16804, 16798, 0, 16702, 16315⟩, ⟨0, 45, 16792, 489, 1833⟩, ⟨5, 16761, 76, 16510, 203⟩]
  | 2, 1, 0 => ![⟨0, 0, 0, 0, 16805⟩, ⟨1, 2, 12, 80, 546⟩, ⟨16805, 16796, 16760, 16456, 14530⟩, ⟨16806, 11, 0, 118, 467⟩]
  | 2, 0, 1 => ![⟨0, 0, 0, 0, 16805⟩, ⟨0, 2, 1, 28, 138⟩, ⟨1, 16796, 2, 16671, 16294⟩, ⟨16805, 13, 16783, 96, 16741⟩]
  | 1, 2, 0 => ![⟨0, 0, 0, 0, 1⟩, ⟨0, 16806, 16800, 16758, 16464⟩, ⟨1, 3, 32, 205, 1460⟩, ⟨16806, 3, 16793, 16771, 16429⟩]
  | 1, 1, 1 => ![⟨0, 0, 0, 0, 1⟩, ⟨0, 16806, 16801, 16765, 16519⟩, ⟨0, 5, 25, 180, 1212⟩, ⟨1, 16803, 16803, 16759, 16529⟩]
  | 1, 0, 2 => ![⟨0, 0, 0, 0, 16806⟩, ⟨0, 1, 0, 11, 57⟩, ⟨0, 16803, 16806, 16761, 16581⟩, ⟨0, 2, 0, 12, 22⟩]
  | 0, 3, 0 => ![⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0⟩]
  | 0, 2, 1 => ![⟨0, 0, 0, 0, 16806⟩, ⟨0, 1, 7, 49, 343⟩, ⟨0, 16804, 16775, 16602, 15347⟩, ⟨0, 16804, 14, 36, 378⟩]
  | 0, 1, 2 => ![⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 4, 30⟩, ⟨0, 1, 16804, 16798, 16660⟩, ⟨0, 16804, 8, 16785, 89⟩]
  | 0, 0, 3 => ![⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 16804, 16795, 16714⟩, ⟨0, 0, 12, 57, 384⟩, ⟨0, 1, 16803, 16780, 16736⟩]
  | _, _, _ => 0
private lemma t3P0_hmon_0 (m : Stage2.ReducedMon 3) :
    let xQ : Fin 4 → ModSer5 := quotOne - quotW + ((0 - 1 : ℤ) : ModSer5) • t3P0_va5
    let yQ : Fin 4 → ModSer5 := quotW - ((0 : ℤ) : ModSer5) • t3P0_va5
    quotMul t3P0_pw5 (quotMul t3P0_pw5 (quotPow t3P0_pw5 xQ m.1.1) (quotPow t3P0_pw5 yQ m.1.2.1))
      (quotPow t3P0_pw5 t3P0_va5 m.1.2.2) 0 = t3P0_mon m 0 := by
  dsimp only; revert m; decide +kernel
private lemma t3P0_hmon_1 (m : Stage2.ReducedMon 3) :
    let xQ : Fin 4 → ModSer5 := quotOne - quotW + ((0 - 1 : ℤ) : ModSer5) • t3P0_va5
    let yQ : Fin 4 → ModSer5 := quotW - ((0 : ℤ) : ModSer5) • t3P0_va5
    quotMul t3P0_pw5 (quotMul t3P0_pw5 (quotPow t3P0_pw5 xQ m.1.1) (quotPow t3P0_pw5 yQ m.1.2.1))
      (quotPow t3P0_pw5 t3P0_va5 m.1.2.2) 1 = t3P0_mon m 1 := by
  dsimp only; revert m; decide +kernel
private lemma t3P0_hmon_2 (m : Stage2.ReducedMon 3) :
    let xQ : Fin 4 → ModSer5 := quotOne - quotW + ((0 - 1 : ℤ) : ModSer5) • t3P0_va5
    let yQ : Fin 4 → ModSer5 := quotW - ((0 : ℤ) : ModSer5) • t3P0_va5
    quotMul t3P0_pw5 (quotMul t3P0_pw5 (quotPow t3P0_pw5 xQ m.1.1) (quotPow t3P0_pw5 yQ m.1.2.1))
      (quotPow t3P0_pw5 t3P0_va5 m.1.2.2) 2 = t3P0_mon m 2 := by
  dsimp only; revert m; decide +kernel
private lemma t3P0_hmon_3 (m : Stage2.ReducedMon 3) :
    let xQ : Fin 4 → ModSer5 := quotOne - quotW + ((0 - 1 : ℤ) : ModSer5) • t3P0_va5
    let yQ : Fin 4 → ModSer5 := quotW - ((0 : ℤ) : ModSer5) • t3P0_va5
    quotMul t3P0_pw5 (quotMul t3P0_pw5 (quotPow t3P0_pw5 xQ m.1.1) (quotPow t3P0_pw5 yQ m.1.2.1))
      (quotPow t3P0_pw5 t3P0_va5 m.1.2.2) 3 = t3P0_mon m 3 := by
  dsimp only; revert m; decide +kernel
private lemma t3P0_hmon (m : Stage2.ReducedMon 3) (i : Fin 4) :
    let xQ : Fin 4 → ModSer5 := quotOne - quotW + ((0 - 1 : ℤ) : ModSer5) • t3P0_va5
    let yQ : Fin 4 → ModSer5 := quotW - ((0 : ℤ) : ModSer5) • t3P0_va5
    quotMul t3P0_pw5 (quotMul t3P0_pw5 (quotPow t3P0_pw5 xQ m.1.1) (quotPow t3P0_pw5 yQ m.1.2.1))
      (quotPow t3P0_pw5 t3P0_va5 m.1.2.2) i = t3P0_mon m i := by
  fin_cases i
  · exact t3P0_hmon_0 m
  · exact t3P0_hmon_1 m
  · exact t3P0_hmon_2 m
  · exact t3P0_hmon_3 m
private def t3P0_pwM : Fin 4 → ModSerN 6 := ![⟨![0, 0, 0, 0, 1, 17]⟩, ⟨![0, 16806, 16790, 16606, 14726, 13652]⟩, ⟨![0, 3, 63, 792, 8433, 15059]⟩, ⟨![0, 6, 36, 182, 603, 14848]⟩]
private def t3P0_MM : Matrix (Fin 4) (Fin 4) (ModSerN 6) := ![![⟨![0, 0, 0, 0, 10, 46]⟩, ⟨![16780, 0, 0, 0, 41, 2108]⟩, ⟨![16804, 0, 0, 0, 13, 287]⟩, ⟨![3, 0, 0, 0, 215, 644]⟩], ![⟨![16806, 16797, 16761, 16459, 14523, 761]⟩, ⟨![16789, 16766, 14699, 5849, 786, 175]⟩, ⟨![16805, 16794, 16520, 15296, 5579, 8905]⟩, ⟨![16790, 16592, 16163, 11269, 15745, 4121]⟩], ![⟨![0, 55, 170, 1546, 9446, 1138]⟩, ⟨![332, 63, 9361, 12135, 5350, 6341]⟩, ⟨![39, 64, 1209, 6485, 14162, 13952]⟩, ⟨![16768, 1133, 2230, 8362, 6191, 4822]⟩], ![⟨![10, 16750, 42, 16209, 15114, 15272]⟩, ⟨![16662, 693, 12477, 10300, 14533, 14830]⟩, ⟨![16793, 1, 16423, 15286, 4482, 10616]⟩, ⟨![185, 15685, 1182, 5237, 15444, 11707]⟩]]
private def t3P0_rhsM : Fin 4 → ModSerN 6 := ![⟨![16798, 0, 0, 0, 58, 994]⟩, ⟨![16801, 16749, 15813, 11115, 8510, 2683]⟩, ⟨![117, 192, 4406, 7056, 11377, 13503]⟩, ⟨![16765, 231, 14933, 12814, 1191, 1288]⟩]
private def t3P0_betaM : Fin 4 → ModSerN 6 := ![⟨![0, 57, 76, 589, 11629, 16322]⟩, ⟨![0, 0, 16805, 1, 16788, 33]⟩, ⟨![3, 16805, 15, 16776, 145, 16310]⟩, ⟨![0, 16805, 16804, 16785, 11185, 11011]⟩]
private def t3P0_fAM : Stage2.V 3 (ModSerN 6) := mkV3 ⟨![0, 0, 0, 0, 19, 19]⟩ ⟨![0, 16788, 16788, 16636, 19, 15439]⟩ ⟨![0, 16750, 16750, 16294, 16636, 12475]⟩ ⟨![0, 19, 57, 152, 323, 722]⟩ ⟨![0, 114, 247, 1045, 1596, 7486]⟩ ⟨![0, 171, 228, 1767, 1273, 15352]⟩ ⟨![0, 0, 16769, 19, 16446, 627]⟩ ⟨![19, 0, 0, 0, 0, 0]⟩ ⟨![57, 16769, 285, 16218, 2755, 7364]⟩ ⟨![0, 16693, 16636, 15553, 15686, 5768]⟩
private def t3P0M_mon (m : Stage2.ReducedMon 3) : Fin 4 → ModSerN 6 :=
  match m.1.1, m.1.2.1, m.1.2.2 with
  | 3, 0, 0 => ![⟨![1, 0, 0, 0, 9, 0]⟩, ⟨![16804, 16798, 0, 16702, 16315, 12730]⟩, ⟨![0, 45, 16792, 489, 1833, 1073]⟩, ⟨![5, 16761, 76, 16510, 203, 10403]⟩]
  | 2, 1, 0 => ![⟨![0, 0, 0, 0, 16805, 16795]⟩, ⟨![1, 2, 12, 80, 546, 3774]⟩, ⟨![16805, 16796, 16760, 16456, 14530, 786]⟩, ⟨![16806, 11, 0, 118, 467, 4119]⟩]
  | 2, 0, 1 => ![⟨![0, 0, 0, 0, 16805, 16806]⟩, ⟨![0, 2, 1, 28, 138, 1097]⟩, ⟨![1, 16796, 2, 16671, 16294, 11983]⟩, ⟨![16805, 13, 16783, 96, 16741, 1773]⟩]
  | 1, 2, 0 => ![⟨![0, 0, 0, 0, 1, 7]⟩, ⟨![0, 16806, 16800, 16758, 16464, 14427]⟩, ⟨![1, 3, 32, 205, 1460, 10036]⟩, ⟨![16806, 3, 16793, 16771, 16429, 14467]⟩]
  | 1, 1, 1 => ![⟨![0, 0, 0, 0, 1, 6]⟩, ⟨![0, 16806, 16801, 16765, 16519, 14811]⟩, ⟨![0, 5, 25, 180, 1212, 8448]⟩, ⟨![1, 16803, 16803, 16759, 16529, 14722]⟩]
  | 1, 0, 2 => ![⟨![0, 0, 0, 0, 16806, 0]⟩, ⟨![0, 1, 0, 11, 57, 461]⟩, ⟨![0, 16803, 16806, 16761, 16581, 14822]⟩, ⟨![0, 2, 0, 12, 22, 592]⟩]
  | 0, 3, 0 => ![⟨![0, 0, 0, 0, 0, 0]⟩, ⟨![0, 0, 0, 0, 0, 0]⟩, ⟨![0, 0, 0, 0, 0, 0]⟩, ⟨![1, 0, 0, 0, 0, 0]⟩]
  | 0, 2, 1 => ![⟨![0, 0, 0, 0, 16806, 16800]⟩, ⟨![0, 1, 7, 49, 343, 2380]⟩, ⟨![0, 16804, 16775, 16602, 15347, 6771]⟩, ⟨![0, 16804, 14, 36, 378, 2340]⟩]
  | 0, 1, 2 => ![⟨![0, 0, 0, 0, 0, 0]⟩, ⟨![0, 0, 0, 4, 30, 218]⟩, ⟨![0, 1, 16804, 16798, 16660, 15932]⟩, ⟨![0, 16804, 8, 16785, 89, 51]⟩]
  | 0, 0, 3 => ![⟨![0, 0, 0, 0, 0, 3]⟩, ⟨![0, 0, 16804, 16795, 16714, 16210]⟩, ⟨![0, 0, 12, 57, 384, 2547]⟩, ⟨![0, 1, 16803, 16780, 16736, 16116]⟩]
  | _, _, _ => 0
private def t3P0M_x1 : Fin 4 → ModSerN 6 := ![⟨![1, 0, 0, 0, 3, 16800]⟩, ⟨![16806, 16804, 7, 16796, 14, 16561]⟩, ⟨![16806, 10, 16783, 34, 16718, 1137]⟩, ⟨![0, 16806, 6, 11, 93, 16269]⟩]
private def t3P0M_y1 : Fin 4 → ModSerN 6 := ![⟨![0, 0, 0, 0, 0, 0]⟩, ⟨![1, 0, 0, 0, 0, 0]⟩, ⟨![0, 0, 0, 0, 0, 0]⟩, ⟨![0, 0, 0, 0, 0, 0]⟩]
private def t3P0M_x2 : Fin 4 → ModSerN 6 := ![⟨![1, 0, 0, 0, 5, 16794]⟩, ⟨![16805, 16802, 13, 3, 192, 794]⟩, ⟨![16806, 23, 16747, 2, 15850, 13842]⟩, ⟨![2, 16785, 52, 16724, 604, 16295]⟩]
private def t3P0M_x3 : Fin 4 → ModSerN 6 := ![⟨![1, 0, 0, 0, 9, 0]⟩, ⟨![16804, 16798, 0, 16702, 16315, 12730]⟩, ⟨![0, 45, 16792, 489, 1833, 1073]⟩, ⟨![5, 16761, 76, 16510, 203, 10403]⟩]
private def t3P0M_y2 : Fin 4 → ModSerN 6 := ![⟨![0, 0, 0, 0, 0, 0]⟩, ⟨![0, 0, 0, 0, 0, 0]⟩, ⟨![1, 0, 0, 0, 0, 0]⟩, ⟨![0, 0, 0, 0, 0, 0]⟩]
private def t3P0M_y3 : Fin 4 → ModSerN 6 := ![⟨![0, 0, 0, 0, 0, 0]⟩, ⟨![0, 0, 0, 0, 0, 0]⟩, ⟨![0, 0, 0, 0, 0, 0]⟩, ⟨![1, 0, 0, 0, 0, 0]⟩]
private def t3P0M_z2 : Fin 4 → ModSerN 6 := ![⟨![0, 0, 0, 0, 16806, 3]⟩, ⟨![0, 1, 16804, 3, 16801, 82]⟩, ⟨![0, 16804, 8, 2, 11, 16494]⟩, ⟨![0, 0, 4, 16770, 40, 16759]⟩]
private def t3P0M_z3 : Fin 4 → ModSerN 6 := ![⟨![0, 0, 0, 0, 0, 3]⟩, ⟨![0, 0, 16804, 16795, 16714, 16210]⟩, ⟨![0, 0, 12, 57, 384, 2547]⟩, ⟨![0, 1, 16803, 16780, 16736, 16116]⟩]
private def t3P0M_xy : Fin 4 → ModSerN 6 := ![⟨![0, 0, 0, 0, 0, 1]⟩, ⟨![1, 0, 16806, 16796, 16722, 16205]⟩, ⟨![16806, 16804, 10, 34, 395, 2463]⟩, ⟨![16806, 10, 16789, 34, 16618, 16501]⟩]
private lemma t3P0M_pows :
    (quotOne - quotW + ((0 - 1 : ℤ) : ModSerN 6) • t3P0_vaM) = t3P0M_x1 ∧
    (quotW - ((0 : ℤ) : ModSerN 6) • t3P0_vaM) = t3P0M_y1 ∧
    quotPow t3P0_pwM t3P0M_x1 2 = t3P0M_x2 ∧ quotPow t3P0_pwM t3P0M_x1 3 = t3P0M_x3 ∧
    quotPow t3P0_pwM t3P0M_y1 2 = t3P0M_y2 ∧ quotPow t3P0_pwM t3P0M_y1 3 = t3P0M_y3 ∧
    quotPow t3P0_pwM t3P0_vaM 2 = t3P0M_z2 ∧ quotPow t3P0_pwM t3P0_vaM 3 = t3P0M_z3 ∧
    quotMul t3P0_pwM t3P0M_x1 t3P0M_y1 = t3P0M_xy := by
  have hx2 : quotPow t3P0_pwM t3P0M_x1 2 = t3P0M_x2 := by rw [quotPow_two_occ]; funext k; fin_cases k <;> (apply modSerN_eq_of_coeff; decide +kernel)
  have hy2 : quotPow t3P0_pwM t3P0M_y1 2 = t3P0M_y2 := by rw [quotPow_two_occ]; funext k; fin_cases k <;> (apply modSerN_eq_of_coeff; decide +kernel)
  have hz2 : quotPow t3P0_pwM t3P0_vaM 2 = t3P0M_z2 := by rw [quotPow_two_occ]; funext k; fin_cases k <;> (apply modSerN_eq_of_coeff; decide +kernel)
  refine ⟨by funext k; fin_cases k <;> (simp only [modSerN_intCast]; apply modSerN_eq_of_coeff; decide +kernel),
    by funext k; fin_cases k <;> (simp only [modSerN_intCast]; apply modSerN_eq_of_coeff; decide +kernel), hx2,
    by rw [quotPow_three_occ, hx2]; funext k; fin_cases k <;> (apply modSerN_eq_of_coeff; decide +kernel), hy2,
    by rw [quotPow_three_occ, hy2]; funext k; fin_cases k <;> (apply modSerN_eq_of_coeff; decide +kernel), hz2,
    by rw [quotPow_three_occ, hz2]; funext k; fin_cases k <;> (apply modSerN_eq_of_coeff; decide +kernel),
    by funext k; fin_cases k <;> (apply modSerN_eq_of_coeff; decide +kernel)⟩
private lemma t3P0M_hmon_a (i : Fin 4) :
    quotMul t3P0_pwM t3P0M_x2 t3P0M_y1 i = t3P0M_mon ⟨(2, 1, 0), by decide⟩ i ∧
    quotMul t3P0_pwM t3P0M_x2 t3P0_vaM i = t3P0M_mon ⟨(2, 0, 1), by decide⟩ i ∧
    quotMul t3P0_pwM t3P0M_x1 t3P0M_y2 i = t3P0M_mon ⟨(1, 2, 0), by decide⟩ i ∧
    quotMul t3P0_pwM t3P0M_xy t3P0_vaM i = t3P0M_mon ⟨(1, 1, 1), by decide⟩ i := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (fin_cases i <;> (apply modSerN_eq_of_coeff; decide +kernel))
private lemma t3P0M_hmon_b (i : Fin 4) :
    quotMul t3P0_pwM t3P0M_x1 t3P0M_z2 i = t3P0M_mon ⟨(1, 0, 2), by decide⟩ i ∧
    quotMul t3P0_pwM t3P0M_y2 t3P0_vaM i = t3P0M_mon ⟨(0, 2, 1), by decide⟩ i ∧
    quotMul t3P0_pwM t3P0M_y1 t3P0M_z2 i = t3P0M_mon ⟨(0, 1, 2), by decide⟩ i := by
  refine ⟨?_, ?_, ?_⟩ <;> (fin_cases i <;> (apply modSerN_eq_of_coeff; decide +kernel))
private lemma t3P0M_hmon (m : Stage2.ReducedMon 3) (i : Fin 4) :
    let xQ : Fin 4 → ModSerN 6 := quotOne - quotW + ((0 - 1 : ℤ) : ModSerN 6) • t3P0_vaM
    let yQ : Fin 4 → ModSerN 6 := quotW - ((0 : ℤ) : ModSerN 6) • t3P0_vaM
    quotMul t3P0_pwM (quotMul t3P0_pwM (quotPow t3P0_pwM xQ m.1.1) (quotPow t3P0_pwM yQ m.1.2.1))
      (quotPow t3P0_pwM t3P0_vaM m.1.2.2) i = t3P0M_mon m i := by
  dsimp only
  rcases t3P0M_pows with ⟨hxQ, hyQ, hx2, hx3, hy2, hy3, hz2, hz3, hxy⟩
  rw [hxQ, hyQ]
  rcases m with ⟨⟨a, b, c⟩, hm⟩
  rcases reducedMon3_cases ⟨(a, b, c), hm⟩ with h | h | h | h | h | h | h | h | h | h <;>
    (injection h with ha hb; injection hb with hb hc; subst ha; subst hb; subst hc)
  · simp only [hx3, quotPow_zero_occ, quotMul_quotOne]; rfl
  · simp only [hx2, quotPow_one_occ, quotPow_zero_occ, quotMul_quotOne]; exact (t3P0M_hmon_a i).1
  · simp only [hx2, quotPow_zero_occ, quotMul_quotOne, quotPow_one_occ]; exact (t3P0M_hmon_a i).2.1
  · simp only [quotPow_one_occ, hy2, quotPow_zero_occ, quotMul_quotOne]; exact (t3P0M_hmon_a i).2.2.1
  · simp only [quotPow_one_occ, hxy]; exact (t3P0M_hmon_a i).2.2.2
  · simp only [quotPow_one_occ, quotPow_zero_occ, quotMul_quotOne, hz2]; exact (t3P0M_hmon_b i).1
  · simp only [quotPow_zero_occ, hy3, quotOne_quotMul (by omega : 0 < 4), quotMul_quotOne]; rfl
  · simp only [quotPow_zero_occ, hy2, quotOne_quotMul (by omega : 0 < 4), quotPow_one_occ]; exact (t3P0M_hmon_b i).2.1
  · simp only [quotPow_zero_occ, quotPow_one_occ, quotOne_quotMul (by omega : 0 < 4), hz2]; exact (t3P0M_hmon_b i).2.2
  · simp only [quotPow_zero_occ, quotOne_quotMul (by omega : 0 < 4), hz3]; rfl
private def t3P0_gQ : Fin 15 → TruncSerQ 9 := ![⟨![1, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨![0, (-6 : ℚ), (-45 : ℚ), (-375 : ℚ), (-3012 : ℚ), (-23766 : ℚ), (-183173 : ℚ), (-1380333 : ℚ), (-10140108 : ℚ)]⟩, ⟨![0, 0, 12, 162, 1794, 17850, 166893, 1492263, 12895740]⟩, ⟨![0, 0, 1, 13, 142, 1401, 13028, 116011, 999258]⟩, ⟨![0, 0, 0, 0, 0, 0, 0, 0, 1]⟩, ⟨![0, (-6 : ℚ), (-36 : ℚ), (-182 : ℚ), (-603 : ℚ), 1959, 67850, 935631, 10364277]⟩, ⟨![0, (-3 : ℚ), (-21 : ℚ), (-147 : ℚ), (-975 : ℚ), (-6054 : ℚ), (-33861 : ℚ), (-151962 : ℚ), (-268044 : ℚ)]⟩, ⟨![0, 0, 3, 42, 471, 4734, 44523, 399942, 3468600]⟩, ⟨![0, 0, 0, 0, 0, 1, 13, 148, 1475]⟩, ⟨![0, 3, 63, 792, 8433, 82287, 758781, 6716460, 57564357]⟩, ⟨![0, 0, 3, 48, 561, 5784, 55278, 502515, 4399062]⟩, ⟨![0, 0, 0, 0, 0, 3, 42, 489, 4956]⟩, ⟨![0, 1, 17, 201, 2081, 19962, 181908, 1595620, 13573633]⟩, ⟨![0, 0, 0, 0, 0, 3, 48, 583, 6089]⟩, ⟨![0, 0, 0, 0, 1, 17, 207, 2173, 21031]⟩]
private def t3P0_pwQ : Fin 4 → TruncSerQ 9 := ![⟨![0, 0, 0, 0, 1, 17, 207, 2173, 21031]⟩, ⟨![0, (-1 : ℚ), (-17 : ℚ), (-201 : ℚ), (-2081 : ℚ), (-19962 : ℚ), (-181908 : ℚ), (-1595620 : ℚ), (-13573633 : ℚ)]⟩, ⟨![0, 3, 63, 792, 8433, 82287, 758781, 6716460, 57564357]⟩, ⟨![0, 6, 36, 182, 603, (-1959 : ℚ), (-67850 : ℚ), (-935631 : ℚ), (-10364277 : ℚ)]⟩]
private def t3P0_qvQ : Fin 4 → TruncSerQ 9 := ![⟨![0, 0, 0, 0, 0, (-3 : ℚ), (-48 : ℚ), (-583 : ℚ), (-6089 : ℚ)]⟩, ⟨![0, 0, 3, 48, 561, 5784, 55278, 502515, 4399062]⟩, ⟨![0, 3, 21, 147, 975, 6054, 33861, 151962, 268044]⟩, ⟨![0, (-6 : ℚ), (-45 : ℚ), (-375 : ℚ), (-3012 : ℚ), (-23766 : ℚ), (-183173 : ℚ), (-1380333 : ℚ), (-10140108 : ℚ)]⟩]
private def t3P0_vaQ : Fin 4 → TruncSerQ 5 := ![⟨![0, 0, 0, 0, (-3 : ℚ)]⟩, ⟨![0, 3, (-7 : ℚ), 11, (-14 : ℚ)]⟩, ⟨![1, (-10 : ℚ), 24, (-34 : ℚ), 89]⟩, ⟨![0, 1, (-6 : ℚ), (-11 : ℚ), (-93 : ℚ)]⟩]
private def t3P0_pwQK : Fin 4 → TruncSerQ 5 := ![⟨![0, 0, 0, 0, 1]⟩, ⟨![0, (-1 : ℚ), (-17 : ℚ), (-201 : ℚ), (-2081 : ℚ)]⟩, ⟨![0, 3, 63, 792, 8433]⟩, ⟨![0, 6, 36, 182, 603]⟩]
private def t3P0_MQ : Matrix (Fin 4) (Fin 4) (TruncSerQ 5) := ![![⟨![0, 0, 0, 0, 10]⟩, ⟨![(-27 : ℚ), 0, 0, 0, 41]⟩, ⟨![(-3 : ℚ), 0, 0, 0, 13]⟩, ⟨![3, 0, 0, 0, 215]⟩], ![⟨![(-1 : ℚ), (-10 : ℚ), (-46 : ℚ), (-348 : ℚ), (-2284 : ℚ)]⟩, ⟨![(-18 : ℚ), (-41 : ℚ), (-2108 : ℚ), (-10958 : ℚ), (-83249 : ℚ)]⟩, ⟨![(-2 : ℚ), (-13 : ℚ), (-287 : ℚ), (-1511 : ℚ), (-11228 : ℚ)]⟩, ⟨![(-17 : ℚ), (-215 : ℚ), (-644 : ℚ), (-5538 : ℚ), (-34676 : ℚ)]⟩], ![⟨![0, 55, 170, 1546, 9446]⟩, ⟨![332, 63, 9361, 45749, 358297]⟩, ⟨![39, 64, 1209, 6485, 47776]⟩, ⟨![(-39 : ℚ), 1133, 2230, 25169, 140647]⟩], ![⟨![10, (-57 : ℚ), 42, (-598 : ℚ), (-1693 : ℚ)]⟩, ⟨![(-145 : ℚ), 693, (-4330 : ℚ), (-6507 : ℚ), (-103116 : ℚ)]⟩, ⟨![(-14 : ℚ), 1, (-384 : ℚ), (-1521 : ℚ), (-12325 : ℚ)]⟩, ⟨![185, (-1122 : ℚ), 1182, (-11570 : ℚ), (-18170 : ℚ)]⟩]]
private def t3P0_rhsQ : Fin 4 → TruncSerQ 5 := ![⟨![(-9 : ℚ), 0, 0, 0, 58]⟩, ⟨![(-6 : ℚ), (-58 : ℚ), (-994 : ℚ), (-5692 : ℚ), (-41911 : ℚ)]⟩, ⟨![117, 192, 4406, 23863, 179447]⟩, ⟨![(-42 : ℚ), 231, (-1874 : ℚ), (-3993 : ℚ), (-49230 : ℚ)]⟩]
private def t3P0_betaQ : Fin 4 → TruncSerQ 5 := ![⟨![0, 57, 76, 589, ((1273 : ℚ) / 3)]⟩, ⟨![0, 0, (-2 : ℚ), 1, (-19 : ℚ)]⟩, ⟨![3, (-2 : ℚ), 15, (-31 : ℚ), 145]⟩, ⟨![0, (-2 : ℚ), (-3 : ℚ), (-22 : ℚ), ((-59 : ℚ) / 3)]⟩]
private def t3P0_fAQ : Stage2.V 3 (TruncSerQ 5) := mkV3 ⟨![0, 0, 0, 0, 19]⟩ ⟨![0, (-19 : ℚ), (-19 : ℚ), (-171 : ℚ), 19]⟩ ⟨![0, (-57 : ℚ), (-57 : ℚ), (-513 : ℚ), (-171 : ℚ)]⟩ ⟨![0, 19, 57, 152, 323]⟩ ⟨![0, 114, 247, 1045, 1596]⟩ ⟨![0, 171, 228, 1767, 1273]⟩ ⟨![0, 0, (-38 : ℚ), 19, (-361 : ℚ)]⟩ ⟨![19, 0, 0, 0, 0]⟩ ⟨![57, (-38 : ℚ), 285, (-589 : ℚ), 2755]⟩ ⟨![0, (-114 : ℚ), (-171 : ℚ), (-1254 : ℚ), (-1121 : ℚ)]⟩
private def t3P0Q_mon (m : Stage2.ReducedMon 3) : Fin 4 → TruncSerQ 5 :=
  match m.1.1, m.1.2.1, m.1.2.2 with
  | 3, 0, 0 => ![⟨![1, 0, 0, 0, 9]⟩, ⟨![(-3 : ℚ), (-9 : ℚ), 0, (-105 : ℚ), (-492 : ℚ)]⟩, ⟨![0, 45, (-15 : ℚ), 489, 1833]⟩, ⟨![5, (-46 : ℚ), 76, (-297 : ℚ), 203]⟩]
  | 2, 1, 0 => ![⟨![0, 0, 0, 0, (-2 : ℚ)]⟩, ⟨![1, 2, 12, 80, 546]⟩, ⟨![(-2 : ℚ), (-11 : ℚ), (-47 : ℚ), (-351 : ℚ), (-2277 : ℚ)]⟩, ⟨![(-1 : ℚ), 11, 0, 118, 467]⟩]
  | 2, 0, 1 => ![⟨![0, 0, 0, 0, (-2 : ℚ)]⟩, ⟨![0, 2, 1, 28, 138]⟩, ⟨![1, (-11 : ℚ), 2, (-136 : ℚ), (-513 : ℚ)]⟩, ⟨![(-2 : ℚ), 13, (-24 : ℚ), 96, (-66 : ℚ)]⟩]
  | 1, 2, 0 => ![⟨![0, 0, 0, 0, 1]⟩, ⟨![0, (-1 : ℚ), (-7 : ℚ), (-49 : ℚ), (-343 : ℚ)]⟩, ⟨![1, 3, 32, 205, 1460]⟩, ⟨![(-1 : ℚ), 3, (-14 : ℚ), (-36 : ℚ), (-378 : ℚ)]⟩]
  | 1, 1, 1 => ![⟨![0, 0, 0, 0, 1]⟩, ⟨![0, (-1 : ℚ), (-6 : ℚ), (-42 : ℚ), (-288 : ℚ)]⟩, ⟨![0, 5, 25, 180, 1212]⟩, ⟨![1, (-4 : ℚ), (-4 : ℚ), (-48 : ℚ), (-278 : ℚ)]⟩]
  | 1, 0, 2 => ![⟨![0, 0, 0, 0, (-1 : ℚ)]⟩, ⟨![0, 1, 0, 11, 57]⟩, ⟨![0, (-4 : ℚ), (-1 : ℚ), (-46 : ℚ), (-226 : ℚ)]⟩, ⟨![0, 2, 0, 12, 22]⟩]
  | 0, 3, 0 => ![⟨![0, 0, 0, 0, 0]⟩, ⟨![0, 0, 0, 0, 0]⟩, ⟨![0, 0, 0, 0, 0]⟩, ⟨![1, 0, 0, 0, 0]⟩]
  | 0, 2, 1 => ![⟨![0, 0, 0, 0, (-1 : ℚ)]⟩, ⟨![0, 1, 7, 49, 343]⟩, ⟨![0, (-3 : ℚ), (-32 : ℚ), (-205 : ℚ), (-1460 : ℚ)]⟩, ⟨![0, (-3 : ℚ), 14, 36, 378]⟩]
  | 0, 1, 2 => ![⟨![0, 0, 0, 0, 0]⟩, ⟨![0, 0, 0, 4, 30]⟩, ⟨![0, 1, (-3 : ℚ), (-9 : ℚ), (-147 : ℚ)]⟩, ⟨![0, (-3 : ℚ), 8, (-22 : ℚ), 89]⟩]
  | 0, 0, 3 => ![⟨![0, 0, 0, 0, 0]⟩, ⟨![0, 0, (-3 : ℚ), (-12 : ℚ), (-93 : ℚ)]⟩, ⟨![0, 0, 12, 57, 384]⟩, ⟨![0, 1, (-4 : ℚ), (-27 : ℚ), (-71 : ℚ)]⟩]
  | _, _, _ => 0
private def t3P0Q_x1 : Fin 4 → TruncSerQ 5 := ![⟨![1, 0, 0, 0, 3]⟩, ⟨![(-1 : ℚ), (-3 : ℚ), 7, (-11 : ℚ), 14]⟩, ⟨![(-1 : ℚ), 10, (-24 : ℚ), 34, (-89 : ℚ)]⟩, ⟨![0, (-1 : ℚ), 6, 11, 93]⟩]
private def t3P0Q_y1 : Fin 4 → TruncSerQ 5 := ![⟨![0, 0, 0, 0, 0]⟩, ⟨![1, 0, 0, 0, 0]⟩, ⟨![0, 0, 0, 0, 0]⟩, ⟨![0, 0, 0, 0, 0]⟩]
private def t3P0Q_x2 : Fin 4 → TruncSerQ 5 := ![⟨![1, 0, 0, 0, 5]⟩, ⟨![(-2 : ℚ), (-5 : ℚ), 13, 3, 192]⟩, ⟨![(-1 : ℚ), 23, (-60 : ℚ), 2, (-957 : ℚ)]⟩, ⟨![2, (-22 : ℚ), 52, (-83 : ℚ), 604]⟩]
private def t3P0Q_x3 : Fin 4 → TruncSerQ 5 := ![⟨![1, 0, 0, 0, 9]⟩, ⟨![(-3 : ℚ), (-9 : ℚ), 0, (-105 : ℚ), (-492 : ℚ)]⟩, ⟨![0, 45, (-15 : ℚ), 489, 1833]⟩, ⟨![5, (-46 : ℚ), 76, (-297 : ℚ), 203]⟩]
private def t3P0Q_y2 : Fin 4 → TruncSerQ 5 := ![⟨![0, 0, 0, 0, 0]⟩, ⟨![0, 0, 0, 0, 0]⟩, ⟨![1, 0, 0, 0, 0]⟩, ⟨![0, 0, 0, 0, 0]⟩]
private def t3P0Q_y3 : Fin 4 → TruncSerQ 5 := ![⟨![0, 0, 0, 0, 0]⟩, ⟨![0, 0, 0, 0, 0]⟩, ⟨![0, 0, 0, 0, 0]⟩, ⟨![1, 0, 0, 0, 0]⟩]
private def t3P0Q_z2 : Fin 4 → TruncSerQ 5 := ![⟨![0, 0, 0, 0, (-1 : ℚ)]⟩, ⟨![0, 1, (-3 : ℚ), 3, (-6 : ℚ)]⟩, ⟨![0, (-3 : ℚ), 8, 2, 11]⟩, ⟨![0, 0, 4, (-37 : ℚ), 40]⟩]
private def t3P0Q_z3 : Fin 4 → TruncSerQ 5 := ![⟨![0, 0, 0, 0, 0]⟩, ⟨![0, 0, (-3 : ℚ), (-12 : ℚ), (-93 : ℚ)]⟩, ⟨![0, 0, 12, 57, 384]⟩, ⟨![0, 1, (-4 : ℚ), (-27 : ℚ), (-71 : ℚ)]⟩]
private def t3P0Q_xy : Fin 4 → TruncSerQ 5 := ![⟨![0, 0, 0, 0, 0]⟩, ⟨![1, 0, (-1 : ℚ), (-11 : ℚ), (-85 : ℚ)]⟩, ⟨![(-1 : ℚ), (-3 : ℚ), 10, 34, 395]⟩, ⟨![(-1 : ℚ), 10, (-18 : ℚ), 34, (-189 : ℚ)]⟩]
private lemma t3P0Q_pows :
    (quotOne - quotW + ((0 - 1 : ℤ) : TruncSerQ 5) • t3P0_vaQ) = t3P0Q_x1 ∧
    (quotW - ((0 : ℤ) : TruncSerQ 5) • t3P0_vaQ) = t3P0Q_y1 ∧
    quotPow t3P0_pwQK t3P0Q_x1 2 = t3P0Q_x2 ∧ quotPow t3P0_pwQK t3P0Q_x1 3 = t3P0Q_x3 ∧
    quotPow t3P0_pwQK t3P0Q_y1 2 = t3P0Q_y2 ∧ quotPow t3P0_pwQK t3P0Q_y1 3 = t3P0Q_y3 ∧
    quotPow t3P0_pwQK t3P0_vaQ 2 = t3P0Q_z2 ∧ quotPow t3P0_pwQK t3P0_vaQ 3 = t3P0Q_z3 ∧
    quotMul t3P0_pwQK t3P0Q_x1 t3P0Q_y1 = t3P0Q_xy := by
  have hx2 : quotPow t3P0_pwQK t3P0Q_x1 2 = t3P0Q_x2 := by rw [quotPow_two_occ]; funext k; fin_cases k <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
  have hy2 : quotPow t3P0_pwQK t3P0Q_y1 2 = t3P0Q_y2 := by rw [quotPow_two_occ]; funext k; fin_cases k <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
  have hz2 : quotPow t3P0_pwQK t3P0_vaQ 2 = t3P0Q_z2 := by rw [quotPow_two_occ]; funext k; fin_cases k <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
  refine ⟨by funext k; fin_cases k <;> (simp only [truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel),
    by funext k; fin_cases k <;> (simp only [truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel), hx2,
    by rw [quotPow_three_occ, hx2]; funext k; fin_cases k <;> (apply truncSerQ_eq_of_coeff; decide +kernel), hy2,
    by rw [quotPow_three_occ, hy2]; funext k; fin_cases k <;> (apply truncSerQ_eq_of_coeff; decide +kernel), hz2,
    by rw [quotPow_three_occ, hz2]; funext k; fin_cases k <;> (apply truncSerQ_eq_of_coeff; decide +kernel),
    by funext k; fin_cases k <;> (apply truncSerQ_eq_of_coeff; decide +kernel)⟩
private lemma t3P0Q_hmon_a (i : Fin 4) :
    quotMul t3P0_pwQK t3P0Q_x2 t3P0Q_y1 i = t3P0Q_mon ⟨(2, 1, 0), by decide⟩ i ∧
    quotMul t3P0_pwQK t3P0Q_x2 t3P0_vaQ i = t3P0Q_mon ⟨(2, 0, 1), by decide⟩ i ∧
    quotMul t3P0_pwQK t3P0Q_x1 t3P0Q_y2 i = t3P0Q_mon ⟨(1, 2, 0), by decide⟩ i ∧
    quotMul t3P0_pwQK t3P0Q_xy t3P0_vaQ i = t3P0Q_mon ⟨(1, 1, 1), by decide⟩ i := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (fin_cases i <;> (apply truncSerQ_eq_of_coeff; decide +kernel))
private lemma t3P0Q_hmon_b (i : Fin 4) :
    quotMul t3P0_pwQK t3P0Q_x1 t3P0Q_z2 i = t3P0Q_mon ⟨(1, 0, 2), by decide⟩ i ∧
    quotMul t3P0_pwQK t3P0Q_y2 t3P0_vaQ i = t3P0Q_mon ⟨(0, 2, 1), by decide⟩ i ∧
    quotMul t3P0_pwQK t3P0Q_y1 t3P0Q_z2 i = t3P0Q_mon ⟨(0, 1, 2), by decide⟩ i := by
  refine ⟨?_, ?_, ?_⟩ <;> (fin_cases i <;> (apply truncSerQ_eq_of_coeff; decide +kernel))
private lemma t3P0Q_hmon (m : Stage2.ReducedMon 3) (i : Fin 4) :
    let xQ : Fin 4 → TruncSerQ 5 := quotOne - quotW + ((0 - 1 : ℤ) : TruncSerQ 5) • t3P0_vaQ
    let yQ : Fin 4 → TruncSerQ 5 := quotW - ((0 : ℤ) : TruncSerQ 5) • t3P0_vaQ
    quotMul t3P0_pwQK (quotMul t3P0_pwQK (quotPow t3P0_pwQK xQ m.1.1) (quotPow t3P0_pwQK yQ m.1.2.1))
      (quotPow t3P0_pwQK t3P0_vaQ m.1.2.2) i = t3P0Q_mon m i := by
  dsimp only
  rcases t3P0Q_pows with ⟨hxQ, hyQ, hx2, hx3, hy2, hy3, hz2, hz3, hxy⟩
  rw [hxQ, hyQ]
  rcases m with ⟨⟨a, b, c⟩, hm⟩
  rcases reducedMon3_cases ⟨(a, b, c), hm⟩ with h | h | h | h | h | h | h | h | h | h <;>
    (injection h with ha hb; injection hb with hb hc; subst ha; subst hb; subst hc)
  · simp only [hx3, quotPow_zero_occ, quotMul_quotOne]; rfl
  · simp only [hx2, quotPow_one_occ, quotPow_zero_occ, quotMul_quotOne]; exact (t3P0Q_hmon_a i).1
  · simp only [hx2, quotPow_zero_occ, quotMul_quotOne, quotPow_one_occ]; exact (t3P0Q_hmon_a i).2.1
  · simp only [quotPow_one_occ, hy2, quotPow_zero_occ, quotMul_quotOne]; exact (t3P0Q_hmon_a i).2.2.1
  · simp only [quotPow_one_occ, hxy]; exact (t3P0Q_hmon_a i).2.2.2
  · simp only [quotPow_one_occ, quotPow_zero_occ, quotMul_quotOne, hz2]; exact (t3P0Q_hmon_b i).1
  · simp only [quotPow_zero_occ, hy3, quotOne_quotMul (by omega : 0 < 4), quotMul_quotOne]; rfl
  · simp only [quotPow_zero_occ, hy2, quotOne_quotMul (by omega : 0 < 4), quotPow_one_occ]; exact (t3P0Q_hmon_b i).2.1
  · simp only [quotPow_zero_occ, quotPow_one_occ, quotOne_quotMul (by omega : 0 < 4), hz2]; exact (t3P0Q_hmon_b i).2.2
  · simp only [quotPow_zero_occ, quotOne_quotMul (by omega : 0 < 4), hz3]; rfl
private lemma t3P0_he0_R : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t3P0_e0) ∈
    Stage2.homSpace 3 (([0].map (RLineF ℚ_[7])).sum + ([(.P2, 1), (.P3, 1)].map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum) :=
  mem_homSpace_occ [0] (by decide) [(.P2, 1), (.P3, 1)] (by decide) t3P0_e0 (fun l hl => by rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 0 t3P0_e0 1 (by decide) (mkV3 0 9 6 (-9) (-15) (-3) 0 0 10 (-3)) (by decide +kernel)) (fun bk hbk hfQ => by rcases List.mem_cons.mp hbk with rfl | hbk; exact pt_le_divHom_k1_int .P2 1 1 0 1 (by simp [diskSpec]) t3P0_e0 hfQ (by decide); rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_k1_int .P3 1 0 1 1 (by simp [diskSpec]) t3P0_e0 hfQ (by decide))
private lemma t3P0_hb_R (s : Fin 4) : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t3P0_b s)) ∈
    Stage2.homSpace 3 (([0].map (RLineF ℚ_[7])).sum + ([(.P2, 1), (.P3, 1)].map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum) := by
  fin_cases s
  · exact mem_homSpace_occ [0] (by decide) [(.P2, 1), (.P3, 1)] (by decide) (t3P0_b 0) (fun l hl => by rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 0 (t3P0_b 0) 1 (by decide) (mkV3 0 0 (-1) 0 1 1 0 0 0 0) (by decide +kernel)) (fun bk hbk hfQ => by rcases List.mem_cons.mp hbk with rfl | hbk; exact pt_le_divHom_k1_int .P2 1 1 0 1 (by simp [diskSpec]) (t3P0_b 0) hfQ (by decide); rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_k1_int .P3 1 0 1 1 (by simp [diskSpec]) (t3P0_b 0) hfQ (by decide))
  · exact mem_homSpace_occ [0] (by decide) [(.P2, 1), (.P3, 1)] (by decide) (t3P0_b 1) (fun l hl => by rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 0 (t3P0_b 1) 1 (by decide) (mkV3 0 (-27) (-18) 27 26 9 0 19 (-30) 9) (by decide +kernel)) (fun bk hbk hfQ => by rcases List.mem_cons.mp hbk with rfl | hbk; exact pt_le_divHom_k1_int .P2 1 1 0 1 (by simp [diskSpec]) (t3P0_b 1) hfQ (by decide); rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_k1_int .P3 1 0 1 1 (by simp [diskSpec]) (t3P0_b 1) hfQ (by decide))
  · exact mem_homSpace_occ [0] (by decide) [(.P2, 1), (.P3, 1)] (by decide) (t3P0_b 2) (fun l hl => by rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 0 (t3P0_b 2) 1 (by decide) (mkV3 0 (-3) (-2) 3 5 1 0 0 3 1) (by decide +kernel)) (fun bk hbk hfQ => by rcases List.mem_cons.mp hbk with rfl | hbk; exact pt_le_divHom_k1_int .P2 1 1 0 1 (by simp [diskSpec]) (t3P0_b 2) hfQ (by decide); rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_k1_int .P3 1 0 1 1 (by simp [diskSpec]) (t3P0_b 2) hfQ (by decide))
  · exact mem_homSpace_occ [0] (by decide) [(.P2, 1), (.P3, 1)] (by decide) (t3P0_b 3) (fun l hl => by rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 0 (t3P0_b 3) 1 (by decide) (mkV3 0 3 (-17) (-3) 14 (-1) 0 0 (-3) 18) (by decide +kernel)) (fun bk hbk hfQ => by rcases List.mem_cons.mp hbk with rfl | hbk; exact pt_le_divHom_k1_int .P2 1 1 0 1 (by simp [diskSpec]) (t3P0_b 3) hfQ (by decide); rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_k1_int .P3 1 0 1 1 (by simp [diskSpec]) (t3P0_b 3) hfQ (by decide))
private lemma t3P0_disj (m : ℤ_[7]) (hm : m ≠ 0) (E : Stage2.Div ℚ_[7])
    (hE : IsChowWDiv 4 E (qcT3DenW (diskParam .P0 m).1 (diskParam .P0 m).2.1 (diskParam .P0 m).2.2)
      (fun a b c => qcT3ChowW a b c (diskParam .P0 m).1 (diskParam .P0 m).2.1 (diskParam .P0 m).2.2)) :
    Disjoint (([0].map (RLineF ℚ_[7])).sum + (([(.P2, 1), (.P3, 1)] : List (Disk11 × ℤ)).map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum).support E.support ∧
    ∀ (j : Fin 3) (m' : ℤ_[7]), Stage2.ptPlace (diskParamPt (t3P0_B3 j) m') ∉ E.support := by
  have hpoly : ∃ chowP : Polynomial (Polynomial ℚ_[7]), ∀ t c : ℚ_[7],
      qcT3ChowW (-t) 1 c (diskParam .P0 m).1 (diskParam .P0 m).2.1 (diskParam .P0 m).2.2 = (chowP.eval (Polynomial.C c)).eval t :=
    let ⟨P, hP, _, _⟩ := t3_chow_poly_spec .P0 0 m; ⟨P, hP⟩
  constructor
  · refine disjoint_R_eff_E ([0] : List (Fin 4)) ([(.P2, 1), (.P3, 1)] : List (Disk11 × ℤ)) E ?_ ?_
    · intro l hl; rcases List.mem_singleton.mp hl with rfl
      exact (hE.disjoint_RLineF_of_chowW_ne_zero hpoly 0 0 3 1 one_ne_zero goldLine_Q7_eq_smul_0 (by simpa using p0_t3ChowW_013_ne m hm)).symm
    · intro bk hbk; rcases List.mem_cons.mp hbk with rfl | hbk
      · exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P2 0 (0 : ℚ_[7]) (by simpa using t3ChowW_pt_ne_zero_of_mod7 .P0 .P2 m 0 0 (by decide +kernel))
      · rcases List.mem_singleton.mp hbk with rfl
        exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P3 0 (1 : ℚ_[7]) (by simpa using t3ChowW_pt_ne_zero_of_mod7 .P0 .P3 m 0 1 (by decide +kernel))
  · intro j m'; fin_cases j
    · exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P1 m' (0 : ℚ_[7]) (by simpa using t3ChowW_pt_ne_zero_of_mod7 .P0 .P1 m m' 0 (by decide +kernel))
    · exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .V0 m' (1 : ℚ_[7]) (by simpa using t3ChowW_pt_ne_zero_of_mod7 .P0 .V0 m m' 1 (by decide +kernel))
    · exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .V1 m' (1 : ℚ_[7]) (by simpa using t3ChowW_pt_ne_zero_of_mod7 .P0 .V1 m m' 1 (by decide +kernel))
private def t3P0_xLM : ModSerN 10 := ⟨![1, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def t3P0_yLM : ModSerN 10 := ⟨![0, 1, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def t3P0_zLM : ModSerN 10 := ⟨![0, 0, 1, 16806, 3, 16799, 23, 16735, 228, 16056]⟩
private def t3P0_mon5M : Fin 18 → ModSerN 10 := ![⟨![1, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨![0, 1, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨![0, 0, 1, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨![0, 0, 0, 1, 0, 0, 0, 0, 0, 0]⟩, ⟨![0, 0, 0, 0, 1, 16806, 3, 16799, 23, 16735]⟩, ⟨![0, 0, 0, 0, 0, 1, 16805, 7, 16785, 71]⟩, ⟨![0, 0, 0, 0, 0, 0, 1, 16804, 12, 16764]⟩, ⟨![0, 0, 0, 0, 1, 0, 0, 0, 0, 0]⟩, ⟨![0, 0, 0, 0, 0, 1, 16806, 3, 16799, 23]⟩, ⟨![0, 0, 0, 0, 0, 0, 1, 16805, 7, 16785]⟩, ⟨![0, 0, 0, 0, 0, 0, 0, 1, 16804, 12]⟩, ⟨![0, 0, 0, 0, 0, 0, 0, 0, 1, 16803]⟩, ⟨![0, 0, 0, 0, 0, 1, 0, 0, 0, 0]⟩, ⟨![0, 0, 0, 0, 0, 0, 1, 16806, 3, 16799]⟩, ⟨![0, 0, 0, 0, 0, 0, 0, 1, 16805, 7]⟩, ⟨![0, 0, 0, 0, 0, 0, 0, 0, 1, 16804]⟩, ⟨![0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩, ⟨![0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩]
private lemma t3P0_mon5M_eq (k : Fin 18) : qcMon5Val t3P0_xLM t3P0_yLM t3P0_zLM k = t3P0_mon5M k := by
  have hM_x2 : (t3P0_xLM : ModSerN 10) ^ 2 = ⟨![1, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ := by apply modSerN_eq_of_coeff; decide +kernel
  have hM_x3 : (t3P0_xLM : ModSerN 10) ^ 3 = ⟨![1, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ := by rw [pow_succ, hM_x2]; apply modSerN_eq_of_coeff; decide +kernel
  have hM_x4 : (t3P0_xLM : ModSerN 10) ^ 4 = ⟨![1, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ := by rw [pow_succ, hM_x3]; apply modSerN_eq_of_coeff; decide +kernel
  have hM_x5 : (t3P0_xLM : ModSerN 10) ^ 5 = ⟨![1, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ := by rw [pow_succ, hM_x4]; apply modSerN_eq_of_coeff; decide +kernel
  have hM_y2 : (t3P0_yLM : ModSerN 10) ^ 2 = ⟨![0, 0, 1, 0, 0, 0, 0, 0, 0, 0]⟩ := by apply modSerN_eq_of_coeff; decide +kernel
  have hM_y3 : (t3P0_yLM : ModSerN 10) ^ 3 = ⟨![0, 0, 0, 1, 0, 0, 0, 0, 0, 0]⟩ := by rw [pow_succ, hM_y2]; apply modSerN_eq_of_coeff; decide +kernel
  have hM_y4 : (t3P0_yLM : ModSerN 10) ^ 4 = ⟨![0, 0, 0, 0, 1, 0, 0, 0, 0, 0]⟩ := by rw [pow_succ, hM_y3]; apply modSerN_eq_of_coeff; decide +kernel
  have hM_y5 : (t3P0_yLM : ModSerN 10) ^ 5 = ⟨![0, 0, 0, 0, 0, 1, 0, 0, 0, 0]⟩ := by rw [pow_succ, hM_y4]; apply modSerN_eq_of_coeff; decide +kernel
  have hM_z2 : (t3P0_zLM : ModSerN 10) ^ 2 = ⟨![0, 0, 0, 0, 1, 16805, 7, 16785, 71, 16569]⟩ := by apply modSerN_eq_of_coeff; decide +kernel
  have hM_z3 : (t3P0_zLM : ModSerN 10) ^ 3 = ⟨![0, 0, 0, 0, 0, 0, 1, 16804, 12, 16764]⟩ := by rw [pow_succ, hM_z2]; apply modSerN_eq_of_coeff; decide +kernel
  have hM_z4 : (t3P0_zLM : ModSerN 10) ^ 4 = ⟨![0, 0, 0, 0, 0, 0, 0, 0, 1, 16803]⟩ := by rw [pow_succ, hM_z3]; apply modSerN_eq_of_coeff; decide +kernel
  have hM_z5 : (t3P0_zLM : ModSerN 10) ^ 5 = ⟨![0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ := by rw [pow_succ, hM_z4]; apply modSerN_eq_of_coeff; decide +kernel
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
private lemma t3P0_gN_eq_a (k : Fin 15) (hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) : qcEvalDeg5 (qcT3CwVec k) t3P0_xLM t3P0_yLM t3P0_zLM * t3P0_invDN = t3P0_gN k := by
  dsimp only [qcEvalDeg5]; simp only [t3P0_mon5M_eq, modSerN_intCast]
  rcases hk with rfl | rfl | rfl | rfl | rfl <;> (apply modSerN_eq_of_coeff; decide +kernel)
private lemma t3P0_gN_eq_b (k : Fin 15) (hk : k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9) : qcEvalDeg5 (qcT3CwVec k) t3P0_xLM t3P0_yLM t3P0_zLM * t3P0_invDN = t3P0_gN k := by
  dsimp only [qcEvalDeg5]; simp only [t3P0_mon5M_eq, modSerN_intCast]
  rcases hk with rfl | rfl | rfl | rfl | rfl <;> (apply modSerN_eq_of_coeff; decide +kernel)
private lemma t3P0_gN_eq_c (k : Fin 15) (hk : k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14) : qcEvalDeg5 (qcT3CwVec k) t3P0_xLM t3P0_yLM t3P0_zLM * t3P0_invDN = t3P0_gN k := by
  dsimp only [qcEvalDeg5]; simp only [t3P0_mon5M_eq, modSerN_intCast]
  rcases hk with rfl | rfl | rfl | rfl | rfl <;> (apply modSerN_eq_of_coeff; decide +kernel)
private lemma t3P0_pwqv_mod :
    (∀ i, toModSerN 10 (t3PwPS .P0 0 i) = t3P0_pwN i) ∧ (∀ i, toModSerN 10 (t3QvPS .P0 0 i) = t3P0_qvN i) := by
  have hcL : toModSerN 10 (diskSpec .P0).xPS = t3P0_xLM ∧ toModSerN 10 (diskSpec .P0).yPS = t3P0_yLM ∧ toModSerN 10 (diskSpec .P0).zPS = t3P0_zLM := by
    have hc0 : toModSerN 10 (diskSpec .P0).xPS = (1 : ModSerN 10) ∧ toModSerN 10 (diskSpec .P0).yPS = (ModSerN.lin 10 0) ∧ toModSerN 10 (diskSpec .P0).zPS = w10_P0 := toModSerN10_coords_P0
    exact ⟨hc0.1.trans (by apply modSerN_eq_of_coeff; decide +kernel), hc0.2.1.trans (by apply modSerN_eq_of_coeff; decide +kernel), hc0.2.2.trans (by apply modSerN_eq_of_coeff; decide +kernel)⟩
  have hg_all : ∀ k : Fin 15, qcEvalDeg5 (qcT3CwVec k) t3P0_xLM t3P0_yLM t3P0_zLM * t3P0_invDN = t3P0_gN k := fun k => by
    fin_cases k
    · exact t3P0_gN_eq_a 0 (by decide)
    · exact t3P0_gN_eq_a 1 (by decide)
    · exact t3P0_gN_eq_a 2 (by decide)
    · exact t3P0_gN_eq_a 3 (by decide)
    · exact t3P0_gN_eq_a 4 (by decide)
    · exact t3P0_gN_eq_b 5 (by decide)
    · exact t3P0_gN_eq_b 6 (by decide)
    · exact t3P0_gN_eq_b 7 (by decide)
    · exact t3P0_gN_eq_b 8 (by decide)
    · exact t3P0_gN_eq_b 9 (by decide)
    · exact t3P0_gN_eq_c 10 (by decide)
    · exact t3P0_gN_eq_c 11 (by decide)
    · exact t3P0_gN_eq_c 12 (by decide)
    · exact t3P0_gN_eq_c 13 (by decide)
    · exact t3P0_gN_eq_c 14 (by decide)
  exact toModSerN_t3PwQv (by omega : 0 < 10) .P0 0 t3P0_xLM t3P0_yLM t3P0_zLM t3P0_invDN t3P0_gN hcL (by have h0 := hg_all 0; rw [h0]; apply modSerN_eq_of_coeff; decide +kernel) hg_all t3P0_pwN t3P0_qvN (fun i => match i with | 0 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [modSerN_intCast]; apply modSerN_eq_of_coeff; decide +kernel | 1 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [modSerN_intCast]; apply modSerN_eq_of_coeff; decide +kernel | 2 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [modSerN_intCast]; apply modSerN_eq_of_coeff; decide +kernel | 3 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [modSerN_intCast]; apply modSerN_eq_of_coeff; decide +kernel) (fun i => match i with | 0 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [modSerN_ofNat, modSerN_intCast]; apply modSerN_eq_of_coeff; decide +kernel | 1 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [modSerN_ofNat, modSerN_intCast]; apply modSerN_eq_of_coeff; decide +kernel | 2 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [modSerN_ofNat, modSerN_intCast]; apply modSerN_eq_of_coeff; decide +kernel | 3 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; apply modSerN_eq_of_coeff; decide +kernel)
private def t3P0_xLQ : TruncSerQ 9 := ⟨![1, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def t3P0_yLQ : TruncSerQ 9 := ⟨![0, 1, 0, 0, 0, 0, 0, 0, 0]⟩
private def t3P0_zLQ : TruncSerQ 9 := ⟨![0, 0, 1, (-1 : ℚ), 3, (-8 : ℚ), 23, (-72 : ℚ), 228]⟩
private def t3P0_mon5Q : Fin 18 → TruncSerQ 9 := ![⟨![1, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨![0, 1, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨![0, 0, 1, 0, 0, 0, 0, 0, 0]⟩, ⟨![0, 0, 0, 1, 0, 0, 0, 0, 0]⟩, ⟨![0, 0, 0, 0, 1, (-1 : ℚ), 3, (-8 : ℚ), 23]⟩, ⟨![0, 0, 0, 0, 0, 1, (-2 : ℚ), 7, (-22 : ℚ)]⟩, ⟨![0, 0, 0, 0, 0, 0, 1, (-3 : ℚ), 12]⟩, ⟨![0, 0, 0, 0, 1, 0, 0, 0, 0]⟩, ⟨![0, 0, 0, 0, 0, 1, (-1 : ℚ), 3, (-8 : ℚ)]⟩, ⟨![0, 0, 0, 0, 0, 0, 1, (-2 : ℚ), 7]⟩, ⟨![0, 0, 0, 0, 0, 0, 0, 1, (-3 : ℚ)]⟩, ⟨![0, 0, 0, 0, 0, 0, 0, 0, 1]⟩, ⟨![0, 0, 0, 0, 0, 1, 0, 0, 0]⟩, ⟨![0, 0, 0, 0, 0, 0, 1, (-1 : ℚ), 3]⟩, ⟨![0, 0, 0, 0, 0, 0, 0, 1, (-2 : ℚ)]⟩, ⟨![0, 0, 0, 0, 0, 0, 0, 0, 1]⟩, ⟨![0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨![0, 0, 0, 0, 0, 0, 0, 0, 0]⟩]
private def t3P0_denQ : TruncSerQ 9 := ⟨![83, (-1831 : ℚ), 14481, (-47844 : ℚ), 49436, 99214, (-500779 : ℚ), 1543356, (-4687827 : ℚ)]⟩
private lemma t3P0_mon5Q_eq (k : Fin 18) : qcMon5Val t3P0_xLQ t3P0_yLQ t3P0_zLQ k = t3P0_mon5Q k := by
  have hQ_x2 : (t3P0_xLQ : TruncSerQ 9) ^ 2 = ⟨![1, 0, 0, 0, 0, 0, 0, 0, 0]⟩ := by apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_x3 : (t3P0_xLQ : TruncSerQ 9) ^ 3 = ⟨![1, 0, 0, 0, 0, 0, 0, 0, 0]⟩ := by rw [pow_succ, hQ_x2]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_x4 : (t3P0_xLQ : TruncSerQ 9) ^ 4 = ⟨![1, 0, 0, 0, 0, 0, 0, 0, 0]⟩ := by rw [pow_succ, hQ_x3]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_x5 : (t3P0_xLQ : TruncSerQ 9) ^ 5 = ⟨![1, 0, 0, 0, 0, 0, 0, 0, 0]⟩ := by rw [pow_succ, hQ_x4]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_y2 : (t3P0_yLQ : TruncSerQ 9) ^ 2 = ⟨![0, 0, 1, 0, 0, 0, 0, 0, 0]⟩ := by apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_y3 : (t3P0_yLQ : TruncSerQ 9) ^ 3 = ⟨![0, 0, 0, 1, 0, 0, 0, 0, 0]⟩ := by rw [pow_succ, hQ_y2]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_y4 : (t3P0_yLQ : TruncSerQ 9) ^ 4 = ⟨![0, 0, 0, 0, 1, 0, 0, 0, 0]⟩ := by rw [pow_succ, hQ_y3]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_y5 : (t3P0_yLQ : TruncSerQ 9) ^ 5 = ⟨![0, 0, 0, 0, 0, 1, 0, 0, 0]⟩ := by rw [pow_succ, hQ_y4]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_z2 : (t3P0_zLQ : TruncSerQ 9) ^ 2 = ⟨![0, 0, 0, 0, 1, (-2 : ℚ), 7, (-22 : ℚ), 71]⟩ := by apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_z3 : (t3P0_zLQ : TruncSerQ 9) ^ 3 = ⟨![0, 0, 0, 0, 0, 0, 1, (-3 : ℚ), 12]⟩ := by rw [pow_succ, hQ_z2]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_z4 : (t3P0_zLQ : TruncSerQ 9) ^ 4 = ⟨![0, 0, 0, 0, 0, 0, 0, 0, 1]⟩ := by rw [pow_succ, hQ_z3]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_z5 : (t3P0_zLQ : TruncSerQ 9) ^ 5 = ⟨![0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ := by rw [pow_succ, hQ_z4]; apply truncSerQ_eq_of_coeff; decide +kernel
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
private lemma t3P0_denQ_eq : qcEvalDeg5 (qcT3CwVec 0) t3P0_xLQ t3P0_yLQ t3P0_zLQ = t3P0_denQ := by
  dsimp only [qcEvalDeg5]; simp only [t3P0_mon5Q_eq, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel
private lemma t3P0_gQ_eq_a (k : Fin 15) (hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) : qcEvalDeg5 (qcT3CwVec 0) t3P0_xLQ t3P0_yLQ t3P0_zLQ * t3P0_gQ k = qcEvalDeg5 (qcT3CwVec k) t3P0_xLQ t3P0_yLQ t3P0_zLQ := by
  rw [t3P0_denQ_eq]; dsimp only [qcEvalDeg5]; simp only [t3P0_mon5Q_eq, truncSerQ_intCast]
  rcases hk with rfl | rfl | rfl | rfl | rfl <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
private lemma t3P0_gQ_eq_b (k : Fin 15) (hk : k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9) : qcEvalDeg5 (qcT3CwVec 0) t3P0_xLQ t3P0_yLQ t3P0_zLQ * t3P0_gQ k = qcEvalDeg5 (qcT3CwVec k) t3P0_xLQ t3P0_yLQ t3P0_zLQ := by
  rw [t3P0_denQ_eq]; dsimp only [qcEvalDeg5]; simp only [t3P0_mon5Q_eq, truncSerQ_intCast]
  rcases hk with rfl | rfl | rfl | rfl | rfl <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
private lemma t3P0_gQ_eq_c (k : Fin 15) (hk : k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14) : qcEvalDeg5 (qcT3CwVec 0) t3P0_xLQ t3P0_yLQ t3P0_zLQ * t3P0_gQ k = qcEvalDeg5 (qcT3CwVec k) t3P0_xLQ t3P0_yLQ t3P0_zLQ := by
  rw [t3P0_denQ_eq]; dsimp only [qcEvalDeg5]; simp only [t3P0_mon5Q_eq, truncSerQ_intCast]
  rcases hk with rfl | rfl | rfl | rfl | rfl <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
private lemma t3P0_pwqv_q :
    (∀ i, toTruncSerQ7Hom 9 (t3PwPS .P0 0 i) = truncSerQToQ7 9 (t3P0_pwQ i)) ∧ (∀ i, toTruncSerQ7Hom 9 (t3QvPS .P0 0 i) = truncSerQToQ7 9 (t3P0_qvQ i)) := by
  have hcL : toTruncSerQ7Hom 9 (diskSpec .P0).xPS = truncSerQToQ7 9 t3P0_xLQ ∧ toTruncSerQ7Hom 9 (diskSpec .P0).yPS = truncSerQToQ7 9 t3P0_yLQ ∧ toTruncSerQ7Hom 9 (diskSpec .P0).zPS = truncSerQToQ7 9 t3P0_zLQ := by
    have hc0 : toTruncSerQ7Hom 9 (diskSpec .P0).xPS = truncSerQToQ7 9 1 ∧ toTruncSerQ7Hom 9 (diskSpec .P0).yPS = truncSerQToQ7 9 (TruncSerQ.lin 9 0) ∧ toTruncSerQ7Hom 9 (diskSpec .P0).zPS = truncSerQToQ7 9 wQ9_P0 := toTruncSerQ7_P0_9
    exact ⟨hc0.1.trans (congrArg (truncSerQToQ7 9) (by apply truncSerQ_eq_of_coeff; decide +kernel)), hc0.2.1.trans (congrArg (truncSerQToQ7 9) (by apply truncSerQ_eq_of_coeff; decide +kernel)), hc0.2.2.trans (congrArg (truncSerQToQ7 9) (by apply truncSerQ_eq_of_coeff; decide +kernel))⟩
  have hg_all : ∀ k : Fin 15, qcEvalDeg5 (qcT3CwVec 0) t3P0_xLQ t3P0_yLQ t3P0_zLQ * t3P0_gQ k = qcEvalDeg5 (qcT3CwVec k) t3P0_xLQ t3P0_yLQ t3P0_zLQ := fun k => by
    fin_cases k
    · exact t3P0_gQ_eq_a 0 (by decide)
    · exact t3P0_gQ_eq_a 1 (by decide)
    · exact t3P0_gQ_eq_a 2 (by decide)
    · exact t3P0_gQ_eq_a 3 (by decide)
    · exact t3P0_gQ_eq_a 4 (by decide)
    · exact t3P0_gQ_eq_b 5 (by decide)
    · exact t3P0_gQ_eq_b 6 (by decide)
    · exact t3P0_gQ_eq_b 7 (by decide)
    · exact t3P0_gQ_eq_b 8 (by decide)
    · exact t3P0_gQ_eq_b 9 (by decide)
    · exact t3P0_gQ_eq_c 10 (by decide)
    · exact t3P0_gQ_eq_c 11 (by decide)
    · exact t3P0_gQ_eq_c 12 (by decide)
    · exact t3P0_gQ_eq_c 13 (by decide)
    · exact t3P0_gQ_eq_c 14 (by decide)
  exact toTruncSerQ7_t3PwQv_mul .P0 0 t3P0_xLQ t3P0_yLQ t3P0_zLQ t3P0_gQ hcL hg_all t3P0_pwQ t3P0_qvQ (fun i => match i with | 0 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 1 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 2 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 3 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel) (fun i => match i with | 0 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [truncSerQ_ofNat, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 1 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [truncSerQ_ofNat, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 2 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [truncSerQ_ofNat, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 3 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; apply truncSerQ_eq_of_coeff; decide +kernel)
private def t3P0_pwQr : Fin 4 → TruncSerQ 4 := ![⟨![0, 0, 0, 0]⟩, ⟨![0, (-1 : ℚ), (-17 : ℚ), (-201 : ℚ)]⟩, ⟨![0, 3, 63, 792]⟩, ⟨![0, 6, 36, 182]⟩]
private def t3P0_qvQr : Fin 4 → TruncSerQ 4 := ![⟨![0, 0, 0, 0]⟩, ⟨![0, 0, 3, 48]⟩, ⟨![0, 3, 21, 147]⟩, ⟨![0, (-6 : ℚ), (-45 : ℚ), (-375 : ℚ)]⟩]
private def t3P0_qm_Qr : Matrix (Fin 4) (Fin 4) (TruncSerQ 4) := ![![⟨![0, (-1 : ℚ), (-17 : ℚ), (-201 : ℚ)]⟩, ⟨![0, 0, 0, 0]⟩, ⟨![0, 0, 0, 0]⟩, ⟨![0, 0, 0, 0]⟩], ![⟨![0, 6, 126, 1584]⟩, ⟨![0, 3, 51, 603]⟩, ⟨![0, 0, (-6 : ℚ), (-138 : ℚ)]⟩, ⟨![0, 0, (-6 : ℚ), (-192 : ℚ)]⟩], ![⟨![0, 18, 108, 546]⟩, ⟨![0, (-6 : ℚ), (-126 : ℚ), (-1584 : ℚ)]⟩, ⟨![0, 3, 69, 1089]⟩, ⟨![0, 0, 12, 510]⟩], ![⟨![4, 0, 0, 0]⟩, ⟨![0, (-6 : ℚ), (-36 : ℚ), (-182 : ℚ)]⟩, ⟨![0, (-6 : ℚ), (-90 : ℚ), (-1152 : ℚ)]⟩, ⟨![0, 3, 105, 1845]⟩]]
private def t3P0_adj_Qr : Matrix (Fin 4) (Fin 4) (TruncSerQ 4) := ![![⟨![0, 0, 0, 27]⟩, ⟨![0, 0, 0, 0]⟩, ⟨![0, 0, 0, 0]⟩, ⟨![0, 0, 0, 0]⟩], ![⟨![0, 0, 0, (-126 : ℚ)]⟩, ⟨![0, 0, 0, (-9 : ℚ)]⟩, ⟨![0, 0, 0, 0]⟩, ⟨![0, 0, 0, 0]⟩], ![⟨![0, 0, 0, (-270 : ℚ)]⟩, ⟨![0, 0, 0, (-18 : ℚ)]⟩, ⟨![0, 0, 0, (-9 : ℚ)]⟩, ⟨![0, 0, 0, 0]⟩], ![⟨![0, 0, (-36 : ℚ), (-1944 : ℚ)]⟩, ⟨![0, 0, 0, (-54 : ℚ)]⟩, ⟨![0, 0, 0, (-18 : ℚ)]⟩, ⟨![0, 0, 0, (-9 : ℚ)]⟩]]
private lemma t3P0_chow_Qr :
    (quotMulMat t3P0_pwQr (quotDeriv t3P0_pwQr)).det = 0 ∧ ∀ i, quotAdj t3P0_pwQr (quotDeriv t3P0_pwQr) t3P0_qvQr i = 0 := by
  have hQM_Qr : quotMulMat t3P0_pwQr (quotDeriv t3P0_pwQr) = t3P0_qm_Qr := by
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
  have hAdj_Qr : t3P0_qm_Qr.adjugate = t3P0_adj_Qr := by
    apply Matrix.ext; intro i j; rw [adj4_fast]; fin_cases i <;> fin_cases j <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
  have hDet_Qr : t3P0_qm_Qr.det = (t3P0_qm_Qr * t3P0_adj_Qr) 0 0 := by
    rw [← hAdj_Qr, Matrix.mul_adjugate]; simp
  exact ⟨by rw [hQM_Qr, hDet_Qr]; apply truncSerQ_eq_of_coeff; decide +kernel, fun i => by unfold quotAdj; rw [hQM_Qr, hAdj_Qr]; fin_cases i <;> (apply truncSerQ_eq_of_coeff; decide +kernel)⟩
private def t3P0_qm_M : Matrix (Fin 4) (Fin 4) (ModSerN 10) := ![![⟨![0, 16806, 16790, 16606, 14726, 13652, 2969, 1045, 6423, 6583]⟩, ⟨![0, 0, 0, 0, 16803, 16739, 15979, 8115, 16718, 1846]⟩, ⟨![0, 0, 0, 0, 0, 6, 138, 2036, 7380, 15082]⟩, ⟨![0, 0, 0, 0, 0, 6, 192, 3924, 14217, 7631]⟩], ![⟨![0, 6, 126, 1584, 59, 13311, 4932, 4127, 764, 2497]⟩, ⟨![0, 3, 51, 603, 6243, 9465, 7900, 13672, 14345, 13865]⟩, ⟨![0, 0, 16801, 16669, 14803, 10127, 11715, 960, 10537, 10650]⟩, ⟨![0, 0, 16801, 16615, 12919, 3688, 14113, 8958, 12263, 2044]⟩], ![⟨![0, 18, 108, 546, 1809, 10930, 14941, 16683, 119, 15331]⟩, ⟨![0, 16801, 16681, 15223, 16748, 3496, 11875, 12680, 16043, 14310]⟩, ⟨![0, 3, 69, 1089, 13809, 1008, 6660, 3869, 14262, 16363]⟩, ⟨![0, 0, 12, 510, 11874, 9441, 7376, 7682, 13264, 3093]⟩], ![⟨![4, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨![0, 16801, 16771, 16625, 16204, 1959, 622, 11246, 11165, 492]⟩, ⟨![0, 16801, 16717, 15655, 3421, 7029, 14486, 16432, 7857, 11126]⟩, ⟨![0, 3, 105, 1845, 8246, 8338, 9475, 9690, 8048, 13880]⟩]]
private def t3P0_adj_M : Matrix (Fin 4) (Fin 4) (ModSerN 10) := ![![⟨![0, 0, 0, 27, 1809, 16485, 11641, 10897, 181, 8008]⟩, ⟨![0, 0, 0, 0, 0, 0, 36, 2556, 15181, 5582]⟩, ⟨![0, 0, 0, 0, 0, 0, 0, 54, 3654, 2362]⟩, ⟨![0, 0, 0, 0, 0, 0, 0, 18, 1224, 12448]⟩], ![⟨![0, 0, 0, 16681, 7465, 14339, 11693, 13555, 15416, 11172]⟩, ⟨![0, 0, 0, 16798, 16060, 1520, 4228, 7327, 13966, 142]⟩, ⟨![0, 0, 0, 0, 16753, 13153, 14805, 6135, 16127, 4550]⟩, ⟨![0, 0, 0, 0, 16789, 15583, 4467, 15892, 15790, 15790]⟩], ![⟨![0, 0, 0, 16537, 1111, 13057, 8050, 2862, 2988, 15357]⟩, ⟨![0, 0, 0, 16789, 15565, 5331, 8290, 2496, 2681, 3851]⟩, ⟨![0, 0, 0, 16798, 16222, 13130, 2959, 1632, 1453, 9176]⟩, ⟨![0, 0, 0, 0, 0, 234, 15822, 4900, 12603, 2395]⟩], ![⟨![0, 0, 16771, 14863, 8512, 11017, 5135, 8461, 15922, 11944]⟩, ⟨![0, 0, 0, 16753, 14071, 4907, 11032, 1928, 9113, 5838]⟩, ⟨![0, 0, 0, 16789, 15889, 6884, 3137, 4447, 9611, 7176]⟩, ⟨![0, 0, 0, 16798, 16330, 2479, 14786, 13758, 1207, 16288]⟩]]
private lemma t3P0_qm_M_r0 (j : Fin 4) : quotMulMat t3P0_pwN (quotDeriv t3P0_pwN) 0 j = t3P0_qm_M 0 j := by
  fin_cases j <;> (apply modSerN_eq_of_coeff; decide +kernel)
private lemma t3P0_qm_M_r1 (j : Fin 4) : quotMulMat t3P0_pwN (quotDeriv t3P0_pwN) 1 j = t3P0_qm_M 1 j := by
  fin_cases j <;> (apply modSerN_eq_of_coeff; decide +kernel)
private lemma t3P0_qm_M_r2 (j : Fin 4) : quotMulMat t3P0_pwN (quotDeriv t3P0_pwN) 2 j = t3P0_qm_M 2 j := by
  fin_cases j <;> (apply modSerN_eq_of_coeff; decide +kernel)
private lemma t3P0_qm_M_r3 (j : Fin 4) : quotMulMat t3P0_pwN (quotDeriv t3P0_pwN) 3 j = t3P0_qm_M 3 j := by
  fin_cases j <;> (apply modSerN_eq_of_coeff; decide +kernel)
private lemma t3P0_adj_M_r0 (j : Fin 4) : t3P0_qm_M.adjugate 0 j = t3P0_adj_M 0 j := by
  rw [adj4_fast]; fin_cases j <;> (apply modSerN_eq_of_coeff; decide +kernel)
private lemma t3P0_adj_M_r1 (j : Fin 4) : t3P0_qm_M.adjugate 1 j = t3P0_adj_M 1 j := by
  rw [adj4_fast]; fin_cases j <;> (apply modSerN_eq_of_coeff; decide +kernel)
private lemma t3P0_adj_M_r2 (j : Fin 4) : t3P0_qm_M.adjugate 2 j = t3P0_adj_M 2 j := by
  rw [adj4_fast]; fin_cases j <;> (apply modSerN_eq_of_coeff; decide +kernel)
private lemma t3P0_adj_M_r3 (j : Fin 4) : t3P0_qm_M.adjugate 3 j = t3P0_adj_M 3 j := by
  rw [adj4_fast]; fin_cases j <;> (apply modSerN_eq_of_coeff; decide +kernel)
private lemma t3P0_chow_M :
    ModSerN.divXPow 4 (quotMulMat t3P0_pwN (quotDeriv t3P0_pwN)).det * t3P0_invUM = 1 ∧ ∀ i, t3P0_invUM * ModSerN.divXPow 4 (quotAdj t3P0_pwN (quotDeriv t3P0_pwN) t3P0_qvN i) = t3P0_vaM i := by
  have hQM_M : quotMulMat t3P0_pwN (quotDeriv t3P0_pwN) = t3P0_qm_M := by
    apply Matrix.ext; intro i j; fin_cases i; exact t3P0_qm_M_r0 j; exact t3P0_qm_M_r1 j; exact t3P0_qm_M_r2 j; exact t3P0_qm_M_r3 j
  have hAdj_M : t3P0_qm_M.adjugate = t3P0_adj_M := by
    apply Matrix.ext; intro i j; fin_cases i; exact t3P0_adj_M_r0 j; exact t3P0_adj_M_r1 j; exact t3P0_adj_M_r2 j; exact t3P0_adj_M_r3 j
  have hDet_M : t3P0_qm_M.det = (t3P0_qm_M * t3P0_adj_M) 0 0 := by
    rw [← hAdj_M, Matrix.mul_adjugate]; simp
  have hdivD_M : ModSerN.divXPow 4 t3P0_qm_M.det = (⟨![16780, 14539, 14563, 11307, 15213, 11]⟩ : ModSerN 6) := by
    rw [hDet_M]; apply modSerN_eq_of_coeff; decide +kernel
  have hdivR_M : ∀ i : Fin 4, ModSerN.divXPow 4 (t3P0_adj_M.mulVec t3P0_qvN i) = (![⟨![0, 0, 0, 0, 81, 6615]⟩, ⟨![0, 16726, 10192, 8847, 8252, 530]⟩, ⟨![16780, 14809, 2981, 13847, 7031, 7585]⟩, ⟨![0, 16780, 14701, 11661, 1809, 383]⟩] : Fin 4 → ModSerN 6) i := fun i => by
    fin_cases i <;> (apply modSerN_eq_of_coeff; decide +kernel)
  exact ⟨by rw [hQM_M, hdivD_M]; apply modSerN_eq_of_coeff; decide +kernel, fun i => by unfold quotAdj; rw [hQM_M, hAdj_M, hdivR_M i]; fin_cases i <;> (apply modSerN_eq_of_coeff; decide +kernel)⟩
private def t3P0_qm_Qfull : Matrix (Fin 4) (Fin 4) (TruncSerQ 9) := ![![⟨![0, (-1 : ℚ), (-17 : ℚ), (-201 : ℚ), (-2081 : ℚ), (-19962 : ℚ), (-181908 : ℚ), (-1595620 : ℚ), (-13573633 : ℚ)]⟩, ⟨![0, 0, 0, 0, (-4 : ℚ), (-68 : ℚ), (-828 : ℚ), (-8692 : ℚ), (-84124 : ℚ)]⟩, ⟨![0, 0, 0, 0, 0, 6, 138, 2036, 24187]⟩, ⟨![0, 0, 0, 0, 0, 6, 192, 3924, 64638]⟩], ![⟨![0, 6, 126, 1584, 16866, 164574, 1517562, 13432920, 115128714]⟩, ⟨![0, 3, 51, 603, 6243, 59886, 545724, 4786860, 40720899]⟩, ⟨![0, 0, (-6 : ℚ), (-138 : ℚ), (-2004 : ℚ), (-23487 : ℚ), (-240390 : ℚ), (-2217564 : ℚ), (-18611619 : ℚ)]⟩, ⟨![0, 0, (-6 : ℚ), (-192 : ℚ), (-3888 : ℚ), (-63540 : ℚ), (-910272 : ℚ), (-11890398 : ℚ), (-144830463 : ℚ)]⟩], ![⟨![0, 18, 108, 546, 1809, (-5877 : ℚ), (-203550 : ℚ), (-2806893 : ℚ), (-31092831 : ℚ)]⟩, ⟨![0, (-6 : ℚ), (-126 : ℚ), (-1584 : ℚ), (-16866 : ℚ), (-164574 : ℚ), (-1517562 : ℚ), (-13432920 : ℚ), (-115128714 : ℚ)]⟩, ⟨![0, 3, 69, 1089, 13809, 152271, 1519290, 13987293, 119764137]⟩, ⟨![0, 0, 12, 510, 11874, 211125, 3200706, 43537812, 546660939]⟩], ![⟨![4, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨![0, (-6 : ℚ), (-36 : ℚ), (-182 : ℚ), (-603 : ℚ), 1959, 67850, 935631, 10364277]⟩, ⟨![0, (-6 : ℚ), (-90 : ℚ), (-1152 : ℚ), (-13386 : ℚ), (-144234 : ℚ), (-1464530 : ℚ), (-14168676 : ℚ), (-131590953 : ℚ)]⟩, ⟨![0, 3, 105, 1845, 25053, 294057, 3118770, 30514395, 277844565]⟩]]
private def t3P0_adj_Qfull : Matrix (Fin 4) (Fin 4) (TruncSerQ 9) := ![![⟨![0, 0, 0, 27, 1809, 66906, 1809990, 40028364, 767088468]⟩, ⟨![0, 0, 0, 0, 0, 0, 36, 2556, 99216]⟩, ⟨![0, 0, 0, 0, 0, 0, 0, 54, 3654]⟩, ⟨![0, 0, 0, 0, 0, 0, 0, 18, 1224]⟩], ![⟨![0, 0, 0, (-126 : ℚ), (-9342 : ℚ), (-372222 : ℚ), (-10660752 : ℚ), (-246662784 : ℚ), (-4903964658 : ℚ)]⟩, ⟨![0, 0, 0, (-9 : ℚ), (-747 : ℚ), (-32094 : ℚ), (-970578 : ℚ), (-23404824 : ℚ), (-480767076 : ℚ)]⟩, ⟨![0, 0, 0, 0, (-54 : ℚ), (-3654 : ℚ), (-136458 : ℚ), (-3725019 : ℚ), (-83060874 : ℚ)]⟩, ⟨![0, 0, 0, 0, (-18 : ℚ), (-1224 : ℚ), (-45954 : ℚ), (-1261440 : ℚ), (-28287198 : ℚ)]⟩], ![⟨![0, 0, 0, (-270 : ℚ), (-15696 : ℚ), (-507960 : ℚ), (-12109797 : ℚ), (-237328785 : ℚ), (-4047341103 : ℚ)]⟩, ⟨![0, 0, 0, (-18 : ℚ), (-1242 : ℚ), (-45090 : ℚ), (-1168200 : ℚ), (-24401268 : ℚ), (-437937318 : ℚ)]⟩, ⟨![0, 0, 0, (-9 : ℚ), (-585 : ℚ), (-20484 : ℚ), (-518058 : ℚ), (-10637199 : ℚ), (-188489052 : ℚ)]⟩, ⟨![0, 0, 0, 0, 0, 234, 15822, 593145, 16298586]⟩], ![⟨![0, 0, (-36 : ℚ), (-1944 : ℚ), (-58716 : ℚ), (-1316736 : ℚ), (-24482664 : ℚ), (-399443508 : ℚ), (-5913123660 : ℚ)]⟩, ⟨![0, 0, 0, (-54 : ℚ), (-2736 : ℚ), (-79128 : ℚ), (-1720089 : ℚ), (-31242285 : ℚ), (-500503347 : ℚ)]⟩, ⟨![0, 0, 0, (-18 : ℚ), (-918 : ℚ), (-26730 : ℚ), (-585108 : ℚ), (-10701612 : ℚ), (-172615086 : ℚ)]⟩, ⟨![0, 0, 0, (-9 : ℚ), (-477 : ℚ), (-14328 : ℚ), (-321354 : ℚ), (-5986341 : ℚ), (-97832340 : ℚ)]⟩]]
private lemma t3P0_qm_Qfull_r0 (j : Fin 4) : quotMulMat t3P0_pwQ (quotDeriv t3P0_pwQ) 0 j = t3P0_qm_Qfull 0 j := by
  fin_cases j <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
private lemma t3P0_qm_Qfull_r1 (j : Fin 4) : quotMulMat t3P0_pwQ (quotDeriv t3P0_pwQ) 1 j = t3P0_qm_Qfull 1 j := by
  fin_cases j <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
private lemma t3P0_qm_Qfull_r2 (j : Fin 4) : quotMulMat t3P0_pwQ (quotDeriv t3P0_pwQ) 2 j = t3P0_qm_Qfull 2 j := by
  fin_cases j <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
private lemma t3P0_qm_Qfull_r3 (j : Fin 4) : quotMulMat t3P0_pwQ (quotDeriv t3P0_pwQ) 3 j = t3P0_qm_Qfull 3 j := by
  fin_cases j <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
private lemma t3P0_adj_Qfull_r0 (j : Fin 4) : t3P0_qm_Qfull.adjugate 0 j = t3P0_adj_Qfull 0 j := by
  rw [adj4_fast]; fin_cases j <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
private lemma t3P0_adj_Qfull_r1 (j : Fin 4) : t3P0_qm_Qfull.adjugate 1 j = t3P0_adj_Qfull 1 j := by
  rw [adj4_fast]; fin_cases j <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
private lemma t3P0_adj_Qfull_r2 (j : Fin 4) : t3P0_qm_Qfull.adjugate 2 j = t3P0_adj_Qfull 2 j := by
  rw [adj4_fast]; fin_cases j <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
private lemma t3P0_adj_Qfull_r3 (j : Fin 4) : t3P0_qm_Qfull.adjugate 3 j = t3P0_adj_Qfull 3 j := by
  rw [adj4_fast]; fin_cases j <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
private lemma t3P0_chow_Qfull :
    ∀ i, TruncSerQ.divXPow 4 (quotMulMat t3P0_pwQ (quotDeriv t3P0_pwQ)).det * t3P0_vaQ i = TruncSerQ.divXPow 4 (quotAdj t3P0_pwQ (quotDeriv t3P0_pwQ) t3P0_qvQ i) := by
  have hQM_Qfull : quotMulMat t3P0_pwQ (quotDeriv t3P0_pwQ) = t3P0_qm_Qfull := by
    apply Matrix.ext; intro i j; fin_cases i; exact t3P0_qm_Qfull_r0 j; exact t3P0_qm_Qfull_r1 j; exact t3P0_qm_Qfull_r2 j; exact t3P0_qm_Qfull_r3 j
  have hAdj_Qfull : t3P0_qm_Qfull.adjugate = t3P0_adj_Qfull := by
    apply Matrix.ext; intro i j; fin_cases i; exact t3P0_adj_Qfull_r0 j; exact t3P0_adj_Qfull_r1 j; exact t3P0_adj_Qfull_r2 j; exact t3P0_adj_Qfull_r3 j
  have hDet_Qfull : t3P0_qm_Qfull.det = (t3P0_qm_Qfull * t3P0_adj_Qfull) 0 0 := by
    rw [← hAdj_Qfull, Matrix.mul_adjugate]; simp
  have hdivD_Qfull : TruncSerQ.divXPow 4 t3P0_qm_Qfull.det = (⟨![(-27 : ℚ), (-2268 : ℚ), (-103086 : ℚ), (-3366900 : ℚ), (-88524063 : ℚ)]⟩ : TruncSerQ 5) := by
    rw [hDet_Qfull]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hdivR_Qfull : ∀ i : Fin 4, TruncSerQ.divXPow 4 (t3P0_adj_Qfull.mulVec t3P0_qvQ i) = (![⟨![0, 0, 0, 0, 81]⟩, ⟨![0, (-81 : ℚ), (-6615 : ℚ), (-293679 : ℚ), (-9403668 : ℚ)]⟩, ⟨![(-27 : ℚ), (-1998 : ℚ), (-81054 : ℚ), (-2389554 : ℚ), (-57254418 : ℚ)]⟩, ⟨![0, (-27 : ℚ), (-2106 : ℚ), (-89181 : ℚ), (-2720925 : ℚ)]⟩] : Fin 4 → TruncSerQ 5) i := fun i => by
    fin_cases i <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
  intro i; unfold quotAdj; rw [hQM_Qfull, hAdj_Qfull, hdivD_Qfull, hdivR_Qfull i]; fin_cases i <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
private theorem t3P0_cert :
    ∃ (vA : Fin 4 → PowerSeries ℤ_[7])
      (hM_det : PadicInt.toZMod (PowerSeries.constantCoeff (chowEvalMat 0 (t3PwPS .P0 0) vA (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t3P0_b s))).det) ≠ 0)
      (m0 : Fin 3 → ℤ_[7])
      (h0 : ∀ j, evalPS (7 * m0 j) (dvd_mul_right 7 (m0 j)) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff (chowMovingF 0 (t3PwPS .P0 0) vA (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t3P0_e0) (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t3P0_b s)) hM_det)) (t3P0_B3 j)) = 0)
      (h1 : ∀ j, PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS (m0 j) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff (chowMovingF 0 (t3PwPS .P0 0) vA (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t3P0_e0) (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t3P0_b s)) hM_det)) (t3P0_B3 j)))) ≠ 0),
      let fA := chowMovingF 0 (t3PwPS .P0 0) vA (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t3P0_e0) (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t3P0_b s)) hM_det
      (∀ e, toModSer5 (fA e) = t3P0_fA5 e) ∧
      (∀ j, PadicInt.toZModPow 4 (m0 j) = (t3P0_m4 j : ZMod (7 ^ 4))) ∧
      (∀ j, toModSer5 (henselRootPSFrom 3 fA (t3P0_B3 j) (m0 j) (h0 j) (h1 j)) = t3P0_s5 j) ∧
      (∀ e, toModSerN 6 (fA e) = t3P0_fAM e) ∧
      (∀ e, toTruncSerQ7Hom 5 (fA e) = truncSerQToQ7 5 (t3P0_fAQ e)) ∧
      (∀ (m : ℤ_[7]), m ≠ 0 → ∀ (E : Stage2.Div ℚ_[7]) (hE : IsChowWDiv 4 E (qcT3DenW (diskParam .P0 m).1 (diskParam .P0 m).2.1 (diskParam .P0 m).2.2) (fun a b c => qcT3ChowW a b c (diskParam .P0 m).1 (diskParam .P0 m).2.1 (diskParam .P0 m).2.2)), (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA (diskSpec .P0).xPS (diskSpec .P0).yPS (diskSpec .P0).zPS) : ℚ_[7]) ≠ 0 → (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA 1 0 0) : ℚ_[7]) ≠ 0 → let mB : Fin 3 → ℤ_[7] := fun j => m0 j + m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSFromTilde 3 fA (t3P0_B3 j) (m0 j) (h0 j) (h1 j)); (∀ j : Fin 3, mod5To4 (PadicInt.toZModPow 5 (mB j)) = mod5To4 (henselM5 (t3P0_m4 j) (t3P0_s5 j) (PadicInt.toZModPow 5 m))) ∧ Disjoint (ptDiv0Q7 .P0 m).1.support (subD0Q7 4 E hE.deg).1.support ∧ h7LocQ7 (ptDiv0Q7 .P0 m) (subD0Q7 4 E hE.deg) = log7 (((evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA (diskSpec .P0).xPS (diskSpec .P0).yPS (diskSpec .P0).zPS) : ℚ_[7]) / (((diskParam .P0 m).1 : ℚ_[7]) + (diskParam .P0 m).2.1 + (diskParam .P0 m).2.2) ^ 3) / (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA 1 0 0) : ℚ_[7])) + (([0].length : ℤ) - 3) * h7LocQ7 (ptDiv0Q7 .P0 m) baseOffsetQ7 + ([0].map (fun l => h7LocQ7 (ptDiv0Q7 .P0 m) (rlineWDiv l))).sum - ([(.P2, 1), (.P3, 1)].map (fun (bk : Disk11 × ℤ) => (bk.2 : ℤ_[7]) * h7LocQ7 (ptDiv0Q7 .P0 m) (baseAltQ7 bk.1))).sum - ∑ j : Fin 3, (h7LocQ7 (ptDiv0Q7 .P0 m) (baseAltQ7 (t3P0_B3 j)) + h7LocQ7 (ptDiv0Q7 .P0 m) ⟨tinyDiv [(t3P0_B3 j, mB j, 0)], degDiv_tinyDiv _⟩)) := by
  rcases t3P0_pwqv_mod with ⟨hPwN, hQvN⟩
  rcases t3P0_pwqv_q with ⟨hPwQ_full, hQvQ_full⟩
  have hPwQ_r : ∀ i, toTruncSerQ7Hom 4 (t3PwPS .P0 0 i) = truncSerQToQ7 4 (t3P0_pwQr i) := fun i => by
    rw [toTruncSerQ7_trunc (by decide : 4 ≤ 9) _ _ (hPwQ_full i)]; congr 1; fin_cases i <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
  have hQvQ_r : ∀ i, toTruncSerQ7Hom 4 (t3QvPS .P0 0 i) = truncSerQToQ7 4 (t3P0_qvQr i) := fun i => by
    rw [toTruncSerQ7_trunc (by decide : 4 ≤ 9) _ _ (hQvQ_full i)]; congr 1; fin_cases i <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
  rcases certify_chowVA_pos (by omega : 0 < 6) (t3PwPS .P0 0) (t3QvPS .P0 0) t3P0_pwQr t3P0_qvQr hPwQ_r hQvQ_r t3P0_chow_Qr.1 t3P0_chow_Qr.2 t3P0_pwN t3P0_qvN hPwN hQvN t3P0_invUM t3P0_vaM t3P0_chow_M.1 t3P0_chow_M.2 with ⟨hD_lt, hD_u, hR_lt, hVAM, hVA_pos⟩
  let vA := chowVA 4 (t3PwPS .P0 0) (t3QvPS .P0 0) hD_lt hD_u hR_lt
  have hPw5 : ∀ i, toModSer5 (t3PwPS .P0 0 i) = t3P0_pw5 i := fun i => (toModSer5_of_toModSerN (by omega) (hPwN i)).trans (by fin_cases i <;> decide +kernel)
  have hVA5 : ∀ i, toModSer5 (vA i) = t3P0_va5 i := fun i => (toModSer5_of_toModSerN (by omega) (hVAM i)).trans (by fin_cases i <;> decide +kernel)
  rcases moving_chow_cubic_cert_occ (by omega) (by omega) .P0 0 (t3PwPS .P0 0) vA t3P0_pw5 t3P0_va5 hPw5 hVA5
    (fun m hm => ⟨(hVA_pos m hm).1, fun _ _ => trivial⟩) (t3QvPS .P0 0) (fun m hm => (hVA_pos m hm).2) [0] [(.P2, 1), (.P3, 1)] t3P0_B3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    t3P0_e0 t3P0_b t3P0_he0_R t3P0_hb_R t3P0_M5 t3P0_rhs5 t3P0_beta5 t3P0_fA5
    (by dsimp only; intro i j; rw [evalV3_quot_eq_of_mon _ _ _ _ _ t3P0_mon t3P0_hmon]; fin_cases i <;> fin_cases j <;> decide +kernel) (by dsimp only; intro i; rw [evalV3_quot_eq_of_mon _ _ _ _ _ t3P0_mon t3P0_hmon]; fin_cases i <;> decide +kernel)
    (mod5To7_det_ne_zero_of_inv t3P0_M5 t3P0_invM7 (by intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by funext i; fin_cases i <;> decide +kernel) (by intro e; revert e; decide +kernel)
    ⟨⟨(0, 2, 1), by decide⟩, by decide⟩
    t3P0_m4 t3P0_s5 (by decide) (by intro j; fin_cases j <;> decide +kernel) (by intro j; fin_cases j <;> decide +kernel)
    (by intro j; fin_cases j <;> decide +kernel) (by intro j; fin_cases j <;> decide +kernel)
    (fun j m' => notMem_R_eff_pt [0] [(.P2, 1), (.P3, 1)] (t3P0_B3 j) m' (by fin_cases j <;> decide)) with
    ⟨hM_det, m0, h0, h1, hfA5, hm4, hs5, hall⟩
  have hPwM : ∀ i, toModSerN 6 (t3PwPS .P0 0 i) = t3P0_pwM i := fun i => by
    apply ModSerN.ext; funext j; have h := congrArg (fun s : ModSerN 10 => s.coeff ⟨j.1, Nat.lt_of_lt_of_le j.2 (by decide)⟩) (hPwN i)
    exact h.trans (by fin_cases i <;> fin_cases j <;> decide +kernel)
  have hdetM7 : mod5To7 (t3P0_MM.det.coeff ⟨0, by decide⟩) ≠ 0 := by
    change (mod5To7.comp (modSerN_c0Hom (by decide : 0 < 6))) t3P0_MM.det ≠ 0
    rw [RingHom.map_det]; decide +kernel
  have hfAM := toModSerN_chowMovingF (by decide : 0 < 6) 0 (t3PwPS .P0 0) vA t3P0_e0 t3P0_b hM_det t3P0_pwM t3P0_vaM hPwM hVAM t3P0_MM t3P0_rhsM t3P0_betaM t3P0_fAM
    (by dsimp only; intro i j; rw [evalV3_quot_eq_of_mon_R _ _ _ _ _ t3P0M_mon t3P0M_hmon]; fin_cases i <;> fin_cases j <;> (simp only [Stage2.mapV, eq_intCast, modSerN_intCast]; apply modSerN_eq_of_coeff; decide +kernel))
    (by dsimp only; intro i; rw [evalV3_quot_eq_of_mon_R _ _ _ _ _ t3P0M_mon t3P0M_hmon]; fin_cases i <;> (simp only [Stage2.mapV, eq_intCast, modSerN_intCast]; apply modSerN_eq_of_coeff; decide +kernel))
    hdetM7 (by funext i; fin_cases i <;> (apply modSerN_eq_of_coeff; decide +kernel)) (by intro e; apply modSerN_eq_of_coeff; intro j; simp only [modSerN_intCast]; revert e j; decide +kernel)
  have hVAQ : ∀ i, toTruncSerQ7Hom 5 (vA i) = truncSerQToQ7 5 (t3P0_vaQ i) :=
    toTruncSerQ7_chowVA (t3PwPS .P0 0) (t3QvPS .P0 0) _ hD_u _ t3P0_pwQ t3P0_qvQ hPwQ_full hQvQ_full t3P0_vaQ t3P0_chow_Qfull
  have hPwQK : ∀ i, toTruncSerQ7Hom 5 (t3PwPS .P0 0 i) = truncSerQToQ7 5 (t3P0_pwQK i) := fun i => by
    rw [toTruncSerQ7_trunc (by decide : 5 ≤ 9) _ _ (hPwQ_full i)]; congr 1; fin_cases i <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
  have hfAQ := toTruncSerQ7_chowMovingF 0 (t3PwPS .P0 0) vA t3P0_e0 t3P0_b hM_det t3P0_pwQK t3P0_vaQ hPwQK hVAQ t3P0_MQ t3P0_rhsQ t3P0_betaQ t3P0_fAQ
    (by dsimp only; intro i j; rw [evalV3_quot_eq_of_mon_R _ _ _ _ _ t3P0Q_mon t3P0Q_hmon]; fin_cases i <;> fin_cases j <;> (simp only [Stage2.mapV, eq_intCast, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel)) (by dsimp only; intro i; rw [evalV3_quot_eq_of_mon_R _ _ _ _ _ t3P0Q_mon t3P0Q_hmon]; fin_cases i <;> (simp only [Stage2.mapV, eq_intCast, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel)) (by funext i; fin_cases i <;> (apply truncSerQ_eq_of_coeff; decide +kernel)) (by intro e; apply truncSerQ_eq_of_coeff; intro j; simp only [truncSerQ_intCast]; revert e j; decide +kernel)
  exact ⟨vA, hM_det, m0, h0, h1, hfA5, hm4, hs5, hfAM, hfAQ, (fun m hm E hE hfQ hfP0 => let h := hall m hm E _ _ hE (t3_chow_poly_spec .P0 0 m) (t3P0_disj m hm E hE).1 (t3P0_disj m hm E hE).2 hfQ hfP0; ⟨h.2.1, h.2.2.1, h.2.2.2⟩)⟩
private def p0_f2Q_Q4 : TruncSerQ 4 := ⟨![0, 0, (-2 : ℚ), 4]⟩
private def p0_f2P0_Q4 : TruncSerQ 4 := ⟨![0, 0, 0, 2]⟩
private def p0_f2Q_M5 : ModSerN 5 := ⟨![0, 0, 16805, 4, 12]⟩
private def p0_f2P0_M5 : ModSerN 5 := ⟨![0, 0, 0, 2, 16801]⟩
private def p0_f3Q_Q5 : TruncSerQ 5 := ⟨![0, 0, (-19 : ℚ), (-57 : ℚ), 38]⟩
private def p0_f3P0_Q5 : TruncSerQ 5 := ⟨![0, 0, 0, 0, 19]⟩
private def p0_f3Q_M6 : ModSerN 6 := ⟨![0, 0, 16788, 16750, 38, 16674]⟩
private def p0_f3P0_M6 : ModSerN 6 := ⟨![0, 0, 0, 0, 19, 19]⟩
private def p0_g5_Q2 : TruncSerQ 2 := ⟨![0, (-1 : ℚ)]⟩
private def p0_g5_M5 : ModSerN 5 := ⟨![0, 16806, 4, 16805, 16803]⟩
private def p0_z_Q3 : TruncSerQ 3 := ⟨![0, 0, 1]⟩
private def p0_z_M5 : ModSerN 5 := ⟨![0, 0, 1, 16806, 3]⟩
private def p0_f4_M5 : ModSer5 := ⟨1, 16803, 2, 5, 16801⟩
private def p0_xmz_M5 : ModSer5 := ⟨1, 0, 16806, 1, 16804⟩
private def p0_xmyz_M5 : ModSer5 := ⟨1, 16806, 16806, 1, 16804⟩
private def p0_pU2 : ModSerN 2 := ⟨![16769, 228]⟩
private def p0_qU2 : ModSerN 2 := ⟨![16769, 190]⟩

private def p0Base49 (B : Disk11) (y : ZMod (7 ^ 2)) : ZMod (7 ^ 2) :=
  mod5To49 (h7BaseDiv0BaseAlt5 B .P0) + h7TinyBaseAlt49 B .P0 y

private def p0H2_49 (y : ZMod (7 ^ 2)) : ZMod (7 ^ 2) :=
  -globalQ2Disk49 .P0 y +
  log7Mod49 ((mod5To49 (p0_pU2.coeff 0) + 7 * mod5To49 (p0_pU2.coeff 1) * y) *
    (mod5To49 (p0_qU2.coeff 0) + 7 * mod5To49 (p0_qU2.coeff 1) * y)⁻¹) +
  (mod5To49 (h7BaseDiv0BaseOffset5 .P0) + h7TinyBaseOffset49 .P0 y) +
  (mod5To49 (baseHeightW5 .P0 2) + h7TinyW49 2 .P0 y) +
  p0Base49 .P1 y - 2 * p0Base49 .P2 y + p0Base49 .P3 y + p0Base49 .P4 y +
  p0Base49 .V0 y + p0Base49 .V1 y

private lemma p0_uniq_mod49 (y : ZMod (7 ^ 2)) (h : p0H2_49 y = 0) : mod49To7 y = 0 := by
  revert y h; decide +kernel

private lemma p0_g1_mod49 : p0H2_49 1 - p0H2_49 (-1) = 7 * (2 * (5 : ZMod (7 ^ 2))) := by
  decide +kernel

theorem disk_P0_elim (m : ℤ_[7]) (hm : m ≠ 0) (T2_div T3_div : Stage2.Div ℚ_[7])
    (hT2 : IsChowWDiv 3 T2_div (t2DenW (diskParam .P0 m).1 (diskParam .P0 m).2.1 (diskParam .P0 m).2.2)
      (fun a b c => qcT2ChowW a b c (diskParam .P0 m).1 (diskParam .P0 m).2.1 (diskParam .P0 m).2.2))
    (hT3 : IsChowWDiv 4 T3_div (qcT3DenW (diskParam .P0 m).1 (diskParam .P0 m).2.1 (diskParam .P0 m).2.2)
      (fun a b c => qcT3ChowW a b c (diskParam .P0 m).1 (diskParam .P0 m).2.1 (diskParam .P0 m).2.2))
    (h2 : qcH2 .P0 m T2_div T3_div hT2.deg hT3.deg = 0) : False := by
  rcases t2P0_cert with ⟨vA2, hM2, m0_2, h0_2, h1_2, hfA2_5, hm4_2, hs5_2, hfA2_Q4, hT2_all⟩
  rcases t3P0_cert with ⟨vA3, hM3, m0_3, h0_3, h1_3, hfA3_5, hm4_3, hs5_3, hfA3_M6, hfA3_Q5, hT3_all⟩
  let fA2 := chowMovingF 0 (t2PwPS .P0 0) vA2 (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t2P0_e0)
    (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t2P0_b s)) hM2
  let fA3 := chowMovingF 0 (t3PwPS .P0 0) vA3 (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t3P0_e0)
    (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t3P0_b s)) hM3
  rcases toModSer5_coords .P0 with ⟨hx5, hy5, hz5⟩
  have hQ4 := toTruncSerQ7_P0_4
  have hQ5 : toTruncSerQ7Hom 5 (diskSpec .P0).xPS = truncSerQToQ7 5 (TruncSerQ.trunc (by decide : 5 ≤ 9) 1) ∧
      toTruncSerQ7Hom 5 (diskSpec .P0).yPS = truncSerQToQ7 5 (TruncSerQ.trunc (by decide : 5 ≤ 9) (TruncSerQ.lin 9 0)) ∧
      toTruncSerQ7Hom 5 (diskSpec .P0).zPS = truncSerQToQ7 5 (TruncSerQ.trunc (by decide : 5 ≤ 9) wQ9_P0) :=
    ⟨toTruncSerQ7_trunc (by decide) _ _ toTruncSerQ7_P0_9.1,
     toTruncSerQ7_trunc (by decide) _ _ toTruncSerQ7_P0_9.2.1,
     toTruncSerQ7_trunc (by decide) _ _ toTruncSerQ7_P0_9.2.2⟩
  have hM6 : toModSerN 6 (diskSpec .P0).xPS = ⟨![1, 0, 0, 0, 0, 0]⟩ ∧
      toModSerN 6 (diskSpec .P0).yPS = ⟨![0, 1, 0, 0, 0, 0]⟩ ∧
      toModSerN 6 (diskSpec .P0).zPS = ⟨![0, 0, 1, 16806, 3, 16799]⟩ :=
    ⟨(toModSerN_trunc_occ (by decide) toModSerN8_coords_P0.1).trans (by apply modSerN_eq_of_coeff; decide +kernel),
     (toModSerN_trunc_occ (by decide) toModSerN8_coords_P0.2.1).trans (by apply modSerN_eq_of_coeff; decide +kernel),
     (toModSerN_trunc_occ (by decide) toModSerN8_coords_P0.2.2).trans (by apply modSerN_eq_of_coeff; decide +kernel)⟩
  have hf2Q_Q4 : toTruncSerQ7Hom 4 (Stage2.evalV 3 fA2 (diskSpec .P0).xPS (diskSpec .P0).yPS (diskSpec .P0).zPS) =
      truncSerQToQ7 4 p0_f2Q_Q4 := by
    rw [Stage2.mapV_evalV, show Stage2.mapV 3 (toTruncSerQ7Hom 4) fA2 = Stage2.mapV 3 (truncSerQToQ7 4) t2P0_fAQ from funext hfA2_Q4,
      hQ4.1, hQ4.2.1, hQ4.2.2, ← Stage2.mapV_evalV]; congr 1; apply truncSerQ_eq_of_coeff; decide +kernel
  have hf2P0_Q4 : toTruncSerQ7Hom 4 (Stage2.evalV 3 fA2 1 0 0) = truncSerQToQ7 4 p0_f2P0_Q4 := by
    rw [Stage2.mapV_evalV, show Stage2.mapV 3 (toTruncSerQ7Hom 4) fA2 = Stage2.mapV 3 (truncSerQToQ7 4) t2P0_fAQ from funext hfA2_Q4,
      map_one, map_zero, ← map_one (truncSerQToQ7 4), ← map_zero (truncSerQToQ7 4), ← Stage2.mapV_evalV]; congr 1; apply truncSerQ_eq_of_coeff; decide +kernel
  have hf2Q_M5 : toModSerN 5 (Stage2.evalV 3 fA2 (diskSpec .P0).xPS (diskSpec .P0).yPS (diskSpec .P0).zPS) = p0_f2Q_M5 := by
    have h5 : toModSer5 (Stage2.evalV 3 fA2 (diskSpec .P0).xPS (diskSpec .P0).yPS (diskSpec .P0).zPS) =
        Stage2.evalV 3 t2P0_fA5 (diskX5 .P0) (diskY5 .P0) (diskZ5 .P0) := by
      rw [Stage2.mapV_evalV, show Stage2.mapV 3 toModSer5 fA2 = t2P0_fA5 from funext hfA2_5, hx5, hy5, hz5]
    rw [toModSerN5_of_toModSer5 h5]; apply modSerN_eq_of_coeff; decide +kernel
  have hf2P0_M5 : toModSerN 5 (Stage2.evalV 3 fA2 1 0 0) = p0_f2P0_M5 := by
    have h5 : toModSer5 (Stage2.evalV 3 fA2 1 0 0) = Stage2.evalV 3 t2P0_fA5 1 0 0 := by
      rw [Stage2.mapV_evalV, show Stage2.mapV 3 toModSer5 fA2 = t2P0_fA5 from funext hfA2_5, map_one, map_zero]
    rw [toModSerN5_of_toModSer5 h5]; apply modSerN_eq_of_coeff; decide +kernel
  have hf3Q_Q5 : toTruncSerQ7Hom 5 (Stage2.evalV 3 fA3 (diskSpec .P0).xPS (diskSpec .P0).yPS (diskSpec .P0).zPS) =
      truncSerQToQ7 5 p0_f3Q_Q5 := by
    rw [Stage2.mapV_evalV, show Stage2.mapV 3 (toTruncSerQ7Hom 5) fA3 = Stage2.mapV 3 (truncSerQToQ7 5) t3P0_fAQ from funext hfA3_Q5,
      hQ5.1, hQ5.2.1, hQ5.2.2, ← Stage2.mapV_evalV]; congr 1; apply truncSerQ_eq_of_coeff; decide +kernel
  have hf3P0_Q5 : toTruncSerQ7Hom 5 (Stage2.evalV 3 fA3 1 0 0) = truncSerQToQ7 5 p0_f3P0_Q5 := by
    rw [Stage2.mapV_evalV, show Stage2.mapV 3 (toTruncSerQ7Hom 5) fA3 = Stage2.mapV 3 (truncSerQToQ7 5) t3P0_fAQ from funext hfA3_Q5,
      map_one, map_zero, ← map_one (truncSerQToQ7 5), ← map_zero (truncSerQToQ7 5), ← Stage2.mapV_evalV]; congr 1; apply truncSerQ_eq_of_coeff; decide +kernel
  have hf3Q_M6 : toModSerN 6 (Stage2.evalV 3 fA3 (diskSpec .P0).xPS (diskSpec .P0).yPS (diskSpec .P0).zPS) = p0_f3Q_M6 := by
    rw [Stage2.mapV_evalV, show Stage2.mapV 3 (toModSerN 6) fA3 = t3P0_fAM from funext hfA3_M6, hM6.1, hM6.2.1, hM6.2.2]; apply modSerN_eq_of_coeff; decide +kernel
  have hf3P0_M6 : toModSerN 6 (Stage2.evalV 3 fA3 1 0 0) = p0_f3P0_M6 := by
    rw [Stage2.mapV_evalV, show Stage2.mapV 3 (toModSerN 6) fA3 = t3P0_fAM from funext hfA3_M6, map_one, map_zero]; apply modSerN_eq_of_coeff; decide +kernel
  have hg5_Q2 : toTruncSerQ7Hom 2 (qcG5Prim (diskSpec .P0).xPS (diskSpec .P0).yPS (diskSpec .P0).zPS) = truncSerQToQ7 2 p0_g5_Q2 := by
    have hx := toTruncSerQ7_trunc (by decide : 2 ≤ 4) _ _ hQ4.1
    have hy := toTruncSerQ7_trunc (by decide : 2 ≤ 4) _ _ hQ4.2.1
    have hz := toTruncSerQ7_trunc (by decide : 2 ≤ 4) _ _ hQ4.2.2
    have hmap : toTruncSerQ7Hom 2 (qcG5Prim (diskSpec .P0).xPS (diskSpec .P0).yPS (diskSpec .P0).zPS) =
        truncSerQToQ7 2 (qcG5Prim (TruncSerQ.trunc (by decide : 2 ≤ 4) 1) (TruncSerQ.trunc (by decide : 2 ≤ 4) (TruncSerQ.lin 4 0)) (TruncSerQ.trunc (by decide : 2 ≤ 4) wQ4_P0)) := by
      simp only [qcG5Prim, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat, hx, hy, hz]
    rw [hmap]; congr 1; dsimp only [qcG5Prim]; simp only [truncSerQ_ofNat]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hg5_M5 : toModSerN 5 (qcG5Prim (diskSpec .P0).xPS (diskSpec .P0).yPS (diskSpec .P0).zPS) = p0_g5_M5 := by
    have h5 : toModSer5 (qcG5Prim (diskSpec .P0).xPS (diskSpec .P0).yPS (diskSpec .P0).zPS) = qcG5Prim (diskX5 .P0) (diskY5 .P0) (diskZ5 .P0) := by
      simp only [qcG5Prim, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat, hx5, hy5, hz5]
    rw [toModSerN5_of_toModSer5 h5]; apply modSerN_eq_of_coeff; decide +kernel
  have hz_Q3 : toTruncSerQ7Hom 3 (diskSpec .P0).zPS = truncSerQToQ7 3 p0_z_Q3 := by
    rw [toTruncSerQ7_trunc (by decide : 3 ≤ 4) _ _ hQ4.2.2]; congr 1; apply truncSerQ_eq_of_coeff; decide +kernel
  have hz_M5 : toModSerN 5 (diskSpec .P0).zPS = p0_z_M5 := by
    rw [toModSerN5_of_toModSer5 hz5]; apply modSerN_eq_of_coeff; decide +kernel
  have hf4_5 : toModSer5 (qcF4Prim (diskSpec .P0).xPS (diskSpec .P0).yPS (diskSpec .P0).zPS) = p0_f4_M5 := by
    simp only [qcF4Prim, map_add, map_sub, map_mul, map_pow, map_ofNat, hx5, hy5, hz5]; decide +kernel
  have hxmz_5 : toModSer5 ((diskSpec .P0).xPS - (diskSpec .P0).zPS) = p0_xmz_M5 := by
    simp only [map_sub, hx5, hz5]; decide +kernel
  have hxmyz_5 : toModSer5 ((diskSpec .P0).xPS - (diskSpec .P0).yPS - (diskSpec .P0).zPS) = p0_xmyz_M5 := by
    simp only [map_sub, hx5, hy5, hz5]; decide +kernel
  rcases certify_divXPowPS_N (k := 2) (M := 3) (by omega) (by omega) _ p0_f2Q_Q4 hf2Q_Q4 (by decide) p0_f2Q_M5 hf2Q_M5 (by decide) with
    ⟨h2Q_lt, hq2Q_u, hq2Q_M3, hq2Q_c0, h2Q_ev⟩
  rcases certify_divXPowPS_N (k := 3) (M := 2) (by omega) (by omega) _ p0_f2P0_Q4 hf2P0_Q4 (by decide) p0_f2P0_M5 hf2P0_M5 (by decide) with
    ⟨h2P0_lt, hq2P0_u, hq2P0_M2, hq2P0_c0, h2P0_ev⟩
  rcases certify_divXPowPS_N (k := 2) (M := 4) (by omega) (by omega) _ p0_f3Q_Q5 hf3Q_Q5 (by decide) p0_f3Q_M6 hf3Q_M6 (by decide) with
    ⟨h3Q_lt, hq3Q_u, hq3Q_M4, hq3Q_c0, h3Q_ev⟩
  rcases certify_divXPowPS_N (k := 4) (M := 2) (by omega) (by omega) _ p0_f3P0_Q5 hf3P0_Q5 (by decide) p0_f3P0_M6 hf3P0_M6 (by decide) with
    ⟨h3P0_lt, hq3P0_u, hq3P0_M2, hq3P0_c0, h3P0_ev⟩
  rcases certify_divXPowPS_N (k := 1) (M := 4) (by omega) (by omega) _ p0_g5_Q2 hg5_Q2 (by decide) p0_g5_M5 hg5_M5 (by decide) with
    ⟨hg5_lt, hqG5_u, hqG5_M4, hqG5_c0, hg5_ev⟩
  rcases certify_divXPowPS_N (k := 2) (M := 3) (by omega) (by omega) _ p0_z_Q3 hz_Q3 (by decide) p0_z_M5 hz_M5 (by decide) with
    ⟨hz_lt, hqZ_u, hqZ_M3, hqZ_c0, hz_ev⟩
  let q2Q := divXPowPS 2 _ h2Q_lt
  let q2P0 := divXPowPS 3 _ h2P0_lt
  let q3Q := divXPowPS 2 _ h3Q_lt
  let q3P0 := divXPowPS 4 _ h3P0_lt
  let qG5 := divXPowPS 1 _ hg5_lt
  let qZ := divXPowPS 2 _ hz_lt
  let f4PS := qcF4Prim (diskSpec .P0).xPS (diskSpec .P0).yPS (diskSpec .P0).zPS
  let xmzPS := (diskSpec .P0).xPS - (diskSpec .P0).zPS
  let xmyzPS := (diskSpec .P0).xPS - (diskSpec .P0).yPS - (diskSpec .P0).zPS
  let pU := -(q3P0 * q2Q * qG5 * xmyzPS)
  let qU := q3Q * q2P0 * f4PS * xmzPS * qZ
  have hpU_M2 : toModSerN 2 pU = p0_pU2 := by
    dsimp only [pU, q3P0, q2Q, qG5, xmyzPS]
    simp only [map_neg, map_mul, hq3P0_M2, toModSerN_trunc_occ (by decide : 2 ≤ 3) hq2Q_M3,
      toModSerN_trunc_occ (by decide : 2 ≤ 4) hqG5_M4, toModSerN_trunc_occ (by decide : 2 ≤ 5) (toModSerN5_of_toModSer5 hxmyz_5)]
    apply modSerN_eq_of_coeff; decide +kernel
  have hqU_M2 : toModSerN 2 qU = p0_qU2 := by
    dsimp only [qU, q3Q, q2P0, f4PS, xmzPS, qZ]
    simp only [map_mul, toModSerN_trunc_occ (by decide : 2 ≤ 4) hq3Q_M4, hq2P0_M2,
      toModSerN_trunc_occ (by decide : 2 ≤ 5) (toModSerN5_of_toModSer5 hf4_5),
      toModSerN_trunc_occ (by decide : 2 ≤ 5) (toModSerN5_of_toModSer5 hxmz_5),
      toModSerN_trunc_occ (by decide : 2 ≤ 3) hqZ_M3]
    apply modSerN_eq_of_coeff; decide +kernel
  have hpU_u : PadicInt.toZMod (PowerSeries.constantCoeff pU) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]
    have hc : PadicInt.toZModPow 5 (PowerSeries.coeff 0 pU) = p0_pU2.coeff 0 := congrArg (fun s : ModSerN 2 => s.coeff 0) hpU_M2
    rw [hc]; decide
  have hqU_u : PadicInt.toZMod (PowerSeries.constantCoeff qU) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]
    have hc : PadicInt.toZModPow 5 (PowerSeries.coeff 0 qU) = p0_qU2.coeff 0 := congrArg (fun s : ModSerN 2 => s.coeff 0) hqU_M2
    rw [hc]; decide
  let mB2 : ℤ_[7] → Fin 3 → ℤ_[7] := fun mm j => m0_2 j + mm * evalPS (7 * mm) (dvd_mul_right 7 mm) (henselRootPSFromTilde 3 fA2 (t2P0_B3 j) (m0_2 j) (h0_2 j) (h1_2 j))
  let mB3 : ℤ_[7] → Fin 3 → ℤ_[7] := fun mm j => m0_3 j + mm * evalPS (7 * mm) (dvd_mul_right 7 mm) (henselRootPSFromTilde 3 fA3 (t3P0_B3 j) (m0_3 j) (h0_3 j) (h1_3 j))
  let g : ℤ_[7] → ℤ_[7] := fun mm =>
    -trueGlobalQ2 (aCoordsQ7 (Stage2.jEmb (diskParamPt .P0 mm))) +
    log7 ((evalPS (7 * mm) (dvd_mul_right 7 mm) pU : ℚ_[7]) / (evalPS (7 * mm) (dvd_mul_right 7 mm) qU : ℚ_[7])) +
    h7LocQ7 (ptDiv0Q7 .P0 mm) baseOffsetQ7 +
    h7LocQ7 (ptDiv0Q7 .P0 mm) (WBasisQ7 2) +
    h7LocQ7 (ptDiv0Q7 .P0 mm) (baseAltQ7 .P1) -
    2 * h7LocQ7 (ptDiv0Q7 .P0 mm) (baseAltQ7 .P2) +
    h7LocQ7 (ptDiv0Q7 .P0 mm) (baseAltQ7 .P3) +
    h7LocQ7 (ptDiv0Q7 .P0 mm) (baseAltQ7 .P4) +
    h7LocQ7 (ptDiv0Q7 .P0 mm) (baseAltQ7 .V0) +
    h7LocQ7 (ptDiv0Q7 .P0 mm) (baseAltQ7 .V1) +
    ∑ j : Fin 3, (h7LocQ7 (ptDiv0Q7 .P0 mm) ⟨tinyDiv [(t3P0_B3 j, mB3 mm j, m0_3 j)], degDiv_tinyDiv _⟩ +
      h7LocQ7 (ptDiv0Q7 .P0 mm) ⟨tinyDiv [(t3P0_B3 j, m0_3 j, 0)], degDiv_tinyDiv _⟩) -
    ∑ j : Fin 3, (h7LocQ7 (ptDiv0Q7 .P0 mm) ⟨tinyDiv [(t2P0_B3 j, mB2 mm j, m0_2 j)], degDiv_tinyDiv _⟩ +
      h7LocQ7 (ptDiv0Q7 .P0 mm) ⟨tinyDiv [(t2P0_B3 j, m0_2 j, 0)], degDiv_tinyDiv _⟩)
  have hptP0 : ∀ mm : ℤ_[7], ptDiv0Q7 .P0 mm = ⟨tinyDiv [(.P0, mm, 0)], degDiv_tinyDiv _⟩ := fun mm => by
    apply Subtype.ext
    have hp0 : Stage2.ptPlace (diskParamPt .P0 0) = Stage2.Place.inf .P0 := ptPlace_diskParamPt_inf .P0
    change Finsupp.single (Stage2.ptPlace (diskParamPt .P0 mm)) 1 - Finsupp.single (Stage2.Place.inf .P0) 1 =
      Finsupp.single (Stage2.ptPlace (diskParamPt .P0 mm)) 1 - Finsupp.single (Stage2.ptPlace (diskParamPt .P0 0)) 1 + 0
    rw [hp0, add_zero]
  have hG2_0 : trueGlobalQ2 (aCoordsQ7 (Stage2.jEmb (diskParamPt .P0 0))) = 0 := by
    rw [aCoordsQ7_P0]; unfold trueGlobalQ2; simp
  -- Build QcSeries for g!
  let S_log := QcSeries.ofLog7UnitDiv pU qU hpU_u hqU_u
  let S_t3 : (j : Fin 3) → QcSeries (fun mm =>
      h7LocQ7 (ptDiv0Q7 .P0 mm) ⟨tinyDiv [(t3P0_B3 j, mB3 mm j, m0_3 j)], degDiv_tinyDiv _⟩ +
      h7LocQ7 (ptDiv0Q7 .P0 mm) ⟨tinyDiv [(t3P0_B3 j, m0_3 j, 0)], degDiv_tinyDiv _⟩) := fun j =>
    (qcSeries_ptDiv0_tinyDiv1_shifted .P0 (t3P0_B3 j) (by fin_cases j <;> decide) (by fin_cases j <;> decide) (m0_3 j)
      (henselRootPSFrom 3 fA3 (t3P0_B3 j) (m0_3 j) (h0_3 j) (h1_3 j))
      (constantCoeff_henselRootPSFrom ..)).add
      (qcSeries_tinyP0_tinyDiv1_const (t3P0_B3 j) (by fin_cases j <;> decide) (m0_3 j))
  let S_t2 : (j : Fin 3) → QcSeries (fun mm =>
      h7LocQ7 (ptDiv0Q7 .P0 mm) ⟨tinyDiv [(t2P0_B3 j, mB2 mm j, m0_2 j)], degDiv_tinyDiv _⟩ +
      h7LocQ7 (ptDiv0Q7 .P0 mm) ⟨tinyDiv [(t2P0_B3 j, m0_2 j, 0)], degDiv_tinyDiv _⟩) := fun j =>
    (qcSeries_ptDiv0_tinyDiv1_shifted .P0 (t2P0_B3 j) (by fin_cases j <;> decide) (by fin_cases j <;> decide) (m0_2 j)
      (henselRootPSFrom 3 fA2 (t2P0_B3 j) (m0_2 j) (h0_2 j) (h1_2 j))
      (constantCoeff_henselRootPSFrom ..)).add
      (qcSeries_tinyP0_tinyDiv1_const (t2P0_B3 j) (by fin_cases j <;> decide) (m0_2 j))
  let S : QcSeries g :=
    (((((((((((qcSeries_trueGlobalQ2 .P0).neg.add S_log).add
      ((qcSeries_tiny_baseOffset_zero .P0).cast (by funext mm; rw [hptP0]))).add
      ((qcSeries_tiny_WBasis 2 .P0).cast (by funext mm; rw [hptP0]))).add
      ((qcSeries_tiny_baseAlt_zero .P0 .P1 (by decide)).cast (by funext mm; rw [hptP0]))).sub
      (((qcSeries_tiny_baseAlt_zero .P0 .P2 (by decide)).cast (by funext mm; rw [hptP0])).zsmul 2)).add
      ((qcSeries_tiny_baseAlt_zero .P0 .P3 (by decide)).cast (by funext mm; rw [hptP0]))).add
      ((qcSeries_tiny_baseAlt_zero .P0 .P4 (by decide)).cast (by funext mm; rw [hptP0]))).add
      ((qcSeries_tiny_baseAlt_zero .P0 .V0 (by decide)).cast (by funext mm; rw [hptP0]))).add
      ((qcSeries_tiny_baseAlt_zero .P0 .V1 (by decide)).cast (by funext mm; rw [hptP0]))).add
      (QcSeries.fin3Sum _ S_t3)).sub (QcSeries.fin3Sum _ S_t2)
  have hc0 : S.c 0 = 0 := by
    rw [QcSeries.c0_eq_eval_zero]; dsimp only [g]
    have hp0z : ptDiv0Q7 .P0 0 = 0 := by rw [hptP0]; apply Subtype.ext; change tinyDiv _ = 0; simp [tinyDiv]
    simp only [hp0z, h7LocQ7_zero_left, hG2_0, neg_zero, zero_add, add_zero, mul_zero, sub_zero, Finset.sum_const_zero]
    have hev0 : ∀ p : PowerSeries ℤ_[7], evalPS 0 (dvd_zero 7) p = PowerSeries.constantCoeff p := fun p => evalPSFun_zero_arg p
    rw [hev0 pU, hev0 qU]
    have hP0c0 : algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff (diskSpec .P0).xPS) = 1 ∧
        algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff (diskSpec .P0).yPS) = 0 ∧
        algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff (diskSpec .P0).zPS) = 0 := by
      refine ⟨?_, ?_, ?_⟩
      · rw [← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec .P0).coeff0_coords.1]; simp [diskSpec]
      · rw [← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec .P0).coeff0_coords.2.1]; simp [diskSpec]
      · rw [← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec .P0).coeff0_coords.2.2]; simp [diskSpec]
    have hc_f4 : ((PowerSeries.constantCoeff f4PS : ℤ_[7]) : ℚ_[7]) = (1 : ℚ_[7]) := by
      change algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff (qcF4Prim _ _ _)) = 1
      simp only [qcF4Prim, map_add, map_sub, map_mul, map_pow, map_ofNat, hP0c0.1, hP0c0.2.1, hP0c0.2.2]; norm_num
    have hc_xmz : ((PowerSeries.constantCoeff xmzPS : ℤ_[7]) : ℚ_[7]) = (1 : ℚ_[7]) := by
      change algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff ((diskSpec .P0).xPS - (diskSpec .P0).zPS)) = 1
      simp only [map_sub, hP0c0.1, hP0c0.2.2]; norm_num
    have hc_xmyz : ((PowerSeries.constantCoeff xmyzPS : ℤ_[7]) : ℚ_[7]) = (1 : ℚ_[7]) := by
      change algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff ((diskSpec .P0).xPS - (diskSpec .P0).yPS - (diskSpec .P0).zPS)) = 1
      simp only [map_sub, hP0c0.1, hP0c0.2.1, hP0c0.2.2]; norm_num
    have hnum : ((PowerSeries.constantCoeff pU : ℤ_[7]) : ℚ_[7]) = -38 := by
      simp only [pU, q3P0, q2Q, qG5, map_neg, map_mul, PadicInt.coe_neg, PadicInt.coe_mul, hq3P0_c0, hq2Q_c0, hqG5_c0, hc_xmyz]
      have hq : -((p0_f3P0_Q5.coeff ⟨4, by decide⟩) * (p0_f2Q_Q4.coeff ⟨2, by decide⟩) * (p0_g5_Q2.coeff ⟨1, by decide⟩) * 1) = (-38 : ℚ) := by decide +kernel
      simpa using congrArg (Rat.cast : ℚ → ℚ_[7]) hq
    have hden : ((PowerSeries.constantCoeff qU : ℤ_[7]) : ℚ_[7]) = -38 := by
      simp only [qU, q3Q, q2P0, qZ, map_mul, PadicInt.coe_mul, hq3Q_c0, hq2P0_c0, hc_f4, hc_xmz, hqZ_c0]
      have hq : (p0_f3Q_Q5.coeff ⟨2, by decide⟩) * (p0_f2P0_Q4.coeff ⟨3, by decide⟩) * 1 * 1 * (p0_z_Q3.coeff ⟨2, by decide⟩) = (-38 : ℚ) := by decide +kernel
      simpa using congrArg (Rat.cast : ℚ → ℚ_[7]) hq
    rw [hnum, hden, div_self (by norm_num), log7_one]
  -- Mod 49 formula for ALL mm : ℤ_[7]!
  have hmod49 : ∀ mm : ℤ_[7], mod5To49 (PadicInt.toZModPow 5 (g mm)) = p0H2_49 (mod5To49 (PadicInt.toZModPow 5 mm)) := fun mm => by
    have ht_zero : ∀ (B : Disk11) (hB0 : B ≠ .P0) (a b : ℤ_[7]),
        mod5To49 (PadicInt.toZModPow 5 (h7LocQ7 (ptDiv0Q7 .P0 mm) ⟨tinyDiv [(B, a, b)], degDiv_tinyDiv _⟩)) = 0 := fun B hB0 a b => by
      have hsp : (⟨tinyDiv [(B, a, b)], degDiv_tinyDiv _⟩ : Stage2.Div0 ℚ_[7]) =
          ⟨tinyDiv [(B, a, 0)], degDiv_tinyDiv _⟩ - ⟨tinyDiv [(B, b, 0)], degDiv_tinyDiv _⟩ := by
        apply Subtype.ext; change tinyDiv _ = tinyDiv _ - tinyDiv _; simp only [tinyDiv, add_zero]; abel
      have hda := disjoint_ptDiv0Q7_tinyDiv1 .P0 B hB0 hB0 mm a
      have hdb := disjoint_ptDiv0Q7_tinyDiv1 .P0 B hB0 hB0 mm b
      rw [hsp, h7LocQ7_sub_right hda hdb, map_sub, map_sub,
        mod5To49_h7LocQ7_ptDiv0_tinyDiv1 .P0 B hB0 hB0 mm a,
        mod5To49_h7LocQ7_ptDiv0_tinyDiv1 .P0 B hB0 hB0 mm b]; ring
    dsimp only [g]
    simp only [map_sub, map_add, map_neg, map_mul, map_ofNat, Fin.sum_univ_three,
      ht_zero (t3P0_B3 0) (by decide), ht_zero (t3P0_B3 1) (by decide), ht_zero (t3P0_B3 2) (by decide),
      ht_zero (t2P0_B3 0) (by decide), ht_zero (t2P0_B3 1) (by decide), ht_zero (t2P0_B3 2) (by decide),
      toZModPow5_trueGlobalQ2_disk, mod5To49_globalQ2Disk5,
      mod5To49_log7_unit_div_N2 hpU_u hqU_u hpU_M2 hqU_M2,
      toZModPow5_h7LocQ7_ptDiv0_baseOffset, mod5To49_h7TinyBaseOffset5,
      toZModPow5_h7LocQ7_ptDiv0_WBasis, mod5To49_h7TinyW5,
      toZModPow5_h7LocQ7_ptDiv0_baseAlt .P0 .P1 (by decide) (by decide),
      toZModPow5_h7LocQ7_ptDiv0_baseAlt .P0 .P2 (by decide) (by decide),
      toZModPow5_h7LocQ7_ptDiv0_baseAlt .P0 .P3 (by decide) (by decide),
      toZModPow5_h7LocQ7_ptDiv0_baseAlt .P0 .P4 (by decide) (by decide),
      toZModPow5_h7LocQ7_ptDiv0_baseAlt .P0 .V0 (by decide) (by decide),
      toZModPow5_h7LocQ7_ptDiv0_baseAlt .P0 .V1 (by decide) (by decide),
      mod5To49_h7TinyBaseAlt5]
    unfold p0H2_49 p0Base49; ring
  have hg_m : g m = 0 := by
    have h7m_ne : ((7 * m : ℤ_[7]) : ℚ_[7]) ≠ 0 := PadicInt.coe_ne_zero.mpr (mul_ne_zero (by norm_num) hm)
    have hne_u : ∀ (p : PowerSeries ℤ_[7]), PadicInt.toZMod (PowerSeries.constantCoeff p) ≠ 0 →
        (evalPS (7 * m) (dvd_mul_right 7 m) p : ℚ_[7]) ≠ 0 := fun p hp h0 =>
      hp (by rw [← toZMod_evalPS (dvd_mul_right 7 m) p, PadicInt.coe_eq_zero.mp h0, map_zero])
    have hf2Q_ne : (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA2 (diskSpec .P0).xPS (diskSpec .P0).yPS (diskSpec .P0).zPS) : ℚ_[7]) ≠ 0 := by
      rw [h2Q_ev m, PadicInt.coe_mul, PadicInt.coe_pow]; exact mul_ne_zero (pow_ne_zero 2 h7m_ne) (hne_u q2Q hq2Q_u)
    have hf2P0_ne : (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA2 1 0 0) : ℚ_[7]) ≠ 0 := by
      rw [h2P0_ev m, PadicInt.coe_mul, PadicInt.coe_pow]; exact mul_ne_zero (pow_ne_zero 3 h7m_ne) (hne_u q2P0 hq2P0_u)
    have hf3Q_ne : (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA3 (diskSpec .P0).xPS (diskSpec .P0).yPS (diskSpec .P0).zPS) : ℚ_[7]) ≠ 0 := by
      rw [h3Q_ev m, PadicInt.coe_mul, PadicInt.coe_pow]; exact mul_ne_zero (pow_ne_zero 2 h7m_ne) (hne_u q3Q hq3Q_u)
    have hf3P0_ne : (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA3 1 0 0) : ℚ_[7]) ≠ 0 := by
      rw [h3P0_ev m, PadicInt.coe_mul, PadicInt.coe_pow]; exact mul_ne_zero (pow_ne_zero 4 h7m_ne) (hne_u q3P0 hq3P0_u)
    rcases hT2_all m hm T2_div hT2 hf2Q_ne hf2P0_ne with ⟨_, hd_T2, hv_T2⟩
    rcases hT3_all m hm T3_div hT3 hf3Q_ne hf3P0_ne with ⟨_, hd_T3, hv_T3⟩
    have hd_P1 := disjoint_ptDiv0Q7_baseAltQ7 .P0 .P1 (by decide) (by decide) m
    have hd_P2 := disjoint_ptDiv0Q7_baseAltQ7 .P0 .P2 (by decide) (by decide) m
    have hd_P4 := disjoint_ptDiv0Q7_baseAltQ7 .P0 .P4 (by decide) (by decide) m
    have hd_2P2 := Disjoint.mono_right (support_zsmul_subset (2 : ℤ) _) hd_P2
    have hd_2P4 := Disjoint.mono_right (support_zsmul_subset (2 : ℤ) _) hd_P4
    have hd_a := disjoint_support_sub hd_T3 hd_T2
    have hd_b := disjoint_support_sub hd_a hd_P1
    have hd_c := disjoint_support_add hd_b hd_2P2
    have h2' := h2
    unfold qcH2 at h2'
    rw [Eclean2Q7_eq, h7LocQ7_sub_right hd_c hd_2P4, h7LocQ7_add_right hd_b hd_2P2,
      h7LocQ7_sub_right hd_a hd_P1, h7LocQ7_sub_right hd_T3 hd_T2,
      h7LocQ7_zsmul_right 2 hd_P2, h7LocQ7_zsmul_right 2 hd_P4, hv_T3, hv_T2] at h2'
    -- Combine the 3 log7 terms into log7(pU / qU)!
    have hlog_comb :
        -log7 (((evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA3 (diskSpec .P0).xPS (diskSpec .P0).yPS (diskSpec .P0).zPS) : ℚ_[7]) /
          (((diskParam .P0 m).1 : ℚ_[7]) + (diskParam .P0 m).2.1 + (diskParam .P0 m).2.2) ^ 3) /
          (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA3 1 0 0) : ℚ_[7])) +
        log7 (((evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA2 (diskSpec .P0).xPS (diskSpec .P0).yPS (diskSpec .P0).zPS) : ℚ_[7]) /
          (((diskParam .P0 m).1 : ℚ_[7]) + (diskParam .P0 m).2.1 + (diskParam .P0 m).2.2) ^ 3) /
          (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA2 1 0 0) : ℚ_[7])) +
        log7 (qcPsi2Q7 .P0 m) =
        log7 ((evalPS (7 * m) (dvd_mul_right 7 m) pU : ℚ_[7]) / (evalPS (7 * m) (dvd_mul_right 7 m) qU : ℚ_[7])) := by
      have hl1_ne : (((diskParam .P0 m).1 : ℚ_[7]) + (diskParam .P0 m).2.1 + (diskParam .P0 m).2.2) ≠ 0 := diskParam_L1_Q7_ne_occ .P0 m
      have hp2N : ((qcPsi2Num (diskParam .P0 m).1 (diskParam .P0 m).2.1 (diskParam .P0 m).2.2 : ℤ_[7]) : ℚ_[7]) =
          -((evalPS (7 * m) (dvd_mul_right 7 m) (qcG5Prim (diskSpec .P0).xPS (diskSpec .P0).yPS (diskSpec .P0).zPS) : ℚ_[7]) *
            (evalPS (7 * m) (dvd_mul_right 7 m) xmyzPS : ℚ_[7])) := by
        have h : qcPsi2Num (diskParam .P0 m).1 (diskParam .P0 m).2.1 (diskParam .P0 m).2.2 =
            -(evalPS (7 * m) (dvd_mul_right 7 m) (qcG5Prim (diskSpec .P0).xPS (diskSpec .P0).yPS (diskSpec .P0).zPS) *
              evalPS (7 * m) (dvd_mul_right 7 m) xmyzPS) := by
          simp only [qcPsi2Num, qcG5Prim, xmyzPS, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]; rfl
        rw [h, PadicInt.coe_neg, PadicInt.coe_mul]
      have hp2D : ((qcPsi2Den (diskParam .P0 m).1 (diskParam .P0 m).2.1 (diskParam .P0 m).2.2 : ℤ_[7]) : ℚ_[7]) =
          (evalPS (7 * m) (dvd_mul_right 7 m) f4PS : ℚ_[7]) *
          (evalPS (7 * m) (dvd_mul_right 7 m) xmzPS : ℚ_[7]) *
          (evalPS (7 * m) (dvd_mul_right 7 m) (diskSpec .P0).zPS : ℚ_[7]) := by
        have h : qcPsi2Den (diskParam .P0 m).1 (diskParam .P0 m).2.1 (diskParam .P0 m).2.2 =
            evalPS (7 * m) (dvd_mul_right 7 m) f4PS * evalPS (7 * m) (dvd_mul_right 7 m) xmzPS *
            evalPS (7 * m) (dvd_mul_right 7 m) (diskSpec .P0).zPS := by
          simp only [qcPsi2Den, f4PS, qcF4Prim, xmzPS, map_add, map_sub, map_mul, map_pow, map_ofNat]; rfl
        rw [h, PadicInt.coe_mul, PadicInt.coe_mul]
      have hf4_ne : (evalPS (7 * m) (dvd_mul_right 7 m) f4PS : ℚ_[7]) ≠ 0 :=
        hne_u f4PS (by rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]; change mod5To7 (toModSer5 f4PS).c0 ≠ 0; rw [hf4_5]; decide)
      have hxmz_ne : (evalPS (7 * m) (dvd_mul_right 7 m) xmzPS : ℚ_[7]) ≠ 0 :=
        hne_u xmzPS (by rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]; change mod5To7 (toModSer5 xmzPS).c0 ≠ 0; rw [hxmz_5]; decide)
      have hxmyz_ne : (evalPS (7 * m) (dvd_mul_right 7 m) xmyzPS : ℚ_[7]) ≠ 0 :=
        hne_u xmyzPS (by rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]; change mod5To7 (toModSer5 xmyzPS).c0 ≠ 0; rw [hxmyz_5]; decide)
      have hg5_ne : (evalPS (7 * m) (dvd_mul_right 7 m) (qcG5Prim (diskSpec .P0).xPS (diskSpec .P0).yPS (diskSpec .P0).zPS) : ℚ_[7]) ≠ 0 := by
        rw [hg5_ev m, PadicInt.coe_mul, PadicInt.coe_pow]; exact mul_ne_zero (pow_ne_zero 1 h7m_ne) (hne_u qG5 hqG5_u)
      have hz_ne : (evalPS (7 * m) (dvd_mul_right 7 m) (diskSpec .P0).zPS : ℚ_[7]) ≠ 0 := by
        rw [hz_ev m, PadicInt.coe_mul, PadicInt.coe_pow]; exact mul_ne_zero (pow_ne_zero 2 h7m_ne) (hne_u qZ hqZ_u)
      have h3_ne : ((evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA3 (diskSpec .P0).xPS (diskSpec .P0).yPS (diskSpec .P0).zPS) : ℚ_[7]) /
          (((diskParam .P0 m).1 : ℚ_[7]) + (diskParam .P0 m).2.1 + (diskParam .P0 m).2.2) ^ 3) /
          (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA3 1 0 0) : ℚ_[7]) ≠ 0 :=
        div_ne_zero (div_ne_zero hf3Q_ne (pow_ne_zero 3 hl1_ne)) hf3P0_ne
      have h2_ne : ((evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA2 (diskSpec .P0).xPS (diskSpec .P0).yPS (diskSpec .P0).zPS) : ℚ_[7]) /
          (((diskParam .P0 m).1 : ℚ_[7]) + (diskParam .P0 m).2.1 + (diskParam .P0 m).2.2) ^ 3) /
          (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA2 1 0 0) : ℚ_[7]) ≠ 0 :=
        div_ne_zero (div_ne_zero hf2Q_ne (pow_ne_zero 3 hl1_ne)) hf2P0_ne
      have hp_ne : qcPsi2Q7 .P0 m ≠ 0 := by
        unfold qcPsi2Q7; dsimp only; rw [hp2N, hp2D]; exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hg5_ne hxmyz_ne)) (mul_ne_zero (mul_ne_zero hf4_ne hxmz_ne) hz_ne)
      rw [← log7_inv, ← log7_mul (inv_ne_zero h3_ne) h2_ne, ← log7_mul (mul_ne_zero (inv_ne_zero h3_ne) h2_ne) hp_ne]
      congr 1; unfold qcPsi2Q7; dsimp only
      rw [hp2N, hp2D, h3Q_ev m, h3P0_ev m, h2Q_ev m, h2P0_ev m, hg5_ev m, hz_ev m]
      simp only [pU, qU, map_neg, map_mul, PadicInt.coe_neg, PadicInt.coe_mul, PadicInt.coe_pow]
      have hq3Q_ne := hne_u q3Q hq3Q_u; have hq2P0_ne := hne_u q2P0 hq2P0_u
      have hq3P0_ne := hne_u q3P0 hq3P0_u; have hq2Q_ne := hne_u q2Q hq2Q_u
      have hqG5_ne := hne_u qG5 hqG5_u; have hqZ_ne := hne_u qZ hqZ_u
      exact (by
        intro s l q3q q2p0 q3p0 q2q qg5 qz f4 xmz xmyz hs hl h1 h2 h3 h4 h5 h6 h7 h8 h9
        field_simp
        : ∀ s l q3q q2p0 q3p0 q2q qg5 qz f4 xmz xmyz : ℚ_[7],
          s ≠ 0 → l ≠ 0 → q3q ≠ 0 → q2p0 ≠ 0 → q3p0 ≠ 0 → q2q ≠ 0 → qg5 ≠ 0 → qz ≠ 0 →
          f4 ≠ 0 → xmz ≠ 0 → xmyz ≠ 0 →
          ((s ^ 2 * q3q / l ^ 3 / (s ^ 4 * q3p0))⁻¹ * (s ^ 2 * q2q / l ^ 3 / (s ^ 3 * q2p0))) *
            (-(s ^ 1 * qg5 * xmyz) / (f4 * xmz * (s ^ 2 * qz))) =
          -(q3p0 * q2q * qg5 * xmyz) / (q3q * q2p0 * f4 * xmz * qz))
        _ _ _ _ _ _ _ _ _ _ _ h7m_ne hl1_ne hq3Q_ne hq2P0_ne hq3P0_ne hq2Q_ne hqG5_ne hqZ_ne hf4_ne hxmz_ne hxmyz_ne
    -- Split tinyDiv [(B, mB, 0)] = tinyDiv [(B, mB, m0)] + tinyDiv [(B, m0, 0)]
    have hsp_t : ∀ (B : Disk11) (hB0 : B ≠ .P0) (a b : ℤ_[7]),
        h7LocQ7 (ptDiv0Q7 .P0 m) ⟨tinyDiv [(B, a, 0)], degDiv_tinyDiv _⟩ =
        h7LocQ7 (ptDiv0Q7 .P0 m) ⟨tinyDiv [(B, a, b)], degDiv_tinyDiv _⟩ +
        h7LocQ7 (ptDiv0Q7 .P0 m) ⟨tinyDiv [(B, b, 0)], degDiv_tinyDiv _⟩ := fun B hB0 a b => by
      have h := h7LocQ7_ptDiv0_tiny_split_m0 .P0 B hB0 hB0 m a b
      have hp0z : baseDiv0Q7 .P0 = 0 := by
        apply Subtype.ext
        have hp0 : Stage2.ptPlace (diskParamPt .P0 0) = Stage2.Place.inf .P0 := ptPlace_diskParamPt_inf .P0
        change Finsupp.single (Stage2.ptPlace (diskParamPt .P0 0)) 1 - Finsupp.single (Stage2.Place.inf .P0) 1 = 0
        rw [hp0, sub_self]
      rw [hp0z, h7LocQ7_zero_left, add_zero, ← hptP0 m] at h; exact h
    dsimp only [g, mB2, mB3, fA2, fA3] at h2' ⊢
    simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      rlineWDiv_three, show rlineWDiv 0 = 0 from rfl, h7LocQ7_zero_right, add_zero, zero_add,
      Fin.sum_univ_three, Nat.cast_add, Nat.cast_one, Int.cast_one, one_mul] at h2' ⊢
    rw [hsp_t (t3P0_B3 0) (by decide) _ (m0_3 0), hsp_t (t3P0_B3 1) (by decide) _ (m0_3 1),
      hsp_t (t3P0_B3 2) (by decide) _ (m0_3 2), hsp_t (t2P0_B3 0) (by decide) _ (m0_2 0),
      hsp_t (t2P0_B3 1) (by decide) _ (m0_2 1), hsp_t (t2P0_B3 2) (by decide) _ (m0_2 2)] at h2'
    rw [show baseAltQ7 (t3P0_B3 0) = baseAltQ7 .P1 from rfl, show baseAltQ7 (t3P0_B3 1) = baseAltQ7 .V0 from rfl,
      show baseAltQ7 (t3P0_B3 2) = baseAltQ7 .V1 from rfl, show baseAltQ7 (t2P0_B3 0) = baseAltQ7 .P1 from rfl,
      show baseAltQ7 (t2P0_B3 1) = baseAltQ7 .P2 from rfl, show baseAltQ7 (t2P0_B3 2) = baseAltQ7 .P4 from rfl] at h2'
    linear_combination h2' - hlog_comb
  have hgdiff : PadicInt.toZModPow 2 (g 1) - PadicInt.toZModPow 2 (g (-1)) = 7 * (2 * (5 : ZMod (7 ^ 2))) := by
    rw [← mod5To49_toZModPow5 (g 1), ← mod5To49_toZModPow5 (g (-1)), hmod49 1, hmod49 (-1)]
    have h1 : mod5To49 (PadicInt.toZModPow 5 (1 : ℤ_[7])) = 1 := by rw [map_one, map_one]
    have hm1 : mod5To49 (PadicInt.toZModPow 5 (-1 : ℤ_[7])) = -1 := by rw [map_neg, map_one, map_neg, map_one]
    rw [h1, hm1]; exact p0_g1_mod49
  exact occupied_elim_direct_mod49 g g g S hc0 (fun _ _ h => h.1) p0H2_49 p0H2_49
    (fun mm _ h0 => by rw [← hmod49 mm, h0, map_zero, map_zero])
    (fun mm _ h0 => by rw [← hmod49 mm, h0, map_zero, map_zero])
    (fun y h => p0_uniq_mod49 y h.1) 5 (by decide) hgdiff m hm ⟨hg_m, hg_m⟩

end BdmtvSplitCartan13.Stage4

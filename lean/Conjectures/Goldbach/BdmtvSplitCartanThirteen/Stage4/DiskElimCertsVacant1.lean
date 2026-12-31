import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DiskElimCertShared

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 4 Disk Elimination — Vacant Residue Disks `V0` and `V1`

Zero-coupling elimination theorems (ZERO imports from `AwayInter*`):
- `disk_V0_elim`: direct `T₂` 3-split + direct `tanRes` 2-split + `T₃` moving cubic (`mod 49`).
- `disk_V1_elim`: direct `T₂` 3-split + degree-1 secant line cancelling `qcF4Prim` identically +
  `T₃` moving cubic (`mod 343`).
-/

namespace BdmtvSplitCartan13.Stage4

open Filter Topology Stage2
open scoped Matrix Polynomial


private def modSer5To7 : ModSer5 →+* ZMod 7 where
  toFun s := mod5To7 s.c0
  map_one' := rfl
  map_mul' a b := by change mod5To7 (a.c0 * b.c0) = _; rw [map_mul]
  map_zero' := rfl
  map_add' a b := by change mod5To7 (a.c0 + b.c0) = _; rw [map_add]

private lemma mod5To7_det_ne_zero_of_inv {d : ℕ} (M : Matrix (Fin d) (Fin d) ModSer5)
    (inv7 : Matrix (Fin d) (Fin d) (ZMod 7))
    (h : ∀ i j, ∑ k : Fin d, mod5To7 (M i k).c0 * inv7 k j = (1 : Matrix (Fin d) (Fin d) (ZMod 7)) i j) :
    mod5To7 M.det.c0 ≠ 0 := by
  have hm : (M.map modSer5To7) * inv7 = 1 := by ext i j; exact h i j
  have hd : (M.map modSer5To7).det * inv7.det = 1 := by rw [← Matrix.det_mul, hm, Matrix.det_one]
  intro h0
  have heq : (M.map modSer5To7).det = mod5To7 M.det.c0 := (RingHom.map_det modSer5To7 M).symm
  rw [heq, h0, zero_mul] at hd
  exact zero_ne_one hd

private lemma disjoint_support_sub {A B C : Stage2.Div ℚ_[7]}
    (hB : Disjoint A.support B.support) (hC : Disjoint A.support C.support) :
    Disjoint A.support (B - C).support := by
  classical exact Disjoint.mono_right Finsupp.support_sub (Finset.disjoint_union_right.mpr ⟨hB, hC⟩)

private lemma disjoint_support_add {A B C : Stage2.Div ℚ_[7]}
    (hB : Disjoint A.support B.support) (hC : Disjoint A.support C.support) :
    Disjoint A.support (B + C).support := by
  classical exact Disjoint.mono_right Finsupp.support_add (Finset.disjoint_union_right.mpr ⟨hB, hC⟩)

private lemma rlineWDiv_two : rlineWDiv 2 = WBasisQ7 1 := rfl
private lemma rlineWDiv_three : rlineWDiv 3 = WBasisQ7 2 := rfl

private lemma evalV3_quot_eq_of_mon {d : ℕ} (p xQ yQ zQ : Fin d → ModSer5)
    (e : Stage2.V 3 ModSer5) (mon : Stage2.ReducedMon 3 → Fin d → ModSer5)
    (hmon : ∀ m i, quotMul p (quotMul p (quotPow p xQ m.1.1) (quotPow p yQ m.1.2.1))
      (quotPow p zQ m.1.2.2) i = mon m i) (i : Fin d) :
    evalV3_quot p e xQ yQ zQ i = ∑ m : Stage2.ReducedMon 3, e m * mon m i :=
  Finset.sum_congr rfl fun m _ => by rw [hmon m i]

/-! ## Section 1: Vacant Disk `V0` (`H₁` and `H₂` mod `49`) -/

/-! ### Moving Cubic `t3V0` (`T3` on `V0`, `lam = 0`, `rlines = [2]`, `fix = [('P3', 2)]`, `B3 = ['P1', 'P5', 'V3']`) -/
private def t3V0_e0 : Stage2.V 3 ℤ := mkV3 (-2) 1 0 1 (-3) 2 0 0 0 0
private def t3V0_b : Fin 4 → Stage2.V 3 ℤ := ![
  mkV3 (-2) 2 2 (-3) (-3) 0 1 0 0 0,
  mkV3 (-2) 2 2 (-2) (-3) 0 0 1 0 0,
  mkV3 (-2) 1 2 (-1) (-3) 0 0 0 1 0,
  mkV3 (-4) 1 2 (-1) (-5) 0 0 0 0 2]
private def t3V0_invD5 : ModSer5 := ⟨13540, 8581, 15223, 14938, 1318⟩
private def t3V0_g5 : Fin 15 → ModSer5 := ![⟨1, 0, 0, 0, 0⟩, ⟨3122, 11726, 6784, 840, 2560⟩, ⟨11769, 16748, 6040, 2275, 14720⟩, ⟨10315, 16601, 12333, 3834, 13574⟩, ⟨8549, 5993, 12926, 3352, 11271⟩, ⟨11124, 5825, 3203, 15679, 8171⟩, ⟨14502, 10873, 4850, 16239, 3174⟩, ⟨15096, 13114, 3484, 16669, 12486⟩, ⟨4420, 6842, 15485, 5289, 8008⟩, ⟨6993, 2928, 58, 8937, 5728⟩, ⟨15257, 1607, 2276, 3896, 736⟩, ⟨12357, 13113, 8273, 15481, 10885⟩, ⟨16766, 11980, 1135, 2176, 92⟩, ⟨1531, 8258, 9981, 5058, 2749⟩, ⟨4815, 6000, 2232, 156, 16133⟩]
private def t3V0_pw5 : Fin 4 → ModSer5 := ![⟨4815, 6000, 2232, 156, 16133⟩, ⟨41, 4827, 15672, 14631, 16715⟩, ⟨6993, 2928, 58, 8937, 5728⟩, ⟨5683, 10982, 13604, 1128, 8636⟩]
private def t3V0_qv5 : Fin 4 → ModSer5 := ![⟨15276, 8549, 6826, 11749, 14058⟩, ⟨15257, 1607, 2276, 3896, 736⟩, ⟨2305, 5934, 11957, 568, 13633⟩, ⟨3122, 11726, 6784, 840, 2560⟩]
private def t3V0_invDisc5 : ModSer5 := ⟨2102, 7812, 12147, 15538, 9231⟩
private def t3V0_va5 : Fin 4 → ModSer5 := ![⟨15392, 16699, 1690, 218, 14941⟩, ⟨7191, 9955, 12785, 13361, 9572⟩, ⟨14158, 8888, 9833, 2918, 13616⟩, ⟨13884, 7032, 5769, 3754, 11362⟩]
private def t3V0_M5 : Matrix (Fin 4) (Fin 4) ModSer5 := ![![⟨97, 16798, 5334, 11700, 15775⟩, ⟨97, 16798, 5334, 11700, 15775⟩, ⟨7880, 15233, 6323, 16172, 10829⟩, ⟨9616, 201, 14431, 1587, 14474⟩], ![⟨8985, 880, 4638, 11175, 7320⟩, ⟨8985, 880, 4638, 11175, 7320⟩, ⟨10390, 9549, 12424, 15063, 5247⟩, ⟨11224, 8552, 429, 2139, 4305⟩], ![⟨9716, 16653, 6865, 1318, 8211⟩, ⟨9717, 16653, 6865, 1318, 8211⟩, ⟨8477, 11542, 13422, 11819, 7284⟩, ⟨5680, 186, 327, 2506, 15845⟩], ![⟨3541, 5690, 8575, 14276, 5599⟩, ⟨3539, 5690, 8575, 14276, 5599⟩, ⟨4369, 15458, 15975, 3245, 12492⟩, ⟨3103, 14778, 4540, 2475, 10740⟩]]
private def t3V0_invM7 : Matrix (Fin 4) (Fin 4) (ZMod 7) := ![![1, 3, 5, 3], ![1, 4, 3, 1], ![0, 6, 6, 3], ![2, 1, 4, 2]]
private def t3V0_rhs5 : Fin 4 → ModSer5 := ![⟨11168, 7159, 2622, 12427, 15142⟩, ⟨2926, 2679, 3527, 13695, 8823⟩, ⟨14199, 15954, 16003, 4550, 3180⟩, ⟨827, 11833, 8351, 11036, 4289⟩]
private def t3V0_beta5 : Fin 4 → ModSer5 := ![⟨8764, 13751, 15781, 2183, 12021⟩, ⟨16470, 11237, 15050, 2472, 13009⟩, ⟨4907, 13149, 14913, 5929, 6880⟩, ⟨6922, 8373, 1891, 2675, 11648⟩]
private def t3V0_fA5 : Stage2.V 3 ModSer5 := mkV3 ⟨12870, 7883, 1790, 1746, 7237⟩ ⟨11877, 4270, 11238, 1107, 1360⟩ ⟨6898, 8985, 11235, 9711, 3081⟩ ⟨12975, 15593, 6595, 13517, 3426⟩ ⟨9420, 11794, 4576, 5294, 14100⟩ ⟨2, 0, 0, 0, 0⟩ ⟨8764, 13751, 15781, 2183, 12021⟩ ⟨16470, 11237, 15050, 2472, 13009⟩ ⟨4907, 13149, 14913, 5929, 6880⟩ ⟨13844, 16746, 3782, 5350, 6489⟩
private def t3V0_fQ5 : ModSer5 := ⟨3369, 10707, 9777, 11178, 7084⟩
private def t3V0_fP05 : ModSer5 := ⟨12870, 7883, 1790, 1746, 7237⟩
private def t3V0_B3 : Fin 3 → Disk11 := ![.P1, .P5, .V3]
private def t3V0_m4 : Fin 3 → ℕ := ![335, 1707, 1370]
private def t3V0_s5 : Fin 3 → ModSer5 := ![⟨0, 4273, 6658, 5836, 6189⟩, ⟨0, 1235, 8009, 11653, 12191⟩, ⟨0, 8087, 2630, 3716, 11321⟩]
private def t3V0_mon (m : Stage2.ReducedMon 3) : Fin 4 → ModSer5 :=
  match m.1.1, m.1.2.1, m.1.2.2 with
  | 3, 0, 0 => ![⟨15910, 12269, 4649, 9149, 5939⟩, ⟨14128, 661, 514, 15577, 8937⟩, ⟨15162, 1126, 925, 3275, 3965⟩, ⟨13561, 10667, 7944, 4783, 9699⟩]
  | 2, 1, 0 => ![⟨9027, 15513, 12981, 12834, 11464⟩, ⟨11870, 8248, 13338, 9468, 4869⟩, ⟨9153, 16709, 2449, 10934, 13346⟩, ⟨11232, 3385, 13512, 16439, 15629⟩]
  | 2, 0, 1 => ![⟨19, 917, 15642, 9106, 6663⟩, ⟨12989, 14178, 10742, 3497, 16303⟩, ⟨15123, 10545, 12479, 14632, 12283⟩, ⟨15699, 12119, 11875, 7236, 13143⟩]
  | 1, 2, 0 => ![⟨11158, 4552, 4036, 15451, 5929⟩, ⟨16769, 11999, 1692, 5774, 3374⟩, ⟨15490, 11610, 10589, 8300, 2490⟩, ⟨15292, 13202, 10190, 5178, 2357⟩]
  | 1, 1, 1 => ![⟨6643, 15032, 15771, 381, 13745⟩, ⟨4197, 7820, 1268, 11169, 7945⟩, ⟨15359, 5860, 13265, 519, 14818⟩, ⟨3646, 4933, 9785, 2658, 8492⟩]
  | 1, 0, 2 => ![⟨10198, 4398, 1679, 14575, 10289⟩, ⟨4641, 928, 1541, 1055, 3918⟩, ⟨10376, 12990, 6302, 565, 16684⟩, ⟨13758, 12260, 6595, 847, 2896⟩]
  | 0, 3, 0 => ![⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0⟩]
  | 0, 2, 1 => ![⟨5649, 12255, 12771, 1356, 10878⟩, ⟨38, 4808, 15115, 11033, 13433⟩, ⟨1318, 5197, 6218, 8507, 14317⟩, ⟨1514, 3605, 6617, 11629, 14450⟩]
  | 0, 1, 2 => ![⟨11301, 4844, 5898, 3211, 11467⟩, ⟨13351, 9726, 933, 1808, 12855⟩, ⟨10548, 5185, 4635, 4835, 7439⟩, ⟨15091, 3556, 532, 11859, 1001⟩]
  | 0, 0, 3 => ![⟨3861, 5400, 10616, 3843, 10433⟩, ⟨207, 4442, 13058, 4381, 14435⟩, ⟨9186, 12304, 9960, 1555, 9976⟩, ⟨15716, 231, 3874, 4582, 9412⟩]
  | _, _, _ => 0
private lemma t3V0_hmon_0 (m : Stage2.ReducedMon 3) :
    let xQ5 : Fin 4 → ModSer5 := quotOne - quotW + ((0 - 1 : ℤ) : ModSer5) • t3V0_va5
    let yQ5 : Fin 4 → ModSer5 := quotW - ((0 : ℤ) : ModSer5) • t3V0_va5
    quotMul t3V0_pw5 (quotMul t3V0_pw5 (quotPow t3V0_pw5 xQ5 m.1.1) (quotPow t3V0_pw5 yQ5 m.1.2.1))
      (quotPow t3V0_pw5 t3V0_va5 m.1.2.2) 0 = t3V0_mon m 0 := by
  dsimp only; revert m; decide +kernel
private lemma t3V0_hmon_1 (m : Stage2.ReducedMon 3) :
    let xQ5 : Fin 4 → ModSer5 := quotOne - quotW + ((0 - 1 : ℤ) : ModSer5) • t3V0_va5
    let yQ5 : Fin 4 → ModSer5 := quotW - ((0 : ℤ) : ModSer5) • t3V0_va5
    quotMul t3V0_pw5 (quotMul t3V0_pw5 (quotPow t3V0_pw5 xQ5 m.1.1) (quotPow t3V0_pw5 yQ5 m.1.2.1))
      (quotPow t3V0_pw5 t3V0_va5 m.1.2.2) 1 = t3V0_mon m 1 := by
  dsimp only; revert m; decide +kernel
private lemma t3V0_hmon_2 (m : Stage2.ReducedMon 3) :
    let xQ5 : Fin 4 → ModSer5 := quotOne - quotW + ((0 - 1 : ℤ) : ModSer5) • t3V0_va5
    let yQ5 : Fin 4 → ModSer5 := quotW - ((0 : ℤ) : ModSer5) • t3V0_va5
    quotMul t3V0_pw5 (quotMul t3V0_pw5 (quotPow t3V0_pw5 xQ5 m.1.1) (quotPow t3V0_pw5 yQ5 m.1.2.1))
      (quotPow t3V0_pw5 t3V0_va5 m.1.2.2) 2 = t3V0_mon m 2 := by
  dsimp only; revert m; decide +kernel
private lemma t3V0_hmon_3 (m : Stage2.ReducedMon 3) :
    let xQ5 : Fin 4 → ModSer5 := quotOne - quotW + ((0 - 1 : ℤ) : ModSer5) • t3V0_va5
    let yQ5 : Fin 4 → ModSer5 := quotW - ((0 : ℤ) : ModSer5) • t3V0_va5
    quotMul t3V0_pw5 (quotMul t3V0_pw5 (quotPow t3V0_pw5 xQ5 m.1.1) (quotPow t3V0_pw5 yQ5 m.1.2.1))
      (quotPow t3V0_pw5 t3V0_va5 m.1.2.2) 3 = t3V0_mon m 3 := by
  dsimp only; revert m; decide +kernel
private lemma t3V0_hmon (m : Stage2.ReducedMon 3) (i : Fin 4) :
    let xQ5 : Fin 4 → ModSer5 := quotOne - quotW + ((0 - 1 : ℤ) : ModSer5) • t3V0_va5
    let yQ5 : Fin 4 → ModSer5 := quotW - ((0 : ℤ) : ModSer5) • t3V0_va5
    quotMul t3V0_pw5 (quotMul t3V0_pw5 (quotPow t3V0_pw5 xQ5 m.1.1) (quotPow t3V0_pw5 yQ5 m.1.2.1))
      (quotPow t3V0_pw5 t3V0_va5 m.1.2.2) i = t3V0_mon m i := by
  fin_cases i
  · exact t3V0_hmon_0 m
  · exact t3V0_hmon_1 m
  · exact t3V0_hmon_2 m
  · exact t3V0_hmon_3 m
private lemma t3V0_he0_R : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t3V0_e0) ∈
    Stage2.homSpace 3 (([2].map (RLineF ℚ_[7])).sum + ([(.P3, 2)].map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum) :=
  mem_homSpace_vac [2] (by decide) [(.P3, 2)] (by decide) t3V0_e0 (fun l hl => by rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 2 t3V0_e0 1 (by decide) (mkV3 0 0 (-2) 0 (-1) 2 0 0 0 0) (by decide +kernel)) (fun bk hbk hfQ => by rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_P3_k 2 (by omega) t3V0_e0 hfQ (fun _ => by decide) (fun _ => by decide) (fun h => absurd h (by omega)))
private lemma t3V0_hb_R (s : Fin 4) : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t3V0_b s)) ∈
    Stage2.homSpace 3 (([2].map (RLineF ℚ_[7])).sum + ([(.P3, 2)].map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum) := by
  fin_cases s
  · exact mem_homSpace_vac [2] (by decide) [(.P3, 2)] (by decide) (t3V0_b 0) (fun l hl => by rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 2 (t3V0_b 0) 1 (by decide) (mkV3 0 0 (-1) (-1) 1 0 0 (-1) (-2) 1) (by decide +kernel)) (fun bk hbk hfQ => by rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_P3_k 2 (by omega) (t3V0_b 0) hfQ (fun _ => by decide) (fun _ => by decide) (fun h => absurd h (by omega)))
  · exact mem_homSpace_vac [2] (by decide) [(.P3, 2)] (by decide) (t3V0_b 1) (fun l hl => by rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 2 (t3V0_b 1) 1 (by decide) (mkV3 0 0 (-1) (-1) 1 0 0 0 (-2) 1) (by decide +kernel)) (fun bk hbk hfQ => by rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_P3_k 2 (by omega) (t3V0_b 1) hfQ (fun _ => by decide) (fun _ => by decide) (fun h => absurd h (by omega)))
  · exact mem_homSpace_vac [2] (by decide) [(.P3, 2)] (by decide) (t3V0_b 2) (fun l hl => by rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 2 (t3V0_b 2) 1 (by decide) (mkV3 0 0 (-1) (-1) 0 0 0 0 (-1) 1) (by decide +kernel)) (fun bk hbk hfQ => by rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_P3_k 2 (by omega) (t3V0_b 2) hfQ (fun _ => by decide) (fun _ => by decide) (fun h => absurd h (by omega)))
  · exact mem_homSpace_vac [2] (by decide) [(.P3, 2)] (by decide) (t3V0_b 3) (fun l hl => by rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 2 (t3V0_b 3) 1 (by decide) (mkV3 0 0 (-2) (-2) (-1) (-2) 0 0 (-2) 4) (by decide +kernel)) (fun bk hbk hfQ => by rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_P3_k 2 (by omega) (t3V0_b 3) hfQ (fun _ => by decide) (fun _ => by decide) (fun h => absurd h (by omega)))
private theorem t3V0_decomp (m : ℤ_[7]) (E : Stage2.Div ℚ_[7])
    (hE : IsChowWDiv 4 E (qcT3DenW (diskParam .V0 m).1 (diskParam .V0 m).2.1 (diskParam .V0 m).2.2)
      (fun a b c => qcT3ChowW a b c (diskParam .V0 m).1 (diskParam .V0 m).2.1 (diskParam .V0 m).2.2)) :
    ∃ (fQm fP0m : ℤ_[7]) (mB : Fin 3 → ℤ_[7]),
      PadicInt.toZMod fQm ≠ 0 ∧ PadicInt.toZMod fP0m ≠ 0 ∧
      PadicInt.toZModPow 5 fQm = evalModSer5AtSevenMul t3V0_fQ5 (PadicInt.toZModPow 5 m) ∧
      PadicInt.toZModPow 5 fP0m = evalModSer5AtSevenMul t3V0_fP05 (PadicInt.toZModPow 5 m) ∧
      (∀ j : Fin 3, mod5To4 (PadicInt.toZModPow 5 (mB j)) = mod5To4 (henselM5 (t3V0_m4 j) (t3V0_s5 j) (PadicInt.toZModPow 5 m))) ∧
      Disjoint (ptDiv0Q7 .V0 m).1.support (subD0Q7 4 E hE.deg).1.support ∧
      h7LocQ7 (ptDiv0Q7 .V0 m) (subD0Q7 4 E hE.deg) =
        log7 (((fQm : ℚ_[7]) / (((diskParam .V0 m).1 : ℚ_[7]) + (diskParam .V0 m).2.1 + (diskParam .V0 m).2.2) ^ 3) / (fP0m : ℚ_[7])) +
        (([2].length : ℤ) - 3) * h7LocQ7 (ptDiv0Q7 .V0 m) baseOffsetQ7 +
        ([2].map (fun l => h7LocQ7 (ptDiv0Q7 .V0 m) (rlineWDiv l))).sum -
        ([(.P3, 2)].map (fun (bk : Disk11 × ℤ) => (bk.2 : ℤ_[7]) * h7LocQ7 (ptDiv0Q7 .V0 m) (baseAltQ7 bk.1))).sum -
        ∑ j : Fin 3, (h7LocQ7 (ptDiv0Q7 .V0 m) (baseAltQ7 (t3V0_B3 j)) +
          h7LocQ7 (ptDiv0Q7 .V0 m) ⟨tinyDiv [(t3V0_B3 j, mB j, 0)], degDiv_tinyDiv _⟩) := by
  rcases toModSer5_t3PwQv .V0 0 t3V0_g5 t3V0_invD5 (by decide +kernel) (by intro k; fin_cases k <;> decide +kernel) t3V0_pw5 t3V0_qv5 (by intro i; fin_cases i <;> decide +kernel) (by intro i; fin_cases i <;> decide +kernel) with ⟨hPw, hQv⟩
  have hpoly : ∃ chowP : Polynomial (Polynomial ℚ_[7]), ∀ t c : ℚ_[7],
      qcT3ChowW (-t) 1 c (diskParam .V0 m).1 (diskParam .V0 m).2.1 (diskParam .V0 m).2.2 = (chowP.eval (Polynomial.C c)).eval t :=
    let ⟨P, hP, _, _⟩ := t3_chow_poly_spec .V0 0 m; ⟨P, hP⟩
  refine moving_chow_cubic_cert (by omega) (by omega) .V0 0 (t3PwPS .V0 0) (t3QvPS .V0 0) t3V0_pw5 t3V0_qv5 t3V0_invDisc5 t3V0_va5
    hPw hQv (by decide +kernel) (by intro i; fin_cases i <;> decide +kernel) [2] [(.P3, 2)] t3V0_B3 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) t3V0_e0 t3V0_b t3V0_he0_R t3V0_hb_R
    t3V0_M5 t3V0_rhs5 t3V0_beta5 t3V0_fA5
    (by dsimp only; intro i j; rw [evalV3_quot_eq_of_mon _ _ _ _ _ t3V0_mon t3V0_hmon]; fin_cases i <;> fin_cases j <;> decide +kernel)
    (by dsimp only; intro i; rw [evalV3_quot_eq_of_mon _ _ _ _ _ t3V0_mon t3V0_hmon]; fin_cases i <;> decide +kernel)
    (mod5To7_det_ne_zero_of_inv t3V0_M5 t3V0_invM7 (by intro i j; fin_cases i <;> fin_cases j <;> decide +kernel)) (by funext i; fin_cases i <;> decide +kernel) (by intro e; revert e; decide +kernel) t3V0_fQ5 t3V0_fP05
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) t3V0_m4 t3V0_s5
    (by decide) (by intro j; fin_cases j <;> decide +kernel) (by intro j; fin_cases j <;> decide +kernel)
    (by intro j; fin_cases j <;> decide +kernel) (by intro j; fin_cases j <;> decide +kernel)
    (fun j m' => notMem_R_eff_pt [2] [(.P3, 2)] (t3V0_B3 j) m' (by fin_cases j <;> decide))
    m E _ _ hE (t3_chow_poly_spec .V0 0 m) ?_ ?_
  · refine disjoint_R_eff_E [2] [(.P3, 2)] E ?_ ?_
    · intro l hl; rcases List.mem_singleton.mp hl with rfl
      have h2ne : (2 : ℚ_[7]) ≠ 0 := by norm_num
      have hcw : qcT3ChowW (-((2 : ℚ_[7])⁻¹)) 1 0 (diskParam .V0 m).1 (diskParam .V0 m).2.1 (diskParam .V0 m).2.2 ≠ 0 := by
        intro h0; apply t3ChowW_ne_zero_of_mod7 .V0 m 1 (-2) 0 (by decide +kernel)
        have hs : qcT3ChowW (1 : ℚ_[7]) (-2) 0 (diskParam .V0 m).1 (diskParam .V0 m).2.1 (diskParam .V0 m).2.2 =
            (-2 : ℚ_[7]) ^ 4 * qcT3ChowW (-((2 : ℚ_[7])⁻¹)) 1 0 (diskParam .V0 m).1 (diskParam .V0 m).2.1 (diskParam .V0 m).2.2 := by
          unfold qcT3ChowW; field_simp [h2ne]; ring
        rw [show ((1 : ℤ) : ℚ_[7]) = 1 by norm_num, show ((-2 : ℤ) : ℚ_[7]) = -2 by norm_num, show ((0 : ℤ) : ℚ_[7]) = 0 by norm_num, hs, h0, mul_zero]
      exact (hE.disjoint_RLineF_of_chowW_ne_zero hpoly 2 (2 : ℚ_[7])⁻¹ 0 (-2) (by norm_num) goldLine_Q7_eq_smul_2 hcw).symm
    · intro bk hbk
      rcases List.mem_singleton.mp hbk with rfl
      exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P3 0 (0 : ℚ_[7]) (by simpa using t3ChowW_pt_ne_zero_of_mod7 .V0 .P3 m 0 0 (by decide +kernel))
  · intro j m'; fin_cases j
    · exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P1 m' (0 : ℚ_[7]) (by simpa using t3ChowW_pt_ne_zero_of_mod7 .V0 .P1 m m' 0 (by decide +kernel))
    · exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P5 m' (0 : ℚ_[7]) (by simpa using t3ChowW_pt_ne_zero_of_mod7 .V0 .P5 m m' 0 (by decide +kernel))
    · exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .V3 m' (0 : ℚ_[7]) (by simpa using t3ChowW_pt_ne_zero_of_mod7 .V0 .V3 m m' 0 (by decide +kernel))

private def t2V0_invD5 : ModSer5 := ⟨9623, 9589, 8725, 9356, 10729⟩
private def t2V0_pw5 : Fin 3 → ModSer5 := ![⟨6539, 4511, 10024, 11915, 10815⟩, ⟨10774, 2592, 13410, 8859, 14145⟩, ⟨11421, 266, 9165, 6027, 15540⟩]
private def t2V0_qv5 : Fin 3 → ModSer5 := ![⟨6709, 10062, 3275, 587, 1772⟩, ⟨7668, 9597, 11740, 13630, 8666⟩, ⟨13669, 2912, 2285, 3574, 279⟩]
private def t2V0_invDisc5 : ModSer5 := ⟨15195, 12447, 11702, 14490, 4270⟩
private def t2V0_va5 : Fin 3 → ModSer5 := ![⟨14981, 15403, 6193, 13561, 11648⟩, ⟨843, 3664, 10858, 6907, 13030⟩, ⟨10879, 4888, 4153, 16229, 14238⟩]
private def t2V0_FPw5 : Stage2.V 3 ModSer5 := mkV3 ⟨6539, 4511, 10024, 11915, 10815⟩ ⟨13584, 16125, 9868, 10990, 12976⟩ ⟨7551, 1910, 6471, 3042, 10314⟩ ⟨2165, 2176, 15636, 9069, 9047⟩ ⟨15106, 10068, 9194, 14296, 10236⟩ ⟨7555, 8158, 2723, 11254, 16729⟩ ⟨11928, 7369, 15792, 9994, 6886⟩ ⟨2175, 8424, 11888, 474, 15462⟩ ⟨13604, 11814, 2372, 10607, 8999⟩ ⟨6551, 10759, 6276, 3320, 423⟩
private def t2V0_B : Fin 3 → Disk11 := ![.P4, .V1, .V3]
private def t2V0_m4 : Fin 3 → ℕ := ![858, 0, 483]
private def t2V0_s5 : Fin 3 → ModSer5 := ![⟨0, 15038, 11883, 429, 7844⟩, ⟨0, 7670, 0, 8493, 2729⟩, ⟨0, 2804, 1204, 1845, 14605⟩]
private def tanV0_L5 : Stage2.V 1 ModSer5 := Stage2.linFormV1 ⟨7277, 6919, 4839, 3564, 14204⟩ ⟨14096, 3352, 13391, 7381, 13017⟩ ⟨2910, 7975, 3309, 12049, 9095⟩
private def tanV0_s5_1 : ModSer5 := ⟨0, 6331, 7968, 6964, 10300⟩
private def tanV0_s5_2 : ModSer5 := ⟨0, 16522, 4753, 264, 3531⟩
private def v0_f4_5 : ModSer5 := ⟨5963, 10859, 5110, 16359, 5223⟩
private def v0_dx_5 : ModSer5 := ⟨7277, 6919, 4839, 3564, 14204⟩
private def v0_l0_5 : ModSer5 := ⟨13698, 6536, 3643, 3307, 3166⟩
private def v0_hs_5 : ModSer5 := ⟨321, 4046, 11661, 7603, 16052⟩
private def v0_psi1N5 : ModSer5 := ⟨1971, 6474, 13101, 10774, 10316⟩
private def v0_psi1D5 : ModSer5 := ⟨11757, 8746, 6100, 12279, 14780⟩
private def v0_psi2N5 : ModSer5 := ⟨5247, 4958, 16521, 7829, 5769⟩
private def v0_psi2D5 : ModSer5 := ⟨9998, 15442, 11833, 6251, 13500⟩
private def v0_L1_5 : ModSer5 := ⟨4567, 13384, 12419, 12307, 12260⟩

private lemma toModSer5_fPw_V0 : ∀ e, toModSer5 (fPwCubicPS .V0 2 e) = t2V0_FPw5 e := by
  have hPw := (toModSer5_t2PwQv .V0 2 t2V0_invD5 (by decide +kernel)
    t2V0_pw5 t2V0_qv5 (by intro i; fin_cases i <;> decide +kernel) (by intro i; fin_cases i <;> decide +kernel)).1
  have hmap : Stage2.mapV 3 toModSer5 (fPwCubicPS .V0 2) = t2V0_FPw5 := by
    unfold fPwCubicPS
    simp only [Stage2.mapV_add, Stage2.mapV_smul, Stage2.mapV_mulV 1 2, Stage2.mapV_mulV 1 1, hPw]
    have hW : Stage2.mapV 1 toModSer5 (Stage2.linFormV1 0 1 (PowerSeries.C ((2 : ℤ) : ℤ_[7]))) =
        Stage2.linFormV1 (0 : ModSer5) 1 (2 : ModSer5) := by
      unfold Stage2.linFormV1
      simp only [Stage2.mapV_add, Stage2.mapV_smul, Stage2.mapV_monToV, map_zero, map_one, toModSer5_C_int]; rfl
    have hL : Stage2.mapV 1 toModSer5 (Stage2.linFormV1 (1 : PowerSeries ℤ_[7]) 1 1) =
        Stage2.linFormV1 (1 : ModSer5) 1 1 := by
      unfold Stage2.linFormV1
      simp only [Stage2.mapV_add, Stage2.mapV_smul, Stage2.mapV_monToV, map_one]
    rw [hW, hL]; decide +kernel
  exact fun e => congrFun hmap e

private lemma toModSer5_tanL_V0 : ∀ e,
    toModSer5 (tanLineCoordsV1 (diskSpec .V0).xPS (diskSpec .V0).yPS (diskSpec .V0).zPS e) = tanV0_L5 e := by
  rcases toModSer5_coords .V0 with ⟨hx, hy, hz⟩
  have hmap : Stage2.mapV 1 toModSer5 (tanLineCoordsV1 (diskSpec .V0).xPS (diskSpec .V0).yPS (diskSpec .V0).zPS) = tanV0_L5 := by
    have h1 : Stage2.mapV 1 toModSer5 (tanLineCoordsV1 (diskSpec .V0).xPS (diskSpec .V0).yPS (diskSpec .V0).zPS) =
        tanLineCoordsV1 (diskX5 .V0) (diskY5 .V0) (diskZ5 .V0) := by
      unfold tanLineCoordsV1 Stage2.linFormV1
      simp only [Stage2.mapV_add, Stage2.mapV_smul, Stage2.mapV_monToV, qfDx, qfDy, qfDz,
        map_add, map_sub, map_mul, map_pow, map_ofNat, map_neg, hx, hy, hz]
    rw [h1]; decide +kernel
  exact fun e => congrFun hmap e

private def v0Base49 (B : Disk11) (y : ZMod (7 ^ 2)) : ZMod (7 ^ 2) :=
  mod5To49 (h7BaseDiv0BaseAlt5 B .V0) + h7TinyBaseAlt49 B .V0 y

private def v0Tiny49 (B : Disk11) (yB : ZMod (7 ^ 2)) : ZMod (7 ^ 2) :=
  h7TinyBaseAlt49 .V0 B yB - h7TinyBaseAlt49 .P0 B yB

private def v0H1_49 (y : ZMod (7 ^ 2)) : ZMod (7 ^ 2) :=
  let mT2_0 := henselM49 (t2V0_m4 0) (t2V0_s5 0) y
  let mT2_1 := henselM49 (t2V0_m4 1) (t2V0_s5 1) y
  let mT2_2 := henselM49 (t2V0_m4 2) (t2V0_s5 2) y
  let hT2 := (v0Base49 .P4 y + v0Tiny49 .P4 mT2_0) + (v0Base49 .V1 y + v0Tiny49 .V1 mT2_1) + (v0Base49 .V3 y + v0Tiny49 .V3 mT2_2)
  let mt1 := henselM49 24 tanV0_s5_1 y
  let mt2 := henselM49 1152 tanV0_s5_2 y
  let hTan := v0Base49 .P4 y + v0Tiny49 .P4 mt1 + v0Base49 .V3 y + v0Tiny49 .V3 mt2
  let hE1 := 3 * hT2 - hTan + 3 * v0Base49 .P1 y + 3 * v0Base49 .P4 y
  let p1N := mod5To49 v0_psi1N5.c0 + 7 * mod5To49 v0_psi1N5.c1 * y
  let p1D := mod5To49 v0_psi1D5.c0 + 7 * mod5To49 v0_psi1D5.c1 * y;
  -hE1 + log7Mod49 (p1N * p1D⁻¹) - globalQ1Disk49 .V0 y

private def v0H2_49 (y : ZMod (7 ^ 2)) : ZMod (7 ^ 2) :=
  let mT2_0 := henselM49 (t2V0_m4 0) (t2V0_s5 0) y
  let mT2_1 := henselM49 (t2V0_m4 1) (t2V0_s5 1) y
  let mT2_2 := henselM49 (t2V0_m4 2) (t2V0_s5 2) y
  let hT2 := (v0Base49 .P4 y + v0Tiny49 .P4 mT2_0) + (v0Base49 .V1 y + v0Tiny49 .V1 mT2_1) + (v0Base49 .V3 y + v0Tiny49 .V3 mT2_2)
  let mT3_0 := henselM49 (t3V0_m4 0) (t3V0_s5 0) y
  let mT3_1 := henselM49 (t3V0_m4 1) (t3V0_s5 1) y
  let mT3_2 := henselM49 (t3V0_m4 2) (t3V0_s5 2) y
  let fQ := mod5To49 t3V0_fQ5.c0 + 7 * mod5To49 t3V0_fQ5.c1 * y
  let fP0 := mod5To49 t3V0_fP05.c0 + 7 * mod5To49 t3V0_fP05.c1 * y
  let l1 := mod5To49 v0_L1_5.c0 + 7 * mod5To49 v0_L1_5.c1 * y
  let hOff := mod5To49 (h7BaseDiv0BaseOffset5 .V0) + h7TinyBaseOffset49 .V0 y
  let hW1 := mod5To49 (baseHeightW5 .V0 1) + h7TinyW49 1 .V0 y
  let hT3 := log7Mod49 (fQ * (l1 ^ 3 * fP0)⁻¹) + (-2 : ZMod (7 ^ 2)) * hOff + hW1 - 2 * v0Base49 .P3 y -
    ((v0Base49 .P1 y + v0Tiny49 .P1 mT3_0) + (v0Base49 .P5 y + v0Tiny49 .P5 mT3_1) + (v0Base49 .V3 y + v0Tiny49 .V3 mT3_2))
  let hE2 := hT3 - hT2 - v0Base49 .P1 y + 2 * v0Base49 .P2 y - 2 * v0Base49 .P4 y
  let p2N := mod5To49 v0_psi2N5.c0 + 7 * mod5To49 v0_psi2N5.c1 * y
  let p2D := mod5To49 v0_psi2D5.c0 + 7 * mod5To49 v0_psi2D5.c1 * y;
  -hE2 + log7Mod49 (p2N * p2D⁻¹) - globalQ2Disk49 .V0 y


private lemma v0_no_root_mod49 : ∀ y : ZMod (7 ^ 2), v0H1_49 y ≠ 0 ∨ v0H2_49 y ≠ 0 := by decide +kernel

/-- **Vacant Disk `V0` Elimination**: no rational point lies in the residue disk `V0`. -/
theorem disk_V0_elim (m : ℤ_[7]) (T2_div T3_div : Stage2.Div ℚ_[7])
    (hT2 : IsChowWDiv 3 T2_div (t2DenW (diskParam .V0 m).1 (diskParam .V0 m).2.1 (diskParam .V0 m).2.2)
      (fun a b c => qcT2ChowW a b c (diskParam .V0 m).1 (diskParam .V0 m).2.1 (diskParam .V0 m).2.2))
    (hT3 : IsChowWDiv 4 T3_div (qcT3DenW (diskParam .V0 m).1 (diskParam .V0 m).2.1 (diskParam .V0 m).2.2)
      (fun a b c => qcT3ChowW a b c (diskParam .V0 m).1 (diskParam .V0 m).2.1 (diskParam .V0 m).2.2))
    (h1 : qcH1 .V0 m T2_div hT2.deg = 0)
    (h2 : qcH2 .V0 m T2_div T3_div hT2.deg hT3.deg = 0) : False := by
  obtain ⟨y, hy⟩ : ∃ y : ZMod (7 ^ 2), mod5To49 (PadicInt.toZModPow 5 m) = y := ⟨_, rfl⟩
  rcases direct_T2_hensel .V0 2 t2V0_invD5 t2V0_pw5 t2V0_qv5 t2V0_invDisc5 t2V0_va5
    (by decide +kernel) (by intro i; fin_cases i <;> decide +kernel) (by intro i; fin_cases i <;> decide +kernel)
    (by decide +kernel) (by intro i; fin_cases i <;> decide +kernel) t2V0_B ![1, 5, 4] (by decide)
    (by intro i; fin_cases i <;> decide +kernel) (by intro i; fin_cases i <;> decide +kernel)
    (fun i => match i with | 0 => ⟨5, by decide +kernel⟩ | 1 => ⟨2, by decide +kernel⟩ | 2 => ⟨5, by decide +kernel⟩) t2V0_FPw5 toModSer5_fPw_V0
    t2V0_m4 t2V0_s5 (by decide) (by intro i; fin_cases i <;> decide +kernel) (by intro i; fin_cases i <;> decide +kernel)
    (by intro i; fin_cases i <;> decide +kernel) (by intro i; fin_cases i <;> decide +kernel) with
    ⟨m0_2, h0_2, h1_2, _, _, hT2_all⟩
  rcases hT2_all m T2_div hT2 with ⟨hT2_split, hmT2_4⟩
  let mT2 : Fin 3 → ℤ_[7] := fun i => m0_2 i + m * evalPS (7 * m) (dvd_mul_right 7 m)
    (henselRootPSFromTilde 3 (fPwCubicPS .V0 2) (t2V0_B i) (m0_2 i) (h0_2 i) (h1_2 i))
  have hmT2_4' : ∀ i : Fin 3, mod5To4 (PadicInt.toZModPow 5 (mT2 i)) =
      mod5To4 (henselM5 (t2V0_m4 i) (t2V0_s5 i) (PadicInt.toZModPow 5 m)) := hmT2_4
  rcases h7LocQ7_ptDiv0_direct_T2_split .V0 m T2_div hT2.deg t2V0_B mT2 hT2_split
    (by decide) (by decide) with ⟨hd_T2, hv_T2⟩
  rcases direct_tanRes_hensel .V0 .P4 .V3 (by decide) (by decide) (by decide) (by decide) (by decide)
    tanV0_L5 toModSer5_tanL_V0 24 1152 tanV0_s5_1 tanV0_s5_2 rfl rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) m with
    ⟨mt1, mt2, hd_tan, hv_tan, hmt1_4, hmt2_4⟩
  rcases t3V0_decomp m T3_div hT3 with ⟨fQm, fP0m, mT3, hfQm_u, hfP0m_u, hfQm5, hfP0m5, hmT3_4, hd_T3, hv_T3⟩
  have hbase49 : ∀ (B : Disk11) (hBV : .V0 ≠ B) (hB0 : B ≠ .P0),
      mod5To49 (PadicInt.toZModPow 5 (h7LocQ7 (ptDiv0Q7 .V0 m) (baseAltQ7 B))) = v0Base49 B y := fun B hBV hB0 => by
    rw [toZModPow5_h7LocQ7_ptDiv0_baseAlt .V0 B hBV hB0 m, map_add, mod5To49_h7TinyBaseAlt5, hy]; rfl
  have hT2_49 : mod5To49 (PadicInt.toZModPow 5 (h7LocQ7 (ptDiv0Q7 .V0 m) (subD0Q7 3 T2_div hT2.deg))) =
      (v0Base49 .P4 y + v0Tiny49 .P4 (henselM49 (t2V0_m4 0) (t2V0_s5 0) y)) +
      (v0Base49 .V1 y + v0Tiny49 .V1 (henselM49 (t2V0_m4 1) (t2V0_s5 1) y)) +
      (v0Base49 .V3 y + v0Tiny49 .V3 (henselM49 (t2V0_m4 2) (t2V0_s5 2) y)) := by
    rw [hv_T2, Fin.sum_univ_three, map_add, map_add, map_add, map_add, map_add,
      map_add, map_add, map_add, map_add, map_add]
    simp only [t2V0_B, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      hbase49 .P4 (by decide) (by decide), hbase49 .V1 (by decide) (by decide), hbase49 .V3 (by decide) (by decide),
      mod5To49_h7LocQ7_ptDiv0_tinyDiv1 .V0 .P4 (by decide) (by decide),
      mod5To49_h7LocQ7_ptDiv0_tinyDiv1 .V0 .V1 (by decide) (by decide),
      mod5To49_h7LocQ7_ptDiv0_tinyDiv1 .V0 .V3 (by decide) (by decide),
      mod5To49_eq_henselM49 (hmT2_4' 0), mod5To49_eq_henselM49 (hmT2_4' 1), mod5To49_eq_henselM49 (hmT2_4' 2), hy]
    rfl
  rcases toModSer5_coords .V0 with ⟨hxV0, hyV0, hzV0⟩
  have hL1_ms5 : toModSer5 ((diskSpec .V0).xPS + (diskSpec .V0).yPS + (diskSpec .V0).zPS) = v0_L1_5 := by
    simp only [map_add, hxV0, hyV0, hzV0]; decide +kernel
  have hf4_ms5 : toModSer5 (qcF4Prim (diskSpec .V0).xPS (diskSpec .V0).yPS (diskSpec .V0).zPS) = v0_f4_5 := by
    simp only [qcF4Prim, map_add, map_sub, map_mul, map_pow, map_ofNat, hxV0, hyV0, hzV0]; decide +kernel
  have hdx_ms5 : toModSer5 (qfDx (diskSpec .V0).xPS (diskSpec .V0).yPS (diskSpec .V0).zPS) = v0_dx_5 := by
    simp only [qfDx, map_add, map_sub, map_mul, map_pow, map_ofNat, hxV0, hyV0, hzV0]; decide +kernel
  have hl0_ms5 : toModSer5 (lineL0 (diskSpec .V0).xPS (diskSpec .V0).yPS (diskSpec .V0).zPS) = v0_l0_5 := by
    simp only [lineL0, map_add, map_mul, map_ofNat, hyV0, hzV0]; decide +kernel
  have hhs_ms5 : toModSer5 (qcHessPrim (diskSpec .V0).xPS (diskSpec .V0).yPS (diskSpec .V0).zPS) = v0_hs_5 := by
    simp only [qcHessPrim, map_add, map_sub, map_mul, map_pow, map_ofNat, hxV0, hyV0, hzV0]; decide +kernel
  have hpsi1N_ms5 : toModSer5 (qcPsi1Num (diskSpec .V0).xPS (diskSpec .V0).yPS (diskSpec .V0).zPS) = v0_psi1N5 := by
    simp only [qcPsi1Num, map_mul, map_pow, hf4_ms5, hdx_ms5, hl0_ms5]; decide +kernel
  have hpsi1D_ms5 : toModSer5 (qcPsi1Den (diskSpec .V0).xPS (diskSpec .V0).yPS (diskSpec .V0).zPS) = v0_psi1D5 := by
    simp only [qcPsi1Den, lineL1, map_mul, map_pow, hzV0, hhs_ms5, hL1_ms5]; decide +kernel
  have hpsi2N_ms5 : toModSer5 (qcPsi2Num (diskSpec .V0).xPS (diskSpec .V0).yPS (diskSpec .V0).zPS) = v0_psi2N5 := by
    simp only [qcPsi2Num, qcG5Prim, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, hxV0, hyV0, hzV0]; decide +kernel
  have hpsi2D_ms5 : toModSer5 (qcPsi2Den (diskSpec .V0).xPS (diskSpec .V0).yPS (diskSpec .V0).zPS) = v0_psi2D5 := by
    simp only [qcPsi2Den, map_sub, map_mul, hf4_ms5, hxV0, hzV0]; decide +kernel
  have hH1_zero : v0H1_49 y = 0 := by
    have h0 := congrArg (fun x => mod5To49 (PadicInt.toZModPow 5 x)) h1
    rw [map_zero, map_zero] at h0; rw [← h0]
    unfold qcH1
    have hd_P1 := disjoint_ptDiv0Q7_baseAltQ7 .V0 .P1 (by decide) (by decide) m
    have hd_P4 := disjoint_ptDiv0Q7_baseAltQ7 .V0 .P4 (by decide) (by decide) m
    have hd_3T2 := Disjoint.mono_right (support_zsmul_subset (3 : ℤ) _) hd_T2
    have hd_a := disjoint_support_sub hd_3T2 hd_tan
    have hd_3P1 := Disjoint.mono_right (support_zsmul_subset (3 : ℤ) _) hd_P1
    have hd_3P4 := Disjoint.mono_right (support_zsmul_subset (3 : ℤ) _) hd_P4
    have hd_b := disjoint_support_add hd_a hd_3P1
    rw [Eclean1Q7_eq, h7LocQ7_add_right hd_b hd_3P4, h7LocQ7_add_right hd_a hd_3P1,
      h7LocQ7_sub_right hd_3T2 hd_tan, h7LocQ7_zsmul_right 3 hd_T2, h7LocQ7_zsmul_right 3 hd_P1,
      h7LocQ7_zsmul_right 3 hd_P4]
    have hp1N_eq : qcPsi1Num (diskParam .V0 m).1 (diskParam .V0 m).2.1 (diskParam .V0 m).2.2 =
        evalPS (7 * m) (dvd_mul_right 7 m) (qcPsi1Num (diskSpec .V0).xPS (diskSpec .V0).yPS (diskSpec .V0).zPS) := by
      simp only [qcPsi1Num, qcF4Prim, qfDx, lineL0, map_add, map_sub, map_mul, map_pow, map_ofNat]; rfl
    have hp1D_eq : qcPsi1Den (diskParam .V0 m).1 (diskParam .V0 m).2.1 (diskParam .V0 m).2.2 =
        evalPS (7 * m) (dvd_mul_right 7 m) (qcPsi1Den (diskSpec .V0).xPS (diskSpec .V0).yPS (diskSpec .V0).zPS) := by
      simp only [qcPsi1Den, qcHessPrim, lineL1, map_add, map_sub, map_mul, map_pow, map_ofNat]; rfl
    have hu1N : PadicInt.toZMod (qcPsi1Num (diskParam .V0 m).1 (diskParam .V0 m).2.1 (diskParam .V0 m).2.2) ≠ 0 := by
      rw [hp1N_eq, toZMod_evalPS_of_ms5 hpsi1N_ms5 m]; decide
    have hu1D : PadicInt.toZMod (qcPsi1Den (diskParam .V0 m).1 (diskParam .V0 m).2.1 (diskParam .V0 m).2.2) ≠ 0 := by
      rw [hp1D_eq, toZMod_evalPS_of_ms5 hpsi1D_ms5 m]; decide
    have hpsi1_log49 : mod5To49 (PadicInt.toZModPow 5 (log7 (qcPsi1Q7 .V0 m))) =
        log7Mod49 ((mod5To49 v0_psi1N5.c0 + 7 * mod5To49 v0_psi1N5.c1 * y) *
          (mod5To49 v0_psi1D5.c0 + 7 * mod5To49 v0_psi1D5.c1 * y)⁻¹) := by
      unfold qcPsi1Q7; rw [mod5To49_log7_div_Z7 _ _ hu1N hu1D, hp1N_eq, hp1D_eq,
        mod5To49_evalPS_seven_mul _ _ hpsi1N_ms5 m, mod5To49_evalPS_seven_mul _ _ hpsi1D_ms5 m, hy]
    have htan_49 : mod5To49 (PadicInt.toZModPow 5 (h7LocQ7 (ptDiv0Q7 .V0 m) (subD0Q7 2 (tanResDivQ7 .V0 m) (degDiv_tanResDivQ7 .V0 m)))) =
        v0Base49 .P4 y + v0Tiny49 .P4 (henselM49 24 tanV0_s5_1 y) +
        v0Base49 .V3 y + v0Tiny49 .V3 (henselM49 1152 tanV0_s5_2 y) := by
      rw [hv_tan, map_add, map_add, map_add, map_add, map_add, map_add,
        hbase49 .P4 (by decide) (by decide), hbase49 .V3 (by decide) (by decide),
        mod5To49_h7LocQ7_ptDiv0_tinyDiv1 .V0 .P4 (by decide) (by decide),
        mod5To49_h7LocQ7_ptDiv0_tinyDiv1 .V0 .V3 (by decide) (by decide),
        mod5To49_eq_henselM49 hmt1_4, mod5To49_eq_henselM49 hmt2_4, hy]; rfl
    simp only [map_sub, map_add, map_neg, map_mul, map_intCast, hpsi1_log49,
      toZModPow5_trueGlobalQ1_disk, mod5To49_globalQ1Disk5, hy,
      hT2_49, htan_49, hbase49 .P1 (by decide) (by decide), hbase49 .P4 (by decide) (by decide)]
    unfold v0H1_49; ring
  have hH2_zero : v0H2_49 y = 0 := by
    have h0 := congrArg (fun x => mod5To49 (PadicInt.toZModPow 5 x)) h2
    rw [map_zero, map_zero] at h0; rw [← h0]
    unfold qcH2
    have hd_P1 := disjoint_ptDiv0Q7_baseAltQ7 .V0 .P1 (by decide) (by decide) m
    have hd_P2 := disjoint_ptDiv0Q7_baseAltQ7 .V0 .P2 (by decide) (by decide) m
    have hd_P4 := disjoint_ptDiv0Q7_baseAltQ7 .V0 .P4 (by decide) (by decide) m
    have hd_2P2 := Disjoint.mono_right (support_zsmul_subset (2 : ℤ) _) hd_P2
    have hd_2P4 := Disjoint.mono_right (support_zsmul_subset (2 : ℤ) _) hd_P4
    have hd_a := disjoint_support_sub hd_T3 hd_T2
    have hd_b := disjoint_support_sub hd_a hd_P1
    have hd_c := disjoint_support_add hd_b hd_2P2
    rw [Eclean2Q7_eq, h7LocQ7_sub_right hd_c hd_2P4, h7LocQ7_add_right hd_b hd_2P2,
      h7LocQ7_sub_right hd_a hd_P1, h7LocQ7_sub_right hd_T3 hd_T2,
      h7LocQ7_zsmul_right 2 hd_P2, h7LocQ7_zsmul_right 2 hd_P4]
    have hp2N_eq : qcPsi2Num (diskParam .V0 m).1 (diskParam .V0 m).2.1 (diskParam .V0 m).2.2 =
        evalPS (7 * m) (dvd_mul_right 7 m) (qcPsi2Num (diskSpec .V0).xPS (diskSpec .V0).yPS (diskSpec .V0).zPS) := by
      simp only [qcPsi2Num, qcG5Prim, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]; rfl
    have hp2D_eq : qcPsi2Den (diskParam .V0 m).1 (diskParam .V0 m).2.1 (diskParam .V0 m).2.2 =
        evalPS (7 * m) (dvd_mul_right 7 m) (qcPsi2Den (diskSpec .V0).xPS (diskSpec .V0).yPS (diskSpec .V0).zPS) := by
      simp only [qcPsi2Den, qcF4Prim, map_add, map_sub, map_mul, map_pow, map_ofNat]; rfl
    have hu2N : PadicInt.toZMod (qcPsi2Num (diskParam .V0 m).1 (diskParam .V0 m).2.1 (diskParam .V0 m).2.2) ≠ 0 := by
      rw [hp2N_eq, toZMod_evalPS_of_ms5 hpsi2N_ms5 m]; decide
    have hu2D : PadicInt.toZMod (qcPsi2Den (diskParam .V0 m).1 (diskParam .V0 m).2.1 (diskParam .V0 m).2.2) ≠ 0 := by
      rw [hp2D_eq, toZMod_evalPS_of_ms5 hpsi2D_ms5 m]; decide
    have hpsi2_log49 : mod5To49 (PadicInt.toZModPow 5 (log7 (qcPsi2Q7 .V0 m))) =
        log7Mod49 ((mod5To49 v0_psi2N5.c0 + 7 * mod5To49 v0_psi2N5.c1 * y) *
          (mod5To49 v0_psi2D5.c0 + 7 * mod5To49 v0_psi2D5.c1 * y)⁻¹) := by
      unfold qcPsi2Q7; rw [mod5To49_log7_div_Z7 _ _ hu2N hu2D, hp2N_eq, hp2D_eq,
        mod5To49_evalPS_seven_mul _ _ hpsi2N_ms5 m, mod5To49_evalPS_seven_mul _ _ hpsi2D_ms5 m, hy]
    let l1m : ℤ_[7] := (diskParam .V0 m).1 + (diskParam .V0 m).2.1 + (diskParam .V0 m).2.2
    have hl1m_eq : l1m = evalPS (7 * m) (dvd_mul_right 7 m) ((diskSpec .V0).xPS + (diskSpec .V0).yPS + (diskSpec .V0).zPS) := by
      simp only [l1m, map_add]; rfl
    have hl1m_u : PadicInt.toZMod l1m ≠ 0 := by rw [hl1m_eq, toZMod_evalPS_of_ms5 hL1_ms5 m]; decide
    have hlog_eq : ((fQm : ℚ_[7]) / (((diskParam .V0 m).1 : ℚ_[7]) + (diskParam .V0 m).2.1 + (diskParam .V0 m).2.2) ^ 3) / (fP0m : ℚ_[7]) =
        (fQm : ℚ_[7]) / ((l1m ^ 3 * fP0m : ℤ_[7]) : ℚ_[7]) := by
      have h1 : (((diskParam .V0 m).1 : ℚ_[7]) + (diskParam .V0 m).2.1 + (diskParam .V0 m).2.2) = (l1m : ℚ_[7]) := by simp [l1m]
      rw [h1, PadicInt.coe_mul, PadicInt.coe_pow, div_div]
    have hden_u : PadicInt.toZMod (l1m ^ 3 * fP0m) ≠ 0 := by rw [map_mul, map_pow]; exact mul_ne_zero (pow_ne_zero 3 hl1m_u) hfP0m_u
    have hfQm_49 : mod5To49 (PadicInt.toZModPow 5 fQm) = mod5To49 t3V0_fQ5.c0 + 7 * mod5To49 t3V0_fQ5.c1 * y := by
      rw [hfQm5]; unfold evalModSer5AtSevenMul; simp only [map_add, map_mul, map_pow, map_ofNat, hy]
      have h72 : (7 : ZMod (7 ^ 2)) ^ 2 = 0 := by decide
      have h73 : (7 : ZMod (7 ^ 2)) ^ 3 = 0 := by decide
      have h74 : (7 : ZMod (7 ^ 2)) ^ 4 = 0 := by decide
      rw [mul_pow, mul_pow, mul_pow, h72, h73, h74]; ring
    have hfP0m_49 : mod5To49 (PadicInt.toZModPow 5 fP0m) = mod5To49 t3V0_fP05.c0 + 7 * mod5To49 t3V0_fP05.c1 * y := by
      rw [hfP0m5]; unfold evalModSer5AtSevenMul; simp only [map_add, map_mul, map_pow, map_ofNat, hy]
      have h72 : (7 : ZMod (7 ^ 2)) ^ 2 = 0 := by decide
      have h73 : (7 : ZMod (7 ^ 2)) ^ 3 = 0 := by decide
      have h74 : (7 : ZMod (7 ^ 2)) ^ 4 = 0 := by decide
      rw [mul_pow, mul_pow, mul_pow, h72, h73, h74]; ring
    have hT3_log49 : mod5To49 (PadicInt.toZModPow 5 (log7 ((fQm : ℚ_[7]) / ((l1m ^ 3 * fP0m : ℤ_[7]) : ℚ_[7])))) =
        log7Mod49 ((mod5To49 t3V0_fQ5.c0 + 7 * mod5To49 t3V0_fQ5.c1 * y) *
          ((mod5To49 v0_L1_5.c0 + 7 * mod5To49 v0_L1_5.c1 * y) ^ 3 * (mod5To49 t3V0_fP05.c0 + 7 * mod5To49 t3V0_fP05.c1 * y))⁻¹) := by
      rw [mod5To49_log7_div_Z7 _ _ hfQm_u hden_u, map_mul, map_mul, map_pow, map_pow, hl1m_eq,
        mod5To49_evalPS_seven_mul _ _ hL1_ms5 m, hfQm_49, hfP0m_49, hy]
    have hT3_49 : mod5To49 (PadicInt.toZModPow 5 (h7LocQ7 (ptDiv0Q7 .V0 m) (subD0Q7 4 T3_div hT3.deg))) =
        log7Mod49 ((mod5To49 t3V0_fQ5.c0 + 7 * mod5To49 t3V0_fQ5.c1 * y) *
          ((mod5To49 v0_L1_5.c0 + 7 * mod5To49 v0_L1_5.c1 * y) ^ 3 * (mod5To49 t3V0_fP05.c0 + 7 * mod5To49 t3V0_fP05.c1 * y))⁻¹) +
        (-2 : ZMod (7 ^ 2)) * (mod5To49 (h7BaseDiv0BaseOffset5 .V0) + h7TinyBaseOffset49 .V0 y) +
        (mod5To49 (baseHeightW5 .V0 1) + h7TinyW49 1 .V0 y) - 2 * v0Base49 .P3 y -
        ((v0Base49 .P1 y + v0Tiny49 .P1 (henselM49 (t3V0_m4 0) (t3V0_s5 0) y)) +
         (v0Base49 .P5 y + v0Tiny49 .P5 (henselM49 (t3V0_m4 1) (t3V0_s5 1) y)) +
         (v0Base49 .V3 y + v0Tiny49 .V3 (henselM49 (t3V0_m4 2) (t3V0_s5 2) y))) := by
      rw [hv_T3, hlog_eq, Fin.sum_univ_three]
      simp only [List.length_singleton, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        Nat.cast_one, rlineWDiv_two, t3V0_B3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        map_sub, map_add, map_mul, map_intCast, map_ofNat, hT3_log49,
        toZModPow5_h7LocQ7_ptDiv0_baseOffset, mod5To49_h7TinyBaseOffset5,
        toZModPow5_h7LocQ7_ptDiv0_WBasis, mod5To49_h7TinyW5,
        hbase49 .P3 (by decide) (by decide), hbase49 .P1 (by decide) (by decide),
        hbase49 .P5 (by decide) (by decide), hbase49 .V3 (by decide) (by decide),
        mod5To49_h7LocQ7_ptDiv0_tinyDiv1 .V0 .P1 (by decide) (by decide),
        mod5To49_h7LocQ7_ptDiv0_tinyDiv1 .V0 .P5 (by decide) (by decide),
        mod5To49_h7LocQ7_ptDiv0_tinyDiv1 .V0 .V3 (by decide) (by decide),
        mod5To49_eq_henselM49 (hmT3_4 0), mod5To49_eq_henselM49 (hmT3_4 1), mod5To49_eq_henselM49 (hmT3_4 2), hy]
      unfold v0Tiny49; ring
    simp only [map_sub, map_add, map_neg, map_mul, map_intCast, hpsi2_log49,
      toZModPow5_trueGlobalQ2_disk, mod5To49_globalQ2Disk5, hy,
      hT3_49, hT2_49, hbase49 .P1 (by decide) (by decide), hbase49 .P2 (by decide) (by decide),
      hbase49 .P4 (by decide) (by decide)]
    unfold v0H2_49; ring
  rcases v0_no_root_mod49 y with hne | hne
  · exact hne hH1_zero
  · exact hne hH2_zero

/-! ## Section 2: Vacant Disk `V1` (`H₂` mod `343` with exact `qcF4Prim` cancellation) -/

/-! ### Moving Cubic `t3V1` (`T3` on `V1`, `lam = 1`, `rlines = [0]`, `fix = [('P4', 1), ('P6', 1)]`, `B3 = ['P2', 'V0', 'V2']`) -/
private def t3V1_e0 : Stage2.V 3 ℤ := mkV3 0 1 3 (-3) (-7) 6 0 0 0 0
private def t3V1_b : Fin 4 → Stage2.V 3 ℤ := ![
  mkV3 (-270) (-417) 1989 347 (-1839) 0 190 0 0 0,
  mkV3 90 177 (-549) (-217) 309 0 0 190 0 0,
  mkV3 (-15) (-1) 177 (-24) (-232) 0 0 0 95 0,
  mkV3 30 211 273 (-351) (-733) 0 0 0 0 570]
private def t3V1_invD5 : ModSer5 := ⟨9019, 1520, 3348, 6410, 827⟩
private def t3V1_g5 : Fin 15 → ModSer5 := ![⟨1, 0, 0, 0, 0⟩, ⟨16806, 12993, 11032, 14734, 15944⟩, ⟨5430, 12943, 2430, 9399, 2331⟩, ⟨8857, 10419, 11189, 3581, 2016⟩, ⟨15923, 7024, 3639, 2818, 6245⟩, ⟨4789, 13958, 13104, 3013, 8849⟩, ⟨5192, 12664, 12521, 5090, 9989⟩, ⟨1353, 3099, 14681, 10130, 743⟩, ⟨15481, 14541, 11085, 15613, 11225⟩, ⟨14135, 8791, 12433, 6827, 356⟩, ⟨5800, 12066, 7841, 16718, 4482⟩, ⟨12820, 15933, 7063, 4466, 6577⟩, ⟨16805, 600, 720, 4200, 10935⟩, ⟨383, 6270, 11716, 13379, 4213⟩, ⟨2754, 230, 7117, 6490, 9157⟩]
private def t3V1_pw5 : Fin 4 → ModSer5 := ![⟨13747, 10384, 7006, 9152, 3803⟩, ⟨799, 7430, 15990, 15792, 15438⟩, ⟨7950, 784, 10577, 4509, 12676⟩, ⟨12019, 6663, 9478, 15867, 8821⟩]
private def t3V1_qv5 : Fin 4 → ModSer5 := ![⟨15105, 7794, 10382, 3613, 8013⟩, ⟨1463, 15907, 3542, 14107, 12016⟩, ⟨755, 11871, 16233, 9726, 2156⟩, ⟨16806, 12993, 11032, 14734, 15944⟩]
private def t3V1_invDisc5 : ModSer5 := ⟨14842, 6492, 14816, 16545, 5270⟩
private def t3V1_va5 : Fin 4 → ModSer5 := ![⟨1480, 1409, 11130, 16567, 8199⟩, ⟨2361, 7521, 5606, 7754, 16188⟩, ⟨9427, 12050, 4068, 4153, 5151⟩, ⟨6871, 11623, 7973, 2773, 3576⟩]
private def t3V1_M5 : Matrix (Fin 4) (Fin 4) ModSer5 := ![![⟨2164, 16547, 14339, 11594, 3330⟩, ⟨15898, 2167, 1118, 7236, 13129⟩, ⟨10436, 8908, 16141, 4769, 3183⟩, ⟨15858, 14898, 198, 8778, 14431⟩], ![⟨924, 14666, 4204, 11079, 4429⟩, ⟨6518, 5720, 7130, 6485, 16007⟩, ⟨11965, 1430, 8604, 2569, 3210⟩, ⟨2525, 6875, 8959, 4242, 10441⟩], ![⟨7183, 12452, 8670, 3949, 15815⟩, ⟨10408, 4996, 929, 6074, 7254⟩, ⟨6832, 14267, 12074, 8858, 14083⟩, ⟨11266, 13185, 4325, 5233, 9675⟩], ![⟨11193, 15361, 12944, 12239, 7768⟩, ⟨13980, 1138, 11740, 12015, 11111⟩, ⟨505, 10895, 4057, 6526, 5159⟩, ⟨10548, 187, 8681, 1695, 7562⟩]]
private def t3V1_invM7 : Matrix (Fin 4) (Fin 4) (ZMod 7) := ![![3, 1, 5, 1], ![0, 6, 0, 2], ![6, 5, 1, 4], ![6, 4, 1, 5]]
private def t3V1_rhs5 : Fin 4 → ModSer5 := ![⟨12096, 9858, 7598, 13094, 358⟩, ⟨7734, 14943, 1475, 3946, 7535⟩, ⟨4636, 10257, 16411, 8158, 11888⟩, ⟨4761, 2416, 4122, 91, 11747⟩]
private def t3V1_beta5 : Fin 4 → ModSer5 := ![⟨3867, 819, 1384, 2, 10470⟩, ⟨948, 7756, 999, 3790, 3911⟩, ⟨16752, 14596, 13262, 14888, 2331⟩, ⟨14766, 10973, 12149, 499, 13854⟩]
private def t3V1_fA5 : Stage2.V 3 ModSer5 := mkV3 ⟨6052, 15722, 16226, 14561, 6620⟩ ⟨7046, 4210, 15383, 4082, 3435⟩ ⟨15742, 8843, 2700, 5584, 14900⟩ ⟨5071, 12852, 277, 7170, 194⟩ ⟨1337, 15778, 236, 3155, 15172⟩ ⟨6, 0, 0, 0, 0⟩ ⟨12029, 4347, 10855, 380, 6074⟩ ⟨12050, 11431, 4933, 14206, 3582⟩ ⟨11582, 8446, 16172, 2572, 2954⟩ ⟨13120, 2406, 446, 15518, 14297⟩
private def t3V1_fQ5 : ModSer5 := ⟨16727, 12158, 2285, 15117, 103⟩
private def t3V1_fP05 : ModSer5 := ⟨6052, 15722, 16226, 14561, 6620⟩
private def t3V1_B3 : Fin 3 → Disk11 := ![.P2, .V0, .V2]
private def t3V1_m4 : Fin 3 → ℕ := ![2167, 502, 2275]
private def t3V1_s5 : Fin 3 → ModSer5 := ![⟨0, 3954, 7412, 14730, 15682⟩, ⟨0, 12724, 451, 9414, 14417⟩, ⟨0, 12792, 11734, 2036, 14110⟩]
private def t3V1_mon (m : Stage2.ReducedMon 3) : Fin 4 → ModSer5 :=
  match m.1.1, m.1.2.1, m.1.2.2 with
  | 3, 0, 0 => ![⟨1, 0, 0, 0, 0⟩, ⟨16804, 0, 0, 0, 0⟩, ⟨3, 0, 0, 0, 0⟩, ⟨16806, 0, 0, 0, 0⟩]
  | 2, 1, 0 => ![⟨2366, 3565, 13120, 4791, 9531⟩, ⟨453, 16781, 5747, 2947, 9883⟩, ⟨8509, 13909, 12872, 1349, 2278⟩, ⟨13584, 1082, 5189, 12644, 15754⟩]
  | 2, 0, 1 => ![⟨14441, 13242, 3687, 12016, 7276⟩, ⟨16355, 26, 11060, 13860, 6924⟩, ⟨8296, 2898, 3935, 15458, 14529⟩, ⟨3224, 15725, 11618, 4163, 1053⟩]
  | 1, 2, 0 => ![⟨13241, 5439, 6158, 9046, 16153⟩, ⟨14831, 11592, 2788, 5190, 11871⟩, ⟨12112, 2947, 8588, 4541, 10797⟩, ⟨16530, 798, 11989, 11773, 2061⟩]
  | 1, 1, 1 => ![⟨16230, 6413, 8486, 8284, 6402⟩, ⟨6603, 14759, 8767, 8054, 8771⟩, ⟨4226, 5641, 3402, 5213, 579⟩, ⟨13105, 2289, 8145, 8135, 1522⟩]
  | 1, 0, 2 => ![⟨4720, 15349, 10484, 8000, 4657⟩, ⟨5577, 9311, 13292, 12316, 4201⟩, ⟨13051, 2578, 1415, 1840, 4852⟩, ⟨7680, 11431, 5335, 5571, 11702⟩]
  | 0, 3, 0 => ![⟨1976, 5992, 15872, 8333, 5538⟩, ⟨9025, 4576, 14655, 6691, 9083⟩, ⟨9390, 11523, 14696, 4511, 14373⟩, ⟨778, 3166, 4183, 5027, 2716⟩]
  | 0, 2, 1 => ![⟨8342, 14105, 12103, 13266, 1940⟩, ⟨15388, 2900, 2122, 7167, 13716⟩, ⟨13593, 10422, 8613, 11931, 1662⟩, ⟨8543, 9602, 5272, 15567, 5376⟩]
  | 0, 1, 2 => ![⟨2587, 4348, 7226, 9959, 11777⟩, ⟨15360, 13462, 13866, 9014, 13779⟩, ⟨13654, 8533, 11193, 13845, 2543⟩, ⟨3253, 9172, 15878, 9448, 10457⟩]
  | 0, 0, 3 => ![⟨15658, 5877, 10176, 6027, 3732⟩, ⟨16380, 13566, 4609, 11994, 9274⟩, ⟨9711, 15647, 9921, 2196, 6626⟩, ⟨14256, 7740, 16402, 3963, 206⟩]
  | _, _, _ => 0
private lemma t3V1_hmon_0 (m : Stage2.ReducedMon 3) :
    let xQ5 : Fin 4 → ModSer5 := quotOne - quotW + ((1 - 1 : ℤ) : ModSer5) • t3V1_va5
    let yQ5 : Fin 4 → ModSer5 := quotW - ((1 : ℤ) : ModSer5) • t3V1_va5
    quotMul t3V1_pw5 (quotMul t3V1_pw5 (quotPow t3V1_pw5 xQ5 m.1.1) (quotPow t3V1_pw5 yQ5 m.1.2.1))
      (quotPow t3V1_pw5 t3V1_va5 m.1.2.2) 0 = t3V1_mon m 0 := by
  dsimp only; revert m; decide +kernel
private lemma t3V1_hmon_1 (m : Stage2.ReducedMon 3) :
    let xQ5 : Fin 4 → ModSer5 := quotOne - quotW + ((1 - 1 : ℤ) : ModSer5) • t3V1_va5
    let yQ5 : Fin 4 → ModSer5 := quotW - ((1 : ℤ) : ModSer5) • t3V1_va5
    quotMul t3V1_pw5 (quotMul t3V1_pw5 (quotPow t3V1_pw5 xQ5 m.1.1) (quotPow t3V1_pw5 yQ5 m.1.2.1))
      (quotPow t3V1_pw5 t3V1_va5 m.1.2.2) 1 = t3V1_mon m 1 := by
  dsimp only; revert m; decide +kernel
private lemma t3V1_hmon_2 (m : Stage2.ReducedMon 3) :
    let xQ5 : Fin 4 → ModSer5 := quotOne - quotW + ((1 - 1 : ℤ) : ModSer5) • t3V1_va5
    let yQ5 : Fin 4 → ModSer5 := quotW - ((1 : ℤ) : ModSer5) • t3V1_va5
    quotMul t3V1_pw5 (quotMul t3V1_pw5 (quotPow t3V1_pw5 xQ5 m.1.1) (quotPow t3V1_pw5 yQ5 m.1.2.1))
      (quotPow t3V1_pw5 t3V1_va5 m.1.2.2) 2 = t3V1_mon m 2 := by
  dsimp only; revert m; decide +kernel
private lemma t3V1_hmon_3 (m : Stage2.ReducedMon 3) :
    let xQ5 : Fin 4 → ModSer5 := quotOne - quotW + ((1 - 1 : ℤ) : ModSer5) • t3V1_va5
    let yQ5 : Fin 4 → ModSer5 := quotW - ((1 : ℤ) : ModSer5) • t3V1_va5
    quotMul t3V1_pw5 (quotMul t3V1_pw5 (quotPow t3V1_pw5 xQ5 m.1.1) (quotPow t3V1_pw5 yQ5 m.1.2.1))
      (quotPow t3V1_pw5 t3V1_va5 m.1.2.2) 3 = t3V1_mon m 3 := by
  dsimp only; revert m; decide +kernel
private lemma t3V1_hmon (m : Stage2.ReducedMon 3) (i : Fin 4) :
    let xQ5 : Fin 4 → ModSer5 := quotOne - quotW + ((1 - 1 : ℤ) : ModSer5) • t3V1_va5
    let yQ5 : Fin 4 → ModSer5 := quotW - ((1 : ℤ) : ModSer5) • t3V1_va5
    quotMul t3V1_pw5 (quotMul t3V1_pw5 (quotPow t3V1_pw5 xQ5 m.1.1) (quotPow t3V1_pw5 yQ5 m.1.2.1))
      (quotPow t3V1_pw5 t3V1_va5 m.1.2.2) i = t3V1_mon m i := by
  fin_cases i
  · exact t3V1_hmon_0 m
  · exact t3V1_hmon_1 m
  · exact t3V1_hmon_2 m
  · exact t3V1_hmon_3 m
private lemma t3V1_he0_R : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t3V1_e0) ∈
    Stage2.homSpace 3 (([0].map (RLineF ℚ_[7])).sum + ([(.P4, 1), (.P6, 1)].map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum) :=
  mem_homSpace_vac [0] (by decide) [(.P4, 1), (.P6, 1)] (by decide) t3V1_e0 (fun l hl => by rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 0 t3V1_e0 1 (by decide) (mkV3 0 0 1 0 (-3) 2 0 0 0 0) (by decide +kernel)) (fun bk hbk hfQ => by rcases List.mem_cons.mp hbk with rfl | hbk; exact pt_le_divHom_k1_int .P4 1 1 1 1 (by simpa using rat_coords_P4) t3V1_e0 hfQ (by decide); rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_k1_int .P6 5 3 2 5 (by norm_num [rat_coords_P6]) t3V1_e0 hfQ (by decide))
private lemma t3V1_hb_R (s : Fin 4) : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t3V1_b s)) ∈
    Stage2.homSpace 3 (([0].map (RLineF ℚ_[7])).sum + ([(.P4, 1), (.P6, 1)].map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum) := by
  fin_cases s
  · exact mem_homSpace_vac [0] (by decide) [(.P4, 1), (.P6, 1)] (by decide) (t3V1_b 0) (fun l hl => by rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 0 (t3V1_b 0) 1 (by decide) (mkV3 0 (-270) 393 270 (-463) 90 0 190 (-300) 90) (by decide +kernel)) (fun bk hbk hfQ => by rcases List.mem_cons.mp hbk with rfl | hbk; exact pt_le_divHom_k1_int .P4 1 1 1 1 (by simpa using rat_coords_P4) (t3V1_b 0) hfQ (by decide); rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_k1_int .P6 5 3 2 5 (by norm_num [rat_coords_P6]) (t3V1_b 0) hfQ (by decide))
  · exact mem_homSpace_vac [0] (by decide) [(.P4, 1), (.P6, 1)] (by decide) (t3V1_b 1) (fun l hl => by rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 0 (t3V1_b 1) 1 (by decide) (mkV3 0 90 (-93) (-90) 53 (-30) 0 0 100 (-30)) (by decide +kernel)) (fun bk hbk hfQ => by rcases List.mem_cons.mp hbk with rfl | hbk; exact pt_le_divHom_k1_int .P4 1 1 1 1 (by simpa using rat_coords_P4) (t3V1_b 1) hfQ (by decide); rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_k1_int .P6 5 3 2 5 (by norm_num [rat_coords_P6]) (t3V1_b 1) hfQ (by decide))
  · exact mem_homSpace_vac [0] (by decide) [(.P4, 1), (.P6, 1)] (by decide) (t3V1_b 2) (fun l hl => by rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 0 (t3V1_b 2) 1 (by decide) (mkV3 0 (-15) 44 15 (-69) 5 0 0 15 5) (by decide +kernel)) (fun bk hbk hfQ => by rcases List.mem_cons.mp hbk with rfl | hbk; exact pt_le_divHom_k1_int .P4 1 1 1 1 (by simpa using rat_coords_P4) (t3V1_b 2) hfQ (by decide); rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_k1_int .P6 5 3 2 5 (by norm_num [rat_coords_P6]) (t3V1_b 2) hfQ (by decide))
  · exact mem_homSpace_vac [0] (by decide) [(.P4, 1), (.P6, 1)] (by decide) (t3V1_b 3) (fun l hl => by rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 0 (t3V1_b 3) 1 (by decide) (mkV3 0 30 121 (-30) (-261) (-10) 0 0 (-30) 180) (by decide +kernel)) (fun bk hbk hfQ => by rcases List.mem_cons.mp hbk with rfl | hbk; exact pt_le_divHom_k1_int .P4 1 1 1 1 (by simpa using rat_coords_P4) (t3V1_b 3) hfQ (by decide); rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_k1_int .P6 5 3 2 5 (by norm_num [rat_coords_P6]) (t3V1_b 3) hfQ (by decide))
private theorem t3V1_decomp (m : ℤ_[7]) (E : Stage2.Div ℚ_[7])
    (hE : IsChowWDiv 4 E (qcT3DenW (diskParam .V1 m).1 (diskParam .V1 m).2.1 (diskParam .V1 m).2.2)
      (fun a b c => qcT3ChowW a b c (diskParam .V1 m).1 (diskParam .V1 m).2.1 (diskParam .V1 m).2.2)) :
    ∃ (fQm fP0m : ℤ_[7]) (mB : Fin 3 → ℤ_[7]),
      PadicInt.toZMod fQm ≠ 0 ∧ PadicInt.toZMod fP0m ≠ 0 ∧
      PadicInt.toZModPow 5 fQm = evalModSer5AtSevenMul t3V1_fQ5 (PadicInt.toZModPow 5 m) ∧
      PadicInt.toZModPow 5 fP0m = evalModSer5AtSevenMul t3V1_fP05 (PadicInt.toZModPow 5 m) ∧
      (∀ j : Fin 3, mod5To4 (PadicInt.toZModPow 5 (mB j)) = mod5To4 (henselM5 (t3V1_m4 j) (t3V1_s5 j) (PadicInt.toZModPow 5 m))) ∧
      Disjoint (ptDiv0Q7 .V1 m).1.support (subD0Q7 4 E hE.deg).1.support ∧
      h7LocQ7 (ptDiv0Q7 .V1 m) (subD0Q7 4 E hE.deg) =
        log7 (((fQm : ℚ_[7]) / (((diskParam .V1 m).1 : ℚ_[7]) + (diskParam .V1 m).2.1 + (diskParam .V1 m).2.2) ^ 3) / (fP0m : ℚ_[7])) +
        (([0].length : ℤ) - 3) * h7LocQ7 (ptDiv0Q7 .V1 m) baseOffsetQ7 +
        ([0].map (fun l => h7LocQ7 (ptDiv0Q7 .V1 m) (rlineWDiv l))).sum -
        ([(.P4, 1), (.P6, 1)].map (fun (bk : Disk11 × ℤ) => (bk.2 : ℤ_[7]) * h7LocQ7 (ptDiv0Q7 .V1 m) (baseAltQ7 bk.1))).sum -
        ∑ j : Fin 3, (h7LocQ7 (ptDiv0Q7 .V1 m) (baseAltQ7 (t3V1_B3 j)) +
          h7LocQ7 (ptDiv0Q7 .V1 m) ⟨tinyDiv [(t3V1_B3 j, mB j, 0)], degDiv_tinyDiv _⟩) := by
  rcases toModSer5_t3PwQv .V1 1 t3V1_g5 t3V1_invD5 (by decide +kernel) (by intro k; fin_cases k <;> decide +kernel) t3V1_pw5 t3V1_qv5 (by intro i; fin_cases i <;> decide +kernel) (by intro i; fin_cases i <;> decide +kernel) with ⟨hPw, hQv⟩
  have hpoly : ∃ chowP : Polynomial (Polynomial ℚ_[7]), ∀ t c : ℚ_[7],
      qcT3ChowW (-t) 1 c (diskParam .V1 m).1 (diskParam .V1 m).2.1 (diskParam .V1 m).2.2 = (chowP.eval (Polynomial.C c)).eval t :=
    let ⟨P, hP, _, _⟩ := t3_chow_poly_spec .V1 1 m; ⟨P, hP⟩
  refine moving_chow_cubic_cert (by omega) (by omega) .V1 1 (t3PwPS .V1 1) (t3QvPS .V1 1) t3V1_pw5 t3V1_qv5 t3V1_invDisc5 t3V1_va5
    hPw hQv (by decide +kernel) (by intro i; fin_cases i <;> decide +kernel) [0] [(.P4, 1), (.P6, 1)] t3V1_B3 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) t3V1_e0 t3V1_b t3V1_he0_R t3V1_hb_R
    t3V1_M5 t3V1_rhs5 t3V1_beta5 t3V1_fA5
    (by dsimp only; intro i j; rw [evalV3_quot_eq_of_mon _ _ _ _ _ t3V1_mon t3V1_hmon]; fin_cases i <;> fin_cases j <;> decide +kernel)
    (by dsimp only; intro i; rw [evalV3_quot_eq_of_mon _ _ _ _ _ t3V1_mon t3V1_hmon]; fin_cases i <;> decide +kernel)
    (mod5To7_det_ne_zero_of_inv t3V1_M5 t3V1_invM7 (by intro i j; fin_cases i <;> fin_cases j <;> decide +kernel)) (by funext i; fin_cases i <;> decide +kernel) (by intro e; revert e; decide +kernel) t3V1_fQ5 t3V1_fP05
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) t3V1_m4 t3V1_s5
    (by decide) (by intro j; fin_cases j <;> decide +kernel) (by intro j; fin_cases j <;> decide +kernel)
    (by intro j; fin_cases j <;> decide +kernel) (by intro j; fin_cases j <;> decide +kernel)
    (fun j m' => notMem_R_eff_pt [0] [(.P4, 1), (.P6, 1)] (t3V1_B3 j) m' (by fin_cases j <;> decide))
    m E _ _ hE (t3_chow_poly_spec .V1 1 m) ?_ ?_
  · refine disjoint_R_eff_E [0] [(.P4, 1), (.P6, 1)] E ?_ ?_
    · intro l hl; rcases List.mem_singleton.mp hl with rfl
      exact (hE.disjoint_RLineF_of_chowW_ne_zero hpoly 0 0 3 1 one_ne_zero goldLine_Q7_eq_smul_0
        (by simpa using t3ChowW_ne_zero_of_mod7 .V1 m 0 1 3 (by decide +kernel))).symm
    · intro bk hbk
      rcases List.mem_cons.mp hbk with rfl | hbk
      · exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P4 0 (0 : ℚ_[7]) (by simpa using t3ChowW_pt_ne_zero_of_mod7 .V1 .P4 m 0 0 (by decide +kernel))
      · rcases List.mem_singleton.mp hbk with rfl
        exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P6 0 (1 : ℚ_[7]) (by simpa using t3ChowW_pt_ne_zero_of_mod7 .V1 .P6 m 0 1 (by decide +kernel))
  · intro j m'; fin_cases j
    · exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P2 m' (0 : ℚ_[7]) (by simpa using t3ChowW_pt_ne_zero_of_mod7 .V1 .P2 m m' 0 (by decide +kernel))
    · exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .V0 m' (0 : ℚ_[7]) (by simpa using t3ChowW_pt_ne_zero_of_mod7 .V1 .V0 m m' 0 (by decide +kernel))
    · exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .V2 m' (0 : ℚ_[7]) (by simpa using t3ChowW_pt_ne_zero_of_mod7 .V1 .V2 m m' 0 (by decide +kernel))

private def t2V1_invD5 : ModSer5 := ⟨4484, 657, 10539, 3474, 14967⟩
private def t2V1_pw5 : Fin 3 → ModSer5 := ![⟨13165, 14835, 2141, 4048, 14539⟩, ⟨8350, 5945, 8927, 2015, 3434⟩, ⟨4482, 278, 5131, 4858, 11262⟩]
private def t2V1_qv5 : Fin 3 → ModSer5 := ![⟨814, 14737, 1388, 16026, 2105⟩, ⟨1417, 16419, 11263, 13812, 16104⟩, ⟨16459, 4409, 8395, 6587, 12678⟩]
private def t2V1_invDisc5 : ModSer5 := ⟨15490, 5805, 14004, 356, 6141⟩
private def t2V1_va5 : Fin 3 → ModSer5 := ![⟨3228, 459, 13449, 6611, 9979⟩, ⟨1955, 15153, 3327, 14754, 4932⟩, ⟨10833, 5839, 68, 7756, 11750⟩]
private def t2V1_FPw5 : Stage2.V 3 ModSer5 := mkV3 ⟨13165, 14835, 2141, 4048, 14539⟩ ⟨14231, 29, 15350, 14159, 13437⟩ ⟨5774, 5974, 7470, 16174, 64⟩ ⟨10256, 6252, 12601, 4225, 11326⟩ ⟨12562, 8143, 2897, 5389, 1623⟩ ⟨6788, 2169, 12234, 6022, 1559⟩ ⟨9191, 4251, 16199, 10921, 12428⟩ ⟨11276, 2447, 558, 10880, 12821⟩ ⟨16271, 9226, 8071, 10662, 16427⟩ ⟨14187, 11030, 6905, 10703, 16034⟩
private def t2V1_B : Fin 3 → Disk11 := ![.P1, .V0, .V1]
private def t2V1_m4 : Fin 3 → ℕ := ![2251, 0, 1079]
private def t2V1_s5 : Fin 3 → ModSer5 := ![⟨0, 10775, 8039, 5136, 686⟩, ⟨0, 9131, 0, 16701, 4905⟩, ⟨0, 14104, 10438, 12921, 12655⟩]
private def v1_Lsec5 : Stage2.V 1 ModSer5 := Stage2.linFormV1 ⟨15012, 11395, 7308, 13933, 3793⟩ ⟨9347, 2709, 3130, 15795, 8862⟩ ⟨9255, 2703, 6369, 3886, 4152⟩
private def v1_Lsec_m4_1 : ℕ := 1844
private def v1_Lsec_m4_2 : ℕ := 1493
private def v1_Lsec_s5_1 : ModSer5 := ⟨0, 8696, 12690, 14286, 7349⟩
private def v1_Lsec_s5_2 : ModSer5 := ⟨0, 16766, 8669, 12950, 2706⟩
private def v1_Lsec_eval5 : ModSer5 := ⟨7777, 15628, 1860, 16684, 11540⟩
private def v1_Lsec_P05 : ModSer5 := ⟨15012, 11395, 7308, 13933, 3793⟩
private def v1_F4_5 : ModSer5 := ⟨11060, 5254, 8392, 4104, 159⟩
private def v1_psi2N5 : ModSer5 := ⟨12140, 16678, 1393, 8670, 5080⟩
private def v1_psi2D_rest5 : ModSer5 := ⟨3102, 4893, 6148, 6976, 5525⟩
private def v1_L1_5 : ModSer5 := ⟨12240, 11831, 12790, 7653, 13998⟩

private lemma toModSer5_fPw_V1 : ∀ e, toModSer5 (fPwCubicPS .V1 2 e) = t2V1_FPw5 e := by
  have hPw := (toModSer5_t2PwQv .V1 2 t2V1_invD5 (by decide +kernel)
    t2V1_pw5 t2V1_qv5 (by intro i; fin_cases i <;> decide +kernel) (by intro i; fin_cases i <;> decide +kernel)).1
  have hmap : Stage2.mapV 3 toModSer5 (fPwCubicPS .V1 2) = t2V1_FPw5 := by
    unfold fPwCubicPS
    simp only [Stage2.mapV_add, Stage2.mapV_smul, Stage2.mapV_mulV 1 2, Stage2.mapV_mulV 1 1, hPw]
    have hW : Stage2.mapV 1 toModSer5 (Stage2.linFormV1 0 1 (PowerSeries.C ((2 : ℤ) : ℤ_[7]))) =
        Stage2.linFormV1 (0 : ModSer5) 1 (2 : ModSer5) := by
      unfold Stage2.linFormV1
      simp only [Stage2.mapV_add, Stage2.mapV_smul, Stage2.mapV_monToV, map_zero, map_one, toModSer5_C_int]; rfl
    have hL : Stage2.mapV 1 toModSer5 (Stage2.linFormV1 (1 : PowerSeries ℤ_[7]) 1 1) =
        Stage2.linFormV1 (1 : ModSer5) 1 1 := by
      unfold Stage2.linFormV1
      simp only [Stage2.mapV_add, Stage2.mapV_smul, Stage2.mapV_monToV, map_one]
    rw [hW, hL]; decide +kernel
  exact fun e => congrFun hmap e

private lemma h7TinyW343_quad (k : Fin 3) (Q : Disk11) :
    ∃ a b : ZMod (7 ^ 3), ∀ y : ZMod (7 ^ 3), h7TinyW343 k Q y = a * y + b * y ^ 2 := by
  refine ⟨7 * mod5To343 ((nuWBasis4 k Q).coeff 0) +
      ∑ i : Fin 3, mod4To343 (alphaBasis4 k i) * (7 * mod5To343 (diskOmega5 Q i).c0),
    196 * mod5To343 ((nuWBasis4 k Q).coeff 1) +
      ∑ i : Fin 3, mod4To343 (alphaBasis4 k i) * (196 * mod5To343 (diskOmega5 Q i).c1), fun y => ?_⟩
  unfold h7TinyW343; simp only [add_mul, Finset.sum_mul, mul_add, mul_assoc, Finset.sum_add_distrib]; ring

private lemma h7TinyBaseAltRat343_quad (Q B : Disk11) :
    ∃ a b : ZMod (7 ^ 3), ∀ y : ZMod (7 ^ 3), h7TinyBaseAltRat343 Q B y = a * y + b * y ^ 2 := by
  have hw := fun k : Fin 3 => h7TinyW343_quad k B
  choose aw bw hwb using hw
  let d := dlogModSerN4_of_N9 (wAltOrd Q B) (wAltOrd_le_four Q B) (ofList9 (wAlt9LNum Q B)) (ofList9 (wAlt9LDen Q B))
  refine ⟨(∑ k : Fin 3, (aRatInt Q k : ZMod (7 ^ 3)) * aw k) + 7 * mod5To343 (d.coeff 0),
    (∑ k : Fin 3, (aRatInt Q k : ZMod (7 ^ 3)) * bw k) + 196 * mod5To343 (d.coeff 1), fun y => ?_⟩
  unfold h7TinyBaseAltRat343; dsimp only [d]
  simp only [hwb, mul_add, Finset.sum_add_distrib, add_mul, Finset.sum_mul, mul_assoc]; ring

private lemma h7TinyBaseOffset343_quad (B : Disk11) :
    ∃ a b : ZMod (7 ^ 3), ∀ y : ZMod (7 ^ 3), h7TinyBaseOffset343 B y = a * y + b * y ^ 2 := by
  have hr := fun Q : Disk11 => h7TinyBaseAltRat343_quad Q B
  choose ar br hrb using hr
  let c := coords9L B; let x := c.1; let yL := c.2.1; let z := c.2.2; let l1 := add9L (add9L x yL) z
  cases B with
  | P1 =>
    let d := dlogModSerN4_of_N9 0 (by omega) (ofList9 (sub9L (sub9L x yL) z)) (ofList9 l1)
    exact ⟨7 * mod5To343 (d.coeff 0) - 2 * ar .P2 - ar .P3 - ar .P6,
      196 * mod5To343 (d.coeff 1) - 2 * br .P2 - br .P3 - br .P6,
      fun y => by unfold h7TinyBaseOffset343; dsimp only [c, x, yL, z, l1, d] at *; simp only [hrb]; ring⟩
  | P3 =>
    let l0 := add9L yL (scale9L 3 z)
    let d := dlogModSerN4_of_N9 0 (by omega) (ofList9 (mul9L z l1)) (ofList9 (mul9L l0 l0))
    exact ⟨7 * mod5To343 (d.coeff 0) - ar .P1 - ar .P2,
      196 * mod5To343 (d.coeff 1) - br .P1 - br .P2,
      fun y => by unfold h7TinyBaseOffset343; dsimp only [c, x, yL, z, l1, l0, d] at *; simp only [hrb]; ring⟩
  | P4 | P5 =>
    let d := dlogModSerN4_of_N9 0 (by omega) (ofList9 (sub9L (sub9L x yL) z)) (ofList9 l1)
    exact ⟨7 * mod5To343 (d.coeff 0) - 2 * ar .P2 - ar .P3 - ar .P6,
      196 * mod5To343 (d.coeff 1) - 2 * br .P2 - br .P3 - br .P6,
      fun y => by unfold h7TinyBaseOffset343; dsimp only [c, x, yL, z, l1, d] at *; simp only [hrb, ↓reduceIte, or_true, true_or]; ring⟩
  | P0 | P2 | P6 | V0 | V1 | V2 | V3 =>
    let d := dlogModSerN4_of_N9 0 (by omega) (ofList9 (sub9L x z)) (ofList9 l1)
    exact ⟨7 * mod5To343 (d.coeff 0) - ar .P1 - ar .P3 - ar .P4 - ar .P5,
      196 * mod5To343 (d.coeff 1) - br .P1 - br .P3 - br .P4 - br .P5,
      fun y => by unfold h7TinyBaseOffset343; dsimp only [c, x, yL, z, l1, d] at *; simp only [hrb, reduceCtorEq, or_self, ↓reduceIte]; ring⟩

private lemma h7TinyBaseAlt343_vac_quad (Qv B : Disk11)
    (hV : Qv = .V0 ∨ Qv = .V1 ∨ Qv = .V2 ∨ Qv = .V3) :
    ∃ a b : ZMod (7 ^ 3), ∀ y : ZMod (7 ^ 3), h7TinyBaseAlt343 Qv B y = a * y + b * y ^ 2 := by
  have hr := fun r : Fin 7 => h7TinyBaseAltRat343_quad (ratDisk r) B
  choose ar br hrb using hr
  rcases h7TinyBaseOffset343_quad B with ⟨ao, bo, hob⟩
  let idx := vacComboFor Qv B
  let aL := ∑ i : Fin 6, if vacComboLC idx i = 0 then (0 : ZMod (7 ^ 3)) else
    (vacComboLC idx i : ZMod (7 ^ 3)) * (7 * mod5To343 ((dlogModSerN4_of_N9 (vacLineOrd i B) (vacLineOrd_le_four i B)
      (ofList9 (vacLineNum9L i B)) (ofList9 (vacLineDen9L i B))).coeff 0))
  let bL := ∑ i : Fin 6, if vacComboLC idx i = 0 then (0 : ZMod (7 ^ 3)) else
    (vacComboLC idx i : ZMod (7 ^ 3)) * (196 * mod5To343 ((dlogModSerN4_of_N9 (vacLineOrd i B) (vacLineOrd_le_four i B)
      (ofList9 (vacLineNum9L i B)) (ofList9 (vacLineDen9L i B))).coeff 1))
  let aR := ∑ r : Fin 7, if vacComboRC idx r = 0 then (0 : ZMod (7 ^ 3)) else (vacComboRC idx r : ZMod (7 ^ 3)) * ar r
  let bR := ∑ r : Fin 7, if vacComboRC idx r = 0 then (0 : ZMod (7 ^ 3)) else (vacComboRC idx r : ZMod (7 ^ 3)) * br r
  let aT := ∑ t : Fin 10, if vacComboTC idx t = 0 then (0 : ZMod (7 ^ 3)) else
    (vacComboTC idx t : ZMod (7 ^ 3)) * (49 * mod5To343 (bidiffMod4 B (vacTinyDisk t)).r0.c0 * (vacTinyM4Nat t : ZMod (7 ^ 3)))
  refine ⟨mod5To343 (vacComboInv5 idx) * (aL - aR - (vacComboOff idx : ZMod (7 ^ 3)) * ao - aT),
    mod5To343 (vacComboInv5 idx) * (bL - bR - (vacComboOff idx : ZMod (7 ^ 3)) * bo), fun y => ?_⟩
  have hsL : (∑ i : Fin 6, if vacComboLC idx i = 0 then (0 : ZMod (7 ^ 3)) else
      let d := dlogModSerN4_of_N9 (vacLineOrd i B) (vacLineOrd_le_four i B) (ofList9 (vacLineNum9L i B)) (ofList9 (vacLineDen9L i B))
      (vacComboLC idx i : ZMod (7 ^ 3)) * (7 * mod5To343 (d.coeff 0) * y + 196 * mod5To343 (d.coeff 1) * y ^ 2)) =
      aL * y + bL * y ^ 2 := by
    dsimp only [aL, bL]; rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
  have hsR : (∑ r : Fin 7, if vacComboRC idx r = 0 then (0 : ZMod (7 ^ 3)) else
      (vacComboRC idx r : ZMod (7 ^ 3)) * h7TinyBaseAltRat343 (ratDisk r) B y) =
      aR * y + bR * y ^ 2 := by
    dsimp only [aR, bR]; rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => by
      split_ifs
      · ring
      · rw [hrb]; ring
  have hsT : (∑ t : Fin 10, if vacComboTC idx t = 0 then (0 : ZMod (7 ^ 3)) else
      (vacComboTC idx t : ZMod (7 ^ 3)) * (49 * mod5To343 (bidiffMod4 B (vacTinyDisk t)).r0.c0 * y * (vacTinyM4Nat t : ZMod (7 ^ 3)))) =
      aT * y := by
    dsimp only [aT]; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => by split_ifs <;> ring
  have hdef : h7TinyBaseAlt343 Qv B y =
      mod5To343 (vacComboInv5 idx) *
        ((∑ i : Fin 6, if vacComboLC idx i = 0 then (0 : ZMod (7 ^ 3)) else
            let d := dlogModSerN4_of_N9 (vacLineOrd i B) (vacLineOrd_le_four i B) (ofList9 (vacLineNum9L i B)) (ofList9 (vacLineDen9L i B))
            (vacComboLC idx i : ZMod (7 ^ 3)) * (7 * mod5To343 (d.coeff 0) * y + 196 * mod5To343 (d.coeff 1) * y ^ 2)) -
         (∑ r : Fin 7, if vacComboRC idx r = 0 then (0 : ZMod (7 ^ 3)) else
            (vacComboRC idx r : ZMod (7 ^ 3)) * h7TinyBaseAltRat343 (ratDisk r) B y) -
         (vacComboOff idx : ZMod (7 ^ 3)) * h7TinyBaseOffset343 B y -
         (∑ t : Fin 10, if vacComboTC idx t = 0 then (0 : ZMod (7 ^ 3)) else
            (vacComboTC idx t : ZMod (7 ^ 3)) * (49 * mod5To343 (bidiffMod4 B (vacTinyDisk t)).r0.c0 * y * (vacTinyM4Nat t : ZMod (7 ^ 3))))) := by
    rcases hV with rfl | rfl | rfl | rfl <;> rfl
  rw [hdef, hsL, hsR, hsT, hob]; ring

private lemma h7TinyBaseAlt343_quad (Q B : Disk11) :
    ∃ a b : ZMod (7 ^ 3), ∀ y : ZMod (7 ^ 3), h7TinyBaseAlt343 Q B y = a * y + b * y ^ 2 := by
  cases Q with
  | P0 | P1 | P2 | P3 | P4 | P5 | P6 => exact h7TinyBaseAltRat343_quad _ B
  | V0 => exact h7TinyBaseAlt343_vac_quad .V0 B (Or.inl rfl)
  | V1 => exact h7TinyBaseAlt343_vac_quad .V1 B (Or.inr (Or.inl rfl))
  | V2 => exact h7TinyBaseAlt343_vac_quad .V2 B (Or.inr (Or.inr (Or.inl rfl)))
  | V3 => exact h7TinyBaseAlt343_vac_quad .V3 B (Or.inr (Or.inr (Or.inr rfl)))

private lemma eq_quad343 {f : ZMod (7 ^ 3) → ZMod (7 ^ 3)} (hq : ∃ a b, ∀ y, f y = a * y + b * y ^ 2)
    (a0 b0 : ZMod (7 ^ 3)) (h1 : f 1 = a0 + b0) (hm1 : f (-1) = -a0 + b0) (y : ZMod (7 ^ 3)) :
    f y = a0 * y + b0 * y ^ 2 := by
  rcases hq with ⟨a, b, hf⟩
  have h1' := hf 1; have hm1' := hf (-1); rw [h1] at h1'; rw [hm1] at hm1'
  have hinv2 : (172 : ZMod (7 ^ 3)) * 2 = 1 := by decide
  have ha : a = a0 := by linear_combination 172 * (hm1' - h1') - (a - a0) * hinv2
  have hb : b = b0 := by linear_combination -172 * (h1' + hm1') - (b - b0) * hinv2
  rw [hf y, ha, hb]

private def v1Base343 (B : Disk11) (y : ZMod (7 ^ 3)) : ZMod (7 ^ 3) :=
  mod5To343 (h7BaseDiv0BaseAlt5 B .V1) + h7TinyBaseAlt343 B .V1 y

private def v1Tiny343 (B : Disk11) (y yB : ZMod (7 ^ 3)) : ZMod (7 ^ 3) :=
  h7TinyBaseAlt343 .V1 B yB - h7TinyBaseAlt343 .P0 B yB +
  49 * mod5To343 (bidiffMod4 .V1 B).r0.c0 * y * yB

private def v1Eval343 (s : ModSer5) (y : ZMod (7 ^ 3)) : ZMod (7 ^ 3) :=
  mod5To343 s.c0 + 7 * mod5To343 s.c1 * y + 49 * mod5To343 s.c2 * y ^ 2

private def v1DivLin343 (s : ModSer5) (m4 : ℕ) (y : ZMod (7 ^ 3)) : ZMod (7 ^ 3) :=
  let t : ZMod (7 ^ 3) := 7 * (m4 : ZMod (7 ^ 3))
  (mod5To343 s.c1 + t * mod5To343 s.c2 + t ^ 2 * mod5To343 s.c3) +
  7 * (mod5To343 s.c2 + t * mod5To343 s.c3) * y +
  49 * mod5To343 s.c3 * y ^ 2

private def v1H2_343 (y : ZMod (7 ^ 3)) : ZMod (7 ^ 3) :=
  let mT2_0 := henselM343 (t2V1_m4 0) (t2V1_s5 0) y
  let mT2_1 := henselM343 (t2V1_m4 1) (t2V1_s5 1) y
  let mr1 := henselM343 v1_Lsec_m4_1 v1_Lsec_s5_1 y
  let mr2 := henselM343 v1_Lsec_m4_2 v1_Lsec_s5_2 y
  let mT3_0 := henselM343 (t3V1_m4 0) (t3V1_s5 0) y
  let mT3_1 := henselM343 (t3V1_m4 1) (t3V1_s5 1) y
  let mT3_2 := henselM343 (t3V1_m4 2) (t3V1_s5 2) y
  let hOff := mod5To343 (h7BaseDiv0BaseOffset5 .V1) + h7TinyBaseOffset343 .V1 y
  let logN := v1Eval343 t3V1_fP05 y * (v1Eval343 v1_L1_5 y) ^ 2 *
    v1DivLin343 v1_Lsec_eval5 1341 y * v1Eval343 v1_psi2N5 y
  let logD := v1Eval343 t3V1_fQ5 y * v1Eval343 v1_Lsec_P05 y *
    v1DivLin343 v1_F4_5 1341 y * v1Eval343 v1_psi2D_rest5 y
  let hT3_noLog := (-2 : ZMod (7 ^ 3)) * hOff -
    (v1Base343 .P4 y + v1Base343 .P6 y) -
    ((v1Base343 .P2 y + v1Tiny343 .P2 y mT3_0) +
     (v1Base343 .V0 y + v1Tiny343 .V0 y mT3_1) +
     (v1Base343 .V2 y + v1Tiny343 .V2 y mT3_2))
  let hT2_noLog := -hOff +
    v1Base343 .P1 y + v1Tiny343 .P1 y mT2_0 +
    v1Base343 .V0 y + v1Tiny343 .V0 y mT2_1 -
    v1Base343 .P4 y - v1Base343 .P6 y - v1Tiny343 .P6 y mr1 -
    v1Base343 .V2 y - v1Tiny343 .V2 y mr2;
  -(hT3_noLog - hT2_noLog - v1Base343 .P1 y + 2 * v1Base343 .P2 y - 2 * v1Base343 .P4 y) +
    log7Mod343 (logN * logD⁻¹) - globalQ2Disk343 .V1 y

private def v1Base343_fast (B : Disk11) (y : ZMod (7 ^ 3)) : ZMod (7 ^ 3) :=
  match B with
  | .P1 => 154 + 112 * y + 147 * y ^ 2
  | .P2 => 168 + 210 * y + 49 * y ^ 2
  | .P4 => 140 + 210 * y + 147 * y ^ 2
  | .P6 => 105 + 140 * y + 0 * y ^ 2
  | .V0 => 42 + 294 * y + 147 * y ^ 2
  | .V2 => 35 + 147 * y + 245 * y ^ 2
  | _ => 0

private def v1Tiny343_fast (B : Disk11) (y yB : ZMod (7 ^ 3)) : ZMod (7 ^ 3) :=
  (match B with
  | .P1 => (84 * yB + 49 * yB ^ 2) - (14 * yB + 196 * yB ^ 2)
  | .P2 => (266 * yB + 294 * yB ^ 2) - (329 * yB + 0 * yB ^ 2)
  | .P6 => (189 * yB + 147 * yB ^ 2) - (245 * yB + 294 * yB ^ 2)
  | .V0 => (105 * yB + 245 * yB ^ 2) - (14 * yB + 196 * yB ^ 2)
  | .V2 => (42 * yB + 147 * yB ^ 2) - (224 * yB + 147 * yB ^ 2)
  | _ => 0) + 49 * mod5To343 (bidiffMod4 .V1 B).r0.c0 * y * yB

private def v1H2_343_fast (y : ZMod (7 ^ 3)) : ZMod (7 ^ 3) :=
  let mT2_0 := henselM343 (t2V1_m4 0) (t2V1_s5 0) y
  let mT2_1 := henselM343 (t2V1_m4 1) (t2V1_s5 1) y
  let mr1 := henselM343 v1_Lsec_m4_1 v1_Lsec_s5_1 y
  let mr2 := henselM343 v1_Lsec_m4_2 v1_Lsec_s5_2 y
  let mT3_0 := henselM343 (t3V1_m4 0) (t3V1_s5 0) y
  let mT3_1 := henselM343 (t3V1_m4 1) (t3V1_s5 1) y
  let mT3_2 := henselM343 (t3V1_m4 2) (t3V1_s5 2) y
  let hOff : ZMod (7 ^ 3) := 210 + 273 * y + 0 * y ^ 2
  let logN := v1Eval343 t3V1_fP05 y * (v1Eval343 v1_L1_5 y) ^ 2 *
    v1DivLin343 v1_Lsec_eval5 1341 y * v1Eval343 v1_psi2N5 y
  let logD := v1Eval343 t3V1_fQ5 y * v1Eval343 v1_Lsec_P05 y *
    v1DivLin343 v1_F4_5 1341 y * v1Eval343 v1_psi2D_rest5 y
  let hT3_noLog := (-2 : ZMod (7 ^ 3)) * hOff -
    (v1Base343_fast .P4 y + v1Base343_fast .P6 y) -
    ((v1Base343_fast .P2 y + v1Tiny343_fast .P2 y mT3_0) +
     (v1Base343_fast .V0 y + v1Tiny343_fast .V0 y mT3_1) +
     (v1Base343_fast .V2 y + v1Tiny343_fast .V2 y mT3_2))
  let hT2_noLog := -hOff +
    v1Base343_fast .P1 y + v1Tiny343_fast .P1 y mT2_0 +
    v1Base343_fast .V0 y + v1Tiny343_fast .V0 y mT2_1 -
    v1Base343_fast .P4 y - v1Base343_fast .P6 y - v1Tiny343_fast .P6 y mr1 -
    v1Base343_fast .V2 y - v1Tiny343_fast .V2 y mr2;
  -(hT3_noLog - hT2_noLog - v1Base343_fast .P1 y + 2 * v1Base343_fast .P2 y - 2 * v1Base343_fast .P4 y) +
    log7Mod343 (logN * logD⁻¹) - globalQ2Disk343 .V1 y

private lemma v1Base343_P1 (y : ZMod (7 ^ 3)) : v1Base343 .P1 y = v1Base343_fast .P1 y := by
  unfold v1Base343 v1Base343_fast
  rw [show mod5To343 (h7BaseDiv0BaseAlt5 .P1 .V1) = 154 from by decide +kernel,
      eq_quad343 (h7TinyBaseAlt343_quad .P1 .V1) 112 147 (by decide +kernel) (by decide +kernel) y]; ring

private lemma v1Base343_P2 (y : ZMod (7 ^ 3)) : v1Base343 .P2 y = v1Base343_fast .P2 y := by
  unfold v1Base343 v1Base343_fast
  rw [show mod5To343 (h7BaseDiv0BaseAlt5 .P2 .V1) = 168 from by decide +kernel,
      eq_quad343 (h7TinyBaseAlt343_quad .P2 .V1) 210 49 (by decide +kernel) (by decide +kernel) y]; ring

private lemma v1Base343_P4 (y : ZMod (7 ^ 3)) : v1Base343 .P4 y = v1Base343_fast .P4 y := by
  unfold v1Base343 v1Base343_fast
  rw [show mod5To343 (h7BaseDiv0BaseAlt5 .P4 .V1) = 140 from by decide +kernel,
      eq_quad343 (h7TinyBaseAlt343_quad .P4 .V1) 210 147 (by decide +kernel) (by decide +kernel) y]; ring

private lemma v1Base343_P6 (y : ZMod (7 ^ 3)) : v1Base343 .P6 y = v1Base343_fast .P6 y := by
  unfold v1Base343 v1Base343_fast
  rw [show mod5To343 (h7BaseDiv0BaseAlt5 .P6 .V1) = 105 from by decide +kernel,
      eq_quad343 (h7TinyBaseAlt343_quad .P6 .V1) 140 0 (by decide +kernel) (by decide +kernel) y]; ring

private lemma v1Base343_V0_c0 : mod5To343 (h7BaseDiv0BaseAlt5 .V0 .V1) = 42 := by decide +kernel
private lemma v1Base343_V0_p1 : h7TinyBaseAlt343 .V0 .V1 1 = 294 + 147 := by decide +kernel
private lemma v1Base343_V0_m1 : h7TinyBaseAlt343 .V0 .V1 (-1) = -294 + 147 := by decide +kernel

private lemma v1Base343_V0 (y : ZMod (7 ^ 3)) : v1Base343 .V0 y = v1Base343_fast .V0 y := by
  unfold v1Base343 v1Base343_fast
  rw [v1Base343_V0_c0, eq_quad343 (h7TinyBaseAlt343_quad .V0 .V1) 294 147 v1Base343_V0_p1 v1Base343_V0_m1 y]; ring

private lemma v1Base343_V2_c0 : mod5To343 (h7BaseDiv0BaseAlt5 .V2 .V1) = 35 := by decide +kernel
private lemma v1Base343_V2_p1 : h7TinyBaseAlt343 .V2 .V1 1 = 147 + 245 := by decide +kernel
private lemma v1Base343_V2_m1 : h7TinyBaseAlt343 .V2 .V1 (-1) = -147 + 245 := by decide +kernel

private lemma v1Base343_V2 (y : ZMod (7 ^ 3)) : v1Base343 .V2 y = v1Base343_fast .V2 y := by
  unfold v1Base343 v1Base343_fast
  rw [v1Base343_V2_c0, eq_quad343 (h7TinyBaseAlt343_quad .V2 .V1) 147 245 v1Base343_V2_p1 v1Base343_V2_m1 y]; ring

private lemma v1Base343_eq_fast : ∀ (B : Disk11) (y : ZMod (7 ^ 3)),
    (B = .P1 ∨ B = .P2 ∨ B = .P4 ∨ B = .P6 ∨ B = .V0 ∨ B = .V2) →
    v1Base343 B y = v1Base343_fast B y := by
  intro B y hB
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl
  · exact v1Base343_P1 y
  · exact v1Base343_P2 y
  · exact v1Base343_P4 y
  · exact v1Base343_P6 y
  · exact v1Base343_V0 y
  · exact v1Base343_V2 y

private lemma v1Tiny343_P1 (y yB : ZMod (7 ^ 3)) : v1Tiny343 .P1 y yB = v1Tiny343_fast .P1 y yB := by
  unfold v1Tiny343 v1Tiny343_fast
  rw [eq_quad343 (h7TinyBaseAlt343_quad .V1 .P1) 84 49 (by decide +kernel) (by decide +kernel) yB,
      eq_quad343 (h7TinyBaseAlt343_quad .P0 .P1) 14 196 (by decide +kernel) (by decide +kernel) yB]

private lemma v1Tiny343_P2 (y yB : ZMod (7 ^ 3)) : v1Tiny343 .P2 y yB = v1Tiny343_fast .P2 y yB := by
  unfold v1Tiny343 v1Tiny343_fast
  rw [eq_quad343 (h7TinyBaseAlt343_quad .V1 .P2) 266 294 (by decide +kernel) (by decide +kernel) yB,
      eq_quad343 (h7TinyBaseAlt343_quad .P0 .P2) 329 0 (by decide +kernel) (by decide +kernel) yB]

private lemma v1Tiny343_P6 (y yB : ZMod (7 ^ 3)) : v1Tiny343 .P6 y yB = v1Tiny343_fast .P6 y yB := by
  unfold v1Tiny343 v1Tiny343_fast
  rw [eq_quad343 (h7TinyBaseAlt343_quad .V1 .P6) 189 147 (by decide +kernel) (by decide +kernel) yB,
      eq_quad343 (h7TinyBaseAlt343_quad .P0 .P6) 245 294 (by decide +kernel) (by decide +kernel) yB]

private lemma v1Tiny343_V0 (y yB : ZMod (7 ^ 3)) : v1Tiny343 .V0 y yB = v1Tiny343_fast .V0 y yB := by
  unfold v1Tiny343 v1Tiny343_fast
  rw [eq_quad343 (h7TinyBaseAlt343_quad .V1 .V0) 105 245 (by decide +kernel) (by decide +kernel) yB,
      eq_quad343 (h7TinyBaseAlt343_quad .P0 .V0) 14 196 (by decide +kernel) (by decide +kernel) yB]

private lemma v1Tiny343_V2 (y yB : ZMod (7 ^ 3)) : v1Tiny343 .V2 y yB = v1Tiny343_fast .V2 y yB := by
  unfold v1Tiny343 v1Tiny343_fast
  rw [eq_quad343 (h7TinyBaseAlt343_quad .V1 .V2) 42 147 (by decide +kernel) (by decide +kernel) yB,
      eq_quad343 (h7TinyBaseAlt343_quad .P0 .V2) 224 147 (by decide +kernel) (by decide +kernel) yB]

private lemma v1Tiny343_eq_fast : ∀ (B : Disk11) (y yB : ZMod (7 ^ 3)),
    (B = .P1 ∨ B = .P2 ∨ B = .P6 ∨ B = .V0 ∨ B = .V2) →
    v1Tiny343 B y yB = v1Tiny343_fast B y yB := by
  intro B y yB hB
  rcases hB with rfl | rfl | rfl | rfl | rfl
  · exact v1Tiny343_P1 y yB
  · exact v1Tiny343_P2 y yB
  · exact v1Tiny343_P6 y yB
  · exact v1Tiny343_V0 y yB
  · exact v1Tiny343_V2 y yB

private lemma v1_no_root_mod343_fast : ∀ y : ZMod (7 ^ 3), v1H2_343_fast y ≠ 0 := by decide +kernel

private lemma v1_no_root_mod343 : ∀ y : ZMod (7 ^ 3), v1H2_343 y ≠ 0 := fun y => by
  have heq : v1H2_343 y = v1H2_343_fast y := by
    unfold v1H2_343 v1H2_343_fast
    have hoff : mod5To343 (h7BaseDiv0BaseOffset5 .V1) + h7TinyBaseOffset343 .V1 y =
        (210 : ZMod (7 ^ 3)) + 273 * y + 0 * y ^ 2 := by
      rw [show mod5To343 (h7BaseDiv0BaseOffset5 .V1) = 210 from by decide +kernel,
          eq_quad343 (h7TinyBaseOffset343_quad .V1) 273 0 (by decide +kernel) (by decide +kernel) y]; ring
    simp only [hoff,
      v1Base343_eq_fast .P1 y (by decide), v1Base343_eq_fast .P2 y (by decide),
      v1Base343_eq_fast .P4 y (by decide), v1Base343_eq_fast .P6 y (by decide),
      v1Base343_eq_fast .V0 y (by decide), v1Base343_eq_fast .V2 y (by decide),
      v1Tiny343_eq_fast .P1 y _ (by decide), v1Tiny343_eq_fast .P2 y _ (by decide),
      v1Tiny343_eq_fast .P6 y _ (by decide), v1Tiny343_eq_fast .V0 y _ (by decide),
      v1Tiny343_eq_fast .V2 y _ (by decide)]
  rw [heq]; exact v1_no_root_mod343_fast y

private lemma v1_mstar_fPw_zero (m_star : ℤ_[7])
    (hF4_s : qcF4Prim (diskParam .V1 m_star).1 (diskParam .V1 m_star).2.1 (diskParam .V1 m_star).2.2 = 0) :
    Stage2.evalV 3 (Stage2.mapV 3 (evalPS (7 * m_star) (dvd_mul_right 7 m_star)) (fPwCubicPS .V1 2))
      (diskParam .V1 m_star).1 (diskParam .V1 m_star).2.1 (diskParam .V1 m_star).2.2 = 0 := by
  let p_s := diskParam .V1 m_star
  let evS := evalPS (7 * m_star) (dvd_mul_right 7 m_star)
  have hsyz := qcF4Prim_T2_fixed_syzygy_lam2 p_s.1 p_s.2.1 p_s.2.2 (qfPoly_diskParam .V1 m_star) hF4_s
  have hzu : PadicInt.toZMod (p_s.2.2 ^ 4 * (p_s.2.1 - p_s.2.2)) ≠ 0 := by
    have hry : PadicInt.toZMod p_s.2.1 = (diskMod7Coords .V1).2.1 := by
      change PadicInt.toZMod (evalPS (7 * m_star) (dvd_mul_right 7 m_star) (diskSpec .V1).yPS) = _
      rw [toZMod_evalPS, ← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec .V1).coeff0_coords.2.1, (toZMod_diskSpec_coords .V1).2.1]
    have hrz : PadicInt.toZMod p_s.2.2 = (diskMod7Coords .V1).2.2 := by
      change PadicInt.toZMod (evalPS (7 * m_star) (dvd_mul_right 7 m_star) (diskSpec .V1).zPS) = _
      rw [toZMod_evalPS, ← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec .V1).coeff0_coords.2.2, (toZMod_diskSpec_coords .V1).2.2]
    rw [map_mul, map_pow, map_sub, hry, hrz]; decide
  have hfac0 : t2DenW p_s.1 p_s.2.1 p_s.2.2 * (p_s.2.1 + 2 * p_s.2.2) ^ 3 +
      -(t2E1yw p_s.1 p_s.2.1 p_s.2.2 + 2 * t2E1w p_s.1 p_s.2.1 p_s.2.2) * (p_s.2.1 + 2 * p_s.2.2) ^ 2 * (p_s.1 + p_s.2.1 + p_s.2.2) +
      (t2E2yw p_s.1 p_s.2.1 p_s.2.2 + 2 * qcT2M11w p_s.1 p_s.2.1 p_s.2.2 + 4 * t2E2w p_s.1 p_s.2.1 p_s.2.2) * (p_s.2.1 + 2 * p_s.2.2) * (p_s.1 + p_s.2.1 + p_s.2.2) ^ 2 +
      -(t2E3yw p_s.1 p_s.2.1 p_s.2.2 + 2 * qcT2M12w p_s.1 p_s.2.1 p_s.2.2 + 4 * qcT2M21w p_s.1 p_s.2.1 p_s.2.2 + 8 * t2E3w p_s.1 p_s.2.1 p_s.2.2) * (p_s.1 + p_s.2.1 + p_s.2.2) ^ 3 = 0 :=
    (mul_eq_zero.mp hsyz).resolve_left (fun h0 => hzu (by rw [h0, map_zero]))
  have hden_ev : evS (t2DenW (diskSpec .V1).xPS (diskSpec .V1).yPS (diskSpec .V1).zPS) = t2DenW p_s.1 p_s.2.1 p_s.2.2 := by
    dsimp only [evS, p_s]; simp only [t2DenW, map_add, map_sub, map_mul, map_pow, map_ofNat]; rfl
  let uInv := evS (invUnitPS (t2DenW (diskSpec .V1).xPS (diskSpec .V1).yPS (diskSpec .V1).zPS) (t2DenW_toZMod_ne_zero .V1))
  have hinv_mul : uInv * t2DenW p_s.1 p_s.2.1 p_s.2.2 = 1 := by
    have h := congrArg evS (invUnitPS_mul (t2DenW (diskSpec .V1).xPS (diskSpec .V1).yPS (diskSpec .V1).zPS) (t2DenW_toZMod_ne_zero .V1))
    rw [map_mul, map_one, hden_ev] at h; exact h
  rw [evalV_fPwCubicPS .V1 2 m_star _ _ _ (qfPoly_diskParam .V1 m_star)]
  have he1y : evS (t2E1yw (diskSpec .V1).xPS (diskSpec .V1).yPS (diskSpec .V1).zPS) = t2E1yw p_s.1 p_s.2.1 p_s.2.2 := by
    dsimp only [evS, p_s]; simp only [t2E1yw, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]; rfl
  have he1z : evS (t2E1w (diskSpec .V1).xPS (diskSpec .V1).yPS (diskSpec .V1).zPS) = t2E1w p_s.1 p_s.2.1 p_s.2.2 := by
    dsimp only [evS, p_s]; simp only [t2E1w, map_add, map_sub, map_mul, map_pow, map_ofNat]; rfl
  have he2y : evS (t2E2yw (diskSpec .V1).xPS (diskSpec .V1).yPS (diskSpec .V1).zPS) = t2E2yw p_s.1 p_s.2.1 p_s.2.2 := by
    dsimp only [evS, p_s]; simp only [t2E2yw, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]; rfl
  have he2z : evS (t2E2w (diskSpec .V1).xPS (diskSpec .V1).yPS (diskSpec .V1).zPS) = t2E2w p_s.1 p_s.2.1 p_s.2.2 := by
    dsimp only [evS, p_s]; simp only [t2E2w, map_add, map_sub, map_mul, map_pow, map_ofNat]; rfl
  have hm11 : evS (qcT2M11w (diskSpec .V1).xPS (diskSpec .V1).yPS (diskSpec .V1).zPS) = qcT2M11w p_s.1 p_s.2.1 p_s.2.2 := by
    dsimp only [evS, p_s]; simp only [qcT2M11w, map_add, map_sub, map_mul, map_pow, map_ofNat]; rfl
  have he3y : evS (t2E3yw (diskSpec .V1).xPS (diskSpec .V1).yPS (diskSpec .V1).zPS) = t2E3yw p_s.1 p_s.2.1 p_s.2.2 := by
    dsimp only [evS, p_s]; simp only [t2E3yw, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]; rfl
  have hm12 : evS (qcT2M12w (diskSpec .V1).xPS (diskSpec .V1).yPS (diskSpec .V1).zPS) = qcT2M12w p_s.1 p_s.2.1 p_s.2.2 := by
    dsimp only [evS, p_s]; simp only [qcT2M12w, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]; rfl
  have hm21 : evS (qcT2M21w (diskSpec .V1).xPS (diskSpec .V1).yPS (diskSpec .V1).zPS) = qcT2M21w p_s.1 p_s.2.1 p_s.2.2 := by
    dsimp only [evS, p_s]; simp only [qcT2M21w, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]; rfl
  have he3z : evS (t2E3w (diskSpec .V1).xPS (diskSpec .V1).yPS (diskSpec .V1).zPS) = t2E3w p_s.1 p_s.2.1 p_s.2.2 := by
    dsimp only [evS, p_s]; simp only [t2E3w, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]; rfl
  have h2C : evS (PowerSeries.C ((2 : ℤ) : ℤ_[7])) = 2 := by rw [evalPS_C]; norm_num
  have hPw2 : evS (t2PwPS .V1 2 2) = -(t2E1yw p_s.1 p_s.2.1 p_s.2.2 + 2 * t2E1w p_s.1 p_s.2.1 p_s.2.2) * uInv := by
    change evS (-(_ + _ * _) * _) = _; rw [map_mul, map_neg, map_add, map_mul, he1y, he1z, h2C]
  have hPw1 : evS (t2PwPS .V1 2 1) = (t2E2yw p_s.1 p_s.2.1 p_s.2.2 + 2 * qcT2M11w p_s.1 p_s.2.1 p_s.2.2 + 4 * t2E2w p_s.1 p_s.2.1 p_s.2.2) * uInv := by
    change evS ((_ + _ * _ + _ ^ 2 * _) * _) = _; rw [map_mul, map_add, map_add, map_mul, map_mul, map_pow, he2y, hm11, he2z, h2C]; ring
  have hPw0 : evS (t2PwPS .V1 2 0) = -(t2E3yw p_s.1 p_s.2.1 p_s.2.2 + 2 * qcT2M12w p_s.1 p_s.2.1 p_s.2.2 + 4 * qcT2M21w p_s.1 p_s.2.1 p_s.2.2 + 8 * t2E3w p_s.1 p_s.2.1 p_s.2.2) * uInv := by
    change evS (-(_ + _ * _ + _ ^ 2 * _ + _ ^ 3 * _) * _) = _
    rw [map_mul, map_neg, map_add, map_add, map_add, map_mul, map_mul, map_mul, map_pow, map_pow, he3y, hm12, hm21, he3z, h2C]; ring
  change (p_s.2.1 + 2 * p_s.2.2) ^ 3 + evS (t2PwPS .V1 2 2) * (p_s.2.1 + 2 * p_s.2.2) ^ 2 * (p_s.1 + p_s.2.1 + p_s.2.2) +
      evS (t2PwPS .V1 2 1) * (p_s.2.1 + 2 * p_s.2.2) * (p_s.1 + p_s.2.1 + p_s.2.2) ^ 2 +
      evS (t2PwPS .V1 2 0) * (p_s.1 + p_s.2.1 + p_s.2.2) ^ 3 = 0
  rw [hPw2, hPw1, hPw0]
  linear_combination (p_s.2.1 + 2 * p_s.2.2) ^ 3 * (-hinv_mul) + uInv * hfac0

private lemma v1_T2_secant_bundle (m : ℤ_[7]) (T2_div : Stage2.Div ℚ_[7])
    (hT2 : IsChowWDiv 3 T2_div (t2DenW (diskParam .V1 m).1 (diskParam .V1 m).2.1 (diskParam .V1 m).2.2)
      (fun a b c => qcT2ChowW a b c (diskParam .V1 m).1 (diskParam .V1 m).2.1 (diskParam .V1 m).2.2))
    (hF4 : qcF4Prim (diskParam .V1 m).1 (diskParam .V1 m).2.1 (diskParam .V1 m).2.2 ≠ 0) :
    ∃ (mT2_0 mT2_1 r1 r2 m_star lsecP0m : ℤ_[7]) (Lsec_Q : Stage2.V 1 ℚ_[7])
      (qL_PS qF_PS : PowerSeries ℤ_[7]),
      PadicInt.toZModPow 4 m_star = (1341 : ZMod (7 ^ 4)) ∧
      mod5To4 (PadicInt.toZModPow 5 mT2_0) = mod5To4 (henselM5 (t2V1_m4 0) (t2V1_s5 0) (PadicInt.toZModPow 5 m)) ∧
      mod5To4 (PadicInt.toZModPow 5 mT2_1) = mod5To4 (henselM5 (t2V1_m4 1) (t2V1_s5 1) (PadicInt.toZModPow 5 m)) ∧
      mod5To4 (PadicInt.toZModPow 5 r1) = mod5To4 (henselM5 v1_Lsec_m4_1 v1_Lsec_s5_1 (PadicInt.toZModPow 5 m)) ∧
      mod5To4 (PadicInt.toZModPow 5 r2) = mod5To4 (henselM5 v1_Lsec_m4_2 v1_Lsec_s5_2 (PadicInt.toZModPow 5 m)) ∧
      PadicInt.toZMod lsecP0m ≠ 0 ∧
      mod5To343 (PadicInt.toZModPow 5 lsecP0m) = v1Eval343 v1_Lsec_P05 (mod5To343 (PadicInt.toZModPow 5 m)) ∧
      PadicInt.toZMod (evalPS (7 * m) (dvd_mul_right 7 m) qL_PS) ≠ 0 ∧
      PadicInt.toZMod (evalPS (7 * m) (dvd_mul_right 7 m) qF_PS) ≠ 0 ∧
      mod5To343 (PadicInt.toZModPow 5 (evalPS (7 * m) (dvd_mul_right 7 m) qL_PS)) =
        v1DivLin343 v1_Lsec_eval5 1341 (mod5To343 (PadicInt.toZModPow 5 m)) ∧
      mod5To343 (PadicInt.toZModPow 5 (evalPS (7 * m) (dvd_mul_right 7 m) qF_PS)) =
        v1DivLin343 v1_F4_5 1341 (mod5To343 (PadicInt.toZModPow 5 m)) ∧
      ((7 * m - 7 * m_star : ℤ_[7]) : ℚ_[7]) ≠ 0 ∧
      qcF4Prim (diskParam .V1 m).1 (diskParam .V1 m).2.1 (diskParam .V1 m).2.2 =
        (7 * m - 7 * m_star) * evalPS (7 * m) (dvd_mul_right 7 m) qF_PS ∧
      Stage2.evalV 1 Lsec_Q (diskParam .V1 m).1 (diskParam .V1 m).2.1 (diskParam .V1 m).2.2 =
        ((7 * m - 7 * m_star : ℤ_[7]) : ℚ_[7]) * (evalPS (7 * m) (dvd_mul_right 7 m) qL_PS : ℚ_[7]) ∧
      Stage2.evalV 1 Lsec_Q 1 0 0 = (lsecP0m : ℚ_[7]) ∧
      Disjoint (ptDiv0Q7 .V1 m).1.support (subD0Q7 3 T2_div hT2.deg).1.support ∧
      h7LocQ7 (ptDiv0Q7 .V1 m) (subD0Q7 3 T2_div hT2.deg) =
        log7 ((Stage2.evalV 1 Lsec_Q (diskParam .V1 m).1 (diskParam .V1 m).2.1 (diskParam .V1 m).2.2 /
          (((diskParam .V1 m).1 : ℚ_[7]) + (diskParam .V1 m).2.1 + (diskParam .V1 m).2.2)) /
          Stage2.evalV 1 Lsec_Q 1 0 0) -
        h7LocQ7 (ptDiv0Q7 .V1 m) baseOffsetQ7 +
        h7LocQ7 (ptDiv0Q7 .V1 m) (baseAltQ7 .P1) + h7LocQ7 (ptDiv0Q7 .V1 m) ⟨tinyDiv [(.P1, mT2_0, 0)], degDiv_tinyDiv _⟩ +
        h7LocQ7 (ptDiv0Q7 .V1 m) (baseAltQ7 .V0) + h7LocQ7 (ptDiv0Q7 .V1 m) ⟨tinyDiv [(.V0, mT2_1, 0)], degDiv_tinyDiv _⟩ -
        h7LocQ7 (ptDiv0Q7 .V1 m) (baseAltQ7 .P4) -
        h7LocQ7 (ptDiv0Q7 .V1 m) (baseAltQ7 .P6) - h7LocQ7 (ptDiv0Q7 .V1 m) ⟨tinyDiv [(.P6, r1, 0)], degDiv_tinyDiv _⟩ -
        h7LocQ7 (ptDiv0Q7 .V1 m) (baseAltQ7 .V2) - h7LocQ7 (ptDiv0Q7 .V1 m) ⟨tinyDiv [(.V2, r2, 0)], degDiv_tinyDiv _⟩ := by
  rcases direct_T2_hensel .V1 2 t2V1_invD5 t2V1_pw5 t2V1_qv5 t2V1_invDisc5 t2V1_va5
    (by decide +kernel) (by intro i; fin_cases i <;> decide +kernel) (by intro i; fin_cases i <;> decide +kernel)
    (by decide +kernel) (by intro i; fin_cases i <;> decide +kernel) t2V1_B ![1, 6, 5] (by decide)
    (by intro i; fin_cases i <;> decide +kernel) (by intro i; fin_cases i <;> decide +kernel)
    (fun i => match i with | 0 => ⟨1, by decide +kernel⟩ | 1 => ⟨5, by decide +kernel⟩ | 2 => ⟨2, by decide +kernel⟩) t2V1_FPw5 toModSer5_fPw_V1
    t2V1_m4 t2V1_s5 (by decide) (by intro i; fin_cases i <;> decide +kernel) (by intro i; fin_cases i <;> decide +kernel)
    (by intro i; fin_cases i <;> decide +kernel) (by intro i; fin_cases i <;> decide +kernel) with
    ⟨m0_2, h0_2, h1_2, hm4_2, hs5_2, hT2_all⟩
  rcases hT2_all m T2_div hT2 with ⟨hT2_split, hmT2_4⟩
  let sV1 := henselRootPSFrom 3 (fPwCubicPS .V1 2) (t2V1_B 2) (m0_2 2) (h0_2 2) (h1_2 2)
  let sTildeV1 := henselRootPSFromTilde 3 (fPwCubicPS .V1 2) (t2V1_B 2) (m0_2 2) (h0_2 2) (h1_2 2)
  let mT2_0 : ℤ_[7] := m0_2 0 + m * evalPS (7 * m) (dvd_mul_right 7 m)
    (henselRootPSFromTilde 3 (fPwCubicPS .V1 2) (t2V1_B 0) (m0_2 0) (h0_2 0) (h1_2 0))
  let mT2_1 : ℤ_[7] := m0_2 1 + m * evalPS (7 * m) (dvd_mul_right 7 m)
    (henselRootPSFromTilde 3 (fPwCubicPS .V1 2) (t2V1_B 1) (m0_2 1) (h0_2 1) (h1_2 1))
  let m3 : ℤ_[7] := m0_2 2 + m * evalPS (7 * m) (dvd_mul_right 7 m) sTildeV1
  have hT2_split' : T2_div =
      Finsupp.single (Stage2.ptPlace (diskParamPt .P1 mT2_0)) 1 +
      Finsupp.single (Stage2.ptPlace (diskParamPt .V0 mT2_1)) 1 +
      Finsupp.single (Stage2.ptPlace (diskParamPt .V1 m3)) 1 := by
    rw [hT2_split, Fin.sum_univ_three]; rfl
  have hsV1_0 : PowerSeries.constantCoeff sV1 = 0 := constantCoeff_henselRootPSFrom 3 (fPwCubicPS .V1 2) .V1 (m0_2 2) (h0_2 2) (h1_2 2)
  let x3PS : PowerSeries ℤ_[7] := compPS (shiftPS (m0_2 2) (diskSpec .V1).xPS) sV1 hsV1_0
  let y3PS : PowerSeries ℤ_[7] := compPS (shiftPS (m0_2 2) (diskSpec .V1).yPS) sV1 hsV1_0
  let z3PS : PowerSeries ℤ_[7] := compPS (shiftPS (m0_2 2) (diskSpec .V1).zPS) sV1 hsV1_0
  let LsecPS : Stage2.V 1 (PowerSeries ℤ_[7]) := secLineV1 x3PS y3PS z3PS 1 1 1
  have hLsec5 : ∀ e, toModSer5 (LsecPS e) = v1_Lsec5 e := by
    rcases toModSerN9_coords .V1 with ⟨hx9, hy9, hz9⟩
    have hx3 : toModSer5 x3PS = (shiftModSer9To5 (coordsN9 .V1).1 (t2V1_m4 2)).comp (t2V1_s5 2) := by
      dsimp only [x3PS]; rw [toModSer5_compPS _ _ hsV1_0, toModSer5_shiftPS_eq _ _ (m0_2 2) (t2V1_m4 2) hx9 (hm4_2 2), hs5_2 2]
    have hy3 : toModSer5 y3PS = (shiftModSer9To5 (coordsN9 .V1).2.1 (t2V1_m4 2)).comp (t2V1_s5 2) := by
      dsimp only [y3PS]; rw [toModSer5_compPS _ _ hsV1_0, toModSer5_shiftPS_eq _ _ (m0_2 2) (t2V1_m4 2) hy9 (hm4_2 2), hs5_2 2]
    have hz3 : toModSer5 z3PS = (shiftModSer9To5 (coordsN9 .V1).2.2 (t2V1_m4 2)).comp (t2V1_s5 2) := by
      dsimp only [z3PS]; rw [toModSer5_compPS _ _ hsV1_0, toModSer5_shiftPS_eq _ _ (m0_2 2) (t2V1_m4 2) hz9 (hm4_2 2), hs5_2 2]
    have hmap : Stage2.mapV 1 toModSer5 LsecPS = v1_Lsec5 := by
      have h1 : Stage2.mapV 1 toModSer5 LsecPS =
          secLineV1 (toModSer5 x3PS) (toModSer5 y3PS) (toModSer5 z3PS) 1 1 1 := by
        unfold LsecPS secLineV1 Stage2.linFormV1
        simp only [Stage2.mapV_add, Stage2.mapV_smul, Stage2.mapV_monToV, map_sub, map_mul, map_one]
      rw [h1, hx3, hy3, hz3]; decide +kernel
    exact fun e => congrFun hmap e
  rcases certify_hensel_root LsecPS v1_Lsec5 hLsec5 .P6 v1_Lsec_m4_1 v1_Lsec_s5_1 rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) with ⟨m0r1, h0r1, h1r1, _, _, hmr1_4⟩
  rcases certify_hensel_root LsecPS v1_Lsec5 hLsec5 .V2 v1_Lsec_m4_2 v1_Lsec_s5_2 rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) with ⟨m0r2, h0r2, h1r2, _, _, hmr2_4⟩
  let r1 : ℤ_[7] := m0r1 + m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSFromTilde 1 LsecPS .P6 m0r1 h0r1 h1r1)
  let r2 : ℤ_[7] := m0r2 + m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSFromTilde 1 LsecPS .V2 m0r2 h0r2 h1r2)
  have hev_xyz3 : ∀ mm : ℤ_[7],
      let m3m := m0_2 2 + mm * evalPS (7 * mm) (dvd_mul_right 7 mm) sTildeV1
      evalPS (7 * mm) (dvd_mul_right 7 mm) x3PS = (diskParam .V1 m3m).1 ∧
      evalPS (7 * mm) (dvd_mul_right 7 mm) y3PS = (diskParam .V1 m3m).2.1 ∧
      evalPS (7 * mm) (dvd_mul_right 7 mm) z3PS = (diskParam .V1 m3m).2.2 := fun mm => by
    intro m3m
    refine ⟨?_, ?_, ?_⟩ <;>
    · dsimp only [x3PS, y3PS, z3PS, m3m, sV1, sTildeV1]
      rw [evalPS_seven_mul_compPS, evalPS_shiftPS, add_comm]; rfl
  let Lsec_m := Stage2.mapV 1 (evalPS (7 * m) (dvd_mul_right 7 m)) LsecPS
  let Lsec_Q := Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) Lsec_m
  have hLsec_m_eq : Lsec_m = secLineV1 (diskParam .V1 m3).1 (diskParam .V1 m3).2.1 (diskParam .V1 m3).2.2 1 1 1 := by
    rcases hev_xyz3 m with ⟨hx, hy, hz⟩
    dsimp only [Lsec_m, LsecPS, secLineV1, Stage2.linFormV1]
    simp only [Stage2.mapV_add, Stage2.mapV_smul, Stage2.mapV_monToV, map_sub, mul_one, hx, hy, hz]; rfl
  let Lsec_P0_PS : PowerSeries ℤ_[7] := Stage2.evalV 1 LsecPS 1 0 0
  let lsecP0m : ℤ_[7] := evalPS (7 * m) (dvd_mul_right 7 m) Lsec_P0_PS
  have hLsec_P0_ms5 : toModSer5 Lsec_P0_PS = v1_Lsec_P05 := by
    dsimp only [Lsec_P0_PS]; rw [Stage2.mapV_evalV, show Stage2.mapV 1 toModSer5 LsecPS = v1_Lsec5 from funext hLsec5, map_one, map_zero]
    decide +kernel
  have hLP0_c : Stage2.evalV 1 Lsec_Q 1 0 0 = (lsecP0m : ℚ_[7]) := by
    have h := evalV_mapV_Q7_evalPS LsecPS m 1 0 0; simp only [PadicInt.coe_one, PadicInt.coe_zero] at h
    rw [show Lsec_Q = _ from rfl, h, evalV_evalPS_P0]
  have hLP0_ne : Stage2.evalV 1 Lsec_Q 1 0 0 ≠ 0 := by
    rw [hLP0_c]; exact coe_evalPS_ne_of_ms5 hLsec_P0_ms5 (by decide) m
  have hLsec_ne : Lsec_Q ≠ 0 := fun h0 => hLP0_ne (by rw [h0, Stage2.evalV_zero])
  have hLsec_div : Stage2.divHom 1 Lsec_Q hLsec_ne =
      Finsupp.single (Stage2.ptPlace (diskParamPt .V1 m3)) 1 +
      Finsupp.single (Stage2.ptPlace (diskParamPt .P4 0)) 1 +
      Finsupp.single (Stage2.ptPlace (diskParamPt .P6 r1)) 1 +
      Finsupp.single (Stage2.ptPlace (diskParamPt .V2 r2)) 1 := by
    let pts : Fin 4 → Stage2.QfPoint ℚ_[7] := ![diskParamPt .V1 m3, diskParamPt .P4 0, diskParamPt .P6 r1, diskParamPt .V2 r2]
    have hinj : Function.Injective (fun i => Stage2.ptPlace (pts i)) := fun i j hij => by
      fin_cases i <;> fin_cases j <;>
        first | rfl | exact absurd (ptPlace_diskParamPt_inj hij).1 (by decide)
    have hord : ∀ i : Fin 4, (1 : ℤ) ≤ Stage2.divHom 1 Lsec_Q hLsec_ne (Stage2.ptPlace (pts i)) := fun i => by
      fin_cases i
      · change (1 : ℤ) ≤ Stage2.divHom 1 Lsec_Q hLsec_ne (Stage2.ptPlace (diskParamPt .V1 m3))
        have hpos : (0 : ℤ) < Stage2.divHom 1 Lsec_Q hLsec_ne (Stage2.ptPlace (diskParamPt .V1 m3)) := by
          unfold diskParamPt; rw [Stage2.divHom_ptPlace_pos_iff]
          change Stage2.evalV 1 (Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) Lsec_m)
            (algebraMap ℤ_[7] ℚ_[7] (diskParam .V1 m3).1)
            (algebraMap ℤ_[7] ℚ_[7] (diskParam .V1 m3).2.1)
            (algebraMap ℤ_[7] ℚ_[7] (diskParam .V1 m3).2.2) = 0
          rw [← Stage2.mapV_evalV, hLsec_m_eq, evalV_secLineV1_left (qfPoly_diskParam .V1 m3), map_zero]
        omega
      · change (1 : ℤ) ≤ Stage2.divHom 1 Lsec_Q hLsec_ne (Stage2.ptPlace (diskParamPt .P4 0))
        have hpos : (0 : ℤ) < Stage2.divHom 1 Lsec_Q hLsec_ne (Stage2.ptPlace (diskParamPt .P4 0)) := by
          rw [diskParamPt_P4_zero]; unfold Stage2.P4_pt; rw [Stage2.divHom_ptPlace_pos_iff]
          change Stage2.evalV 1 (Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) Lsec_m)
            (algebraMap ℤ_[7] ℚ_[7] 1) (algebraMap ℤ_[7] ℚ_[7] 1) (algebraMap ℤ_[7] ℚ_[7] 1) = 0
          rw [← Stage2.mapV_evalV, hLsec_m_eq, evalV_secLineV1_right (by unfold qfPoly; ring), map_zero]
        omega
      · change (1 : ℤ) ≤ Stage2.divHom 1 Lsec_Q hLsec_ne (Stage2.ptPlace (diskParamPt .P6 r1))
        exact le_of_eq ((henselRootPSFrom_spec 1 LsecPS .P6 m0r1 h0r1 h1r1 m).2.2 hLsec_ne).symm
      · change (1 : ℤ) ≤ Stage2.divHom 1 Lsec_Q hLsec_ne (Stage2.ptPlace (diskParamPt .V2 r2))
        exact le_of_eq ((henselRootPSFrom_spec 1 LsecPS .V2 m0r2 h0r2 h1r2 m).2.2 hLsec_ne).symm
    have h4 := line_div_eq_four_pts hLsec_ne pts hinj hord
    rw [h4, Fin.sum_univ_four]; simp only [pts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
  let F4_PS : PowerSeries ℤ_[7] := qcF4Prim (diskSpec .V1).xPS (diskSpec .V1).yPS (diskSpec .V1).zPS
  let Lsec_V1_PS : PowerSeries ℤ_[7] := Stage2.evalV 1 LsecPS (diskSpec .V1).xPS (diskSpec .V1).yPS (diskSpec .V1).zPS
  rcases toModSer5_coords .V1 with ⟨hxV1, hyV1, hzV1⟩
  have hF4_ms5 : toModSer5 F4_PS = v1_F4_5 := by
    dsimp only [F4_PS]; simp only [qcF4Prim, map_add, map_sub, map_mul, map_pow, map_ofNat, hxV1, hyV1, hzV1]
    decide +kernel
  have hLsecV1_ms5 : toModSer5 Lsec_V1_PS = v1_Lsec_eval5 := by
    dsimp only [Lsec_V1_PS]
    rw [Stage2.mapV_evalV, show Stage2.mapV 1 toModSer5 LsecPS = v1_Lsec5 from funext hLsec5, hxV1, hyV1, hzV1]
    decide +kernel
  obtain ⟨m_star, hm_star_F4, hm_star_4⟩ := exists_evalPS_eq_zero_and_mod4 F4_PS
    (by rw [toZMod_coeff0_of_ms5 hF4_ms5]; decide)
    (by rw [toZMod_coeff1_of_ms5 hF4_ms5]; decide) 1341 (by rw [hF4_ms5]; decide +kernel)
  have hm_star_Lsec : evalPS (7 * m_star) (dvd_mul_right 7 m_star) Lsec_V1_PS = 0 := by
    let p_s := diskParam .V1 m_star
    have hF4_s : qcF4Prim p_s.1 p_s.2.1 p_s.2.2 = 0 := by
      have h1 : evalPS (7 * m_star) (dvd_mul_right 7 m_star) F4_PS = qcF4Prim p_s.1 p_s.2.1 p_s.2.2 := by
        dsimp only [F4_PS, p_s]; simp only [qcF4Prim, map_add, map_sub, map_mul, map_pow, map_ofNat]; rfl
      rw [← h1]; exact hm_star_F4
    let evS := evalPS (7 * m_star) (dvd_mul_right 7 m_star)
    have hFPw_s := v1_mstar_fPw_zero m_star hF4_s
    have hm3_eq : m_star = m0_2 2 + m_star * evS sTildeV1 :=
      (henselRootPSFrom_spec 3 (fPwCubicPS .V1 2) .V1 (m0_2 2) (h0_2 2) (h1_2 2) m_star).2.1 m_star hFPw_s
    rcases hev_xyz3 m_star with ⟨hx3s, hy3s, hz3s⟩
    rw [← hm3_eq] at hx3s hy3s hz3s
    have hLs_eq : Stage2.mapV 1 evS LsecPS = secLineV1 p_s.1 p_s.2.1 p_s.2.2 1 1 1 := by
      dsimp only [LsecPS, secLineV1, Stage2.linFormV1]
      simp only [Stage2.mapV_add, Stage2.mapV_smul, Stage2.mapV_monToV, map_sub, mul_one]
      rw [hx3s, hy3s, hz3s]
    have hevL := (evalV_evalPS_disk LsecPS .V1 m_star).symm
    rw [hLs_eq, evalV_secLineV1_left (qfPoly_diskParam .V1 m_star)] at hevL
    exact hevL
  let qL_PS := divLinearPS m_star Lsec_V1_PS hm_star_Lsec
  let qF_PS := divLinearPS m_star F4_PS hm_star_F4
  have hqL_u : PadicInt.toZMod (PowerSeries.constantCoeff qL_PS) ≠ 0 := by
    rw [toZMod_constantCoeff_divLinearPS, toZMod_coeff1_of_ms5 hLsecV1_ms5]; decide
  have hqF_u : PadicInt.toZMod (PowerSeries.constantCoeff qF_PS) ≠ 0 := by
    rw [toZMod_constantCoeff_divLinearPS, toZMod_coeff1_of_ms5 hF4_ms5]; decide
  have hF4_eq_ev : qcF4Prim (diskParam .V1 m).1 (diskParam .V1 m).2.1 (diskParam .V1 m).2.2 =
      (7 * m - 7 * m_star) * evalPS (7 * m) (dvd_mul_right 7 m) qF_PS := by
    have h1 : qcF4Prim (diskParam .V1 m).1 (diskParam .V1 m).2.1 (diskParam .V1 m).2.2 =
        evalPS (7 * m) (dvd_mul_right 7 m) F4_PS := by
      dsimp only [F4_PS]; simp only [qcF4Prim, map_add, map_sub, map_mul, map_pow, map_ofNat]; rfl
    rw [h1, eq_X_sub_mul_divLinearPS m_star F4_PS hm_star_F4, map_mul, map_sub, evalPS_X, evalPS_C]
  have hLsec_eq_ev : Stage2.evalV 1 Lsec_m (diskParam .V1 m).1 (diskParam .V1 m).2.1 (diskParam .V1 m).2.2 =
      (7 * m - 7 * m_star) * evalPS (7 * m) (dvd_mul_right 7 m) qL_PS := by
    rw [evalV_evalPS_disk]; change evalPS (7 * m) (dvd_mul_right 7 m) Lsec_V1_PS = _
    rw [eq_X_sub_mul_divLinearPS m_star Lsec_V1_PS hm_star_Lsec, map_mul, map_sub, evalPS_X, evalPS_C]
  have hlin_ne : ((7 * m - 7 * m_star : ℤ_[7]) : ℚ_[7]) ≠ 0 := fun h0 => hF4 (by
    rw [hF4_eq_ev, PadicInt.coe_eq_zero.mp h0, zero_mul])
  have hqLm_u : PadicInt.toZMod (evalPS (7 * m) (dvd_mul_right 7 m) qL_PS) ≠ 0 := by rw [toZMod_evalPS]; exact hqL_u
  have hqFm_u : PadicInt.toZMod (evalPS (7 * m) (dvd_mul_right 7 m) qF_PS) ≠ 0 := by rw [toZMod_evalPS]; exact hqF_u
  have hqLm_ne : (evalPS (7 * m) (dvd_mul_right 7 m) qL_PS : ℚ_[7]) ≠ 0 := fun h0 => hqLm_u (by rw [PadicInt.coe_eq_zero.mp h0, map_zero])
  have hLQ_c : Stage2.evalV 1 Lsec_Q (diskParam .V1 m).1 (diskParam .V1 m).2.1 (diskParam .V1 m).2.2 =
      ((7 * m - 7 * m_star : ℤ_[7]) : ℚ_[7]) * (evalPS (7 * m) (dvd_mul_right 7 m) qL_PS : ℚ_[7]) := by
    rw [evalV_mapV_Q7_evalPS, hLsec_eq_ev, PadicInt.coe_mul]
  have hLQ_ne : Stage2.evalV 1 Lsec_Q (diskParam .V1 m).1 (diskParam .V1 m).2.1 (diskParam .V1 m).2.2 ≠ 0 := by
    rw [hLQ_c]; exact mul_ne_zero hlin_ne hqLm_ne
  rcases h7LocQ7_ptDiv0_direct_T2_with_secant .V1 .P1 .V0 .P4 .P6 .V2 m mT2_0 mT2_1 m3 r1 r2
    T2_div hT2.deg hT2_split' Lsec_Q hLsec_ne hLsec_div
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hLQ_ne hLP0_ne with ⟨hd_T2, hv_T2⟩
  exact ⟨mT2_0, mT2_1, r1, r2, m_star, lsecP0m, Lsec_Q, qL_PS, qF_PS,
    hm_star_4, hmT2_4 0, hmT2_4 1, hmr1_4 m, hmr2_4 m,
    by rw [toZMod_evalPS_of_ms5 hLsec_P0_ms5 m]; decide,
    by rw [mod5To343_evalPS_seven_mul _ _ hLsec_P0_ms5 m]; rfl,
    hqLm_u, hqFm_u,
    by rw [mod5To343_evalPS_divLinearPS m_star 1341 hm_star_4 Lsec_V1_PS hm_star_Lsec v1_Lsec_eval5 hLsecV1_ms5 m]; rfl,
    by rw [mod5To343_evalPS_divLinearPS m_star 1341 hm_star_4 F4_PS hm_star_F4 v1_F4_5 hF4_ms5 m]; rfl,
    hlin_ne, hF4_eq_ev, hLQ_c, hLP0_c, hd_T2, hv_T2⟩

/-- **Vacant Disk `V1` Elimination**: no rational point with `qcF4Prim ≠ 0` lies in the residue disk `V1`. -/
theorem disk_V1_elim (m : ℤ_[7]) (T2_div T3_div : Stage2.Div ℚ_[7])
    (hT2 : IsChowWDiv 3 T2_div (t2DenW (diskParam .V1 m).1 (diskParam .V1 m).2.1 (diskParam .V1 m).2.2)
      (fun a b c => qcT2ChowW a b c (diskParam .V1 m).1 (diskParam .V1 m).2.1 (diskParam .V1 m).2.2))
    (hT3 : IsChowWDiv 4 T3_div (qcT3DenW (diskParam .V1 m).1 (diskParam .V1 m).2.1 (diskParam .V1 m).2.2)
      (fun a b c => qcT3ChowW a b c (diskParam .V1 m).1 (diskParam .V1 m).2.1 (diskParam .V1 m).2.2))
    (hF4 : qcF4Prim (diskParam .V1 m).1 (diskParam .V1 m).2.1 (diskParam .V1 m).2.2 ≠ 0)
    (h2 : qcH2 .V1 m T2_div T3_div hT2.deg hT3.deg = 0) : False := by
  obtain ⟨y, hy⟩ : ∃ y : ZMod (7 ^ 3), mod5To343 (PadicInt.toZModPow 5 m) = y := ⟨_, rfl⟩
  rcases v1_T2_secant_bundle m T2_div hT2 hF4 with
    ⟨mT2_0, mT2_1, r1, r2, m_star, lsecP0m, Lsec_Q, qL_PS, qF_PS,
      _, hmT2_0, hmT2_1, hmr1, hmr2, hlsecP0_u, hlsecP0_343,
      hqLm_u, hqFm_u, hqL_343, hqF_343, hlin_ne, hF4_eq_ev, hLQ_c, hLP0_c, hd_T2, hv_T2⟩
  rcases t3V1_decomp m T3_div hT3 with ⟨fT3Q, fT3P0, mT3, hfT3Q_u, hfT3P0_u, hfT3Q5, hfT3P05, hmT3_4, hd_T3, hv_T3⟩
  rcases toModSer5_coords .V1 with ⟨hxV1, hyV1, hzV1⟩
  have h0 := congrArg (fun x => mod5To343 (PadicInt.toZModPow 5 x)) h2
  rw [map_zero, map_zero] at h0
  apply v1_no_root_mod343 y
  have hd_P1 := disjoint_ptDiv0Q7_baseAltQ7 .V1 .P1 (by decide) (by decide) m
  have hd_P2 := disjoint_ptDiv0Q7_baseAltQ7 .V1 .P2 (by decide) (by decide) m
  have hd_P4 := disjoint_ptDiv0Q7_baseAltQ7 .V1 .P4 (by decide) (by decide) m
  have hd_2P2 := Disjoint.mono_right (support_zsmul_subset (2 : ℤ) _) hd_P2
  have hd_2P4 := Disjoint.mono_right (support_zsmul_subset (2 : ℤ) _) hd_P4
  have hd_a := disjoint_support_sub hd_T3 hd_T2
  have hd_b := disjoint_support_sub hd_a hd_P1
  have hd_c := disjoint_support_add hd_b hd_2P2
  let l1m : ℤ_[7] := (diskParam .V1 m).1 + (diskParam .V1 m).2.1 + (diskParam .V1 m).2.2
  let psi2Nm : ℤ_[7] := qcPsi2Num (diskParam .V1 m).1 (diskParam .V1 m).2.1 (diskParam .V1 m).2.2
  let psi2Drest : ℤ_[7] := ((diskParam .V1 m).1 - (diskParam .V1 m).2.2) * (diskParam .V1 m).2.2
  have hL1_ms5 : toModSer5 ((diskSpec .V1).xPS + (diskSpec .V1).yPS + (diskSpec .V1).zPS) = v1_L1_5 := by
    simp only [map_add, hxV1, hyV1, hzV1]; decide +kernel
  have hpsi2N_ms5 : toModSer5 (qcPsi2Num (diskSpec .V1).xPS (diskSpec .V1).yPS (diskSpec .V1).zPS) = v1_psi2N5 := by
    simp only [qcPsi2Num, qcG5Prim, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, hxV1, hyV1, hzV1]; decide +kernel
  have hpsi2Dr_ms5 : toModSer5 (((diskSpec .V1).xPS - (diskSpec .V1).zPS) * (diskSpec .V1).zPS) = v1_psi2D_rest5 := by
    simp only [map_sub, map_mul, hxV1, hzV1]; decide +kernel
  have hl1m_eq : l1m = evalPS (7 * m) (dvd_mul_right 7 m) ((diskSpec .V1).xPS + (diskSpec .V1).yPS + (diskSpec .V1).zPS) := by
    simp only [l1m, map_add]; rfl
  have hp2N_eq : psi2Nm = evalPS (7 * m) (dvd_mul_right 7 m) (qcPsi2Num (diskSpec .V1).xPS (diskSpec .V1).yPS (diskSpec .V1).zPS) := by
    dsimp only [psi2Nm]; simp only [qcPsi2Num, qcG5Prim, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]; rfl
  have hp2Dr_eq : psi2Drest = evalPS (7 * m) (dvd_mul_right 7 m) (((diskSpec .V1).xPS - (diskSpec .V1).zPS) * (diskSpec .V1).zPS) := by
    dsimp only [psi2Drest]; simp only [map_sub, map_mul]; rfl
  have hl1m_u : PadicInt.toZMod l1m ≠ 0 := by rw [hl1m_eq, toZMod_evalPS_of_ms5 hL1_ms5 m]; decide
  have hp2N_u : PadicInt.toZMod psi2Nm ≠ 0 := by rw [hp2N_eq, toZMod_evalPS_of_ms5 hpsi2N_ms5 m]; decide
  have hp2Dr_u : PadicInt.toZMod psi2Drest ≠ 0 := by rw [hp2Dr_eq, toZMod_evalPS_of_ms5 hpsi2Dr_ms5 m]; decide
  have hne_of_u : ∀ a : ℤ_[7], PadicInt.toZMod a ≠ 0 → (a : ℚ_[7]) ≠ 0 := fun a ha h0 => ha (by rw [PadicInt.coe_eq_zero.mp h0, map_zero])
  have hqLm_ne := hne_of_u _ hqLm_u
  have hqFm_ne := hne_of_u _ hqFm_u
  let logNumZ : ℤ_[7] := fT3P0 * l1m ^ 2 * evalPS (7 * m) (dvd_mul_right 7 m) qL_PS * psi2Nm
  let logDenZ : ℤ_[7] := fT3Q * lsecP0m * evalPS (7 * m) (dvd_mul_right 7 m) qF_PS * psi2Drest
  have hlogNum_u : PadicInt.toZMod logNumZ ≠ 0 := by
    dsimp only [logNumZ]; simp only [map_mul, map_pow]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hfT3P0_u (pow_ne_zero 2 hl1m_u)) hqLm_u) hp2N_u
  have hlogDen_u : PadicInt.toZMod logDenZ ≠ 0 := by
    dsimp only [logDenZ]; simp only [map_mul]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hfT3Q_u hlsecP0_u) hqFm_u) hp2Dr_u
  have hlog_comb :
      -log7 (((fT3Q : ℚ_[7]) / (((diskParam .V1 m).1 : ℚ_[7]) + (diskParam .V1 m).2.1 + (diskParam .V1 m).2.2) ^ 3) / (fT3P0 : ℚ_[7])) +
      log7 ((Stage2.evalV 1 Lsec_Q (diskParam .V1 m).1 (diskParam .V1 m).2.1 (diskParam .V1 m).2.2 /
        (((diskParam .V1 m).1 : ℚ_[7]) + (diskParam .V1 m).2.1 + (diskParam .V1 m).2.2)) / Stage2.evalV 1 Lsec_Q 1 0 0) +
      log7 (qcPsi2Q7 .V1 m) = log7 ((logNumZ : ℚ_[7]) / (logDenZ : ℚ_[7])) := by
    have hL1c : (((diskParam .V1 m).1 : ℚ_[7]) + (diskParam .V1 m).2.1 + (diskParam .V1 m).2.2) = (l1m : ℚ_[7]) := by simp [l1m]
    have hpsi2_c : qcPsi2Q7 .V1 m = (psi2Nm : ℚ_[7]) / (((7 * m - 7 * m_star : ℤ_[7]) : ℚ_[7]) *
        (evalPS (7 * m) (dvd_mul_right 7 m) qF_PS : ℚ_[7]) * (psi2Drest : ℚ_[7])) := by
      unfold qcPsi2Q7 qcPsi2Den; dsimp only [psi2Nm, psi2Drest]
      rw [hF4_eq_ev]; push_cast; ring
    have ha_ne : ((fT3Q : ℚ_[7]) / (l1m : ℚ_[7]) ^ 3) / (fT3P0 : ℚ_[7]) ≠ 0 :=
      div_ne_zero (div_ne_zero (hne_of_u _ hfT3Q_u) (pow_ne_zero 3 (hne_of_u _ hl1m_u))) (hne_of_u _ hfT3P0_u)
    have hb_ne : (((7 * m - 7 * m_star : ℤ_[7]) : ℚ_[7]) * (evalPS (7 * m) (dvd_mul_right 7 m) qL_PS : ℚ_[7]) / (l1m : ℚ_[7])) / (lsecP0m : ℚ_[7]) ≠ 0 :=
      div_ne_zero (div_ne_zero (mul_ne_zero hlin_ne hqLm_ne) (hne_of_u _ hl1m_u)) (hne_of_u _ hlsecP0_u)
    have hc_ne : (psi2Nm : ℚ_[7]) / (((7 * m - 7 * m_star : ℤ_[7]) : ℚ_[7]) * (evalPS (7 * m) (dvd_mul_right 7 m) qF_PS : ℚ_[7]) * (psi2Drest : ℚ_[7])) ≠ 0 :=
      div_ne_zero (hne_of_u _ hp2N_u) (mul_ne_zero (mul_ne_zero hlin_ne hqFm_ne) (hne_of_u _ hp2Dr_u))
    rw [hL1c, hLQ_c, hLP0_c, hpsi2_c, neg_add_eq_sub, ← log7_div hb_ne ha_ne, ← log7_mul (div_ne_zero hb_ne ha_ne) hc_ne]
    congr 1; dsimp only [logNumZ, logDenZ]; push_cast
    have h1 := hne_of_u _ hfT3Q_u; have h2 := hne_of_u _ hfT3P0_u; have h3 := hne_of_u _ hl1m_u
    have h4 := hne_of_u _ hlsecP0_u; have h5 := hne_of_u _ hp2Dr_u
    have hm_ne : (m : ℚ_[7]) - (m_star : ℚ_[7]) ≠ 0 := fun h0 => hlin_ne (by
      have h7c : ((7 : ℤ_[7]) : ℚ_[7]) = 7 := map_ofNat (algebraMap ℤ_[7] ℚ_[7]) 7
      rw [PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_mul, h7c]; linear_combination 7 * h0)
    field_simp [h1, h2, h3, h4, h5, hm_ne, hqFm_ne]
  have hqc_eq : qcH2 .V1 m T2_div T3_div hT2.deg hT3.deg =
      -((((-2 : ℤ_[7]) * h7LocQ7 (ptDiv0Q7 .V1 m) baseOffsetQ7 -
        (h7LocQ7 (ptDiv0Q7 .V1 m) (baseAltQ7 .P4) + h7LocQ7 (ptDiv0Q7 .V1 m) (baseAltQ7 .P6)) -
        ∑ j : Fin 3, (h7LocQ7 (ptDiv0Q7 .V1 m) (baseAltQ7 (t3V1_B3 j)) +
          h7LocQ7 (ptDiv0Q7 .V1 m) ⟨tinyDiv [(t3V1_B3 j, mT3 j, 0)], degDiv_tinyDiv _⟩)) -
        (-h7LocQ7 (ptDiv0Q7 .V1 m) baseOffsetQ7 +
         h7LocQ7 (ptDiv0Q7 .V1 m) (baseAltQ7 .P1) + h7LocQ7 (ptDiv0Q7 .V1 m) ⟨tinyDiv [(.P1, mT2_0, 0)], degDiv_tinyDiv _⟩ +
         h7LocQ7 (ptDiv0Q7 .V1 m) (baseAltQ7 .V0) + h7LocQ7 (ptDiv0Q7 .V1 m) ⟨tinyDiv [(.V0, mT2_1, 0)], degDiv_tinyDiv _⟩ -
         h7LocQ7 (ptDiv0Q7 .V1 m) (baseAltQ7 .P4) -
         h7LocQ7 (ptDiv0Q7 .V1 m) (baseAltQ7 .P6) - h7LocQ7 (ptDiv0Q7 .V1 m) ⟨tinyDiv [(.P6, r1, 0)], degDiv_tinyDiv _⟩ -
         h7LocQ7 (ptDiv0Q7 .V1 m) (baseAltQ7 .V2) - h7LocQ7 (ptDiv0Q7 .V1 m) ⟨tinyDiv [(.V2, r2, 0)], degDiv_tinyDiv _⟩) -
        h7LocQ7 (ptDiv0Q7 .V1 m) (baseAltQ7 .P1) + 2 * h7LocQ7 (ptDiv0Q7 .V1 m) (baseAltQ7 .P2) -
        2 * h7LocQ7 (ptDiv0Q7 .V1 m) (baseAltQ7 .P4))) +
      log7 ((logNumZ : ℚ_[7]) / (logDenZ : ℚ_[7])) - trueGlobalQ2 (aCoordsQ7 (Stage2.jEmb (diskParamPt .V1 m))) := by
    unfold qcH2
    rw [Eclean2Q7_eq, h7LocQ7_sub_right hd_c hd_2P4, h7LocQ7_add_right hd_b hd_2P2,
      h7LocQ7_sub_right hd_a hd_P1, h7LocQ7_sub_right hd_T3 hd_T2,
      h7LocQ7_zsmul_right 2 hd_P2, h7LocQ7_zsmul_right 2 hd_P4, hv_T3, hv_T2]
    have hr0 : h7LocQ7 (ptDiv0Q7 .V1 m) (rlineWDiv 0) = 0 := by
      simp [rlineWDiv, h7LocQ7_symm, h7LocQ7_zero_left]
    simp only [List.length_singleton, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_one, Int.cast_one, Int.cast_ofNat, one_mul, hr0]
    linear_combination hlog_comb
  rw [hqc_eq] at h0; rw [← h0]
  have hfT3Q_343 : mod5To343 (PadicInt.toZModPow 5 fT3Q) = v1Eval343 t3V1_fQ5 y := by
    rw [hfT3Q5]; unfold evalModSer5AtSevenMul v1Eval343; simp only [map_add, map_mul, map_pow, map_ofNat, hy]
    have h73 : (7 : ZMod (7 ^ 3)) ^ 3 = 0 := by decide
    have h74 : (7 : ZMod (7 ^ 3)) ^ 4 = 0 := by decide
    rw [mul_pow, mul_pow, mul_pow, h73, h74]; ring
  have hfT3P0_343 : mod5To343 (PadicInt.toZModPow 5 fT3P0) = v1Eval343 t3V1_fP05 y := by
    rw [hfT3P05]; unfold evalModSer5AtSevenMul v1Eval343; simp only [map_add, map_mul, map_pow, map_ofNat, hy]
    have h73 : (7 : ZMod (7 ^ 3)) ^ 3 = 0 := by decide
    have h74 : (7 : ZMod (7 ^ 3)) ^ 4 = 0 := by decide
    rw [mul_pow, mul_pow, mul_pow, h73, h74]; ring
  have hlogN_343 : mod5To343 (PadicInt.toZModPow 5 logNumZ) =
      v1Eval343 t3V1_fP05 y * (v1Eval343 v1_L1_5 y) ^ 2 * v1DivLin343 v1_Lsec_eval5 1341 y * v1Eval343 v1_psi2N5 y := by
    dsimp only [logNumZ]; simp only [map_mul, map_pow, hfT3P0_343, hl1m_eq, hp2N_eq, hqL_343,
      mod5To343_evalPS_seven_mul _ _ hL1_ms5 m, mod5To343_evalPS_seven_mul _ _ hpsi2N_ms5 m, hy]; rfl
  have hlogD_343 : mod5To343 (PadicInt.toZModPow 5 logDenZ) =
      v1Eval343 t3V1_fQ5 y * v1Eval343 v1_Lsec_P05 y * v1DivLin343 v1_F4_5 1341 y * v1Eval343 v1_psi2D_rest5 y := by
    have hp2Dr_343 : mod5To343 (PadicInt.toZModPow 5 psi2Drest) = v1Eval343 v1_psi2D_rest5 y := by
      rw [hp2Dr_eq, mod5To343_evalPS_seven_mul _ _ hpsi2Dr_ms5 m, hy]; rfl
    dsimp only [logDenZ]; simp only [map_mul, hfT3Q_343, hlsecP0_343, hp2Dr_343, hqF_343, hy]
  have hlog_343 : mod5To343 (PadicInt.toZModPow 5 (log7 ((logNumZ : ℚ_[7]) / (logDenZ : ℚ_[7])))) =
      log7Mod343 ((v1Eval343 t3V1_fP05 y * (v1Eval343 v1_L1_5 y) ^ 2 * v1DivLin343 v1_Lsec_eval5 1341 y * v1Eval343 v1_psi2N5 y) *
        (v1Eval343 t3V1_fQ5 y * v1Eval343 v1_Lsec_P05 y * v1DivLin343 v1_F4_5 1341 y * v1Eval343 v1_psi2D_rest5 y)⁻¹) := by
    rw [mod5To343_log7_div_Z7 _ _ hlogNum_u hlogDen_u, hlogN_343, hlogD_343]
  have hbase343 : ∀ (B : Disk11) (hBV : .V1 ≠ B) (hB0 : B ≠ .P0),
      mod5To343 (PadicInt.toZModPow 5 (h7LocQ7 (ptDiv0Q7 .V1 m) (baseAltQ7 B))) = v1Base343 B y := fun B hBV hB0 => by
    rw [toZModPow5_h7LocQ7_ptDiv0_baseAlt .V1 B hBV hB0 m, map_add, mod5To343_h7TinyBaseAlt5, hy]; rfl
  rw [Fin.sum_univ_three]
  simp only [t3V1_B3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    map_sub, map_add, map_neg, map_mul, map_ofNat, hlog_343,
    toZModPow5_trueGlobalQ2_disk, mod5To343_globalQ2Disk5,
    toZModPow5_h7LocQ7_ptDiv0_baseOffset, mod5To343_h7TinyBaseOffset5,
    hbase343 .P1 (by decide) (by decide), hbase343 .P2 (by decide) (by decide),
    hbase343 .P4 (by decide) (by decide), hbase343 .P6 (by decide) (by decide),
    hbase343 .V0 (by decide) (by decide), hbase343 .V2 (by decide) (by decide),
    mod5To343_h7LocQ7_ptDiv0_tinyDiv1 .V1 .P1 (by decide) (by decide),
    mod5To343_h7LocQ7_ptDiv0_tinyDiv1 .V1 .P2 (by decide) (by decide),
    mod5To343_h7LocQ7_ptDiv0_tinyDiv1 .V1 .P6 (by decide) (by decide),
    mod5To343_h7LocQ7_ptDiv0_tinyDiv1 .V1 .V0 (by decide) (by decide),
    mod5To343_h7LocQ7_ptDiv0_tinyDiv1 .V1 .V2 (by decide) (by decide),
    mod5To343_eq_henselM343 hmT2_0, mod5To343_eq_henselM343 hmT2_1,
    mod5To343_eq_henselM343 hmr1, mod5To343_eq_henselM343 hmr2,
    mod5To343_eq_henselM343 (hmT3_4 0), mod5To343_eq_henselM343 (hmT3_4 1), mod5To343_eq_henselM343 (hmT3_4 2), hy]
  unfold v1H2_343 v1Tiny343; ring

end BdmtvSplitCartan13.Stage4
